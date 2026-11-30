module
public import I0469.Replay
import Mathlib.Data.Nat.Bits

@[expose] public section
namespace PalomarI0469
open BinaryTape

def tapeCode (bits : List Bool) : Nat := bits.foldr pushBit 0

def pack (c : Conf) : Packed := (c.q, tapeCode c.l, tapeCode c.r)

@[simp] private theorem code_nil : tapeCode [] = 0 := rfl

@[simp] private theorem code_cons (b : Bool) (bs : List Bool) :
    tapeCode (b :: bs) = pushBit b (tapeCode bs) := rfl

private theorem code_trim (bs : List Bool) : tapeCode (trim bs) = tapeCode bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [trim_cons]
    split
    · rename_i h
      have hzero : tapeCode bs = 0 := by rw [← ih, h.2]; rfl
      simp [pushBit, h.1, hzero]
    · simp only [code_cons, ih]

private theorem code_head (bs : List Bool) : (tapeCode bs).testBit 0 = bs.headD false := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    cases b <;> simp [pushBit, Nat.testBit_zero]

private theorem code_tail (bs : List Bool) : tapeCode bs / 2 = tapeCode bs.tail := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    cases b with
    | false => simp [pushBit]
    | true => simp [pushBit]; omega

theorem pack_step (M : TMN) (c : Conf) : (step M c).map pack = packedStep M (pack c) := by
  obtain ⟨q, l, r⟩ := c
  simp only [step, packedStep, pack, code_head]
  cases M q (r.headD false) with
  | none => rfl
  | some row =>
    obtain ⟨w, d, next⟩ := row
    cases d <;> simp [pack, zc, zl, code_trim, code_tail]

theorem pack_run (M : TMN) (n : Nat) (c : Conf) :
    (run M n c).map pack = packedRun M n (pack c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [run, packedRun, ← pack_step]
    cases step M c with
    | none => rfl
    | some d => exact ih d

theorem tapeCode_append (l r : List Bool) :
    tapeCode (l ++ r) = l.foldr pushBit (tapeCode r) := by
  simp only [tapeCode, List.foldr_append]

theorem pack_zc (q : Nat) (l r : List Bool) :
    pack (zc q l r) = (q, tapeCode l, tapeCode r) := by
  simp only [zc, pack, code_trim]

theorem tapeCode_fixed_width {a b : List Bool} (width : a.length = b.length)
    (code : tapeCode a = tapeCode b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at width
  | cons bit left ih =>
    cases b with
    | nil => simp at width
    | cons other right =>
      have head : bit = other := by
        simpa only [code_head, List.headD_cons] using congrArg (fun n : Nat => n.testBit 0) code
      have tail : tapeCode left = tapeCode right := by
        simpa only [code_tail, List.tail_cons] using congrArg (fun n : Nat => n / 2) code
      have remaining : left.length = right.length := by
        simp only [List.length_cons] at width
        omega
      obtain rfl := head
      rw [ih remaining tail]

private theorem bits_tapeCode (word : List Bool) : (tapeCode word).bits = trim word := by
  induction word with
  | nil => exact Nat.zero_bits
  | cons bit rest ih =>
    cases bit with
    | false =>
      by_cases empty : trim rest = []
      · have zero : tapeCode rest = 0 := by rw [← code_trim rest, empty]; rfl
        simp [trim_cons, empty, zero, pushBit, Nat.zero_bits]
      · have nz : tapeCode rest ≠ 0 := by
          intro zero
          apply empty
          rw [← ih, zero, Nat.zero_bits]
        simpa [trim_cons, empty, pushBit, ih] using Nat.bit0_bits (tapeCode rest) nz
    | true => simp [trim_cons, pushBit, ih]

private def normalize (c : Conf) : Conf := zc c.q c.l c.r

private theorem normal_zc (q : Nat) (l r : List Bool) :
    normalize (zc q l r) = zc q l r := by
  simp [normalize, zc, trim_trim]

private def unpack (c : Packed) : Conf :=
  ⟨c.1, c.2.1.bits, c.2.2.bits⟩

private theorem unpack_pack (c : Conf) : unpack (pack c) = normalize c := by
  simp only [unpack, pack, normalize, zc, bits_tapeCode]

private theorem run_normal {M : TMN} {n : Nat} {c d : Conf} (hc : normalize c = c)
    (trace : run M n c = some d) : normalize d = d := by
  induction n generalizing c with
  | zero =>
    have same : c = d := Option.some.inj trace
    rwa [same] at hc
  | succ n ih =>
    cases edge : step M c with
    | none => simp [run, edge] at trace
    | some next =>
      have normal : normalize next = next := by
        simp only [step] at edge
        split at edge
        · contradiction
        · cases edge; exact normal_zc _ _ _
        · cases edge; exact normal_zc _ _ _
      exact ih normal (by simpa only [run, edge] using trace)

/-- The packed and list runs agree in both directions on normalized tapes. -/
theorem run_of_packed_zc {M : TMN} {n q q' : Nat} {l r l' r' : List Bool}
    (trace : packedRun M n (pack (zc q l r)) = some (pack (zc q' l' r'))) :
    run M n (zc q l r) = some (zc q' l' r') := by
  have mapped := (pack_run M n (zc q l r)).trans trace
  cases replay : run M n (zc q l r) with
  | none => simp [replay] at mapped
  | some c =>
    have same : pack c = pack (zc q' l' r') := by simpa only [replay, Option.map_some, Option.some.injEq] using mapped
    have normalized := congrArg unpack same
    rw [unpack_pack, unpack_pack, run_normal (normal_zc q l r) replay, normal_zc] at normalized
    exact congrArg some normalized

end PalomarI0469
