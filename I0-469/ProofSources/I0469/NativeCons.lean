module
public import I0469.NativeReader
public import I0469.NativeFormula

@[expose] public section
namespace PalomarI0469.NativeCons
open NativeControl NativeReader NativePairing PalomarI0469.Runtime M6.Source.Cantor

set_option maxRecDepth 10000

/-- The binary constructor splits the old stack, packs the operands, and
multiplies the resulting code by four to leave room for the tag. -/
structure Cons (stem exit : Site) : Prop where
  unpack : Split stem 2
  restore : Transfer (atSite stem "010") (atSite stem "1000") 7 2
  pack : PairLoop (atSite stem "1000") (atSite stem "110") 1 6 7
  test : Decrement (atSite stem "110") (atSite stem "111000") exit 7
  credit : IncRun 1 (atSite stem "111000") (atSite stem "1111") 4
  back : Jump (atSite stem "1111") (atSite stem "110") continueOne

def Cons.Check (stem exit : Site) : Prop :=
  let p := atSite stem
  Split.Check stem 2 ∧
  NativeResolver.transferEnd (p "010") 7 2 = some (p "1000") ∧
  NativeResolver.pairEnd (p "1000") 1 6 7 = some (p "110") ∧
  NativeResolver.decrement (p "110") 7 = some (p "111000", exit) ∧
  NativeResolver.increments 4 (p "111000") 1 = some (p "1111") ∧
  NativeResolver.jump (p "1111") continueOne = some (p "110")

instance (stem exit : Site) : Decidable (Cons.Check stem exit) := by
  unfold Cons.Check
  infer_instance

theorem Cons.ofCheck {stem exit : Site} (check : Cons.Check stem exit) : Cons stem exit := by
  obtain ⟨unpack, restore, pair, test, credit, back⟩ := check
  exact ⟨Split.ofCheck unpack, NativeResolver.transfer_sound restore, NativeResolver.pair_sound pair,
    NativeResolver.decrement_sound test, NativeResolver.increments_sound credit, NativeResolver.jump_sound back⟩

private def scaled (r : Registers) : Registers := write (write r 7 0) 1 (r 1 + 4 * r 7)

private theorem scale {stem exit : Site} (rows : Cons stem exit)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve (atSite stem "110") r exit (scaled r) := by
  let δ : Registers := fun i => if i = 1 then 4 else 0
  have body (s : Registers) : Advances reserve (atSite stem "111000") s (atSite stem "110")
      (addScaled s δ 1) := by
    have same : write s 1 (s 1 + 4) = addScaled s δ 1 := by
      funext i
      by_cases h : i = 1 <;> simp [write, addScaled, δ, h]
    rw [← same]
    exact (rows.credit.run nonempty s).trans (rows.back.run reserve _)
  have output : write (addScaled r δ (r 7)) 7 0 = scaled r := by
    funext i
    by_cases h₁ : i = 1 <;> by_cases h₇ : i = 7 <;>
      simp_all [scaled, addScaled, write, δ, Nat.mul_comm]
  simpa only [output] using accumulate rows.test rfl nonempty body r

/-- The archived compiler transposes the two components of the formula
code while keeping the WFF stack in its original orientation. -/
def result (r : Registers) : Registers :=
  let contents := decode (r 2)
  write (write r 2 contents.2) 1 (NativeFormula.imp contents.1 (r 1))

theorem Cons.run {stem exit : Site} (rows : Cons stem exit) {reserve : List Nat}
    (nonempty : reserve ≠ []) (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve (atSite stem "000") r exit (result r) := by
  let unpacked := unpaired 2 r
  let restored := transfer 7 2 unpacked
  let packed := paired 1 6 7 restored
  have full := (rows.unpack.run (by decide) (by decide) nonempty r).trans
    ((rows.restore.run (by decide) nonempty unpacked).trans
      ((rows.pack.run (by decide) (by decide) (by decide) nonempty restored).trans
        (scale rows nonempty packed)))
  have output : scaled packed = result r := by
    funext i
    by_cases h₁ : i = 1 <;> by_cases h₂ : i = 2 <;> by_cases h₆ : i = 6 <;> by_cases h₇ : i = 7 <;>
      simp_all [packed, restored, unpacked, scaled, paired, transfer, result, write,
        NativeFormula.imp, NativeFormula.tagged,
        unpaired_clean 2 r first second]
  exact output ▸ full

def resultWithTag (tag : Nat) (r : Registers) : Registers :=
  write (result r) 1 (result r 1 + tag)

def resolve (s : Site) (tag : Nat) : Option Site :=
  let stem := s.take (s.length - 3)
  if s = atSite stem "000" then do
    let (_, exit) ← NativeResolver.decrement (atSite stem "110") 7
    if Cons.Check stem exit then NativeResolver.increments tag exit 1 else none
  else none

theorem resolve_sound {s t : Site} {tag : Nat} (ok : resolve s tag = some t)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) : Advances reserve s r t (resultWithTag tag r) := by
  let stem := s.take (s.length - 3)
  by_cases source : s = atSite stem "000"
  · simp only [resolve, show s.take (s.length - 3) = stem from rfl, ite_eq_left source] at ok
    obtain ⟨⟨body, exit⟩, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    by_cases valid : Cons.Check stem exit
    · simp only [ite_eq_left valid] at rest
      rw [source]
      exact ((Cons.ofCheck valid).run nonempty r first second).trans
        ((NativeResolver.increments_sound rest).run nonempty (result r))
    · simp [valid] at rest
  · simp [resolve, stem, source] at ok

/-- The implication constructor in MP leaves the encoded comparison
formula on top and the original tail on the WFF stack. -/
theorem mp_cons {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve (bits "111101000") r (bits "1111100") (result r) := by
  have compiled : resolve (bits "111101000") 0 = some (bits "1111100") := by decide +kernel
  simpa [resultWithTag] using resolve_sound compiled nonempty r first second

end PalomarI0469.NativeCons
