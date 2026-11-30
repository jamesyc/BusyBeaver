module
public import I0469.NativeStack
public import I0469.DecoderRuns

@[expose] public section
namespace PalomarI0469.NativeResolver
open NativeControl NativePairing NativeStack PalomarI0469.Runtime Decoder

def canonical (s : Site) : Option Site :=
  match DecoderRuns.decode 118 root s with
  | some (w, _, 0) => some w
  | _ => none

theorem canonical_code {s w : Site} (ok : canonical s = some w) : tapeCode w = tapeCode s := by
  cases row : DecoderRuns.decode 118 root s with
  | none => simp [canonical, row] at ok
  | some p =>
    obtain ⟨word, port, rest⟩ := p
    cases rest with
    | zero =>
      have equal : word = w := by simpa [canonical, row] using ok
      subst w
      exact DecoderLookup.reassembles ((DecoderRuns.decode_eq _ _ _).symm.trans row)
    | succ n => simp [canonical, row] at ok

def StartsWith (s : Site) (port : Nat) : Prop :=
  DecoderRuns.decode 118 root s = some (s, port, 0)

instance (s : Site) (port : Nat) : Decidable (StartsWith s port) := by
  unfold StartsWith
  infer_instance

private theorem startsWith_exact {s : Site} {port : Nat} (ok : StartsWith s port) :
    decodeInstruction 118 root (tapeCode s) = some (s, port, 0) := by
  simpa only [StartsWith, DecoderRuns.decode_eq, DecoderLookup.decode_eq] using ok

def increment (s : Site) (i : Fin 9) : Option Site :=
  if StartsWith s (issueControl .inc i) then canonical (addressCarry s.reverse).reverse else none

def decrement (s : Site) (i : Fin 9) : Option (Site × Site) :=
  if StartsWith s (issueControl .dec i) then do
    let rest ← stripMarked false s.reverse 1
    let yes ← canonical (addressCarry s.reverse).reverse
    let no ← canonical (addressCarry rest).reverse
    return (yes, no)
  else none

def jump (s : Site) (port : Nat) : Option Site :=
  if StartsWith s port ∧ purePort port = true ∧ port ≠ workingStates then do
    let (target, _) ← pureUpdate port s
    canonical target
  else none

theorem increment_sound {s t : Site} {i : Fin 9} (ok : increment s i = some t) : Increment s t i := by
  unfold increment at ok
  split at ok
  · rename_i row
    exact ⟨startsWith_exact row, (canonical_code ok).symm⟩
  · contradiction

theorem decrement_sound {s yes no : Site} {i : Fin 9}
    (ok : decrement s i = some (yes, no)) : Decrement s yes no i := by
  unfold decrement at ok
  split at ok
  · rename_i row
    obtain ⟨rest, stripped, path⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨taken, take, target⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨skipped, skip, eq⟩ := Option.bind_eq_some_iff.mp target
    have same : (taken, skipped) = (yes, no) := Option.some.inj eq
    cases same
    exact ⟨startsWith_exact row, (canonical_code take).symm,
      by simp only [stripped, Option.map_some, (canonical_code skip).symm]⟩
  · contradiction

theorem jump_sound {s t : Site} {port : Nat} (ok : jump s port = some t) : Jump s t port := by
  unfold jump at ok
  split at ok
  · rename_i row
    obtain ⟨⟨address, growth⟩, update, target⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨startsWith_exact row.1, row.2.1, row.2.2,
      by simp only [update, Option.map_some, (canonical_code target).symm]⟩
  · contradiction

def increments : Nat → Site → Fin 9 → Option Site
  | 0, s, _ => some s
  | n + 1, s, i => (increment s i).bind fun t => increments n t i

theorem increments_sound {n : Nat} {s t : Site} {i : Fin 9}
    (ok : increments n s i = some t) : IncRun i s t n := by
  induction n generalizing s with
  | zero =>
    have same : s = t := Option.some.inj ok
    subst t
    exact .done s
  | succ n ih =>
    simp only [increments] at ok
    obtain ⟨middle, step, next⟩ := Option.bind_eq_some_iff.mp ok
    exact .step (increment_sound step) (ih next)

def closeLoop (beginning back exit : Site) (port : Nat) : Option Site := do
  let returnSite ← jump back port
  if returnSite = beginning then some exit else none

theorem closeLoop_sound {s back exit t : Site} {port : Nat}
    (ok : closeLoop s back exit port = some t) : exit = t ∧ Jump back s port := by
  unfold closeLoop at ok
  obtain ⟨ret, backJump, closes⟩ := Option.bind_eq_some_iff.mp ok
  by_cases same : ret = s
  · subst ret
    exact ⟨by simpa using closes, jump_sound backJump⟩
  · simp [same] at closes

/-- Resolve a transfer from its first instruction through its checked
back edge. The result is the canonical instruction at the loop exit. -/
def transferEnd (s : Site) (src dst : Fin 9) : Option Site := do
  let (credit, exit) ← decrement s src
  let back ← increment credit dst
  closeLoop s back exit continueOne

theorem transfer_sound {s t : Site} {src dst : Fin 9}
    (ok : transferEnd s src dst = some t) : Transfer s t src dst := by
  unfold transferEnd at ok
  obtain ⟨⟨credit, exit⟩, test, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨back, inc, endRun⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨rfl, again⟩ := closeLoop_sound endRun
  exact ⟨credit, back, continueOne, decrement_sound test, increment_sound inc, again⟩

def drainEnd (s : Site) (src : Fin 9) : Option Site := do
  let (back, exit) ← decrement s src
  closeLoop s back exit continueZero

theorem drain_sound {s t : Site} {src : Fin 9} (ok : drainEnd s src = some t) : Drain s t src := by
  unfold drainEnd at ok
  obtain ⟨⟨back, exit⟩, test, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl, again⟩ := closeLoop_sound tail
  exact ⟨back, continueZero, decrement_sound test, again⟩

def duplicateEnd (s : Site) (src a b : Fin 9) : Option Site := do
  let (first, exit) ← decrement s src
  let second ← increment first a
  let back ← increment second b
  closeLoop s back exit continueOne

theorem duplicate_sound {s t : Site} {src a b : Fin 9}
    (ok : duplicateEnd s src a b = some t) : Duplicate s t src a b := by
  unfold duplicateEnd at ok
  obtain ⟨⟨first, exit⟩, test, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨second, addA, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨back, addB, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨rfl, again⟩ := closeLoop_sound tail
  exact ⟨first, second, back, continueOne, decrement_sound test, increment_sound addA,
    increment_sound addB, again⟩

def pairEnd (s : Site) (a b out : Fin 9) : Option Site := do
  let test ← duplicateEnd s b a out
  let (move, exit) ← decrement test a
  let credit ← transferEnd move a b
  let back ← increment credit out
  closeLoop s back exit canonicalContinueTwo

theorem pair_sound {s t : Site} {a b out : Fin 9}
    (ok : pairEnd s a b out = some t) : PairLoop s t a b out := by
  unfold pairEnd at ok
  obtain ⟨test, gather, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨move, exit⟩, dec, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨credit, moveBack, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨back, inc, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨rfl, again⟩ := closeLoop_sound tail
  exact ⟨test, move, credit, back, canonicalContinueTwo, duplicate_sound gather, decrement_sound dec,
    transfer_sound moveBack, increment_sound inc, again⟩

def pushEnd (s : Site) : Option Site := do
  let pairEntry ← transferEnd s 2 6
  let store ← pairEnd pairEntry 1 6 7
  transferEnd store 7 2

theorem push_sound {s t : Site} (ok : pushEnd s = some t) : Push s t := by
  unfold pushEnd at ok
  obtain ⟨pairEntry, move, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨store, pack, tail⟩ := Option.bind_eq_some_iff.mp tail
  exact ⟨pairEntry, store, transfer_sound move, pair_sound pack, transfer_sound tail⟩

def emitEnd (s : Site) (p : Fin 9) : Option Site := do
  let copy ← pushEnd s
  let restore ← duplicateEnd copy p 6 1
  transferEnd restore 6 p

theorem emit_sound {s t : Site} {p : Fin 9} (ok : emitEnd s p = some t) : Emit s t p := by
  unfold emitEnd at ok
  obtain ⟨copy, save, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨restore, take, tail⟩ := Option.bind_eq_some_iff.mp tail
  exact ⟨copy, restore, push_sound save, duplicate_sound take, transfer_sound tail⟩

end PalomarI0469.NativeResolver
