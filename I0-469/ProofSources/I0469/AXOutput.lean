module
public import I0469.NativeAX
public import I0469.SymbolicFormula
public import I0451.Logic.AxiomBundle

@[expose] public section
namespace PalomarI0469.AXOutput
open NativeControl SymbolicFormula I0451.Logic M6.Source.Cantor

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def encoding : AxiomEncoding Nat :=
  ⟨NativeFormula.imp, NativeFormula.mem, NativeFormula.all, NativeFormula.equal,
    NativeFormula.existential, NativeFormula.conjunction⟩

def symbolicNeg (p : Value) : Value := .tagged 0 p (.number 1)

def symbols : AxiomEncoding Value :=
  ⟨Value.tagged 0, Value.tagged 1, Value.tagged 2, Value.tagged 3,
    fun a b => symbolicNeg (.tagged 2 a (symbolicNeg b)),
    fun a b => symbolicNeg (.tagged 0 a (symbolicNeg b))⟩

def bodyInput : Bank := put Value.input 2 (.packed (.input 3) (.input 2))

def bodyOutput : Bank :=
  let heads := symbols.heads (.input 4) (.input 5) (.input 3) (.input 1)
  let bundle := symbols.bundle (.input 4) (.input 5) (.input 3)
  put (put Value.input 2 (heads.foldr Value.packed (.input 2))) 1 bundle

private theorem body_checked :
    (SymbolicFormula.run (FormulaWords.operations NativeAX.bodyWords) bodyInput).any
      (fun out => bankMatches out bodyOutput) = true := by
  decide +kernel

theorem body_symbolic : SymbolicFormula.run (FormulaWords.operations NativeAX.bodyWords) bodyInput =
    some bodyOutput := by
  have check := body_checked
  cases result : SymbolicFormula.run (FormulaWords.operations NativeAX.bodyWords) bodyInput with
  | none => simp [result] at check
  | some out =>
    have eq : out = bodyOutput := banks_equal (by simpa only [result, Option.any_some] using check)
    exact congrArg some eq

private theorem fold_eval (forms : List Value) (tail : Value) (r : Registers) :
    (forms.foldr Value.packed tail).eval r = (forms.map (Value.eval r)).foldr pair (tail.eval r) := by
  induction forms with
  | nil => rfl
  | cons f rest ih => simp [Value.eval, ih]

def assembled (r : Registers) : Registers :=
  let heads := encoding.heads (r 4) (r 5) (r 3) (r 1)
  write (write r 2 (heads.foldr pair (r 2))) 1 (encoding.bundle (r 4) (r 5) (r 3))

theorem assemble (r : Registers) :
    FormulaMacros.run (FormulaWords.operations NativeAX.bodyWords) (write r 2 (pair (r 3) (r 2))) = assembled r := by
  have sound := SymbolicFormula.run_sound body_symbolic r
  simpa [bodyInput, bodyOutput, assembled, fold_eval, Value.eval, symbols, symbolicNeg, encoding,
    AxiomEncoding.heads, AxiomEncoding.bundle, AxiomEncoding.subset, AxiomEncoding.containerCode,
    AxiomEncoding.collectionCode, AxiomEncoding.extensionalityCode,
    NativeFormula.imp, NativeFormula.mem, NativeFormula.all, NativeFormula.equal,
    NativeFormula.negation, NativeFormula.existential, NativeFormula.conjunction] using sound

def arguments (r : Registers) : Registers :=
  let y := decode (r 8)
  let x := decode y.2
  let saved := pair (NativeFormula.all (r 4) (r 5)) (pair (r 1) (r 2))
  write (write (write (write r 1 x.1) 2 saved) 5 (r 5 + y.1)) 8 x.2

private theorem prepared (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    NativeAX.prepared r = write (arguments r) 2 (pair (arguments r 3) (arguments r 2)) := by
  funext i
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [NativeAX.prepared, NativeAX.gathered, NativeAX.firstFormula, NativeAX.afterRead, NativeAX.afterHeader,
      NativeAX.header, arguments, FormulaMacros.run, FormulaMacros.Macro.effect, FormulaMacros.paramRank,
      NativeStack.saved, NativeStack.emitted, NativeCons.resultWithTag, NativeCons.result,
      NativeReader.readResult, NativeReader.Reader.source, NativeReader.Reader.destination,
      NativeReader.unpaired, NativeReader.setPair, transfer, write, decode_pair, first, second,
      show pair 0 0 = 0 by rfl, NativeFormula.imp, NativeFormula.all, NativeFormula.tagged]

def checkedFormula (r : Registers) : Nat := if r 3 = r 4 ∨ r 3 = r 5 then 0 else r 1

def finish (r : Registers) : Registers :=
  write (write (write (write (write (write r 1 (checkedFormula r)) 3 0) 4 0) 5 0) 6 0) 7 0

private theorem finish_eq (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    NativeAX.finishAxiom r = finish r := by
  let split := write (write (write r 3 0) 6 (r 3)) 7 (r 3)
  have split_eq : duplicate 3 6 7 r = split := by simp [split, duplicate, first, second]
  let cleared := clearPair 5 6 split
  let tested := if r 5 = r 3 then write cleared 1 0 else cleared
  have tested_eq : discardIfEqual 5 6 split = tested := by
    unfold discardIfEqual tested cleared
    rw [show split 5 = r 5 by simp [split, write], show split 6 = r 3 by simp [split, write]]
  let moved := transfer 4 5 (transfer 7 6 tested)
  have v5 : moved 5 = r 4 := by
    by_cases equal : r 5 = r 3 <;> simp [moved, transfer, tested, equal, cleared, clearPair, split, write]
  have v6 : moved 6 = r 3 := by
    by_cases equal : r 5 = r 3 <;> simp [moved, transfer, tested, equal, cleared, clearPair, split, write]
  unfold NativeAX.finishAxiom
  dsimp only
  rw [split_eq, tested_eq]
  change discardIfEqual 5 6 moved = finish r
  unfold discardIfEqual
  rw [v5, v6]
  have checked : checkedFormula r = (if r 4 = r 3 ∨ r 5 = r 3 then 0 else r 1) := by
    have symmetric : (r 3 = r 4 ∨ r 3 = r 5) ↔ (r 4 = r 3 ∨ r 5 = r 3) := or_congr eq_comm eq_comm
    simp [checkedFormula, symmetric]
  funext i
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  by_cases ca : r 4 = r 3 <;> by_cases cb : r 5 = r 3 <;>
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [moved, tested, cleared, split, clearPair, transfer, write, finish, checked, ca, cb]

/-- AX saves generalization and the shared logical heads, then selects
the CXVG conjunction exactly when its two guarded labels differ. -/
theorem output (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    NativeAX.evaluate r = finish (assembled (arguments r)) := by
  unfold NativeAX.evaluate NativeAX.constructed
  rw [prepared r first second, assemble]
  apply finish_eq
  · simpa [assembled, arguments] using first
  · simpa [assembled, arguments] using second

end PalomarI0469.AXOutput
