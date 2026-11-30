module
public import I0469.ExtraProgram
public import I0469.SymbolicFormula

@[expose] public section
namespace PalomarI0469.ExtraOutput
open NativeControl SymbolicFormula M6.Source.Cantor

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def initial : Bank := put (put (put Value.input 3 (.number 0)) 4 (.number 0)) 5 (.number 0)
def choiceResult : Option Bank := SymbolicFormula.run NativeExtra.choiceProgram initial
def afterChoice : Bank := choiceResult.getD initial
def rankResult : Option Bank := SymbolicFormula.run NativeExtra.rankProgram afterChoice
def afterRank : Bank := rankResult.getD afterChoice

def nextWord (state : Bank) (word : Value) : Bank :=
  put (put state 2 (.packed (state 1) (state 2))) 1 word

def checked (base : Bank) (result : Option Bank) : Bool := result.any fun out =>
  (out 1).closed && bankMatches out (nextWord base (out 1))

theorem checked_sound {base : Bank} {result : Option Bank} (check : checked base result = true) :
    let out := result.getD base
    result = some out ∧ (out 1).closed = true ∧ out = nextWord base (out 1) := by
  cases result with
  | none => contradiction
  | some out =>
    have check' := Bool.and_eq_true_iff.mp check
    exact ⟨rfl, check'.1, banks_equal check'.2⟩

theorem choice_checked : checked initial choiceResult = true := by decide +kernel
theorem rank_checked : checked afterChoice rankResult = true := by decide +kernel

def choiceCode : Nat := (afterChoice 1).eval (fun _ => 0)
def rankCode : Nat := (afterRank 1).eval (fun _ => 0)

theorem choice_word_closed : (afterChoice 1).closed = true := (checked_sound choice_checked).2.1
theorem rank_word_closed : (afterRank 1).closed = true := (checked_sound rank_checked).2.1

def store (r : Registers) (word : Nat) : Registers := write (write r 2 (pair (r 1) (r 2))) 1 word

private theorem values_nextWord (base : Bank) (word : Value) (r : Registers) :
    values (nextWord base word) r = store (values base r) (word.eval r) := by
  simp only [nextWord, values_put, Value.eval, store] <;> rfl

private theorem initial_values (r : Registers) (mode : r 3 = 0) :
    values initial r = write (write r 4 0) 5 0 := by
  have same : write r 3 0 = r := by simpa only [mode] using write_same r 3
  simp only [initial, values_put, Value.eval]
  change write (write (write r 3 0) 4 0) 5 0 = _
  rw [same]

theorem output (r : Registers) (mode : r 3 = 0) :
    NativeExtra.evaluate r = store (store (write (write r 4 0) 5 0) choiceCode) rankCode := by
  obtain ⟨choice_eq, choice_closed, choice_shape⟩ := checked_sound choice_checked
  obtain ⟨rank_eq, rank_closed, rank_shape⟩ := checked_sound rank_checked
  have choice := SymbolicFormula.run_sound choice_eq r
  have rank := SymbolicFormula.run_sound rank_eq r
  change FormulaMacros.run NativeExtra.choiceProgram (values initial r) = values afterChoice r at choice
  change FormulaMacros.run NativeExtra.rankProgram (values afterChoice r) = values afterRank r at rank
  have savedChoice : values afterChoice r = store (values initial r) choiceCode := by
    calc
      _ = values (nextWord initial (afterChoice 1)) r := congrArg (fun s => values s r) choice_shape
      _ = _ := by
        rw [values_nextWord]
        exact congrArg (store (values initial r)) (Value.eval_closed (afterChoice 1) choice_closed r (fun _ => 0))
  have savedRank : values afterRank r = store (values afterChoice r) rankCode := by
    calc
      _ = values (nextWord afterChoice (afterRank 1)) r := congrArg (fun s => values s r) rank_shape
      _ = _ := by
        rw [values_nextWord]
        exact congrArg (store (values afterChoice r)) (Value.eval_closed (afterRank 1) rank_closed r (fun _ => 0))
  rw [NativeExtra.evaluate, ← initial_values r mode, choice, rank, savedRank, savedChoice]

end PalomarI0469.ExtraOutput
