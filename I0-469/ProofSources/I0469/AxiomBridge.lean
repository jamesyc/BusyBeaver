module
public import I0469.ExtraOutput
public import I0469.RankStatement
public import I0451.Logic.NormalForm

@[expose] public section
namespace PalomarI0469.AxiomBridge
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory I0451.Logic

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def variableKey : Variable → Nat
  | .bound n => n * 2
  | .free n => n * 2 + 1

def canonical : NormalForm → NormalForm
  | .member positive x y => if x = y then .constant (!positive) else .member positive x y
  | .equal positive x y =>
      if variableKey x ≤ variableKey y then .equal positive x y else .equal positive y x
  | .quantify universal body => .quantify universal (canonical body)
  | .conjunction a b => (canonical a).joinAnd (canonical b)
  | .disjunction a b => (canonical a).joinOr (canonical b)
  | .constant truth => .constant truth

theorem canonical_sound {V : Type} (E : V → V → Prop) (irrefl : ∀ x, ¬E x x)
    (source : NormalForm) (free bound : Nat → V) :
    (canonical source).eval E free bound ↔ source.eval E free bound := by
  induction source generalizing bound with
  | constant _ => rfl
  | member positive x y =>
    by_cases same : x = y
    · subst y
      cases positive <;> simp [canonical, NormalForm.eval, signed, irrefl]
    · simp [canonical, same]
  | equal positive x y =>
    by_cases ordered : variableKey x ≤ variableKey y
    · simp [canonical, ordered]
    · simp [canonical, ordered, NormalForm.eval, Eq.comm]
  | quantify universal body ih => cases universal <;> simp [canonical, NormalForm.eval, ih]
  | conjunction a b left right => simp [canonical, NormalForm.eval_joinAnd, NormalForm.eval, left, right]
  | disjunction a b left right => simp [canonical, NormalForm.eval_joinOr, NormalForm.eval, left, right]

def index {n : Nat} : SetTheorySemiterm Empty n → Fin n
  | .bvar i => i
  | .fvar e | .func e _ => Empty.elim e

def atomic {n k : Nat} (positive : Bool) (symbol : Language.Set.Rel k)
    (args : Fin k → SetTheorySemiterm Empty n) : NormalForm :=
  match symbol with
  | .eq => .equal positive (.bound (index (args 0)).val) (.bound (index (args 1)).val)
  | .mem => .member positive (.bound (index (args 0)).val) (.bound (index (args 1)).val)

def logicalForm {n : Nat} : SetTheorySemisentence n → NormalForm
  | .verum => .constant true
  | .falsum => .constant false
  | .rel symbol args => atomic true symbol args
  | .nrel symbol args => atomic false symbol args
  | .all f => .quantify true (logicalForm f)
  | .exs f => .quantify false (logicalForm f)
  | .and a b => .conjunction (logicalForm a) (logicalForm b)
  | .or a b => .disjunction (logicalForm a) (logicalForm b)

private theorem term_value {V : Type} [SetStructure V] {n : Nat} (t : SetTheorySemiterm Empty n)
    (bound : Nat → V) : Semiterm.val (L := ℒₛₑₜ) (fun i : Fin n => bound i.val) Empty.elim t =
      bound (index t).val := by
  cases t with
  | bvar _ => rfl
  | fvar u | func u _ => exact u.elim

private theorem quantifier_values {V : Type} {n : Nat} (v : V) (bound : Nat → V) :
    (fun i : Fin (n + 1) => pushValue v bound i.val) = v :> (fun i : Fin n => bound i.val) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem eval_aux {V : Type} [SetStructure V] {n : Nat} (source : SetTheorySemisentence n)
    (values : Fin n → V) : source.Evalb values = Semiformula.EvalAux (standardStructure V) Empty.elim values source := rfl

theorem logicalForm_sound {V : Type} [SetStructure V] {n : Nat} (source : SetTheorySemisentence n)
    (free bound : Nat → V) :
    (logicalForm source).eval (fun (x y : V) => x ∈ y) free bound ↔
      source.Evalb (fun i : Fin n => bound i.val) := by
  change (logicalForm source).eval (fun (x y : V) => x ∈ y) free bound ↔
    source.Eval (fun i : Fin n => bound i.val) (Empty.elim : Empty → V)
  induction source generalizing bound with
  | verum | falsum => simp [logicalForm, NormalForm.eval, eval_aux, Semiformula.EvalAux]
  | rel symbol args | nrel symbol args =>
    have terms : (Semiterm.val (fun i => bound i.val) (Empty.elim : Empty → V) ∘ args) =
        fun i => bound (index (args i)).val := funext (fun i => term_value (args i) bound)
    cases symbol <;> simp only [Semiformula.eval_rel, Semiformula.eval_nrel, terms] <;> rfl
  | and a b left right =>
    change (_ ∧ _) ↔ (a.and b).Eval _ _
    exact (and_congr (left bound) (right bound)).trans Iff.rfl
  | or a b left right =>
    change (_ ∨ _) ↔ (a.or b).Eval _ _
    exact (or_congr (left bound) (right bound)).trans Iff.rfl
  | all body ih | exs body ih =>
    simp [logicalForm, NormalForm.eval, ih, quantifier_values, eval_aux, Semiformula.EvalAux]

def matchesSentence (tree : SymbolicFormula.Value) (σ : SetTheorySentence) : Bool :=
  tree.formula?.any fun actual => decide (canonical (actual.normalize [] true) = canonical (logicalForm σ))

theorem matches_sound {tree : SymbolicFormula.Value} {σ : SetTheorySentence}
    (checked : matchesSentence tree σ = true) {V : Type} [SetStructure V] [Nonempty V]
    (irrefl : ∀ x : V, x ∉ x) (values : Nat → V) (r : NativeControl.Registers) :
    NativeFormula.Eval (fun (x y : V) => x ∈ y) values (tree.eval r) ↔ V↓[ℒₛₑₜ] ⊧ σ := by
  let E := fun (x y : V) => x ∈ y
  cases parsed : tree.formula? with
  | none => simp [matchesSentence, parsed] at checked
  | some actual =>
    have same : canonical (actual.normalize [] true) = canonical (logicalForm σ) := by
      simpa [matchesSentence, parsed] using checked
    rw [SymbolicFormula.Value.formula_code parsed r, NativeFormula.eval_code]
    have named : (actual.normalize [] true).eval E values values ↔ actual.eval E values :=
      actual.eval_normalize E irrefl [] true values values
    have target := logicalForm_sound (V := V) σ values values
    have nil : (fun i : Fin 0 => values i.val) = ![] := Subsingleton.elim _ _
    rw [nil] at target
    have checkedForm := (canonical_sound E irrefl (actual.normalize [] true) values values).symm.trans
      ((by rw [same] : (canonical (actual.normalize [] true)).eval E values values ↔
        (canonical (logicalForm σ)).eval E values values).trans
          (canonical_sound E irrefl (logicalForm σ) values values))
    exact named.symm.trans (checkedForm.trans (target.trans (by simp [models_iff])))

private theorem choice_aligned : matchesSentence (ExtraOutput.afterChoice 1) ClosedChoice.sentence = true := by
  decide +kernel

private theorem rank_aligned : matchesSentence (ExtraOutput.afterRank 1) RankStatement.sentence = true := by
  decide +kernel

theorem emitted_choice {V : Type} [SetStructure V] [Nonempty V] (irrefl : ∀ x : V, x ∉ x)
    (values : Nat → V) :
    NativeFormula.Eval (fun (x y : V) => x ∈ y) values ExtraOutput.choiceCode ↔
      V↓[ℒₛₑₜ] ⊧ ClosedChoice.sentence :=
  matches_sound choice_aligned irrefl values (fun _ => 0)

theorem emitted_rank {V : Type} [SetStructure V] [Nonempty V] (irrefl : ∀ x : V, x ∉ x)
    (values : Nat → V) :
    NativeFormula.Eval (fun (x y : V) => x ∈ y) values ExtraOutput.rankCode ↔
      V↓[ℒₛₑₜ] ⊧ RankStatement.sentence :=
  matches_sound rank_aligned irrefl values (fun _ => 0)

end PalomarI0469.AxiomBridge
