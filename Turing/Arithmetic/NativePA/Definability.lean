module
public import Turing.Arithmetic.NativePA.Model
public import Turing.ClassicalProof.Arithmetic.Internal.ModelBridge
public import Foundation.FirstOrder.Tarski.Definability
@[expose] public section

namespace Turing.Arithmetic.NativePA
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.ClassicalProof Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
open Turing.Arithmetic.Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem named_definable {n : Nat} (φ : PAFormula)
    (terms : Nat → ArithmeticSemiterm Nat n) (parameters : Nat → V) :
    FFL.FirstOrder.Language.Definable ℒₒᵣ (fun v : Fin n → V =>
      PAFormula.HoldsIn (fun i => (⟨(terms i).val v parameters⟩ : PAM V)) φ) := by
  refine ⟨(Rew.rewriteMap parameters) ▹ translateFormula terms φ,?_⟩
  intro v
  simp only [Semiformula.eval_rewriteMap]
  exact (formula_eval φ terms parameters v).trans
    (PAM.holdsIn_iff_raw _ φ).symm

/-- Definability survives the named-PA/Foundation carrier bridge. -/
theorem definable1_raw {P : PAM V → Prop} (defined : Definable1 (PAM V) P) :
    ℒₒᵣ-predicate (fun x : V => P ⟨x⟩) := by
  obtain ⟨k,ps,φ,eqv⟩ := defined
  let parameters (i : Nat) : V := if h : i < k then (ps ⟨i,h⟩).raw else 0
  let terms (i : Nat) : ArithmeticSemiterm Nat 1 := if i = k then #0 else &i
  apply (named_definable (bfToPA φ) terms parameters).of_iff
  intro v
  dsimp only
  rw [eqv]
  symm
  apply holdsIn_bfToPA
  intro i
  apply PAM.ext
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [terms]
  · simp [terms,parameters,ne_of_lt j.isLt,j.isLt]

theorem definable2_raw {P : PAM V → PAM V → Prop} (defined : Definable2 (PAM V) P) :
    ℒₒᵣ-relation (fun x y : V => P ⟨x⟩ ⟨y⟩) := by
  obtain ⟨k,ps,φ,eqv⟩ := defined
  let parameters (i : Nat) : V := if h : i < k then (ps ⟨i,h⟩).raw else 0
  let terms (i : Nat) : ArithmeticSemiterm Nat 2 :=
    if i = k then #0 else if i = k+1 then #1 else &i
  apply (named_definable (bfToPA φ) terms parameters).of_iff
  intro v
  dsimp only
  rw [eqv]
  symm
  apply holdsIn_bfToPA
  intro i
  apply PAM.ext
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [terms]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [terms]
    · simp [terms,parameters,ne_of_lt j.isLt,ne_of_lt (Nat.lt_succ_of_lt j.isLt),j.isLt]

theorem function1_raw {f : PAM V → PAM V} (defined : DefinableFun1 (PAM V) f) :
    ℒₒᵣ-function₁ (fun x : V => (f ⟨x⟩).raw) := by
  have h := (definable2_raw defined).retraction (![1,0] : Fin 2 → Fin 2)
  exact h.of_iff (fun v => by simp [PAM.ext_iff,eq_comm])

end Turing.Arithmetic.NativePA
