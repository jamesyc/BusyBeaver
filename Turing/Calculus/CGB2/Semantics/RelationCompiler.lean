module
public import Turing.Calculus.CGB2.Semantics.Freshness
public import Turing.Theory.ZF.Soundness
public import Turing.SetTheory.GateModel.Hull
public import Turing.Theory.ZF.Foundation.Semantics.ToSource
@[expose] public section

namespace Turing.Calculus.CGB2.Semantics
open Turing.Theory.ZF
open Turing.Calculus.CGB2.Primitive (updateEnv)

variable {V : Type u} {mem : V → V → Prop}

private def named (n : Nat) (ρ : Nat → Nat) : Turing.Theory.ZF.Formula → Turing.Calculus.CGB2.Primitive.Formula
  | .bot => .F
  | .eq x y => .I (.E (ρ x) (ρ y)) .F
  | .mem x y => .I (.N (ρ x) (ρ y)) .F
  | .and p q => .I (.I (named n ρ p) (.I (named n ρ q) .F)) .F
  | .or p q => .I (.I (named n ρ p) .F) (named n ρ q)
  | .imp p q => .I (named n ρ p) (named n ρ q)
  | .all p => .Q (2*n+3) (named (n+1) (pushValue ρ (2*n+3)) p)
  | .ex p => .I (.Q (2*n+3) (.I (named (n+1) (pushValue ρ (2*n+3)) p) .F)) .F

private def Fresh (n : Nat) (ρ : Nat → Nat) : Prop :=
  ∀ k i, n ≤ k → ρ i ≠ 2*k+3

private theorem interpret_named (n : Nat) (ρ : Nat → Nat) (p : Turing.Theory.ZF.Formula)
    (fresh : Fresh n ρ) (v : Nat → V) :
    (named n ρ p).eval mem (fun x y => x ≠ y) v ↔ eval mem p (v ∘ ρ) := by
  classical
  induction p generalizing n ρ v with
  | bot => rfl
  | eq | mem => simp [named, Turing.Calculus.CGB2.Primitive.Formula.eval, eval]
  | imp p q ip iq => exact imp_congr (ip _ _ fresh _) (iq _ _ fresh _)
  | and p q ip iq =>
    change (¬(_ → ¬_)) ↔ _ ∧ _
    rw [ip _ _ fresh _, iq _ _ fresh _]
    simp
  | or p q ip iq =>
    change (¬_ → _) ↔ _ ∨ _
    rw [ip _ _ fresh _, iq _ _ fresh _]
    grind
  | all p ih | ex p ih =>
    have hf : Fresh (n+1) (pushValue ρ (2*n+3)) := by
      intro k i hk
      cases i with
      | zero => change 2*n+3 ≠ 2*k+3; omega
      | succ j => exact fresh k j (by omega)
    have hv (x : V) : (updateEnv v (2*n+3) x) ∘ pushValue ρ (2*n+3) =
        pushValue (v ∘ ρ) x := by
      funext i
      cases i with
      | zero => simp [updateEnv, pushValue]
      | succ j => simp [updateEnv, pushValue, fresh n j (by omega)]
    first
    | change (∀ x, _) ↔ ∀ x, _
      apply forall_congr'
      intro x
      simpa only [hv] using ih _ _ hf (updateEnv v (2*n+3) x)
    | change (¬∀ x, ¬_) ↔ ∃ x, _
      rw [not_forall]
      apply exists_congr
      intro x
      simp only [not_not]
      simpa only [hv] using ih _ _ hf (updateEnv v (2*n+3) x)

private def slot : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => 2*i+4

/-- Ordinary de Bruijn definability with two distinguished arguments and
finitely many parameters (only finitely many assignment slots are read). -/
def DefRel (mem : V → V → Prop) (R : V → V → Prop) : Prop :=
  ∃ (p : Turing.Theory.ZF.Formula) (v : Nat → V),
    ∀ x y, eval mem p (pushValue (pushValue v y) x) ↔ R x y

/-- Compile a definable relation into a primitive matrix. Slots 0 and 1
are target and source. All parameter slots begin at 4; odd slots are binders. -/
theorem matrix_of_defRel {R : V → V → Prop} (definable : DefRel mem R) :
    ∃ (p : Turing.Calculus.CGB2.Primitive.Formula) (s : Nat → V),
      ∀ t, (∀ i, 2 ≤ i → t i = s i) →
        (Holds mem t p.code ↔ R (t 1) (t 0)) := by
  obtain ⟨p, v, hv⟩ := definable
  let φ := named 0 slot p
  let s : Nat → V := fun j => v ((j - 4)/2)
  refine ⟨φ, s, fun t ht => ?_⟩
  have hf : Fresh 0 slot := by
    intro k i _
    rcases i with _ | ⟨_ | i⟩ <;> simp only [slot] <;> omega
  have he : t ∘ slot = pushValue (pushValue v (t 0)) (t 1) := by
    funext i
    rcases i with _ | ⟨_ | i⟩
    · rfl
    · rfl
    · change t (2*i+4) = v i
      rw [ht _ (by omega)]
      change v ((2*i+4-4)/2) = v i
      congr 1; omega
  exact (holds_code mem t φ).trans ((interpret_named 0 slot p hf t).trans (he ▸ hv _ _))

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Representation.FoundationBridge

/-- Foundation's finite-parameter relation-definability notion supplies the
ordinary syntax accepted by the primitive matrix compiler. -/
theorem defRel_of_foundation {V : Type} [SetStructure V] [Nonempty V]
    {R : V → V → Prop} (h : ℒₛₑₜ-relation R) :
    DefRel (fun x y : V => x ∈ y) R := by
  classical
  obtain ⟨p,hp⟩ := h.definable
  let ps := p.freeVariables.toList
  let num : V → Nat := fun x => ps.idxOf x
  let params : Nat → V := fun i => ps[i]?.getD (Classical.choice ‹Nonempty V›)
  let q := Rew.rewriteMap num ▹ p
  refine ⟨toSource q, params, ?_⟩
  intro x y
  let v := pushValue (pushValue params y) x
  have fv : (fun j => v (2+j)) = params := by
    funext j
    change pushValue (pushValue params y) x (2+j) = params j
    rw [Nat.add_comm 2 j]
    rfl
  have eqv := (toSource_eval q v).symm
  rw [fv] at eqv
  apply eqv.trans
  rw [show q = Rew.rewriteMap num ▹ p from rfl, Semiformula.eval_rewriteMap]
  have same := Semiformula.eval_iff_of_funEqOn (s := inferInstance) (b := fun i : Fin 2 => v i.val)
    (f := fun a => params (num a)) (f' := id) p
  refine (same ?_).trans (hp (fun i : Fin 2 => v i.val))
  intro a ha
  have ha' : a ∈ ps := Finset.mem_toList.mpr ha
  change ps[ps.idxOf a]?.getD _ = a
  rw [List.getElem?_idxOf ha']
  rfl

end Turing.Calculus.CGB2.Semantics
