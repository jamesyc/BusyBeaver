module
public import Turing.Calculus.CGB2.Semantics.RelationCompiler
public import Turing.Logic.Membership.Foundation.Semantics.ToSource
public import Foundation.FirstOrder.SetTheory.Basic.Model

@[expose] public section
namespace Turing.Calculus.CGB2.Semantics
open Turing.Logic.Membership

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Logic.Membership.Foundation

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
