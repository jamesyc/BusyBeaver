module
public import Turing.Theory.ZF.Foundation.Semantics.ToSource
public import Turing.Theory.ZF.Foundation.Models.ProofEquivalence
@[expose] public section
/-! Checked Foundation bridge, with no added consistency or soundness assumption. -/
namespace Turing.Theory.ZF
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
/-- The copied source axioms also suffice for every actual Foundation ZF axiom. -/
theorem models_foundationZF_of_satisfiesZF {V:Type} [SetStructure V] [Nonempty V]
 (h:Model (fun x y:V=>x∈y)) : V↓[Language.set] ⊧* 𝗭𝗙 := by
 classical
 apply models_theory_iff.mpr
 intro φ hφ
 have ht:=Turing.SetTheory.Representation.FoundationBridge.foundation_zf_axiom_translation φ hφ
 let s:Nat→V:=fun _=>Classical.choice (inferInstance:Nonempty V)
 have he:=Turing.SetTheory.Representation.NDSemantics.source_sound (fun x y:V=>x∈y)
  h ht s
 have hf:=(Turing.SetTheory.Representation.FoundationBridge.toSource_eval (φ:Proposition Language.set) s).mpr he
 have hs:(fun i:Fin 0=>s i.val)=(![]:Fin 0→V):=Subsingleton.elim _ _
 simpa only [Semiformula.eval_emb,hs,models_iff,Semiformula.Realize,Semiformula.Evalb] using hf

alias challenge_model_to_foundation := models_foundationZF_of_satisfiesZF

theorem consistent_iff_foundation :
 Consistent ↔ FFL.Entailment.Consistent (𝗭𝗙:SetTheory) := by
 have hb : (Turing.SetTheory.Representation.FoundationBridge.ofSource 0 (.bot : Formula)).univCl=(⊥:SetTheorySentence) := by
  change ((⊥:SetTheorySentence):Proposition Language.set).univCl=⊥
  exact Semiformula.univCl_coe_sentence _
 rw [Consistent,FFL.Entailment.consistent_iff_unprovable_bot]
 constructor
 · intro hc hp
   apply hc
   apply Turing.SetTheory.Representation.NDSemantics.foundation_proof_to_source
   simpa only [hb] using hp
 · intro hc hp
   apply hc
   simpa only [hb] using
    Turing.SetTheory.Representation.NDSemantics.source_proof_to_foundation hp
/-- Validity in every Foundation model yields a derivation in the membership calculus. -/
theorem provable_of_valid_in_zf (p : Formula)
    (valid : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      ∀ s : Nat → V, eval (fun x y : V => x ∈ y) p s) : Provable p := by
  apply Turing.SetTheory.Representation.NDSemantics.foundation_proof_to_source
  apply SetTheory.complete.{0}
  intro V _ _ _
  rw [models_iff_proposition]
  intro s
  apply (Turing.SetTheory.Representation.FoundationBridge.certificate_ofSource_eval p 0 ![] s).mpr
  exact valid V _

end Turing.Theory.ZF
