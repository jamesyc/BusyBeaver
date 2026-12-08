module

public import Turing.Theory.ZF.Basic

/-! Gödel's second-incompleteness deduction in ordinary first-order ZF,
parameterized by explicit derivability conditions and a fixed point for the
object-language provability predicate. -/

@[expose] public section
namespace Turing.Theory.ZF


private theorem mpZF {p q : Formula} (hf : Provable (.imp p q)) (hp : Provable p) :
    Provable q := by
  obtain ⟨Γ, hΓ, dΓ⟩ := hf
  obtain ⟨Δ, hΔ, dΔ⟩ := hp
  refine ⟨Γ ++ Δ, fun a ha => (List.mem_append.mp ha).elim (hΓ a) (hΔ a), ?_⟩
  exact ND.ie (ND.wk (fun _ h => List.mem_append_left Δ h) dΓ)
    (ND.wk (fun _ h => List.mem_append_right Γ h) dΔ)

/-- Compose two implications which each have a finite derivation from ordinary ZF. -/
theorem provable_imp_trans {p q r : Formula} (ha : Provable (.imp p q)) (hb : Provable (.imp q r)) :
    Provable (.imp p r) := by
  obtain ⟨Γ, hΓ, dΓ⟩ := ha
  obtain ⟨Δ, hΔ, dΔ⟩ := hb
  refine ⟨Γ ++ Δ, fun a h => (List.mem_append.mp h).elim (hΓ a) (hΔ a), ND.ii ?_⟩
  have wk₁ : ContextSub Γ (p :: (Γ ++ Δ)) := fun _ h => List.mem_cons_of_mem _ (List.mem_append_left Δ h)
  have wk₂ : ContextSub Δ (p :: (Γ ++ Δ)) := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right Γ h)
  exact ND.ie (ND.wk wk₂ dΔ) (ND.ie (ND.wk wk₁ dΓ) (ND.ctx List.mem_cons_self))

private theorem applyUnder {p q r : Formula}
    (hf : Provable (.imp p (.imp q r))) (ha : Provable (.imp p q)) : Provable (.imp p r) := by
  obtain ⟨Γ,hΓ,dΓ⟩ := hf
  obtain ⟨Δ,hΔ,dΔ⟩ := ha
  refine ⟨Γ ++ Δ, fun a h => (List.mem_append.mp h).elim (hΓ a) (hΔ a), ND.ii ?_⟩
  have wk₁ : ContextSub Γ (p :: (Γ ++ Δ)) := fun _ h => List.mem_cons_of_mem _ (List.mem_append_left Δ h)
  have wk₂ : ContextSub Δ (p :: (Γ ++ Δ)) := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right Γ h)
  have dh : ND (.seq (p :: (Γ ++ Δ)) p) := ND.ctx List.mem_cons_self
  exact ND.ie (ND.ie (ND.wk wk₁ dΓ) dh) (ND.ie (ND.wk wk₂ dΔ) dh)

/-- Data for a provability predicate with a Gödel fixed point. These are
hypotheses on an object-language construction, independent of the machine. -/
structure DerivabilityData where
  box : Formula → Formula
  necessitate {p : Formula} : Provable p → Provable (box p)
  distribute (p q : Formula) : Provable (.imp (box (.imp p q)) (.imp (box p) (box q)))
  iterate (p : Formula) : Provable (.imp (box p) (box (box p)))
  diagonal : ∃ g : Formula,
    Provable (.imp g (Neg (box g))) ∧ Provable (.imp (Neg (box g)) g)

/-- Gödel's second-incompleteness argument for these exact natural-deduction rules. -/
theorem no_proof_of_internal_consistency (D : DerivabilityData) (h : Consistent) :
    ¬ Provable (Neg (D.box .bot)) := by
  intro hcon
  obtain ⟨g, hd, hi⟩ := D.diagonal
  have step₁ : Provable (.imp (D.box g) (D.box (Neg (D.box g)))) :=
    mpZF (D.distribute g (Neg (D.box g))) (D.necessitate hd)
  have step₂ : Provable (.imp (D.box g) (.imp (D.box (D.box g)) (D.box .bot))) :=
    provable_imp_trans step₁ (D.distribute (D.box g) .bot)
  have collapse : Provable (.imp (D.box g) (D.box .bot)) := applyUnder step₂ (D.iterate g)
  have noG : Provable (Neg (D.box g)) := provable_imp_trans collapse hcon
  exact h (mpZF noG (D.necessitate (mpZF hi noG)))

/-- Any consequences of an internal refutation inherit this negative
unprovability statement. The proof-predicate assumptions appear in D. -/
theorem no_negative_of_refutation_implications {R P : Formula}
    (D : DerivabilityData) (h : Consistent)
    (hbox : Provable (.imp (D.box .bot) R)) (hRP : Provable (.imp R P)) :
    ¬ Provable (Neg P) := fun hneg =>
  no_proof_of_internal_consistency D h (provable_imp_trans hbox (provable_imp_trans hRP hneg))

end Turing.Theory.ZF
