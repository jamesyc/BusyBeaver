module
public import Turing.Theory.ZF.Basic

/-! A direct check on the consistency assumption, using the challenge's
standalone de Bruijn and arithmetic syntax. No standard-model construction
is needed for this implication. -/
@[expose] public section
namespace Turing.Theory.ZF

/-- The false arithmetic sentence `∃x, x ≠ x` shows that the standalone
arithmetic soundness hypothesis implies ordinary syntactic consistency. -/
theorem consistent_of_arithmetic_soundness (hs : Turing.Theory.ZF.ArithmeticSigma1Sound) :
    Turing.Theory.ZF.Consistent := by
  intro hb
  let φ : Turing.Theory.ZF.SigmaFormula := .exists_ (.atom (.var 0) (.var 0) true false)
  have hbnd : φ.bound 0 := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have hrep : Turing.Theory.ZF.RepresentsArithmetic φ .bot := by
    refine ⟨True.intro, ?_⟩
    intro V E _ _ s env _
    constructor
    · exact False.elim
    · rintro ⟨x, _, a, b, ⟨_,ha⟩, ⟨_,hb'⟩, hne⟩
      exact hne (ha.trans hb'.symm)
  have h := hs φ hbnd .bot hrep hb (fun _ => 0)
  simp [φ, Turing.Theory.ZF.SigmaFormula.natEval, Turing.Theory.ZF.ArithTerm.natValue] at h

/-- Syntactic consistency after adjoining one closed sentence to first-order ZF. -/
def ConsistentWith (H : Formula) : Prop :=
  ¬ ∃ Γ : Context, (∀ p ∈ Γ, Axiom p ∨ p = H) ∧ ND (.seq Γ .bot)

theorem consistentWith_iff (H : Formula) : ConsistentWith H ↔ ¬ Provable (Neg H) := by
  classical
  constructor
  · intro h
    rintro ⟨Γ, hΓ, hd⟩
    apply h
    refine ⟨H :: Γ, ?_, ND.ie (ND.wk (fun _ hp => List.mem_cons_of_mem _ hp) hd) (ND.ctx (List.mem_cons_self))⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr rfl
    · exact Or.inl (hΓ p hp)
  · intro h
    rintro ⟨Γ, hΓ, hd⟩
    let Δ := Γ.filter (fun p => decide (p ≠ H))
    apply h
    refine ⟨Δ, ?_, ND.ii (ND.wk (Δ := H :: Δ) ?_ hd)⟩
    · intro p hp
      obtain ⟨hm, hn⟩ := List.mem_filter.mp hp
      exact (hΓ p hm).resolve_right (of_decide_eq_true hn)
    · intro p hp
      by_cases he : p = H
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨hp, decide_eq_true he⟩))

end Turing.Theory.ZF
