module
public import Turing.Logic.Membership.Extensions
public import Turing.Theory.ZF.Basic

open Turing.Logic.Membership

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
  let φ : Turing.Logic.FirstOrder.SigmaFormula := .exists_ (.atom (.var 0) (.var 0) true false)
  have hbnd : φ.bound 0 := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have hrep : Turing.Theory.ZF.RepresentsArithmetic φ .bot := by
    refine ⟨True.intro, ?_⟩
    intro V E _ _ s env _
    constructor
    · exact False.elim
    · rintro ⟨x, _, a, b, ⟨_,ha⟩, ⟨_,hb'⟩, hne⟩
      exact hne (ha.trans hb'.symm)
  have h := hs φ hbnd .bot hrep hb (fun _ => 0)
  change φ.natEval (fun _ => 0) at h
  simp [φ, Turing.Logic.FirstOrder.SigmaFormula.natEval, Turing.Logic.FirstOrder.SigmaFormula.value,
    Turing.Logic.FirstOrder.ArithTerm.value] at h

/-- Syntactic consistency after adjoining one closed sentence to first-order ZF. -/
def ConsistentWith (H : Formula) : Prop :=
  ¬ ∃ Γ : Context, (∀ p ∈ Γ, Axiom p ∨ p = H) ∧ ND (.seq Γ .bot)

theorem consistentWith_iff (H : Formula) : ConsistentWith H ↔ ¬ Provable (Neg H) :=
  (not_congr (Turing.Logic.Membership.Theory.derives_adjoin_iff (base := Axiom) (σ := H) (p := .bot))).trans
    Turing.Logic.Membership.Theory.consistent_add_iff_not_derives_neg

end Turing.Theory.ZF
