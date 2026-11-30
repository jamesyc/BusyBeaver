module
public import I0469.EffectiveTarget
public import I0451.Logic.UniformCraig

@[expose] public section
namespace PalomarI0469.ExplicitTarget
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic ZF207.Internal.Arith

noncomputable def memCodeDef (i j : Nat) : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “p. ∃ a, !qqBvarDef a ↑i ∧ ∃ b, !qqBvarDef b ↑j ∧
    ∃ v, !adjoinDef v b 0 ∧ ∃ w, !adjoinDef w a v ∧ !qqRelDef p 2 1 w”

noncomputable def eqCodeDef : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “p. ∃ a, !qqBvarDef a 0 ∧ ∃ b, !qqBvarDef b 1 ∧
    ∃ v, !adjoinDef v b 0 ∧ ∃ w, !adjoinDef w a v ∧ !qqRelDef p 2 0 w”

/-- Bind one parameterized separation instance by its arity and body code. -/
noncomputable def separationGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out n p. ∃ v, !bv3Def v n ∧ ∃ z, !qqBvarDef z 0 ∧ ∃ w, !adjoinDef w z v ∧
    ∃ a, !(substsGraph ℒₛₑₜ) a w p ∧ ∃ m, !(memCodeDef 0 2) m ∧
    ∃ b, !qqAndDef b m a ∧ ∃ l, !(memCodeDef 0 1) l ∧ ∃ c, !(iffGraph ℒₛₑₜ) c l b ∧
    ∃ d, !qqAllDef d c ∧ ∃ e, !qqExsDef e d ∧ ∃ f, !qqAllDef f e ∧ !qqAllsDef out f n”

noncomputable def pairSubstDef (i j : Nat) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out p v. ∃ a, !qqBvarDef a ↑i ∧ ∃ b, !qqBvarDef b ↑j ∧ ∃ x, !adjoinDef x b v ∧
    ∃ y, !adjoinDef y a x ∧ !(substsGraph ℒₛₑₜ) out y p”

noncomputable def totalGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out n p. ∃ v, !bv2Def v n ∧ ∃ a, !(pairSubstDef 1 0) a p v ∧ ∃ w, !bv3Def w n ∧
    ∃ b, !(pairSubstDef 2 0) b p w ∧ ∃ e, !eqCodeDef e ∧
    ∃ c, !(impGraph ℒₛₑₜ) c b e ∧ ∃ d, !qqAllDef d c ∧ ∃ f, !qqAndDef f a d ∧
    ∃ g, !qqExsDef g f ∧ !qqAllDef out g”

noncomputable def imageGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out n p. ∃ v, !bv3Def v n ∧ ∃ w, !(termBShiftVecGraph ℒₛₑₜ) w n v ∧
    ∃ a, !(pairSubstDef 0 1) a p w ∧ ∃ m, !(memCodeDef 0 3) m ∧ ∃ b, !qqAndDef b m a ∧
    ∃ c, !qqExsDef c b ∧ ∃ l, !(memCodeDef 0 1) l ∧ ∃ d, !(iffGraph ℒₛₑₜ) d l c ∧
    ∃ e, !qqAllDef e d ∧ ∃ f, !qqExsDef f e ∧ !qqAllDef out f”

/-- Bind one parameterized replacement instance by its arity and body code. -/
noncomputable def replacementGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out n p. ∃ a, !totalGraph a n p ∧ ∃ b, !imageGraph b n p ∧
    ∃ c, !(impGraph ℒₛₑₜ) c a b ∧ !qqAllsDef out c n”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem memCode_eval (i j : Nat) (p : V) :
    (memCodeDef i j).val.Eval ![p] Empty.elim ↔ p = membershipCode (i : V) (j : V) := by
  simp [memCodeDef, membershipCode, numeral_eq_natCast]

private theorem eqCode_eval (p : V) :
    eqCodeDef.val.Eval ![p] Empty.elim ↔ p = equalityCode 0 (1 : V) := by
  simp [eqCodeDef, equalityCode]

private theorem pairSubst_eval (i j : Nat) (out p v : V) :
    (pairSubstDef i j).val.Eval ![out, p, v] Empty.elim ↔
      out = subst ℒₛₑₜ (^#(i : V) ∷ ^#(j : V) ∷ v) p := by
  simp [pairSubstDef, subst.defined.iff, numeral_eq_natCast]

private theorem total_eval (out n p : V) : totalGraph.val.Eval ![out, n, p] Empty.elim ↔
    out = qqAll (qqExs (subst ℒₛₑₜ (^#(1 : V) ∷ ^#(0 : V) ∷ bv2 n) p ^⋏
      qqAll (Bootstrapping.imp ℒₛₑₜ (subst ℒₛₑₜ (^#(2 : V) ∷ ^#(0 : V) ∷ bv3 n) p) (equalityCode 0 1)))) := by
  simp [totalGraph, pairSubst_eval, eqCode_eval, bv2_defined.iff, bv3_defined.iff, imp.defined.iff]

private theorem image_eval (out n p : V) : imageGraph.val.Eval ![out, n, p] Empty.elim ↔
    out = qqAll (qqExs (qqAll (Bootstrapping.iff ℒₛₑₜ (membershipCode 0 1)
      (qqExs (membershipCode 0 3 ^⋏ subst ℒₛₑₜ (^#(0 : V) ∷ ^#(1 : V) ∷ bv4 n) p))))) := by
  simp [imageGraph, pairSubst_eval, memCode_eval, bv4, bv3_defined.iff,
    termBShiftVec.defined.iff, iff.defined.iff]

theorem separationGraph_defined :
    𝚺ᴬ₁-Function₂[V] separationInstanceCode via separationGraph := .mk fun v => by
  simp [separationGraph, separationInstanceCode, memCode_eval,
    bv3_defined.iff, subst.defined.iff, iff.defined.iff, qqAlls_defined.iff]

theorem replacementGraph_defined :
    𝚺ᴬ₁-Function₂[V] replacementInstanceCode via replacementGraph := .mk fun v => by
  simp [replacementGraph, replacementInstanceCode, total_eval, image_eval,
    imp.defined.iff, qqAlls_defined.iff]

end PalomarI0469.ExplicitTarget
