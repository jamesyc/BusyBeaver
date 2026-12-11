module
public import Turing.Calculus.CGB2.Named.Debruijn.Syntax
@[expose] public section

namespace Turing.Calculus.CGB2.Named.Debruijn
open Turing.ClassicalProof.Named
namespace DB
export Turing.Logic.Membership (Context Row ND shift shiftContext subst substMap)
end DB

/-- Simultaneous replacement of all hypotheses by deductions in another context. -/
theorem context_map {Ax : FOFormula → Prop} {Γ Δ : List FOFormula} {p : FOFormula}
    (hypotheses : ∀ q ∈ Γ, ND Ax Δ q) (proof : ND Ax Γ p) : ND Ax Δ p := by
  induction Γ generalizing p with
  | nil => exact ND.weakenNil proof
  | cons q Γ ih =>
    exact .impE (ih (fun r hr => hypotheses r (List.mem_cons_of_mem _ hr)) (.impI proof))
      (hypotheses q List.mem_cons_self)

theorem encode_shift (p : DB.Formula) (ρ : Nat → Nat) (x : Nat) :
    encode (DB.pushValue ρ x) (DB.shift p) = encode ρ p := by
  rw [DB.shift, encode_rename]
  rfl

theorem encode_shiftContext (Γ : DB.Context) (ρ : Nat → Nat) (x : Nat) :
    (DB.shiftContext Γ).map (encode (DB.pushValue ρ x)) = Γ.map (encode ρ) := by
  simp only [DB.shiftContext, List.map_map, Function.comp_def, encode_shift]

theorem encode_instance (p : DB.Formula) (ρ : Nat → Nat) (t : Nat) :
    encode ρ (DB.subst t p) = encode (DB.pushValue ρ (ρ t)) p := by
  rw [DB.subst, encode_rename]
  congr 1
  funext i
  cases i <;> rfl

/-- An eigenvariable bound is chosen once for an entire finite deduction. -/
def High (B : Nat) (ρ : Nat → Nat) : Prop := ∀ i, B ≤ ρ i

def Judgment (Ax : FOFormula → Prop) (ρ : Nat → Nat) : DB.Row → Prop
  | .seq Γ p => ND Ax (Γ.map (encode ρ)) (encode ρ p)
  | .branches Γ p q r =>
    ND Ax (encode ρ p :: Γ.map (encode ρ)) (encode ρ r) ∧
    ND Ax (encode ρ q :: Γ.map (encode ρ)) (encode ρ r)

/-- Natural deduction with de Bruijn eigenvariables compiles to the ordinary
named calculus. Bounds concern only fresh variable names, never proof strength. -/
theorem compile_row {Ax : FOFormula → Prop} {r : DB.Row} (proof : DB.ND r) :
    ∃ B, ∀ ρ, High B ρ → Judgment Ax ρ r := by
  induction proof with
  | ctx h => exact ⟨0, fun ρ _ => .hyp (List.mem_map.mpr ⟨_, h, rfl⟩)⟩
  | pc Γ p q =>
    refine ⟨0, fun ρ _ => ?_⟩
    exact .impI (ND.byContra (ND.notE ND.hyp0 (.impE ND.hyp1
      (.impI (ND.absurd ND.hyp0 ND.hyp1)))))
  | ii _ ih =>
    obtain ⟨B, ih⟩ := ih
    exact ⟨B, fun ρ hρ => .impI (ih ρ hρ)⟩
  | ie _ _ ih₁ ih₂ =>
    obtain ⟨B, ih₁⟩ := ih₁
    obtain ⟨C, ih₂⟩ := ih₂
    exact ⟨max B C, fun ρ hρ => .impE
      (ih₁ ρ (fun i => Nat.le_trans (Nat.le_max_left B C) (hρ i)))
      (ih₂ ρ (fun i => Nat.le_trans (Nat.le_max_right B C) (hρ i)))⟩
  | exp _ ih =>
    obtain ⟨B, ih⟩ := ih
    exact ⟨B, fun ρ hρ => ND.efqE (ih ρ hρ)⟩
  | ci _ _ ih₁ ih₂ =>
    obtain ⟨B, ih₁⟩ := ih₁
    obtain ⟨C, ih₂⟩ := ih₂
    exact ⟨max B C, fun ρ hρ => ND.andI
      (ih₁ ρ (fun i => Nat.le_trans (Nat.le_max_left B C) (hρ i)))
      (ih₂ ρ (fun i => Nat.le_trans (Nat.le_max_right B C) (hρ i)))⟩
  | ce1 _ ih =>
    obtain ⟨B, ih⟩ := ih
    exact ⟨B, fun ρ hρ => ND.andEL (ih ρ hρ)⟩
  | ce2 _ ih =>
    obtain ⟨B, ih⟩ := ih
    exact ⟨B, fun ρ hρ => ND.andER (ih ρ hρ)⟩
  | di1 _ ih =>
    obtain ⟨B, ih⟩ := ih
    exact ⟨B, fun ρ hρ => ND.orIL (ih ρ hρ)⟩
  | di2 _ ih =>
    obtain ⟨B, ih⟩ := ih
    exact ⟨B, fun ρ hρ => ND.orIR (ih ρ hρ)⟩
  | branchPair _ _ ih₁ ih₂ =>
    obtain ⟨B, ih₁⟩ := ih₁
    obtain ⟨C, ih₂⟩ := ih₂
    exact ⟨max B C, fun ρ hρ => ⟨
      ih₁ ρ (fun i => Nat.le_trans (Nat.le_max_left B C) (hρ i)),
      ih₂ ρ (fun i => Nat.le_trans (Nat.le_max_right B C) (hρ i))⟩⟩
  | de _ _ ih₁ ih₂ =>
    obtain ⟨B, ih₁⟩ := ih₁
    obtain ⟨C, ih₂⟩ := ih₂
    refine ⟨max B C, fun ρ hρ => ?_⟩
    have cases_ := ih₂ ρ (fun i => Nat.le_trans (Nat.le_max_right B C) (hρ i))
    exact ND.orE (ih₁ ρ (fun i => Nat.le_trans (Nat.le_max_left B C) (hρ i))) cases_.1 cases_.2
  | wk sub _ ih =>
    obtain ⟨B, ih⟩ := ih
    refine ⟨B, fun ρ hρ => .weaken (fun q hq => ?_) (ih ρ hρ)⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨p, sub p hp, rfl⟩
  | @allI Γ p _ ih =>
    obtain ⟨B, ih⟩ := ih
    refine ⟨max B (height p + 1), fun ρ hρ => ?_⟩
    let x := height p
    let body := encode (DB.pushValue ρ x) p
    let context := Γ.map (encode ρ)
    let y := max B (FOFormula.freshVarList (body :: context))
    have high : High B (DB.pushValue ρ y) := by
      intro i
      cases i with
      | zero => exact Nat.le_max_left _ _
      | succ i => exact Nat.le_trans (Nat.le_max_left B _) (hρ i)
    have fresh : body.usesVar y = false :=
      FOFormula.usesVar_mem_of_ge_freshVarList (Nat.le_max_right _ _) body List.mem_cons_self
    have freshContext : ∀ q ∈ context, q.usesVar y = false := fun q hq =>
      FOFormula.usesVar_mem_of_ge_freshVarList (Nat.le_max_right _ _) q (List.mem_cons_of_mem _ hq)
    have renamed : body.subst x y = encode (DB.pushValue ρ y) p :=
      encode_subst_head p ρ x y (Nat.le_refl _) (fun i => by have := hρ i; dsimp [x]; omega)
    have premise : ND Ax context (encode (DB.pushValue ρ y) p) := by
      simpa only [Judgment, encode_shiftContext] using ih (DB.pushValue ρ y) high
    have alpha : ND Ax [] (.iff (.all x body) (.all y (body.subst x y))) :=
      ND.alphaRename_nil (encode_hasBound p (DB.pushValue ρ x) x (Nat.le_refl _)) fresh
    exact .impE (ND.weakenNil (ND.iffER alpha))
      (by rw [renamed]; exact .allI freshContext premise)
  | @allE Γ p t _ ih =>
    obtain ⟨B, ih⟩ := ih
    refine ⟨max B (height p + 1), fun ρ hρ => ?_⟩
    have instance_ := ND.allE (y := ρ t)
      (encode_hasBound p (DB.pushValue ρ (height p)) (height p) (Nat.le_refl _))
      (encode_hasBound p (DB.pushValue ρ (height p)) (ρ t) (by have := hρ t; omega))
      (ih ρ (fun i => Nat.le_trans (Nat.le_max_left B _) (hρ i)))
    rw [encode_subst_head p ρ (height p) (ρ t) (Nat.le_refl _)
      (fun i => by have := hρ i; omega)] at instance_
    simpa only [Judgment, encode_instance] using instance_
  | @exI Γ p t _ ih =>
    obtain ⟨B, ih⟩ := ih
    refine ⟨max B (height p + 1), fun ρ hρ => ?_⟩
    apply ND.exI (y := ρ t)
      (encode_hasBound p (DB.pushValue ρ (height p)) (height p) (Nat.le_refl _))
      (encode_hasBound p (DB.pushValue ρ (height p)) (ρ t) (by have := hρ t; omega))
    rw [encode_subst_head p ρ (height p) (ρ t) (Nat.le_refl _)
      (fun i => by have := hρ i; omega)]
    simpa only [Judgment, encode_instance] using
      ih ρ (fun i => Nat.le_trans (Nat.le_max_left B _) (hρ i))
  | @exE Γ p q _ _ ih₁ ih₂ =>
    obtain ⟨B, ih₁⟩ := ih₁
    obtain ⟨C, ih₂⟩ := ih₂
    refine ⟨max (max B C) (height p + 1), fun ρ hρ => ?_⟩
    let x := height p
    let body := encode (DB.pushValue ρ x) p
    let conclusion := encode ρ q
    let context := Γ.map (encode ρ)
    let y := max C (FOFormula.freshVarList (body :: conclusion :: context))
    have fresh {a : FOFormula} (ha : a ∈ body :: conclusion :: context) : a.usesVar y = false :=
      FOFormula.usesVar_mem_of_ge_freshVarList (Nat.le_max_right _ _) a ha
    have high : High C (DB.pushValue ρ y) := by
      intro i
      cases i with
      | zero => exact Nat.le_max_left _ _
      | succ i => exact Nat.le_trans (Nat.le_max_right B C) (Nat.le_trans (Nat.le_max_left _ _) (hρ i))
    have renamed : body.subst x y = encode (DB.pushValue ρ y) p :=
      encode_subst_head p ρ x y (Nat.le_refl _) (fun i => by have := hρ i; dsimp [x]; omega)
    have premise : ND Ax ((body.subst x y) :: context) conclusion := by
      rw [renamed]
      simpa only [Judgment, List.map_cons, encode_shiftContext, encode_shift] using ih₂ _ high
    have alpha : ND Ax [] (.iff (.ex x body) (.ex y (body.subst x y))) :=
      ND.notCongr (ND.alphaRename_nil
        (by simpa only [FOFormula.hasBound, Bool.or_false] using
          encode_hasBound p (DB.pushValue ρ x) x (Nat.le_refl _))
        (by simpa only [FOFormula.usesVar, Bool.or_false] using fresh List.mem_cons_self))
    exact ND.exE_free
      (fun a ha => FOFormula.hasFree_eq_false_of_usesVar
        (fresh (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))))
      (FOFormula.hasFree_eq_false_of_usesVar (fresh (List.mem_cons_of_mem _ List.mem_cons_self)))
      (.impE (ND.weakenNil (ND.iffEL alpha))
        (ih₁ ρ (fun i => Nat.le_trans (Nat.le_max_left B C) (Nat.le_trans (Nat.le_max_left _ _) (hρ i))))) premise

theorem compile {Ax : FOFormula → Prop} {Γ : DB.Context} {p : DB.Formula}
    (proof : DB.ND (.seq Γ p)) :
    ∃ B, ∀ ρ, High B ρ → ND Ax (Γ.map (encode ρ)) (encode ρ p) := compile_row proof

end Turing.Calculus.CGB2.Named.Debruijn
