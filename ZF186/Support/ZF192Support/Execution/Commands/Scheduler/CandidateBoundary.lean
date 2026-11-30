module
public import ZF192Support.Execution.Commands.Program.MacroHistory
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Fresh scheduler candidate n enters the command interpreter at live pointer
n+1. This is distinct from retained residual pointer zero (candidate exhausted). -/
noncomputable def candidateEntry (n:M) (s:Store M) : M := commandCfgCode (n+1) s
/-- A leading AX has tag at least two, whose Cantor diagonal starts at three. -/
lemma ax_candidate_bound (a x y tail : M) : 3 ≤ commandCode (.ax a x y) tail := by
  let b := modelCantor y (modelCantor x tail)
  let s := a + 2 + b
  have hs : (2 : M) ≤ s :=
    (show (2 : M) ≤ a + 2 from le_add_self).trans (by dsimp only [s]; simp)
  have hs' : (3 : M) ≤ s + 1 := by
    simpa only [show (2 : M) + 1 = 3 by norm_num] using
      (_root_.add_le_add hs (_root_.le_refl (1 : M)))
  have doubled : 2 * (3 : M) ≤ 2 * modelCantor (a + 2) b := calc
    2 * (3 : M) ≤ s * (s + 1) := mul_le_mul hs hs' (by simp) (by simp)
    _ ≤ s * (s + 1) + 2 * b := by simp
    _ = 2 * modelCantor (a + 2) b := (modelCantor_equation _ _).symm
  exact (mul_le_mul_iff_right₀ (show (0 : M) < 2 by simp)).mp doubled

end ZF192Support.ModelCommands
