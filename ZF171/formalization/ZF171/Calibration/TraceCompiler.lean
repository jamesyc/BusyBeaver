module
public import ZF171.Calibration.TraceInduction
public import ZF171.Internal.CompactLine
public import ZF171.Internal.FFLCompactCodes

/-! Compile every internal proof list accepted by the source checker.
The chosen fresh-variable reserve is eight labels above each actual line
of the source proof. The reserve remains fixed across all proof steps. -/
@[expose] public section
namespace ZF171.CompactProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding ZF171.FFLArithmetic
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open Turing.SetTheory.Representation.ArithmeticRepresentation Turing.Halting
open ZF171.FFLCompactCodes
variable {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel A := FFLArithmetic.namedModel

/-- The only input to proof-list compilation is correctness of the source
axiom templates. The inference rules and the exit at falsity are verified here. -/
theorem compile_trace
    (head : ∀ (K : PAM A) (x : A), wrap x + 8 ≤ K → cAxiom x →
      Line K (CompactSyntax.decode (wrap x)))
    (h : D.val.Evalb ![(1 : A)]) :
    NDProvA (ZFAxA (M := A)) 0 (fBotA A) := by
  obtain ⟨T,valid,occurs⟩ := (D_iff (1 : A)).mp h
  let K : PAM A := wrap T + 10
  have hi {x : A} (hx : x < T) : wrap x < K :=
    lt_of_lt_of_le (wrap_lt.mpr hx) (le_add_right_pam _ _)
  have hm {x : A} (hx : x < T) : wrap x + 8 ≤ K := by
    exact add_le_add_pam (wrap_lt.mpr hx).le
      (by simpa only [Nat.cast_ofNat] using (natCast_le_iff.mpr (by decide : 8 ≤ 10) :
        ((8 : Nat) : PAM A) ≤ ((10 : Nat) : PAM A)))
  let P (x : A) := Line K (CompactSyntax.decode (wrap x))
  have defP : ℒₒᵣ-predicate P :=
    FFLArithmetic.definable A (line_definable (paFun_const K)
      (CompactSyntax.paFun_decode (paFun_proj (M := A) (0 : Fin 1))))
  have hg : P 1 := by
    apply fold_trace T defP (fun hx => head K _ (hm hx)) _ _ valid occurs
    · intro x y hy px pxy
      change Line K (CompactSyntax.decode (wrap x)) at px
      change Line K (CompactSyntax.decode (wrap (Turing.Internal.imp x y))) at pxy
      change Line K (CompactSyntax.decode (wrap y))
      rw [wrap_imp] at pxy
      by_cases hz : CompactSyntax.imp (wrap x) (wrap y) = 0
      · rw [(CompactSyntax.imp_eq_zero_iff _ _).mp hz |>.2,CompactSyntax.decode_zero]
        exact line_top _
      · rw [CompactSyntax.decode_imp _ _ hz] at pxy
        exact line_mp stagesKitA ((CompactSyntax.fresh_decode_le _).trans (hi hy).le) px pxy
    · intro i x hx px
      change Line K (CompactSyntax.decode (wrap (Turing.Internal.all i x)))
      rw [wrap_all, CompactSyntax.decode_all]
      exact line_gen (hi (lt_of_le_of_lt (le_all_l x (le_refl i)) hx)) px
  have h1 : wrap (1 : A) = 1 := by apply PAM.ext; change (1 : A) = 0+1; rw [zero_add]
  unfold P at hg
  rw [h1, CompactSyntax.decode_one] at hg
  exact line_bot hg

/-- Old refutation implies the actual O'Rear refutation sentence in the
same arithmetic model, with no assumption on its proof lengths. -/
theorem refutation_of_compile
    (head : ∀ (K : PAM A) (x : A), wrap x + 8 ≤ K → cAxiom x →
      Line K (CompactSyntax.decode (wrap x)))
    (h : D.val.Evalb ![(1 : A)]) : FFLArithmetic.refutation.Evalb (M := A) ![] :=
  (FFLArithmetic.refutation_iff_orear A).mpr
    (ndProvA_bot_to_mzfInconsistent (compile_trace head h))

end ZF171.CompactProof
