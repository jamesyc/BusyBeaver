module

public import ZF171.Internal.PAEquivalence
public import Foundation.FirstOrder.Arithmetic.Schemata

/-! Read ordinary Peano-arithmetic formulas on the carrier of a Foundation arithmetic
model. Bound variables in Foundation count inwards from the most recent binder.
The environment below keeps this convention independent of named binders. -/

@[expose] public section
namespace ZF171.FFLArithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Turing.ClassicalProof Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Translation
open Turing.Arithmetic.Model
open Turing.Arithmetic.Model.BinaryHistory

scoped instance named (M : Type*) [ORingStructure M] : PAStructure M :=
  ⟨0, (· + 1), (· + ·), (· * ·)⟩

abbrev Tm (ξ : Type*) (n : Nat) := ArithmeticSemiterm ξ n

variable {ξ : Type*}

def term {n : Nat} (ρ : Nat → Tm ξ n) : PATerm → Tm ξ n
  | .var i => ρ i
  | .zero => .func Language.Zero.zero ![]
  | .succ t => .func Language.Add.add ![term ρ t, .func Language.One.one ![]]
  | .add s t => .func Language.Add.add ![term ρ s, term ρ t]
  | .mul s t => .func Language.Mul.mul ![term ρ s, term ρ t]

def under {n : Nat} (ρ : Nat → Tm ξ n) (i j : Nat) : Tm ξ (n+1) :=
  if j = i then #0 else Rew.bShift (ρ j)

def formula : {n : Nat} → (Nat → Tm ξ n) → PAFormula → ArithmeticSemiformula ξ n
  | _, _, .bot => ⊥
  | _, ρ, .eq s t => .rel Language.Eq.eq ![term ρ s,term ρ t]
  | _, ρ, .and φ ψ => formula ρ φ ⋏ formula ρ ψ
  | _, ρ, .or φ ψ => formula ρ φ ⋎ formula ρ ψ
  | _, ρ, .imp φ ψ => formula ρ φ 🡒 formula ρ ψ
  | _, ρ, .all i φ => ∀¹ formula (under ρ i) φ
  | _, ρ, .ex i φ => ∃¹ formula (under ρ i) φ

variable {M : Type*} [ORingStructure M]

theorem term_correct {n : Nat} (ρ : Nat → Tm ξ n) (b : Fin n → M) (v : ξ → M) (t : PATerm) :
    (term ρ t).val b v = PATerm.evalIn (fun i => (ρ i).val b v) t := by
  induction t with
  | var => rfl
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) ih
  | add s t ih jh => exact congrArg₂ (· + ·) ih jh
  | mul s t ih jh => exact congrArg₂ (· * ·) ih jh

theorem under_correct {n : Nat} (ρ : Nat → Tm ξ n) (b : Fin n → M) (v : ξ → M)
    (i : Nat) (a : M) :
    (fun j => (under ρ i j).val (a :> b) v) =
      Function.update (fun j => (ρ j).val b v) i a := by
  funext j
  by_cases h : j = i
  · subst j; simp [under]
  · simp [under, h, Function.update_of_ne]

theorem formula_correct {n : Nat} (ρ : Nat → Tm ξ n) (b : Fin n → M) (v : ξ → M)
    (φ : PAFormula) :
    (formula ρ φ).Eval b v ↔ PAFormula.HoldsIn (fun i => (ρ i).val b v) φ := by
  induction φ generalizing n with
  | bot => rfl
  | eq s t => simp [formula, PAFormula.HoldsIn, term_correct]
  | and φ ψ ih jh => simp [formula, PAFormula.HoldsIn, ih, jh]
  | or φ ψ ih jh => simp [formula, PAFormula.HoldsIn, ih, jh]
  | imp φ ψ ih jh => simp [formula, PAFormula.HoldsIn, ih, jh]
  | all i φ ih => simp [formula, PAFormula.HoldsIn, ih, under_correct]
  | ex i φ ih => simp [formula, PAFormula.HoldsIn, ih, under_correct]

/-- Native Peano induction applies to the translation of each named formula, preserving
all parameters, including nonstandard ones. -/
theorem namedModel [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : PAModel M where
  succ_ne_zero := by intro a; change a + 1 ≠ 0; simp
  succ_inj := by intro a b h; change a + 1 = b + 1 at h; simpa using h
  add_zero := by intro a; exact add_zero a
  add_succ := by intro a b; exact (add_assoc a b 1).symm
  mul_zero := by intro a; exact mul_zero a
  mul_succ := by intro a b; change a * (b + 1) = a * b + a; rw [mul_add, mul_one]
  ind := by
    intro i φ _ v h0 hs
    let ρ : Nat → Tm Nat 1 := fun j => if j = i then #0 else &j
    have he (x : M) : (fun j => (ρ j).val ![x] v) = Function.update v i x := by
      funext j
      by_cases h : j = i
      · subst j; simp [ρ]
      · simp [ρ, h, Function.update_of_ne]
    have : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
      models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
    apply InductionScheme.succ_induction (C := (fun _ => True))
      (P := fun x => PAFormula.HoldsIn (Function.update v i x) φ) _ h0 hs
    exact ⟨v, formula ρ φ, True.intro, fun x => by rw [formula_correct, he]⟩

section Mathlib
open _root_.FirstOrder _root_.FirstOrder.Language
open ZF171.Internal
open Turing.Theory.ZF.ORear.Internal Turing.ClassicalProof.Arithmetic.Internal Turing.ClassicalProof.Arithmetic.PAM

scoped instance arithmetic (A : Type) [ORingStructure A] : L_arith.Structure A where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := _root_.Empty.elim r

variable (A : Type) [ORingStructure A]

/-- The named arithmetic wrapper is isomorphic to the original carrier. -/
def unwrap : PAM A ≃[L_arith] A where
  toFun := PAM.raw
  invFun := PAM.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_fun' := by intro n f v; cases f <;> rfl
  map_rel' := by intro n r; exact _root_.Empty.elim r

theorem peano [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] : A ⊨ Turing.Arithmetic.Model.PA := by
  have : PAModel A := namedModel
  exact (StrongHomClass.elementarilyEquivalent (L := L_arith) (unwrap A)).theory_model_iff.mp (pam_models_PA (M := A))

/-- A closed Foundation arithmetic sentence for the internal O'Rear proof search. -/
def refutation : ArithmeticSemisentence 0 :=
  formula (fun _ => .func Language.Zero.zero ![]) paZFInconsistent

theorem refutation_iff_orear [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    refutation.Evalb (M := A) ![] ↔ @MZFInconsistent A (named A) namedModel := by
  have : PAModel A := namedModel
  have h := formula_correct (M := A) (n := 0) (ξ := _root_.Empty)
    (fun _ => .func Language.Zero.zero ![]) ![] _root_.Empty.elim paZFInconsistent
  exact h.trans <| (PAM.holdsIn_iff_raw (fun _ => (⟨0⟩ : PAM A)) paZFInconsistent).symm.trans <|
    paZFInconsistent_holdsIn_iff _

theorem refutation_iff_cgb2 [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    refutation.Evalb (M := A) ![] ↔ CInconsistentA (PAM A) := by
  have : PAModel A := namedModel
  exact (refutation_iff_orear A).trans
    ⟨mzfInconsistent_to_cInconsistentA, cInconsistentA_to_mzfInconsistent⟩

/-- The forward direction uses only proof compilation and the forward simulation. -/
theorem halts_of_refutation [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] (h : refutation.Evalb (M := A) ![]) :
    A ⊨ sigma1Halts ZF171.Verification.candidate := by
  have : PAModel A := namedModel
  exact ((StrongHomClass.elementarilyEquivalent (L := L_arith) (unwrap A)).realize_sentence _).mp
    (sigma1Halts_of_cInconsistentA (pam_models_PA (M := A)) (mzfInconsistent_to_cInconsistentA ((refutation_iff_orear A).mp h)))

theorem refutation_iff_halts [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    refutation.Evalb (M := A) ![] ↔ A ⊨ sigma1Halts ZF171.Verification.candidate := by
  have : PAModel A := namedModel
  exact (refutation_iff_cgb2 A).trans <| (sigma1Halts_iff_cInconsistentA (pam_models_PA (M := A))
    (paDef_cProofA (paFun_proj 0)).toFinite).symm.trans <|
    (StrongHomClass.elementarilyEquivalent (L := L_arith) (unwrap A)).realize_sentence _

/-- The first k named variables select arguments and all later names retain
their original parameter values. This witness is valid on nonstandard inputs. -/
theorem definability_witness {k : Nat} {P : (Fin k → PAM A) → Prop} (hp : PADefN k P) :
    ∃ (e : Nat → A) (φ : ArithmeticSemiformula Nat k), ∀ xs : Fin k → A,
      φ.Eval xs e ↔ P (fun j => ⟨xs j⟩) := by
  obtain ⟨ψ, v, hv⟩ := hp
  let ρ : Nat → Tm Nat k := fun j => if h : j < k then #⟨j, h⟩ else &j
  refine ⟨fun i => (v i).raw, formula ρ ψ, fun xs => ?_⟩
  let args : Fin k → PAM A := fun j => ⟨xs j⟩
  have he : (fun i => (ρ i).val xs (fun j => (v j).raw)) =
      (fun i => (paEnv v args i).raw) := by
    funext i
    by_cases h : i < k <;> simp [ρ, h, paEnv, args]
  rw [formula_correct, he, ← PAM.holdsIn_iff_raw]
  exact hv args

theorem definable {k : Nat} {P : (Fin k → PAM A) → Prop} (hp : PADefN k P) :
    FFL.FirstOrder.Language.Definable ℒₒᵣ (fun xs : Fin k → A => P (fun j => ⟨xs j⟩)) := by
  obtain ⟨e, φ, hφ⟩ := definability_witness A hp
  refine ⟨Rew.rewriteMap e ▹ φ, fun xs => ?_⟩
  simpa [Semiformula.eval_rewriteMap] using hφ xs

/-- A formula and parameter assignment for the target calculus proof predicate
at every code on the original model carrier. -/
theorem cProof_witness [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ∃ (e : Nat → A) (φ : ArithmeticSemiformula Nat 1), ∀ x : A,
      φ.Eval ![x] e ↔ CProofA (PAM A) ⟨x⟩ := by
  have : PAModel A := namedModel
  obtain ⟨e, φ, hφ⟩ := definability_witness A (paDef_cProofA (paFun_proj (M := A) (0 : Fin 1)))
  exact ⟨e, φ, fun x => hφ ![x]⟩

end Mathlib
end ZF171.FFLArithmetic
