module
public import I0469.ArithmeticRecode
public import I0469.ArithmeticRules
public import I0451.Logic.Tait.Derivation

public section
namespace PalomarI0469.NativeInternalLogic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZF207.CKernel.Generic
open I0451.Logic.Tait (IntLogic codes imp mem all eqc ceqv rlab chiS refutation_tr)
open ArithmeticDerivation (Derivable derivesDef derivesDef_eval modelCodes modelRules)
open ArithmeticRecode (recode recodeDef recode_eval)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[expose] noncomputable def literalEquality (admissible : V → Prop) : EqLogic V :=
  modelRules.eqLogic (fun x => ⟨x + 1, (lt_add_one x).ne'⟩) admissible

local notation "LiteralEquality" => literalEquality (V := V) (fun x => x ≠ rlab 0)

local macro "simp_native" : tactic => `(tactic|
  simp only [codes, I0451.Arithmetization.NativeDerivable.nativeCodes, literalEquality, modelRules,
    NativeHilbert.Rules.eqLogic, NativeHilbert.Rules.hilbert, ArithmeticDerivation.modelCodes,
    Codes.head1, Codes.head2, Codes.ex, Codes.neg, ArithmeticRecode.recode_imp,
    ArithmeticRecode.recode_all, ArithmeticRecode.recode_equal, ArithmeticRecode.recode_mem,
    ArithmeticRecode.recode_false] at *)

@[expose] noncomputable def originalHilbert : Logic V where
  toCodes := codes
  Prov p := Derivable (recode p)
  mp {a b} premise conditional := by
    exact Derivable.detach premise (by simpa using conditional)
  gen x {a} proof := by
    simpa using Derivable.generalize x proof
  k a b := by
    have proof := (LiteralEquality).k (recode a) (recode b)
    simp_native
    exact proof
  s a b c := by
    have proof := (LiteralEquality).s (recode a) (recode b) (recode c)
    simp_native
    exact proof
  peirce a b := by
    have proof := (LiteralEquality).peirce (recode a) (recode b)
    simp_native
    exact proof
  r2 d a h := by
    have proof := (LiteralEquality).r2 d (recode a) (recode h)
    simp_native
    exact proof
  h1 d h := by
    have proof := (LiteralEquality).h1 d (recode h)
    simp_native
    exact proof
  h2 d a h := by
    have proof := (LiteralEquality).h2 d a (recode h)
    simp_native
    exact proof

@[expose] noncomputable def originalEquality (admissible : V → Prop) : EqLogic V where
  toLogic := originalHilbert
  E := ceqv
  ok := admissible
  witness x y distinct hx hy := by
    have proof := (literalEquality admissible).witness x y distinct hx hy
    simp only [originalHilbert]
    simp_native
    exact proof
  eVac a b c ca cb ha hb hc := by
    have proof := (literalEquality admissible).eVac a b c ca cb ha hb hc
    simp only [originalHilbert]
    simp_native
    exact proof
  memVac a b c ca cb := by
    have proof := (literalEquality admissible).memVac a b c ca cb
    simp only [originalHilbert]
    simp_native
    exact proof
  eSymm a b ha hb := by
    have proof := (literalEquality admissible).eSymm a b ha hb
    simp only [originalHilbert]
    simp_native
    exact proof
  eTrans a b c ha hb hc := by
    have proof := (literalEquality admissible).eTrans a b c ha hb hc
    simp only [originalHilbert]
    simp_native
    exact proof

def provableDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “original. ∃ literal, !recodeDef literal original ∧ !derivesDef literal”

theorem provable_eval (original : V) : provableDef.val.Evalb ![original] ↔ Derivable (recode original) := by
  have conversion (p q : V) : recodeDef.val.Eval (p :> fun _ : Fin 1 => q) Empty.elim ↔ p = recode q := by
    simpa only [Matrix.vec_single_eq_const] using recode_eval p q
  have legal (p : V) : derivesDef.val.Eval (fun _ : Fin 1 => p) Empty.elim ↔ Derivable p := by
    simpa only [Matrix.vec_single_eq_const] using derivesDef_eval p
  simp [provableDef, conversion, legal, Matrix.comp_vecCons', Function.comp_def]

/-- Foundation's existing uniform sequent compiler uses the untransposed
codes. Its proof predicate reads those codes through the verified literal
recoder, so the compiler works with the I0-469 proof books. -/
noncomputable def nativeLogic : IntLogic V where
  D := provableDef
  S := originalEquality (fun x => x ≠ rlab 0)
  codes_eq := rfl
  prov_iff p := (provable_eval p).symm
  E_eq _ _ := rfl
  ok_iff _ := Iff.rfl
  eq_vacuity a b c ca cb := by
    have proof := (modelRules (V := V)).vac_eq (a := a) (b := b) (c := c) ca cb
    simp only [originalEquality, originalHilbert]
    simp_native
    exact proof
  mem_sub_left a b w := by
    apply (modelRules (V := V)).head (a := b) (b := w) (c := a) (x := 0)
    simp only [originalEquality, originalHilbert]
    simp_native
    simp [NativeHilbert.template, I0451.Logic.AxiomEncoding.heads, ArithmeticDerivation.modelCodes]
  mem_sub_right a b w := by
    apply (modelRules (V := V)).head (a := a) (b := b) (c := w) (x := 0)
    simp only [originalEquality, originalHilbert]
    simp_native
    simp [NativeHilbert.template, I0451.Logic.AxiomEncoding.heads, ArithmeticDerivation.modelCodes]

theorem nativeLogic_pr (p : V) : (nativeLogic (V := V)).Pr p ↔ Derivable (recode p) := provable_eval p

/-- The original code operations with I0-469 provability and ordinary
equality, for named source formulas using any label. -/
@[expose] noncomputable def namedLogic : EqLogic V := originalEquality fun _ => True

theorem namedLogic_prov (p : V) : (namedLogic (V := V)).Prov p ↔ Derivable (recode p) := Iff.rfl

theorem namedLogic_truth : (namedLogic (V := V)).Prov 0 := by
  apply (namedLogic_prov 0).mpr
  rw [ArithmeticRecode.recode_zero]
  exact Derivable.single .truth

theorem namedLogic_refl (x : V) : (namedLogic (V := V)).Prov ((namedLogic (V := V)).E x x) := by
  have proof := (modelRules (V := V)).eq_refl x (x + 1) (lt_add_one x).ne'
  simp only [namedLogic, originalEquality, originalHilbert]
  simp_native
  exact proof

@[simp] theorem namedLogic_all (x a : V) : (namedLogic (V := V)).all x a = all x a := rfl

theorem namedLogic_mem_left (a b w : V) :
    (namedLogic (V := V)).Prov ((namedLogic (V := V)).imp ((namedLogic (V := V)).E a b)
      ((namedLogic (V := V)).imp ((namedLogic (V := V)).mem a w) ((namedLogic (V := V)).mem b w))) :=
  (nativeLogic (V := V)).mem_sub_left a b w

theorem namedLogic_mem_right (a b w : V) :
    (namedLogic (V := V)).Prov ((namedLogic (V := V)).imp ((namedLogic (V := V)).E a b)
      ((namedLogic (V := V)).imp ((namedLogic (V := V)).mem w a) ((namedLogic (V := V)).mem w b))) :=
  (nativeLogic (V := V)).mem_sub_right a b w

theorem recoded_refutation [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (U : SetTheory) [U.Δ₁]
    (axioms : ∀ p : V, p ∈ U.Δ₁Class → ∀ offset, Derivable (recode (chiS offset p)))
    (proof : Bootstrapping.Provable U (^⊥ : V)) : Derivable (1 : V) := by
  have compiled := refutation_tr (nativeLogic (V := V)) U
    (fun p present offset => (nativeLogic_pr _).mpr (axioms p present offset)) proof
  simpa using (nativeLogic_pr 1).mp compiled

end PalomarI0469.NativeInternalLogic
