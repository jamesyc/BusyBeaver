module
public import I0469.NativeCertificates
public import I0469.ProofWords
public import I0451.Logic.SetSyntax

@[expose] public section
namespace PalomarI0469.NativeTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open ProofWords NativeFormula
open AXOutput (encoding)
open I0451.Logic (assign)

def closedFormula (n : Nat) : SetTheorySentence :=
  (I0451.Logic.SetSyntax.translate (fun i => Semiterm.fvar i) (decode n) : SetTheorySemiproposition 0).univCl

theorem models_closedFormula {V : Type} [SetStructure V] [Nonempty V] (n : Nat) :
    V↓[ℒₛₑₜ] ⊧ closedFormula n ↔ ∀ env : Nat → V, Eval (fun x y : V => x ∈ y) env n := by
  simp only [closedFormula, models_iff, Semiformula.eval_univCl]
  apply forall_congr'
  intro s
  rw [I0451.Logic.SetSyntax.translate_eval]
  exact Iff.rfl

def irreflexivity : SetTheorySentence := “∀ a, a ∉ a”

/-- CXVG's concrete logical heads and guarded bundles, together with
irreflexivity and the two EXTRA sentences. -/
inductive SourceAxiom : SetTheorySentence → Prop where
  | irrefl : SourceAxiom irreflexivity
  | choice : SourceAxiom (closedFormula ExtraOutput.choiceCode)
  | rank : SourceAxiom (closedFormula ExtraOutput.rankCode)
  | head (a b c x f : Nat) : f ∈ encoding.heads a b c x → SourceAxiom (closedFormula f)
  | bundle (a b c : Nat) : c ≠ a → c ≠ b → SourceAxiom (closedFormula (encoding.bundle a b c))

def theory : SetTheory := 𝗘𝗤 ℒₛₑₜ ∪ SourceAxiom

instance : 𝗘𝗤 ℒₛₑₜ ⪯ theory :=
  FFL.Entailment.WeakerThan.ofSubset fun _ h => Or.inl h

theorem models_irreflexive {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* theory] :
    ∀ x : V, x ∉ x := by
  simpa [irreflexivity, models_iff] using
    (Theory.models V theory (Or.inr SourceAxiom.irrefl) : V↓[ℒₛₑₜ] ⊧ irreflexivity)

theorem models_derivation {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* theory]
    {n : Nat} (proof : Derives n) : ∀ env : Nat → V, Eval (fun x y : V => x ∈ y) env n := by
  induction proof with
  | truth => exact eval_zero _
  | choice => exact (models_closedFormula _).mp (Theory.models V theory (Or.inr .choice))
  | rank => exact (models_closedFormula _).mp (Theory.models V theory (Or.inr .rank))
  | head a b c x f member =>
    exact (models_closedFormula _).mp (Theory.models V theory (Or.inr (.head a b c x f member)))
  | bundle a b c left right =>
    exact (models_closedFormula _).mp (Theory.models V theory (Or.inr (.bundle a b c left right)))
  | gen label _ _ ih => exact fun env => (eval_all _ env _ _).mpr fun v => ih (assign env label v)
  | mp _ _ ia ib => exact fun env => (eval_imp _ env _ _).mp (ib env) (ia env)

theorem provable_of_derivation {n : Nat} (proof : Derives n) : theory ⊢ closedFormula n := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  exact (models_closedFormula _).mpr (models_derivation proof)

theorem nonhalting_of_consistent (consistent : FFL.Entailment.Consistent theory) :
    ¬ BinaryTape.Halts machine blank := by
  intro halt
  have refuted := literal_halts_iff_refutation.mp halt
  apply FFL.Entailment.consistent_iff_unprovable_bot.mp consistent
  apply SetTheory.complete.{0}
  intro M _ _ _
  let env : Nat → M := fun _ => Classical.arbitrary M
  exact (refutation_false (E := fun (x y : M) => x ∈ y) models_irreflexive env
    (models_derivation refuted env)).elim

end PalomarI0469.NativeTheory
