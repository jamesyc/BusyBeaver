module
public import I0469.InternalForcingReader
public import I0469.ConsistencyProofTransportInterpretation

@[expose] public section
namespace PalomarI0469.HereditaryReader
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SourceBase I0451.Omega I0451.Logic ZF207.Internal.Arith ZF207.OmegaInterpretation
open NativeInternalLogic (searchedTheory)

private theorem searched_proof (σ : SetTheorySentence)
    (h : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* NativeTheory.theory], V↓[ℒₛₑₜ] ⊧ σ) :
    searchedTheory ⊢ σ :=
  NativeInternalLogic.native_weaker_than_searched.subset (SetTheory.complete.{0} _ _ h)

theorem facts : InterpFacts reader searchedTheory := by
  constructor
  all_goals
    apply searched_proof
    intro V _ _ _
    let base := NativeFoundation.native_bare (V := V)
    let := base.wf_nonempty
    let := base.wf_zf
    let pr := number base
    have onto : Function.Surjective pr := (reads base (Classical.arbitrary V)).surj
    have dom (e x : V) : reader.dom.Eval ![e,x] Empty.elim := (reads base e).dom x
    have eq (e x y : V) : reader.eq.Eval ![e,x,y] Empty.elim ↔ pr x = pr y := (reads base e).eq x y
    have zero (e x : V) : reader.zero.Eval ![e,x] Empty.elim ↔ pr x = 0 := (reads base e).zero x
    have one (e x : V) : reader.one.Eval ![e,x] Empty.elim ↔ pr x = 1 := (reads base e).one x
    have add (e a b y : V) : reader.add.Eval ![e,a,b,y] Empty.elim ↔ pr y = pr a + pr b :=
      ((reads base e).add a b y).trans eq_comm
    have mul (e a b y : V) : reader.mul.Eval ![e,a,b,y] Empty.elim ↔ pr y = pr a * pr b :=
      ((reads base e).mul a b y).trans eq_comm
    simp [models_iff,dom,eq,zero,one,add,mul]
  all_goals first
    | exact onto _
    | exact fun _ _ => onto _
    | intro a b c d e; simp_all
    | intro a b c; simp_all

theorem inhabited_marker : searchedTheory ⊢ ∃¹ reader.mark := by
  apply searched_proof
  intro M _ _ _
  simp [models_iff, reader]

noncomputable def codeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y p. ∃ b, !qqBvarDef b 0 ∧ ∃ m, !(markAtDef reader) m b ∧
    ∃ j, !(JDef reader) j b 1 p ∧ ∃ i, !(impGraph ℒₛₑₜ) i m j ∧ !qqAllDef y i”

theorem codeGraph_defined {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₁ (kax reader : M → M) via codeGraph := .mk fun v => by
  simp [codeGraph,kax,jhat,(markAt_defined reader).iff,(J_defined reader).iff,imp.defined.iff]

private theorem fixed_code {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {p : M} (wf : IsFormula ℒₒᵣ p) (closed : shift ℒₒᵣ p = p) :
    shift ℒₛₑₜ (kax reader p) = kax reader p := by
  have mark : IsSemiformula ℒₛₑₜ 1 (markAt reader (^#0 : M)) := markAt_semiformula reader (by simp)
  have translated := jhat_semiformula reader wf
  have body : shift ℒₛₑₜ (jhat reader p) = jhat reader p := by
    have bound : IsSemiformula ℒₒᵣ 1 p := ⟨wf.isUFormula, le_trans wf.bv_le (by simp)⟩
    have commute := J_shift reader 1 p bound (^#0) (by simp)
    simpa [jhat,closed] using commute.symm
  have marker : shift ℒₛₑₜ (markAt reader (^#0 : M)) = markAt reader (^#0 : M) := by
    rw [shift_markAt reader (show IsSemiterm ℒₛₑₜ 1 (^#0 : M) by simp)]
    simp
  simp [kax,Bootstrapping.imp,mark.isUFormula,translated.isUFormula,shift_neg mark,marker,body]

theorem closed_reader (σ : ArithmeticSentence) : (kaxP reader σ).freeVariables = ∅ := by
  apply Semiformula.freeVariables_eq_empty_of_shift_eq
  apply (Semiformula.quote_inj_iff (V := Nat)).mp
  rw [Semiformula.quote_shift, quote_kaxP]
  apply fixed_code (Sentence.quote_isSemiformula₀ σ)
  rw [Sentence.quote_def, ← Semiformula.quote_shift]
  simp

def sentence (σ : ArithmeticSentence) : SetTheorySentence := (kaxP reader σ).toEmpty (closed_reader σ)

theorem quote_sentence (σ : ArithmeticSentence) : (⌜sentence σ⌝ : Nat) = kax reader (⌜σ⌝ : Nat) := by
  rw [Sentence.quote_def,sentence,Semiformula.emb_toEmpty,quote_kaxP]

variable {V : Type} [SetStructure V] [Nonempty V] (base : BareModel V)
variable [Nonempty (WellFoundedPart V)] [(WellFoundedPart V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

include base in
theorem sentence_models (σ : ArithmeticSentence) :
    V↓[ℒₛₑₜ] ⊧ sentence σ ↔ (arithmeticTranslation.Model (WellFoundedPart V))↓[ℒₒᵣ] ⊧ σ := by
  let f : Nat → V := fun _ => Classical.arbitrary V
  have eq : V↓[ℒₛₑₜ] ⊧ sentence σ ↔ (kaxP reader σ).Eval ![] f :=
    (Semiformula.eval_toEmpty (f := f) (closed_reader σ)).symm
  rw [eq]
  simp only [kaxP,Semiformula.eval_all,LogicalConnective.HomClass.map_or,LogicalConnective.HomClass.map_neg,eval_tpl]
  have formula (x : V) :
      (Jx reader #0 (Rew.castLE (by simp : 0 ≤ 1) ▹ (Rewriting.emb σ : Proposition ℒₒᵣ))).Eval
        ![x] f ↔ (arithmeticTranslation.Model (WellFoundedPart V))↓[ℒₒᵣ] ⊧ σ := by
    rw [eval_Jx (reads base x) _ (#0) ![x] f (by simp)]
    simp [Semiformula.eval_castLE,Semiformula.eval_emb,models_iff,Semiformula.Realize,Matrix.empty_eq]
  simp only [show reader.mark = ⊤ from rfl, LogicalConnective.HomClass.map_top, LogicalConnective.Prop.or_eq,
    LogicalConnective.Prop.neg_eq,formula]
  simp

/-- A theorem about arithmetic in the ordinary rank-and-choice theory can
be read by the exact proof search through its hereditary submodel. -/
theorem proof_of_rank {σ : ArithmeticSentence}
    (proof : RankChoiceTheory.theory ⊢ arithmeticTranslation.translate σ) : searchedTheory ⊢ sentence σ := by
  apply searched_proof
  intro V _ _ _
  let base := NativeFoundation.native_bare (V := V)
  let := base.wf_nonempty
  let := base.wf_zf
  have emitted := NativeFoundation.wellFounded_models_emitted (V := V)
  have rank : (WellFoundedPart V)↓[ℒₛₑₜ] ⊧* RankChoiceTheory.theory :=
    models_of_subtheory (U := NativeModelSoundness.emittedTheory) emitted
  exact (sentence_models base σ).mpr ((translated_models σ).mp (models_of_provable rank proof))

end PalomarI0469.HereditaryReader
