module
public import I0469.ConsistencyProofTransportSchemas

@[expose] public section
namespace PalomarI0469.ExplicitTarget
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Logic

attribute [local irreducible] I0Theory.i0SetAxiom

/-- Finite portion of the parameterized presentation of ZFC + I0. -/
def fixedAxioms : List SetTheorySentence :=
  [Theory.Eq.refl _, Theory.Eq.symm _, Theory.Eq.trans _,
   Theory.Eq.relExt Language.Set.Rel.eq, Theory.Eq.relExt Language.Set.Rel.mem,
   “∃ e, !isEmpty e”, “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y”,
   “∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y”,
   “∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w”, “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x”,
   “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”,
   “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”, Axiom.choice, I0Theory.i0SetAxiom]

private theorem fixed_iff {σ : SetTheorySentence} :
    σ ∈ fixedAxioms ↔ σ ∈ (𝗕𝗦𝗧 : SetTheory) ∨ σ ∈ (𝗔𝗖 ∪ {I0Theory.i0SetAxiom} : SetTheory) := by
  simp only [fixedAxioms, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first
      | exact Or.inl (.equality _ (.refl))
      | exact Or.inl (.equality _ (.symm))
      | exact Or.inl (.equality _ (.trans))
      | exact Or.inl (.equality _ (.relExt _))
      | exact Or.inl .empty_set
      | exact Or.inl .extensionality
      | exact Or.inl .pairing
      | exact Or.inl .union
      | exact Or.inl .power_set
      | exact Or.inl .infinity
      | exact Or.inl .foundation
      | exact Or.inr (.inl rfl)
      | exact Or.inr (.inr rfl)
  · rintro (base | choice | rank)
    · cases base with
      | equality _ eq =>
        cases eq with
        | funcExt f => nomatch f
        | relExt r => cases r <;> tauto
        | _ => tauto
      | _ => tauto
    · change σ = Axiom.choice at choice
      subst σ
      tauto
    · change σ = I0Theory.i0SetAxiom at rank
      subst σ
      tauto

noncomputable def fixedDef : List SetTheorySentence → 𝚺ᴬ₁.Semisentence 1
  | [] => .mkSigma “p. ⊥”
  | σ :: rest => .mkSigma “p. p = ↑(⌜σ⌝ : Nat) ∨ !(fixedDef rest) p”

private theorem fixed_eval {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (xs) (p : V) :
    (fixedDef xs).val.Evalb ![p] ↔ ∃ σ ∈ xs, p = (⌜σ⌝ : V) := by
  induction xs with
  | nil => simp [fixedDef]
  | cons σ rest ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    simpa [fixedDef, numeral_eq_natCast] using or_congr Iff.rfl ih

noncomputable def setEnumeration : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “out. !(fixedDef fixedAxioms) out ∨
    (∃ n p, !(isSemiformula ℒₛₑₜ).sigma (n + 1) p ∧ !(shiftGraph ℒₛₑₜ) p p ∧ !separationGraph out n p) ∨
    (∃ n p, !(isSemiformula ℒₛₑₜ).sigma (n + 2) p ∧ !(shiftGraph ℒₛₑₜ) p p ∧ !replacementGraph out n p)”

theorem setEnumeration_eval {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (out : V) :
    setEnumeration.val.Evalb ![out] ↔ (∃ σ ∈ fixedAxioms, out = (⌜σ⌝ : V)) ∨
      (∃ n p, IsSemiformula ℒₛₑₜ (n + 1) p ∧ p = shift ℒₛₑₜ p ∧ out = separationInstanceCode n p) ∨
      (∃ n p, IsSemiformula ℒₛₑₜ (n + 2) p ∧ p = shift ℒₛₑₜ p ∧ out = replacementInstanceCode n p) := by
  have fixed : ∀ p : V, (fixedDef fixedAxioms).val.Eval ![p] Empty.elim ↔
      ∃ σ ∈ fixedAxioms, p = (⌜σ⌝ : V) := fixed_eval _
  simp [setEnumeration, fixed, separationGraph_defined.iff, replacementGraph_defined.iff]

private theorem closed_quote {L : Language} [L.Encodable] [L.LORDefinable] {n : Nat} (σ : Semisentence L n) :
    shift L (⌜σ⌝ : Nat) = ⌜σ⌝ := by
  rw [Sentence.quote_def, ← Semiformula.quote_shift]
  congr 1
  unfold Rewriting.emb Rewriting.shift
  rw [← TransitiveRewriting.comp_app]
  congr 2
  ext x <;> simp

private theorem schema_iff {k : Nat} (form : ∀ n, SetTheorySemisentence (n + k) → SetTheorySentence)
    (code : Nat → Nat → Nat) (quote : ∀ n φ, (⌜form n φ⌝ : Nat) = code n (⌜φ⌝ : Nat))
    (σ : SetTheorySentence) :
    (∃ n p, IsSemiformula ℒₛₑₜ (n + k) p ∧ p = shift ℒₛₑₜ p ∧ (⌜σ⌝ : Nat) = code n p) ↔
      ∃ n φ, σ = form n φ := by
  constructor
  · rintro ⟨n, p, well, closed, generated⟩
    obtain ⟨q, rfl⟩ := well.sound
    obtain ⟨φ, rfl⟩ := UniformCraig.fixed_proposition_is_sentence ℒₛₑₜ closed.symm
    exact ⟨n, φ, Sentence.quote_inj_iff.mp (generated.trans (quote n φ).symm)⟩
  · rintro ⟨n, φ, rfl⟩
    exact ⟨n, ⌜φ⌝, by simpa [Sentence.quote_def] using
      (Semiformula.quote_isSemiformula (V := Nat) (φ : Semiproposition ℒₛₑₜ (n + k))),
      (closed_quote φ).symm, quote n φ⟩

abbrev parameterizedTarget := parameterizedExtension (𝗔𝗖 ∪ {I0Theory.i0SetAxiom})

theorem setEnumeration_exact (σ : SetTheorySentence) :
    setEnumeration.val.Evalb ![(⌜σ⌝ : Nat)] ↔ σ ∈ parameterizedTarget := by
  rw [setEnumeration_eval]
  have finite : (∃ φ ∈ fixedAxioms, (⌜σ⌝ : Nat) = (⌜φ⌝ : Nat)) ↔ σ ∈ fixedAxioms := by simp
  have sep := schema_iff (k := 1) (fun _ φ => ∀¹* separationWithParameters φ)
    separationInstanceCode (fun _ φ => by simpa using quote_separationInstance (V := Nat) φ) σ
  have repl := schema_iff (k := 2) (fun _ φ => ∀¹* replacementWithParameters φ)
    replacementInstanceCode (fun _ φ => by simpa using quote_replacementInstance (V := Nat) φ) σ
  change _ ↔ ((_ ∨ _) ∨ _) ∨ _
  have reorder (a b c d : Prop) : (a ∨ d) ∨ b ∨ c ↔ ((a ∨ b) ∨ c) ∨ d := by tauto
  apply Iff.trans _ (reorder _ _ _ _)
  refine or_congr (finite.trans fixed_iff) (or_congr sep ?_)
  constructor
  · rintro ⟨n, p, shape, closed, code⟩
    apply repl.mp
    exact ⟨n, p, by convert shape using 1; norm_num, closed, code⟩
  · intro h
    obtain ⟨n, p, shape, closed, code⟩ := repl.mpr h
    exact ⟨n, p, by convert shape using 1; norm_num, closed, code⟩

end PalomarI0469.ExplicitTarget
