module
public import I0469.NativeFoundation
public import I0451.Omega.ReaderFacts

@[expose] public section
namespace PalomarI0469.HereditaryReader
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open SourceBase I0451.Omega ZF207.Internal.Arith ZF207.OmegaInterpretation

/-- Send every hereditary set to itself and every other set to the empty set. -/
def normalForm : SetTheorySemisentence 2 :=
  “y x. (!wfFormula x ∧ y = x) ∨ (¬!wfFormula x ∧ ∀ z, z ∉ y)”

def atom {k : Nat} : Language.Set.Rel k → SetTheorySemisentence k
  | .eq => “x y. ∃ u v, !normalForm u x ∧ !normalForm v y ∧ u = v”
  | .mem => “x y. ∃ u v, !normalForm u x ∧ !normalForm v y ∧ u ∈ v”

/-- All ambient points are representatives, and equality and membership
are read on their hereditary representatives. -/
def pull {ξ : Type} : {n : Nat} → SetTheorySemiformula ξ n → SetTheorySemiformula ξ n
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .rel r ts => (Rew.embSubsts ts) ▹ atom r
  | _, .nrel r ts => ∼((Rew.embSubsts ts) ▹ atom r)
  | _, .and p q => pull p ⋏ pull q
  | _, .or p q => pull p ⋎ pull q
  | _, .all p => ∀¹ pull p
  | _, .exs p => ∃¹ pull p

def reader : Interp where
  mark := “e. ⊤”
  dom := “e x. ⊤”
  eq := pull omegaReader.eq
  lt := pull omegaReader.lt
  zero := pull omegaReader.zero
  one := pull omegaReader.one
  add := pull omegaReader.add
  mul := pull omegaReader.mul

variable {V : Type} [SetStructure V] [Nonempty V] (base : BareModel V)

noncomputable def emptyPoint : WellFoundedPart V :=
  ⟨base.empty.choose, hereditary_intro base (fun y hy => (base.empty.choose_spec y hy).elim)⟩

noncomputable def project (x : V) : WellFoundedPart V := by
  classical
  exact if hx : HereditarilyRegular x then ⟨x,hx⟩ else emptyPoint base

theorem project_surjective : Function.Surjective (project base) := by
  rintro ⟨x,hx⟩
  exact ⟨x,by simp [project,hx]⟩

private theorem normalForm_eval (y x : V) :
    normalForm.Eval ![y,x] Empty.elim ↔ y = (project base x).val := by
  have wf : ∀ a : V, wfFormula.Eval ![a] Empty.elim ↔ HereditarilyRegular a := wfFormula_eval
  have empty : (∀ a : V, a ∉ y) ↔ y = (emptyPoint base).val := by
    constructor
    · intro h
      exact base.extensionality _ _ fun a => ⟨fun z => (h a z).elim, fun z => (base.empty.choose_spec a z).elim⟩
    · rintro rfl
      exact base.empty.choose_spec
  by_cases hx : HereditarilyRegular x <;> simp [normalForm,wf,project,hx,empty]

private theorem atom_eval {k : Nat} (r : Language.Set.Rel k) (v : Fin k → V) :
    (atom r).Evalb v ↔ Tarski.Structure.rel (L := ℒₛₑₜ) r (project base ∘ v) := by
  have norm : DefinedFunction (fun w : Fin 1 → V => (project base (w 0)).val) normalForm :=
    .mk fun w => by rw [Matrix.fun_eq_vec_two w]; exact normalForm_eval base _ _
  cases r
  · change _ ↔ project base (v 0) = project base (v 1)
    simp [atom,norm.iff,Subtype.ext_iff]
  · change _ ↔ (project base (v 0)).val ∈ (project base (v 1)).val
    simp [atom,norm.iff]

private theorem term_project {ξ : Type} {n : Nat} (t : SetTheorySemiterm ξ n) (b : Fin n → V) (v : ξ → V) :
    project base (t.val b v) = t.val (project base ∘ b) (project base ∘ v) := by
  cases t with
  | bvar | fvar => rfl
  | func f _ => nomatch f

theorem pull_eval {ξ : Type} {n : Nat} (φ : SetTheorySemiformula ξ n) (b : Fin n → V) (v : ξ → V) :
    (pull φ).Eval b v ↔ φ.Eval (project base ∘ b) (project base ∘ v) := by
  induction φ with
  | verum | falsum => rfl
  | rel r ts =>
    rw [pull,Semiformula.eval_embSubsts]
    apply (atom_eval base r _).trans
    simp only [Semiformula.eval_rel,Function.comp_def,term_project]
  | nrel r ts =>
    rw [pull,LogicalConnective.HomClass.map_neg,LogicalConnective.Prop.neg_eq,Semiformula.eval_nrel]
    apply not_congr
    rw [Semiformula.eval_embSubsts]
    apply (atom_eval base r _).trans
    simp only [Function.comp_def,term_project]
  | and p q hp hq => exact and_congr (hp b) (hq b)
  | or p q hp hq => exact or_congr (hp b) (hq b)
  | all p ih =>
    change (∀ a : V, (pull p).Eval (a :> b) v) ↔ ∀ a : WellFoundedPart V, p.Eval (a :> _) _
    simp only [ih, Matrix.comp_vecCons'']
    refine ⟨fun h y => ?_, fun h x => h (project base x)⟩
    obtain ⟨x,rfl⟩ := project_surjective base y
    exact h x
  | exs p ih =>
    change (∃ a : V, (pull p).Eval (a :> b) v) ↔ ∃ a : WellFoundedPart V, p.Eval (a :> _) _
    simp only [ih, Matrix.comp_vecCons'']
    refine ⟨fun ⟨x,h⟩ => ⟨project base x,h⟩, ?_⟩
    rintro ⟨y,h⟩
    obtain ⟨x,rfl⟩ := project_surjective base y
    exact ⟨x,h⟩

theorem pull_evalb {n : Nat} (φ : SetTheorySemisentence n) (b : Fin n → V) :
    (pull φ).Evalb b ↔ φ.Evalb (project base ∘ b) := by
  simpa only [Semiformula.Evalb.eq_1, Empty.eq_elim] using pull_eval base φ b Empty.elim

variable [Nonempty (WellFoundedPart V)] [(WellFoundedPart V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable abbrev number (x : V) : arithmeticTranslation.Model (WellFoundedPart V) := projectOmega (project base x)

theorem reads (e : V) : Reads reader e (number base) := by
  have previous := omegaReader_reads (project base e)
  refine ⟨previous.surj.comp (project_surjective base), fun x => by simp [reader],
    fun x y => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun a b y => ?_, fun a b y => ?_⟩
  · change (pull omegaReader.eq).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.eq (project base x) (project base y)
  · change (pull omegaReader.lt).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.lt (project base x) (project base y)
  · change (pull omegaReader.zero).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.zero (project base x)
  · change (pull omegaReader.one).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.one (project base x)
  · change (pull omegaReader.add).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.add (project base a) (project base b) (project base y)
  · change (pull omegaReader.mul).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.mul (project base a) (project base b) (project base y)

end PalomarI0469.HereditaryReader
