module
public import I0469.SetForcingCheckInfinity
public import I0469.ArithmeticHalting
public import I0451.Omega.ArithmeticConsequences

@[expose] public section
namespace PalomarI0469.SetForcing.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open ZF207.OmegaInterpretation
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

theorem map_insert (a b : V) : f (insert a b) = insert (f a) (f b) := by
  apply mem_ext_iff.mpr
  intro z
  rw [j.mem_image_iff,mem_insert,j.mem_image_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases mem_insert.mp ht with rfl | h
    · exact .inl rfl
    · exact .inr ⟨_,h,rfl⟩
  · rintro (rfl | ⟨t,ht,rfl⟩)
    · exact ⟨_,by simp,rfl⟩
    · exact ⟨_,mem_insert.mpr (.inr ht),rfl⟩

theorem map_singleton (a : V) : f ({a} : V) = ({f a} : W) := by
  apply mem_ext_iff.mpr
  intro z
  simp [j.mem_image_iff]

theorem map_pair (a b : V) : f ({a,b} : V) = ({f a,f b} : W) := by
  rw [j.map_insert,j.map_singleton]

theorem map_kpair (a b : V) : f (⟨a,b⟩ₖ : V) = (⟨f a,f b⟩ₖ : W) := by
  simp only [kpair,j.map_pair,j.map_singleton]

theorem edge_iff (g a b : V) : (⟨f a,f b⟩ₖ : W) ∈ f g ↔ (⟨a,b⟩ₖ : V) ∈ g := by
  rw [← j.map_kpair,j.mem_iff]

private theorem edge_origin {g A Y : V} (fn : g ∈ Y ^ A) {u v : W} (hit : (⟨u,v⟩ₖ : W) ∈ f g) :
    ∃ a ∈ A, ∃ b ∈ Y, u = f a ∧ v = f b ∧ (⟨a,b⟩ₖ : V) ∈ g := by
  obtain ⟨p,hp,equal⟩ := (j.mem_image_iff _ g).mp hit
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
  rw [j.map_kpair] at equal
  exact ⟨a,ha,b,hb,(kpair_iff.mp equal).1,(kpair_iff.mp equal).2,hp⟩

theorem map_function {g A Y : V} (fn : g ∈ Y ^ A) : f g ∈ f Y ^ f A := by
  apply mem_function.intro
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (j.mem_image_iff _ g).mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    rw [j.map_kpair]
    exact mem_prod_iff.mpr ⟨_,(j.mem_iff a A).mpr ha,_,(j.mem_iff b Y).mpr hb,rfl⟩
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff _ A).mp hu
    obtain ⟨b,edge,unique⟩ := exists_unique_of_mem_function fn a ha
    refine ⟨f b,(j.edge_iff g a b).mpr edge,fun v hit => ?_⟩
    obtain ⟨a',_,b',_,first,last,entry⟩ := j.edge_origin fn hit
    exact last.trans (congrArg f (unique b' ((j.toEmbedding.injective first).symm ▸ entry)))

/-- Transport an internally finite recursion witness, including every
entry the extension sees in that ground set. -/
private theorem map_result {bp : NaturalNumberRec.Blueprint 1} (c : NaturalNumberRec.Construction V bp)
    (d : NaturalNumberRec.Construction W bp) (a n : V) (hn : n ∈ (ω : V))
    (zero : f (c.zero ![a]) = d.zero ![f a])
    (step : ∀ i z, f (c.succ ![a] i z) = d.succ ![f a] (f i) (f z)) :
    f (c.result ![a] n) = d.result ![f a] (f n) := by
  obtain ⟨s,run,last⟩ := c.result_spec ![a] hn
  have fn := isFunction_iff.mp run.isFunction
  have lifted := j.map_function fn
  have target : d.CSeq ![f a] (f n) (f s) := by
    refine ⟨j.map_omega ▸ (j.mem_iff n ω).mpr hn, IsFunction.of_mem lifted,
      (domain_eq_of_mem_function lifted).trans ((congrArg f run.domain_eq).trans (j.map_succ n)), ?_, ?_⟩
    · have e := (j.edge_iff s 0 _).mpr run.zero
      simpa only [zero_def,j.map_empty,zero] using e
    · intro t ht z hit
      obtain ⟨i,_,b,_,rfl,rfl,entry⟩ := j.edge_origin fn hit
      have old := run.succ i ((j.mem_iff i n).mp ht) b entry
      simpa only [j.map_succ,step] using (j.edge_iff s _ _).mpr old
  exact (d.result_graph ![f a] _ _).mpr (.inl ⟨f s,target,(j.edge_iff s _ _).mpr last⟩)

theorem map_add (a n : V) (hn : n ∈ (ω : V)) : f (add a n) = add (f a) (f n) :=
  j.map_result addConstruction addConstruction a n hn rfl (fun _ z => j.map_succ z)

theorem map_mul (a n : V) (ha : a ∈ (ω : V)) (hn : n ∈ (ω : V)) : f (mul a n) = mul (f a) (f n) :=
  j.map_result mulConstruction mulConstruction a n hn j.map_empty (fun _ z => j.map_add z a ha)

local notation "I" => arithmeticTranslation.Model V
local notation "A" => arithmeticTranslation.Model W

noncomputable def numbers : I ≃ A := by
  let g (x : I) : A := ⟨f x.val,(domain_eval _).mpr (j.map_omega ▸ (j.mem_iff _ _).mpr (model_mem_omega x))⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y eq
    exact DirectTranslation.Model.ext (j.toEmbedding.injective (congrArg DirectTranslation.Model.val eq))
  · intro y
    obtain ⟨x,hx,eq⟩ := (j.mem_image_iff y.val ω).mp (j.map_omega.symm ▸ model_mem_omega y)
    exact ⟨⟨x,(domain_eval _).mpr hx⟩,DirectTranslation.Model.ext eq.symm⟩

theorem numbers_val (x : I) : (j.numbers x).val = f x.val := rfl

private theorem symm_val (y : A) : f (j.numbers.symm y).val = y.val :=
  congrArg DirectTranslation.Model.val (j.numbers.apply_symm_apply y)

private theorem numbers_structure :
    Tarski.Structure.ofEquiv (L := ℒₒᵣ) j.numbers = FFL.FirstOrder.Arithmetic.standardModel A := by
  apply Tarski.Structure.ext
  · funext k op v
    change j.numbers (Tarski.Structure.func op (j.numbers.symm ∘ v)) = _
    apply DirectTranslation.Model.ext
    rw [j.numbers_val]
    cases op with
    | zero =>
      change f (0 : I).val = (0 : A).val
      simpa only [val_zero,zero_def] using j.map_empty
    | one =>
      change f (1 : I).val = (1 : A).val
      simp only [val_one,one_def',j.map_singleton,j.map_empty]
    | add =>
      change f ((j.numbers.symm (v 0) + j.numbers.symm (v 1) : I).val) = (v 0 + v 1 : A).val
      rw [val_add,val_add,j.map_add _ _ (model_mem_omega _),j.symm_val,j.symm_val]
    | mul =>
      change f ((j.numbers.symm (v 0) * j.numbers.symm (v 1) : I).val) = (v 0 * v 1 : A).val
      rw [val_mul,val_mul,j.map_mul _ _ (model_mem_omega _) (model_mem_omega _),j.symm_val,j.symm_val]
  · funext k r v
    apply propext
    rw [Tarski.Structure.ofEquiv_rel]
    cases r with
    | eq => exact j.numbers.symm.injective.eq_iff
    | lt =>
      change (j.numbers.symm (v 0) < j.numbers.symm (v 1)) ↔ v 0 < v 1
      rw [lt_iff_mem,lt_iff_mem,← j.mem_iff (j.numbers.symm (v 0)).val (j.numbers.symm (v 1)).val,
        j.symm_val,j.symm_val]

include j in
theorem arithmetic_iff (φ : ArithmeticSentence) :
    V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔ W↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ := by
  rw [I0451.Omega.translated_models,I0451.Omega.translated_models]
  have equiv := Tarski.Structure.ElementaryEquiv.ofEquiv (L := ℒₒᵣ) j.numbers
  rw [j.numbers_structure] at equiv
  exact equiv.models

end PalomarI0469.SetForcing.MembershipEndEmbedding

namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable [((GenericExtension trans G refl)↓[ℒₛₑₜ]) ⊧* 𝗭𝗙]

/-- The name quotient, whenever it satisfies ZF, has exactly the ground's
arithmetic, even for a countable externally ill-founded ground. -/
theorem check_arithmetic_iff (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) (φ : ArithmeticSentence) :
    V↓[ℒₛₑₜ] ⊧ ZF207.OmegaInterpretation.arithmeticTranslation.translate φ ↔
      (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧ ZF207.OmegaInterpretation.arithmeticTranslation.translate φ :=
  (checkEmbedding trans G refl topIn top).arithmetic_iff φ

theorem check_halting_iff (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) :
    V↓[ℒₛₑₜ] ⊧ setHalting ↔ (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧ setHalting :=
  check_arithmetic_iff trans G refl topIn top arithmeticHalting.val

end PalomarI0469.SetForcing
