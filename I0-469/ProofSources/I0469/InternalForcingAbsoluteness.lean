module
public import I0469.ConstructibleTupleSemantics
public import I0469.ArithmeticHalting
public import I0451.Omega.ArithmeticConsequences

@[expose] public section
namespace PalomarI0469.ArithmeticAbsoluteness
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open RelativeHierarchy ZF207.OmegaInterpretation
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (omega : P (ω : V))
include omega
local notation "W" => Subtype P

/-- A recursion certificate in the transitive class is a recursion
certificate in the ambient ZF model, at every internally finite length. -/
private theorem result_val {p : NaturalNumberRec.Blueprint 1}
    (inner : NaturalNumberRec.Construction W p) (outside : NaturalNumberRec.Construction V p)
    (a n : W) (finite : n ∈ (ω : W))
    (zero : (inner.zero ![a]).val = outside.zero ![a.val])
    (next : ∀ i z : W, (inner.succ ![a] i z).val = outside.succ ![a.val] i.val z.val) :
    (inner.result ![a] n).val = outside.result ![a.val] n.val := by
  obtain ⟨s,cseq,last⟩ := inner.result_spec ![a] finite
  have raw := (class_function_iff s (domain s) (range s)).mp (isFunction_iff.mp cseq.isFunction)
  have domainEq : domain s.val = SetTheory.succ n.val :=
    (class_domain_val s).symm.trans ((congrArg Subtype.val cseq.domain_eq).trans (TransitiveClass.succ_val n))
  have nat : n.val ∈ (ω : V) := (TransitiveClass.omega_val omega) ▸ (show n.val ∈ (ω : W).val from finite)
  have transferred : outside.CSeq ![a.val] n.val s.val := by
    refine ⟨nat, isFunction_iff.mpr (by simpa only [class_domain_val,class_range_val] using raw),
      domainEq, ?_, ?_⟩
    · have bound := (class_entry_iff s 0 _).mp cseq.zero
      simpa only [zero_def,TransitiveClass.empty_val,zero] using bound
    · intro i hi z hit
      let time : W := ⟨i,TransitiveClass.mem n.property hi⟩
      have hz : z ∈ (range s).val := (class_range_val s).symm ▸ mem_range_of_kpair_mem hit
      let val : W := ⟨z,TransitiveClass.mem (range s).property hz⟩
      have entry := cseq.succ time hi val ((class_entry_iff s time val).mpr hit)
      simpa only [TransitiveClass.succ_val,next,time,val] using (class_entry_iff s _ _).mp entry
  exact (outside.result_graph ![a.val] _ _).mpr (.inl ⟨s.val,transferred,(class_entry_iff s n _).mp last⟩)

theorem add_val (a n : W) (hn : n ∈ (ω : W)) :
    (add a n).val = add a.val n.val :=
  result_val omega addConstruction addConstruction a n hn rfl (fun _ z => TransitiveClass.succ_val z)

theorem mul_val (a n : W) (ha : a ∈ (ω : W)) (hn : n ∈ (ω : W)) :
    (mul a n).val = mul a.val n.val :=
  result_val omega mulConstruction mulConstruction a n hn TransitiveClass.empty_val (fun _ z => add_val omega z a ha)

local notation "I" => arithmeticTranslation.Model W
local notation "A" => arithmeticTranslation.Model V

/-- The interpreted naturals of the inner and outer models have
the same elements, including their nonstandard naturals. -/
noncomputable def numbers : I ≃ A where
  toFun x := ⟨x.val.val, (domain_eval _).mpr ((TransitiveClass.omega_val omega) ▸
    (show x.val.val ∈ (ω : W).val from model_mem_omega x))⟩
  invFun x := ⟨⟨x.val,TransitiveClass.mem omega (model_mem_omega x)⟩,
    (domain_eval _).mpr (show x.val ∈ (ω : W).val by rw [TransitiveClass.omega_val omega]; exact model_mem_omega x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem structures_agree :
    Tarski.Structure.ofEquiv (L := ℒₒᵣ) (numbers omega) = FFL.FirstOrder.Arithmetic.standardModel A := by
  apply Tarski.Structure.ext
  · funext k f v
    change numbers omega (Tarski.Structure.func f ((numbers omega).symm ∘ v)) = _
    apply DirectTranslation.Model.ext
    cases f with
    | zero =>
      change ((0 : I).val).val = (0 : A).val
      simp only [val_zero,zero_def,TransitiveClass.empty_val]
    | one =>
      change ((1 : I).val).val = (1 : A).val
      simp only [val_one,one_def',class_singleton_val,TransitiveClass.empty_val]
    | add =>
      change ((((numbers omega).symm (v 0) + (numbers omega).symm (v 1) : I).val)).val = (v 0 + v 1 : A).val
      simp only [val_add]
      exact add_val omega _ _ (model_mem_omega _)
    | mul =>
      change ((((numbers omega).symm (v 0) * (numbers omega).symm (v 1) : I).val)).val = (v 0 * v 1 : A).val
      simp only [val_mul]
      exact mul_val omega _ _ (model_mem_omega _) (model_mem_omega _)
  · funext k r v
    apply propext
    rw [Tarski.Structure.ofEquiv_rel]
    cases r with
    | eq => exact (numbers omega).symm.injective.eq_iff
    | lt => exact (lt_iff_mem _ _).trans (lt_iff_mem _ _).symm

theorem models_iff (φ : ArithmeticSentence) :
    W↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔ V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ := by
  rw [I0451.Omega.translated_models, I0451.Omega.translated_models]
  have equiv := Tarski.Structure.ElementaryEquiv.ofEquiv (L := ℒₒᵣ) (numbers omega)
  rw [structures_agree omega] at equiv
  exact equiv.models

theorem halting_iff : W↓[ℒₛₑₜ] ⊧ setHalting ↔ V↓[ℒₛₑₜ] ⊧ setHalting :=
  models_iff omega arithmeticHalting.val

end PalomarI0469.ArithmeticAbsoluteness
