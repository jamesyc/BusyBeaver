module
public import Turing.Theory.I0.Iteration.InverseReflection.FromFamily
public import Turing.Theory.I0.Iteration.InverseReflection.Reserve
public import Turing.Theory.I0.Iteration.InverseReflection.Theta

public section

open Turing.SetTheory.Classes (relativeConstructibleStage)

open Turing.SetTheory.Recursion

open Turing.SetTheory.Coding.FormulaWords Turing.OmegaInterpretation Turing.SetTheory.Recursion

open Turing.SetTheory.Graphs (function_value_entry)

open Turing.SetTheory
open Turing.SetTheory.Classes (TransitiveClass)
open Turing.SetTheory.Graphs

namespace Turing.Theory.I0.Iteration.InverseReflection
open Turing.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode (Domain)
open Turing.FirstOrder.MembershipFragment (Formula)
open Turing.SetTheory.Coding.SetElementarity (domainMem)
open Turing.FirstOrder.MembershipFragment Turing.Theory.I0.Iteration Turing.SetTheory.Forcing Turing.SetTheory.Graphs Turing.SetTheory.RelativeHierarchy Turing.SetTheory.Collapse
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)
attribute [local instance] stageSetStructure

/-- The collapse preserves any fixed formula with the carrier and a
named parameter fixed by the frozen maps. -/
theorem collapse_test_of_hull {D H A C γ chart J : V} (trD : IsTransitive D)
    (sub : H ⊆ D) (cH : C ∈ H) (small : IsTransitive A) (large : IsTransitive C)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (fn : J ∈ C ^ A) (γfixed : value J γ = γ)
    (carrier : H ∩ C = range J) (mem : ∀ a ∈ A, ∀ b ∈ A, a ∈ b ↔ value J a ∈ value J b)
    (chartFn : chart ∈ H ^ A) (onto : range chart = H)
    (elementary : let lift (x : Domain E H) : Domain E D := ⟨x.val,sub _ x.property⟩
      ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain E H), φ.eval (domainMem H) v ↔ φ.eval (domainMem D) (lift ∘ v))
    [liveD : Nonempty (Domain E D)] [zf : (Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (φ : Formula 2) (gD : γ ∈ D)
    (bad : φ.eval (domainMem D) (![⟨C,sub _ cH⟩,⟨γ,gD⟩] : Fin 2 → Domain E D)) :
    ∃ (T : V) (tr : IsTransitive T) (c a : Domain E T), c.val = A ∧ a.val = γ ∧ (ω : V) ∈ T ∧
      (letI : Nonempty (Domain E T) := ⟨c⟩; (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧
      φ.eval (domainMem T) ![c,a] := by
  obtain ⟨T,g,collapse,_,_,e,reads,truth⟩ := collapse_elementary_hull sub trD chartFn onto elementary
  obtain ⟨gC,fixed⟩ := collapse_inverse_carrier small large collapse cH fn carrier mem
  have img : γ ∈ range J := γfixed ▸ mem_range_of_kpair_mem (function_value_entry fn γA)
  have γH := (mem_inter_iff.mp (carrier.symm ▸ img)).1
  let c : Domain E H := ⟨C,cH⟩
  let a : Domain E H := ⟨γ,γH⟩
  letI := IsFunction.of_mem collapse.function
  have atC : (e c).val = A := (value_of_entry (reads c)).symm.trans gC
  have sg := fixed γ γA
  rw [γfixed] at sg
  have atγ : (e a).val = γ := (value_of_entry (reads a)).symm.trans sg
  let lifted (x : Domain E H) : Domain E D := ⟨x.val,sub _ x.property⟩
  letI : Nonempty (Domain E T) := ⟨e c⟩
  letI : (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ hσ => by
    have transfer := truth (lower σ id Empty.elim) (![] : Fin 0 → Domain E H)
    change (lower σ id Empty.elim).eval (domainMem D) (lifted ∘ ![]) ↔ (lower σ id Empty.elim).eval (domainMem T) (e ∘ ![]) at transfer
    rw [show lifted ∘ (![] : Fin 0 → Domain E H) = ![] from Subsingleton.elim _ _,
      show (e : Domain E H → Domain E T) ∘ (![] : Fin 0 → Domain E H) = ![] from Subsingleton.elim _ _] at transfer
    exact (closed_eval (V := Domain E T) σ).mp (transfer.mp ((closed_eval (V := Domain E D) σ).mpr (Theory.models _ 𝗭𝗙 hσ)))⟩
  let law := φ
  have copy := truth law (![c,a] : Fin 2 → Domain E H)
  change law.eval (domainMem D) (lifted ∘ ![c,a]) ↔ law.eval (domainMem T) (e ∘ ![c,a]) at copy
  have src : lifted ∘ ![c,a] = (![⟨C,sub _ cH⟩,⟨γ,gD⟩] : Fin 2 → Domain E D) := by funext i; fin_cases i <;> rfl
  have dst : (e : Domain E H → Domain E T) ∘ ![c,a] = ![e c,e a] := by funext i; fin_cases i <;> rfl
  rw [src,dst] at copy
  exact ⟨T,collapse.transitive,e c,e a,atC,atγ,
    collapse.transitive.transitive A (atC ▸ (e c).property) (ω : V) omega,inferInstance,copy.mp bad⟩

set_option maxHeartbeats 1000000 in
/-- Freeze the tower family and read a fixed formula in the collapsed hull. -/
theorem reflect_test_from_family [Countable V] {A C D family chart γ : V}
    (small : IsTransitive A) (large : IsTransitive C) (tr : IsTransitive D) (cIn : C ∈ D)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (γD : γ ∈ D) (chartFn : chart ∈ D ^ C) (live : IsNonempty family)
    (functions : ∀ k ∈ family, k ∈ C ^ A) (fixed : ∀ k ∈ family, value k γ = γ)
    (mem : ∀ k ∈ family, ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y)
    (interpolation : PrefixInterpolation A C D family chart tr cIn)
    [Nonempty (Domain E D)] [(Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (φ : Formula 2) (bad : φ.eval (domainMem D) (![⟨C,cIn⟩,⟨γ,γD⟩] : Fin 2 → Domain E D))
    {result : Prop}
    (finish : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (j : MembershipEndEmbedding V M),
      (∀ ξ : Ordinal M, ∃ α : Ordinal V, j.toEmbedding α.val = ξ.val) →
      ∀ (T : M), IsTransitive T → (ω : M) ∈ T →
        ∀ (c a : Domain (fun x y : M => x ∈ y) T), c.val = j.toEmbedding A → a.val = j.toEmbedding γ →
          (letI : Nonempty (Domain (fun x y : M => x ∈ y) T) := ⟨c⟩;
            (Domain (fun x y : M => x ∈ y) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) →
          φ.eval (domainMem T) ![c,a] → result) : result := by
  classical
  let Q := freezingPoset A C family
  let O := extensionOrder Q
  let trans := extensionOrder_trans Q
  let refl := extensionOrder_refl Q
  have top : (∅ : V) ∈ Q := freezing_top live
  let greatest := fun p (hp : p ∈ Q) => extensionOrder_iff.mpr ⟨hp,top,empty_subset p⟩
  obtain ⟨G,_⟩ := ground_generic_exists top refl trans
  let M := GenericExtension trans G refl
  letI := generic_extension_zf trans G refl top greatest
  let j := checkEmbedding trans G refl top greatest
  let inc := j.toEmbedding
  obtain ⟨f,fn,read⟩ := generic_freezing_graph G functions live
  let src := Domain E A
  let ret := Domain E C
  have pick (a : src) : ∃ b : ret, value f (inc a.val) = inc b.val := by
    have entry := function_value_entry fn ((j.mem_iff _ _).mpr a.property)
    obtain ⟨b,hb,eq⟩ := (j.mem_image_iff _ C).mp (mem_of_mem_functions fn entry).2
    exact ⟨⟨b,hb⟩,eq⟩
  let old (a : src) : ret := (pick a).choose
  have agrees (a : src) : value f (inc a.val) = inc (old a).val := (pick a).choose_spec
  have records (a : src) (b : ret) : old a = b ↔ ∃ p, G.holds p ∧ (⟨a.val,b.val⟩ₖ : V) ∈ p := by
    letI := IsFunction.of_mem fn
    rw [← read]
    constructor
    · rintro rfl
      exact agrees a ▸ function_value_entry fn ((j.mem_iff _ _).mpr a.property)
    · intro e
      exact Subtype.ext (inc.injective ((agrees a).symm.trans (value_of_entry e)))
  have witness : WitnessRefinement A C family D chart := witnessRefinement_of_interpolation tr cIn functions chartFn interpolation
  let g := compose f (inc chart)
  let H := range g
  obtain ⟨sub,gFn,inside,truth⟩ := realized_elementary_range j chartFn fn old agrees
    (fun φ v => freezing_range_elementary G chartFn witness old records φ v)
  obtain ⟨⟨x,center⟩,left,right⟩ := generic_carrier_range G (carrierRefinement_of_interpolation tr cIn functions interpolation) old records
  have cH : inc C ∈ H := (inside _).mpr ⟨x,congrArg inc center.symm⟩
  have values (y : M) : y ∈ range f ↔ ∃ a : src, y = inc (old a).val := by
    letI := IsFunction.of_mem fn
    constructor
    · intro hy
      obtain ⟨x,e⟩ := mem_range_iff.mp hy
      have edgeValue : value f x = y := value_of_entry e
      obtain ⟨a,ha,eq⟩ := (j.mem_image_iff x A).mp (mem_of_mem_functions fn e).1
      let source : src := ⟨a,ha⟩
      have evaluated : value f x = inc (old source).val :=
        (congrArg (value f) eq).trans (agrees source)
      exact ⟨source,edgeValue.symm.trans evaluated⟩
    · rintro ⟨a,rfl⟩
      exact agrees a ▸ value_mem_range fn ((j.mem_iff _ _).mpr a.property)
  have slice : H ∩ inc C = range f := by
    apply mem_ext_iff.mpr
    intro y
    rw [mem_inter_iff,values]
    constructor
    · rintro ⟨h,yC⟩
      obtain ⟨a,rfl⟩ := (inside _).mp h
      obtain ⟨b,e⟩ := right a ((j.mem_iff _ _).mp yC)
      exact ⟨b,congrArg inc e.symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,e⟩ := left a
      exact ⟨(inside _).mpr ⟨b,congrArg inc e.symm⟩,(j.mem_iff _ _).mpr (old a).property⟩
  have γFixed : value f (inc γ) = inc γ := by
    let a : src := ⟨γ,γA⟩
    obtain ⟨p,hp,hit⟩ := (records a (old a)).mp rfl
    obtain ⟨k,hk,subset⟩ := (mem_freezingPoset.mp (G.condition p hp)).2.2
    letI := IsFunction.of_mem (functions k hk)
    exact (agrees a).trans (congrArg inc ((value_of_entry (subset _ hit)).symm.trans (fixed k hk)))
  have cmp (a : M) (ha : a ∈ inc A) (b : M) (hb : b ∈ inc A) : a ∈ b ↔ value f a ∈ value f b := by
    obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff a A).mp ha
    obtain ⟨v,hv,rfl⟩ := (j.mem_image_iff b A).mp hb
    rw [agrees ⟨u,hu⟩,agrees ⟨v,hv⟩,j.mem_iff,j.mem_iff]
    exact generic_mem_iff G functions mem old records ⟨u,hu⟩ ⟨v,hv⟩
  let whole := checkSetEquiv j D
  have matchMem : ∀ a b, domainMem D a b ↔ domainMem (inc D) (whole a) (whole b) := checkSetEquiv_mem j D
  letI : Nonempty (Domain (fun a b : M => a ∈ b) (inc D)) := ⟨⟨inc C,(j.mem_iff _ _).mpr cIn⟩⟩
  letI : (Domain (fun a b : M => a ∈ b) (inc D))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ hσ => by
    have law := Formula.eval_equiv whole _ _ matchMem (lower σ id Empty.elim) (![] : Fin 0 → Domain E D)
    rw [show (whole : Domain E D → _) ∘ (![] : Fin 0 → Domain E D) = ![] from Subsingleton.elim _ _] at law
    exact (closed_eval (V := Domain (fun a b : M => a ∈ b) (inc D)) σ).mp (law.mp ((closed_eval (V := Domain E D) σ).mpr (Theory.models _ 𝗭𝗙 hσ)))⟩
  let args : Fin 2 → Domain E D := ![⟨C,cIn⟩,⟨γ,γD⟩]
  have trueIn := (Formula.eval_equiv whole _ _ matchMem φ args).mp bad
  have names : (whole : Domain E D → _) ∘ args = ![whole (args 0),whole (args 1)] := by funext i; fin_cases i <;> rfl
  rw [names] at trueIn
  obtain ⟨T,trT,c,a,cA,aγ,om,zfT,holds⟩ := collapse_test_of_hull (j.map_transitive tr) sub cH
    (j.map_transitive small) (j.map_transitive large) (by rw [← j.map_omega]; exact (j.mem_iff _ _).mpr omega)
    ((j.mem_iff _ _).mpr γA) fn γFixed slice cmp gFn rfl truth φ ((j.mem_iff _ _).mpr γD) trueIn
  exact finish M j (fun ξ => by
    obtain ⟨β,eq⟩ := generic_ordinal_is_ground trans refl top greatest G ξ.val ξ.ordinal
    exact ⟨β,eq.symm⟩) T trT om c a cA aγ zfT holds

def locatedStageDef (φ : Formula 2) : SetTheorySemisentence 2 :=
  let test := stageTestDef φ
  “C A. ∃ α, !IsOrdinal.dfn α ∧ !test C A α”

private theorem locatedStage_eval (φ : Formula 2) (C A : V) : (locatedStageDef φ).Evalb ![C,A] ↔
    ∃ α : Ordinal V, StageTest φ C A α.val := by
  simp [locatedStageDef,(stageTest_defines φ).iff,IsOrdinal.defined.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const,-Subtype.exists]
  exact ⟨fun ⟨x,h,r⟩ => ⟨h.toOrdinal,r⟩,fun ⟨x,r⟩ => ⟨x.val,x.ordinal,r⟩⟩

/-- Checked old stages have exactly the old members. Testing a fixed
formula on the two checked parameters is absolute in both directions. -/
theorem mapped_stage_test_iff {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (j : MembershipEndEmbedding V M) (φ : Formula 2) {C A : V} (tr : IsTransitive C) (α : Ordinal V) :
    StageTest φ (j.toEmbedding C) (j.toEmbedding A) (j.toEmbedding α.val) ↔ StageTest φ C A α.val := by
  refine ⟨?_,true_in_mapped_set j φ tr α⟩
  rw [StageTest,← Turing.SetTheory.MembershipEndEmbedding.map_relative_stage j C tr α]
  let S := relativeConstructibleStage C α.val
  let e := checkSetEquiv j S
  rintro ⟨x,y,hx,hy,expr⟩
  obtain ⟨c,rfl⟩ := e.surjective x
  obtain ⟨a,rfl⟩ := e.surjective y
  have truth := Formula.eval_equiv e _ _ (checkSetEquiv_mem j S) φ ![c,a]
  have env : (e : Domain E S → _) ∘ ![c,a] = ![e c,e a] := by funext i; fin_cases i <;> rfl
  rw [env] at truth
  exact ⟨c,a,j.toEmbedding.injective hx,j.toEmbedding.injective hy,truth.mpr expr⟩

private theorem located_stage_above {T : V} (tr : IsTransitive T)
    (φ : Formula 2) (ωT : (ω : V) ∈ T) (c a : Domain E T)
    [Nonempty (Domain E T)] [full : (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (trC : IsTransitive c.val) (holds : (locatedStageDef φ).Evalb ![c,a]) :
    ∃ α : Ordinal V, StageTest φ c.val a.val α.val := by
  let P (x : V) := x ∈ T
  letI : TransitiveClass P := ⟨fun h mem => tr.transitive _ h _ mem,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨c⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let e : MembershipEndEmbedding (Subtype P) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,e⟩ => e.symm ▸ hz⟩ }
  obtain ⟨β,hβ⟩ := (locatedStage_eval φ c a).mp holds
  let α := ((TransitiveClass.ordinal_iff (P := P) β.val).mp β.ordinal).toOrdinal
  exact ⟨α,true_in_mapped_set e φ ((TransitiveClass.transitive_iff c).mpr trC) β hβ⟩

/-- Stage-local truth can be read inside a full reserve that contains
the index and the named parameters. -/
theorem located_stage_in_reserve {T : V} (tr : IsTransitive T) (φ : Formula 2)
    (c a : Domain E T)
    [Nonempty (Domain E T)] [full : (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (trC : IsTransitive c.val) (idx : Ordinal V) (inT : idx.val ∈ T)
    (holds : StageTest φ c.val a.val idx.val) :
    (lower (locatedStageDef φ) id Empty.elim).eval (domainMem T) ![c,a] := by
  let P (x : V) := x ∈ T
  letI : TransitiveClass P := ⟨fun h mem => tr.transitive _ h _ mem,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨c⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  let e : MembershipEndEmbedding (Subtype P) V :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      mem_image := fun y x => ⟨fun h => ⟨⟨y,TransitiveClass.mem x.property h⟩,h,rfl⟩,fun ⟨z,hz,e⟩ => e.symm ▸ hz⟩ }
  let n : Subtype P := ⟨idx.val,inT⟩
  let α := ((TransitiveClass.ordinal_iff (P := P) n).mpr idx.ordinal).toOrdinal
  have truth := (mapped_stage_test_iff e φ ((TransitiveClass.transitive_iff c).mpr trC) α).mp holds
  exact (quoted _ ![c,a]).mpr ((locatedStage_eval φ c a).mpr ⟨α,truth⟩)

/-- Reflect an assertion about some relative stage and recover the
smaller stage in the original ground. -/
theorem reflected_stage_test_from_family [Countable V] {A C D family chart γ : V}
    (small : IsTransitive A) (large : IsTransitive C) (tr : IsTransitive D) (cIn : C ∈ D)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (γD : γ ∈ D) (chartFn : chart ∈ D ^ C) (live : IsNonempty family)
    (functions : ∀ k ∈ family, k ∈ C ^ A) (fixed : ∀ k ∈ family, value k γ = γ)
    (mem : ∀ k ∈ family, ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y)
    (interpolation : PrefixInterpolation A C D family chart tr cIn)
    [Nonempty (Domain E D)] [(Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (φ : Formula 2)
    (test : (lower (locatedStageDef φ) id Empty.elim).eval (domainMem D) (![⟨C,cIn⟩,⟨γ,γD⟩] : Fin 2 → Domain E D)) :
    ∃ α : Ordinal V, StageTest φ A γ α.val := by
  refine reflect_test_from_family small large tr cIn omega γA γD chartFn live functions fixed mem interpolation
    (lower (locatedStageDef φ) id Empty.elim) test ?_
  intro M _ _ _ j ord T trT om c a cA aγ full holds
  letI : Nonempty (Domain (fun x y : M => x ∈ y) T) := ⟨c⟩
  letI : (Domain (fun x y : M => x ∈ y) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  obtain ⟨δ,yes⟩ := located_stage_above trT φ om c a (cA.symm ▸ j.map_transitive small)
    ((quoted _ ![c,a]).mp holds)
  rw [cA,aγ] at yes
  obtain ⟨α,idx⟩ := ord δ
  rw [← idx] at yes
  exact ⟨α,(mapped_stage_test_iff j φ small α).mp yes⟩

end Turing.Theory.I0.Iteration.InverseReflection
