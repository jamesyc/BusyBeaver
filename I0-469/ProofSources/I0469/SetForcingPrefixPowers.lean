module
public import I0469.SetForcingDiagonalAgreement
public import I0469.RankPairCodes

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (cumulativeLevel)
open RelativeHierarchy SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

/-- At a small prefix, the lifted inclusion preserves both successive
power sets of the evaluated lower-rank names. This is the comparison
needed for transferring history rules between the generic models. -/
theorem DiagonalGround.prefix_power_ranks :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let f := e.toEmbedding
    ∀ (h : Ordinal A), RankStatement.SuccClosed h → carrierPoint Y = ℘ (cumulativeLevel h.val) →
    ∀ {P o one : A}, P ⊆ cumulativeLevel h.val →
    ∀ (law : Iteration.OrderLaws P o one) (H : GroundGeneric (f P) (Refines (f o))),
        let G := e.restrictGeneric H
        let big := e.map_order_laws law
        letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
        letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
        let O := (genericNameModel law.2.1 G law.1).val (cumulativeLevel h.val ×ˢ P)
        let N := (genericNameModel big.2.1 H big.1).val (f (cumulativeLevel h.val ×ˢ P))
        ∃ L : MembershipEndEmbedding (GenericExtension law.2.1 G law.1) (GenericExtension big.2.1 H big.1),
          (∀ x : A, L.toEmbedding (check law.2.1 G law.1 one x) = check big.2.1 H big.1 (f one) (f x)) ∧
          L.toEmbedding O = N ∧ L.toEmbedding (℘ O) = ℘ N ∧ L.toEmbedding (℘ (℘ O)) = ℘ (℘ N) := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  dsimp only
  intro h closed rank P o one small law H
  let G := e.restrictGeneric H
  let T := cumulativeLevel h.val
  let C := carrierPoint Y
  have atC : C = ℘ T := rank
  have TC : T ⊆ C := fun x hx => (congrArg (fun a : A => x ∈ a) atC).mpr (mem_power_iff.mpr ((RankStage.level_transitive h).transitive x hx))
  have box : T ×ˢ P ⊆ T := by
    intro z hz
    obtain ⟨a,ha,p,hp,rfl⟩ := mem_prod_iff.mp hz
    exact pair_at_limit h closed ha (small p hp)
  let names := ℘ (T ×ˢ P)
  have named : names ⊆ C := fun n hn => (congrArg (fun a : A => n ∈ a) atC).mpr (mem_power_iff.mpr (subset_trans (mem_power_iff.mp hn) box))
  have pow := e.power_of_subset_agreement (T ×ˢ P) (fun x hx => by
    have contained := subset_trans hx (e.check_subset (subset_trans box TC))
    have cover : x.val ⊆ Y := (class_subset_iff x (f C)).mp contained
    exact ⟨⟨x.val,d.subsets x.val cover x.property⟩,rfl⟩)
  obtain ⟨L,values,checks,agrees⟩ := d.prefix_subset_agreement (subset_trans small TC) named law H
  let big := e.map_order_laws law
  letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let M := genericNameModel law.2.1 G law.1
  let N := genericNameModel big.2.1 H big.1
  have target : N.val (f (names ×ˢ P)) = ℘ (N.val (f (T ×ˢ P))) := by
    rw [e.map_product names P,show f names = ℘ (f (T ×ˢ P)) from pow,e.map_product T P]
    exact N.full_power_name (f T)
  have powers : L.toEmbedding (℘ (M.val (T ×ˢ P))) = ℘ (N.val (f (T ×ˢ P))) := by
    rw [← M.full_power_name T,values]
    exact target
  refine ⟨L,checks,values _,powers,?_⟩
  have all := L.power_of_subset_agreement (℘ (M.val (T ×ˢ P))) (fun x hx => agrees x (target.symm ▸ (powers ▸ hx)))
  exact all.trans (congrArg (fun v => ℘ v) powers)

end PalomarI0469.SetForcing
