module
public import I0469.SetForcingCheckedPower
public import I0469.SetForcingMasterPowerLift
public import I0469.SetForcingDiagonalWitness

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Logic.SetAssignments (at_iff_mem_kpair)
open RelativeHierarchy SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

/-- The checked copy of the old diagonal code acts on checked
subsets of the carrier in the larger generic. Its action is the
original map's action, read through the same-generic inclusion. -/
theorem DiagonalGround.checked_master_code :
    letI := class_zf Y
    letI := class_zf (extensionBase Y k)
    let e := d.inclusion
    let f := e.toEmbedding
    ∀ (j : A → A), (∀ s ∈ ℘ (carrierPoint Y), At (fun a b : V => a ∈ b) k s.val (j s).val) →
      ∀ {P order one : A}, ∀ (law : Iteration.OrderLaws P order one)
        (H : GroundGeneric (f P) (Refines (f order))),
        let G := e.restrictGeneric H
        let big := e.map_order_laws law
        letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
        letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
        let p := check law.2.1 G law.1 one
        let q := check big.2.1 H big.1 (f one)
        ∀ L : MembershipEndEmbedding (GenericExtension law.2.1 G law.1) (GenericExtension big.2.1 H big.1),
          (∀ s : A, L.toEmbedding (p s) = q (f s)) →
          ∃ K : GenericExtension big.2.1 H big.1,
            ∀ s ∈ ℘ (carrierPoint Y), value K (L.toEmbedding (p s)) = L.toEmbedding (p (j s)) := by
  letI := class_zf Y
  letI := class_zf (extensionBase Y k)
  let e := d.inclusion
  let f := e.toEmbedding
  let C := carrierPoint Y
  let code : B := ⟨k,extension_has_parameter Y k⟩
  dsimp only
  intro j reads P order one law H L checks
  let big := e.map_order_laws law
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let q := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  have agreement (x : V) (hx : x ⊆ Y) :=
    Iff.intro (extension_contains_class d.transitive k) (d.subsets x hx)
  have equal : (℘ C).val = (℘ (f C)).val := (extension_power_agreement Y k).mpr agreement
  have fn : code ∈ (℘ (f C)) ^ (℘ (f C)) := (class_function_iff _ _ _).mpr
    (by rw [← equal]; exact d.graph)
  letI := IsFunction.of_mem (q.map_function fn)
  refine ⟨q.toEmbedding code,fun s hs => ?_⟩
  rw [checks s,checks (j s)]
  have edge : (⟨f s,f (j s)⟩ₖ : B) ∈ code :=
    (at_iff_mem_kpair _ _ _).mp ((class_at_iff code (f s) (f (j s))).mpr (reads s hs))
  exact value_of_entry ((q.edge_iff code _ _).mpr edge)

end PalomarI0469.SetForcing
