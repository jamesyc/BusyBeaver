module
public import I0469.I0InverseReflectionCommonPart
public import I0451.Logic.Relativize

public section
namespace PalomarI0469.InverseReflection
open I0451.Identity (Formula Elementary)

variable {A C S T : Type} {mem : S → S → Prop}

/-- Finite witness requests for a charted inverse-limit comparison. The
chart after the unchanged prefix can differ from the original chart. -/
theorem capture_charted_witness (head : C → C) (initialMap : S → S) (elementary : Elementary mem initialMap)
    (chart previous : C → S) (natural : ∀ b, chart (head b) = initialMap (previous b))
    (onto : Function.Surjective previous) (tail : A → C) (replacement : T → A → C)
    (saturates : ∀ {l : Nat} (names : Fin l → A) (target : C), ∃ t : T,
      (∀ i, replacement t (names i) = tail (names i)) ∧ ∃ z, replacement t z = target)
    {n : Nat} (φ : Formula (n+1)) (v : Fin n → A)
    (needed : ∃ x : S, φ.eval mem (Fin.cases x (chart ∘ head ∘ tail ∘ v))) :
    ∃ t : T, (∀ i, replacement t (v i) = tail (v i)) ∧
      ∃ z : A, φ.eval mem (Fin.cases (chart (head (replacement t z))) (chart ∘ head ∘ replacement t ∘ v)) := by
  let args := previous ∘ tail ∘ v
  have moved : initialMap ∘ args = chart ∘ head ∘ tail ∘ v := funext fun i => (natural (tail (v i))).symm
  have reflection := elementary (.ex φ) args
  rw [moved] at reflection
  obtain ⟨y,valid⟩ := reflection.mpr needed
  obtain ⟨b,rfl⟩ := onto y
  obtain ⟨t,agrees,z,atB⟩ := saturates v b
  refine ⟨t,agrees,z,?_⟩
  have image := (elementary φ (Fin.cases (previous b) args)).mp valid
  have all : initialMap ∘ Fin.cases (previous b) args =
      Fin.cases (chart (head (replacement t z))) (chart ∘ head ∘ replacement t ∘ v) := by
    funext i
    induction i using Fin.cases with
    | zero => exact (natural b).symm.trans (congrArg (chart ∘ head) atB.symm)
    | succ i => exact (natural (tail (v i))).symm.trans (congrArg (chart ∘ head) (agrees i).symm)
  rwa [all] at image

/-- Capture both sorts of witnesses needed to identify the carrier in
the collapse of the witness hull. One direction makes every carrier
image a chart value, the other provides a carrier preimage for a chart
value that belongs to the carrier. -/
theorem capture_carrier_in_chart (inc : C → S) (head : C → C) (initialMap : S → S)
    (chart previous : C → S) (natural : ∀ b, chart (head b) = initialMap (previous b))
    (carrier : ∀ b, inc (head b) = initialMap (inc b)) (onto : Function.Surjective previous)
    (reflectsCarrier : ∀ s, initialMap s ∈ Set.range inc → s ∈ Set.range inc)
    (tail : A → C) (replacement : T → A → C)
    (saturates : ∀ {l : Nat} (names : Fin l → A) (target : C), ∃ t : T,
      (∀ i, replacement t (names i) = tail (names i)) ∧ ∃ z, replacement t z = target)
    {n : Nat} (names : Fin n → A) (a : A) :
    (∃ t : T, (∀ i, replacement t (names i) = tail (names i)) ∧ replacement t a = tail a ∧
      ∃ z : A, chart (head (replacement t z)) = inc (head (tail a))) ∧
    (chart (head (tail a)) ∈ Set.range inc →
      ∃ t : T, (∀ i, replacement t (names i) = tail (names i)) ∧ replacement t a = tail a ∧
        ∃ z : A, inc (head (replacement t z)) = chart (head (tail a))) := by
  let keep := Fin.cases (motive := fun _ => A) a names
  constructor
  · obtain ⟨b,read⟩ := onto (inc (tail a))
    obtain ⟨t,l,z,hit⟩ := saturates keep b
    exact ⟨t,fun i => l i.succ,l 0,z,by rw [hit,natural,read,carrier]⟩
  · intro present
    rw [natural] at present
    obtain ⟨b,read⟩ := reflectsCarrier _ present
    obtain ⟨t,l,z,hit⟩ := saturates keep b
    exact ⟨t,fun i => l i.succ,l 0,z,by rw [hit,carrier,read,natural]⟩

end PalomarI0469.InverseReflection
