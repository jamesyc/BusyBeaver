module
public import Turing.SetTheory.Coding.NaturalBounds
public import Turing.SetTheory.Coding.Relativize
public import Turing.SetTheory.Coding.ZFModel
public import Turing.FirstOrder.MembershipFragment
public import Turing.Store

@[expose] public section
namespace Turing.SetTheory.Coding.ZFModel

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
abbrev domainMem (d : V) (x y : Domain E d) : Prop := x.val ∈ y.val

def unorderedPairFormula : Turing.FirstOrder.MembershipFragment.Formula 3 :=
  .universal (.conjunction
    (.imp (.mem 0 1) (.imp (.negation (.eq 0 2)) (.eq 0 3)))
    (.conjunction (.imp (.eq 0 2) (.mem 0 1)) (.imp (.eq 0 3) (.mem 0 1))))

theorem unorderedPairFormula_eval {d : V} (transitive : IsTransitive d) (p x y : Domain E d) :
    unorderedPairFormula.eval (domainMem d) ![p,x,y] ↔ p.val = ({x.val, y.val} : V) := by
  classical
  simp only [unorderedPairFormula, Turing.FirstOrder.MembershipFragment.Formula.eval_universal,
    Turing.FirstOrder.MembershipFragment.Formula.eval_conjunction, Turing.FirstOrder.MembershipFragment.Formula.eval_negation, Turing.FirstOrder.MembershipFragment.Formula.eval]
  change (∀ z : Domain E d,
    (z.val ∈ p.val → z ≠ x → z = y) ∧ (z = x → z.val ∈ p.val) ∧ (z = y → z.val ∈ p.val)) ↔ _
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro member
      let index : Domain E d := ⟨z, transitive.transitive _ p.property z member⟩
      by_cases same : index = x
      · exact mem_insert.mpr (.inl (congrArg Subtype.val same))
      · have other := (h index).1 member same
        exact mem_insert.mpr (.inr (by simpa using congrArg Subtype.val other))
    · intro member
      rcases (show z = x.val ∨ z = y.val by simpa using member) with rfl | rfl
      · exact (h x).2.1 rfl
      · exact (h y).2.2 rfl
  · intro eq z
    have iffPair : z.val ∈ p.val ↔ z = x ∨ z = y := by
      rw [eq]
      simp [Subtype.ext_iff]
    exact ⟨fun h different => ((iffPair.mp h).resolve_left different),
      fun h => iffPair.mpr (.inl h), fun h => iffPair.mpr (.inr h)⟩

theorem elementary_preserves_pair {d : V} (transitive : IsTransitive d)
    {j : Domain E d → Domain E d} (elementary : Turing.FirstOrder.MembershipFragment.Elementary (domainMem d) j)
    {p x y : Domain E d} (eq : p.val = ({x.val, y.val} : V)) :
    (j p).val = ({(j x).val, (j y).val} : V) := by
  apply (unorderedPairFormula_eval transitive (j p) (j x) (j y)).mp
  have args : j ∘ ![p,x,y] = ![j p,j x,j y] := by simp [Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  rw [← args]
  exact (elementary unorderedPairFormula ![p,x,y]).mp ((unorderedPairFormula_eval transitive p x y).mpr eq)

theorem pair_components_in {d x y : V} (transitive : IsTransitive d) (member : ⟨x,y⟩ₖ ∈ d) :
    x ∈ d ∧ y ∈ d := by
  have xy : ({x,y} : V) ∈ d := transitive.transitive _ member _ (by simp [kpair])
  exact ⟨transitive.transitive _ xy _ (by simp), transitive.transitive _ xy _ (by simp)⟩

theorem elementary_preserves_kpair {d : V} (transitive : IsTransitive d)
    {j : Domain E d → Domain E d} (elementary : Turing.FirstOrder.MembershipFragment.Elementary (domainMem d) j)
    {p x y : Domain E d} (eq : p.val = ⟨x.val,y.val⟩ₖ) :
    (j p).val = ⟨(j x).val,(j y).val⟩ₖ := by
  let u : Domain E d := ⟨{x.val}, transitive.transitive p.val p.property _ (by simp [eq, kpair])⟩
  let v : Domain E d := ⟨{x.val,y.val}, transitive.transitive p.val p.property _ (by simp [eq, kpair])⟩
  have head := elementary_preserves_pair transitive elementary (p := u) (x := x) (y := x)
    (by simp [u])
  have tail := elementary_preserves_pair transitive elementary (p := v) (x := x) (y := y) rfl
  have both := elementary_preserves_pair transitive elementary (p := p) (x := u) (y := v) eq
  simpa [kpair, head, tail] using both

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem elementary_preserves_subset {d : V} (transitive : IsTransitive d)
    {j : Domain E d → Domain E d} (elementary : Turing.FirstOrder.MembershipFragment.Elementary (domainMem d) j)
    (a b : Domain E d) : a.val ⊆ b.val ↔ (j a).val ⊆ (j b).val := by
  let formula : Turing.FirstOrder.MembershipFragment.Formula 2 := .universal (.imp (.mem 0 1) (.mem 0 2))
  have evaluate (x y : Domain E d) : formula.eval (domainMem d) ![x,y] ↔ x.val ⊆ y.val := by
    simp only [formula, Turing.FirstOrder.MembershipFragment.Formula.eval_universal, Turing.FirstOrder.MembershipFragment.Formula.eval]
    change (∀ z : Domain E d, z.val ∈ x.val → z.val ∈ y.val) ↔ _
    exact ⟨fun h z hz => h ⟨z, transitive.transitive x.val x.property z hz⟩ hz,
      fun h z => h z.val⟩
  have args : j ∘ ![a,b] = ![j a,j b] := by simp [Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  exact (evaluate a b).symm.trans (((by rw [← args]; exact elementary formula ![a,b] :
    formula.eval (domainMem d) ![a,b] ↔ formula.eval (domainMem d) ![j a,j b])).trans (evaluate (j a) (j b)))

end Turing.SetTheory.Coding.ZFModel
