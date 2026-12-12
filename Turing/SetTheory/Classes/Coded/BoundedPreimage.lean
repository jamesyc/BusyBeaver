module
public import Turing.SetTheory.Classes.Coded.Sequences

public section

open Turing.SetTheory.Classes (class_mem)

open Turing.SetTheory.Coding.FormulaWords

open Turing.OmegaInterpretation

open Turing.SetTheory
open Turing.SetTheory.Classes (ConstructiblePoint)

namespace Turing.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode (At)
open Turing.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open Turing.SetTheory.Graphs (atDef)
open Turing.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

/-- Pull a set back along an internally coded graph on the given domain. -/
noncomputable def boundedPreimage (W graph A : V) : V :=
  sep W (fun t => ∃ u ∈ A, (⟨t, u⟩ₖ : V) ∈ graph) (by definability)

theorem mem_boundedPreimage {W graph A t : V} :
    t ∈ boundedPreimage W graph A ↔ t ∈ W ∧ ∃ u ∈ A, At E graph t u := by
  simp [boundedPreimage, mem_sep_iff, at_iff_mem_kpair]

def boundedPreimageDef : SetTheorySemisentence 4 :=
  “Y W g A. ∀ t, t ∈ Y ↔ t ∈ W ∧ ∃ u ∈ A, !atDef g t u”

theorem boundedPreimage_defines : ℒₛₑₜ-function₃[V] boundedPreimage via boundedPreimageDef := by
  refine .mk fun v => ?_
  change boundedPreimageDef.Evalb v ↔ v 0 = boundedPreimage (v 1) (v 2) (v 3)
  rw [mem_ext_iff]
  simp [boundedPreimageDef, mem_boundedPreimage, at_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

instance boundedPreimage_definable : ℒₛₑₜ-function₃[V] boundedPreimage := boundedPreimage_defines.to_definable

theorem class_preimage_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (W g A : ConstructiblePoint X) : (boundedPreimage W g A).val = boundedPreimage W.val g.val A.val := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_boundedPreimage]
  constructor
  · intro inside
    let p : ConstructiblePoint X := ⟨t, class_mem (boundedPreimage W g A).property inside⟩
    have prior : p ∈ boundedPreimage W g A := inside
    obtain ⟨inW, y, hy, edge⟩ := mem_boundedPreimage.mp prior
    exact ⟨inW, y.val, hy, (class_at_iff g p y).mp edge⟩
  · rintro ⟨inW, y, inA, edge⟩
    let p : ConstructiblePoint X := ⟨t, class_mem W.property inW⟩
    let out : ConstructiblePoint X := ⟨y, class_mem A.property inA⟩
    have found : p ∈ boundedPreimage W g A := mem_boundedPreimage.mpr
      ⟨inW, out, inA, (class_at_iff g p out).mpr edge⟩
    exact found

end Turing.SetTheory
