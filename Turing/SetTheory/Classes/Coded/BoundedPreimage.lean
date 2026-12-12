module
public import Turing.SetTheory.Classes.Coded.Sequences
public import Turing.SetTheory.Coding.GraphPreimage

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

theorem class_preimage_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (W g A : ConstructiblePoint X) : (boundedPreimage W g A).val = boundedPreimage W.val g.val A.val := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_boundedPreimage_at]
  constructor
  · intro inside
    let p : ConstructiblePoint X := ⟨t, class_mem (boundedPreimage W g A).property inside⟩
    have prior : p ∈ boundedPreimage W g A := inside
    obtain ⟨inW, y, hy, edge⟩ := mem_boundedPreimage_at.mp prior
    exact ⟨inW, y.val, hy, (class_at_iff g p y).mp edge⟩
  · rintro ⟨inW, y, inA, edge⟩
    let p : ConstructiblePoint X := ⟨t, class_mem W.property inW⟩
    let out : ConstructiblePoint X := ⟨y, class_mem A.property inA⟩
    have found : p ∈ boundedPreimage W g A := mem_boundedPreimage_at.mpr
      ⟨inW, out, inA, (class_at_iff g p out).mpr edge⟩
    exact found

end Turing.SetTheory
