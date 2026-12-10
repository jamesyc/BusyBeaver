module
public import Turing.SetTheory.Classes.FoundationFormulaWords
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Mathlib.Data.Fin.Rev

/-! Represent finite parameter vectors by internal sequence objects. -/
@[expose] public section

namespace Turing.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ofNat_mem_of_lt {m n : Nat} (before : m < n) : (m : V) ∈ (n : V) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [num_succ_def]
    rcases Nat.lt_succ_iff_lt_or_eq.mp before with smaller | rfl
    · exact mem_succ_iff.mpr (.inr (ih smaller))
    · exact mem_succ_self _

theorem ofNat_injective : Function.Injective (SetTheory.ofNat : Nat → V) := by
  intro m n equal
  rcases lt_trichotomy m n with smaller | same | larger
  · have mem := ofNat_mem_of_lt (V := V) smaller
    rw [← show (m : V) = (n : V) from equal] at mem
    exact (mem_irrefl _ mem).elim
  · exact same
  · have mem := ofNat_mem_of_lt (V := V) larger
    rw [show (m : V) = (n : V) from equal] at mem
    exact (mem_irrefl _ mem).elim


theorem mem_ofNat_iff {n : Nat} {i : V} :
    i ∈ (n : V) ↔ ∃ k : Fin n, (k.val : V) = i := by
  constructor
  · induction n with
    | zero => simp [zero_def]
    | succ n ih =>
      rw [num_succ_def]
      intro member
      rcases mem_succ_iff.mp member with rfl | earlier
      · exact ⟨Fin.last n, rfl⟩
      · obtain ⟨j, same⟩ := ih earlier
        exact ⟨j.castSucc, same⟩
  · rintro ⟨k, rfl⟩
    exact ofNat_mem_of_lt k.isLt


abbrev StagePoint (d : V) := {x : V // x ∈ d}

instance stagePointSetStructure (d : V) : SetStructure (StagePoint d) := submodel (U := {x | x ∈ d})

structure MatchesArguments {d : V} {n : Nat} (args : V) (v : Fin n → StagePoint d) : Prop where
  tuple : Tuple d args (n : V)
  reads : ∀ i : Fin n, znth args (i.rev.val : V) = (v i).val

theorem matching_arguments_exist {d : V} {n : Nat} (v : Fin n → StagePoint d) :
    ∃ args, MatchesArguments args v := by
  let contents (i : Fin n) := (v i.rev).val
  let args := vecToSeq contents
  have seq : Seq args := vecToSeq_seq contents
  have length : lh args = (n : V) := lh_vecToSeq contents
  have read (i : Fin n) : znth args (i.val : V) = (v i.rev).val :=
    seq.znth_eq_of_mem (mem_vectoSeq contents i)
  refine ⟨args, ⟨seq, length, ?_⟩, fun i => by simpa only [Fin.rev_rev] using read i.rev⟩
  intro x member
  obtain ⟨i, entry⟩ := mem_range_iff.mp member
  have pos : i ∈ (n : V) := length ▸ seq.lt_lh_of_mem entry
  obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp pos
  have eq := (seq.znth_eq_of_mem entry).symm.trans (read slot)
  exact eq.symm ▸ (v slot.rev).property

theorem MatchesArguments.append {d args : V} {n : Nat} {v : Fin n → StagePoint d}
    (previous : MatchesArguments args v) (value : StagePoint d) :
    MatchesArguments (args ⁀' value.val) (Fin.cases value v) := by
  have tuple := previous.tuple.append value.property
  have length : succ (n : V) = ((n + 1 : Nat) : V) := (num_succ_def n).symm
  rw [length] at tuple
  refine ⟨tuple, ?_⟩
  have sequence := previous.tuple.1
  have new := sequence.seqCons value.val
  intro i
  cases i using Fin.cases with
  | zero =>
    have eq : ((Fin.rev (0 : Fin (n + 1))).val : V) = lh args := by
      rw [Fin.rev_zero, Fin.val_last, previous.tuple.2.1]
    rw [eq]
    exact new.znth_eq_of_mem (Seq.mem_seqCons args value.val)
  | succ i =>
    have eq : ((Fin.rev i.succ).val : V) = (i.rev.val : V) := by rw [Fin.rev_succ]; rfl
    have earlier : (i.rev.val : V) ∈ lh args :=
      previous.tuple.2.1.symm ▸ ofNat_mem_of_lt i.rev.isLt
    rw [eq]
    exact (new.znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt earlier).mpr (sequence.znth earlier))).trans
      (previous.reads i)

end Turing.SetTheory.Classes
