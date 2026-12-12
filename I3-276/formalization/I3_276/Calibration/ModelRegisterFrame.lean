module
public import I3_276.Calibration.ModelReplay
public import I3_276.Machine.GraphExecution
public import I3_276.Machine.Startup
public import Turing.Machine.Tape.StandardReplay
public import Turing.Search.Arithmetic.PackedFrame

open Turing (Store)

open Turing.ArithmeticMachine (replay_of_run)
@[expose] public section

open I3_276.Shared

open Turing

namespace I3_276.VM.Model
open Turing.Machine.Packed Turing.ArithmeticMachine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev value (rs : Nat → M) (extra : M) (i : Nat) : M := layout.values rs extra i

abbrev setReg (rs : Nat → M) (r : Nat) (n : M) : Nat → M := Turing.Store.set rs r n

noncomputable def registerCode (pc : String) (rs : Nat → M) (extra : M) : M :=
  code (frame pc 64 «variables») (value rs extra)

/-- Arbitrarily many internal machine steps from blank to a register state.
The spare width may also be nonstandard. -/
def At (pc : String) (rs : Nat → M) : Prop := ∃ slack : M, Reaches machine 0 (registerCode pc rs slack)

theorem inc (pc dst : String) (r : Nat) (hr : r < 11) (len : dst.length ≤ 64)
    (checked : verifySite pc (.inc r dst) = true) (rs : Nat → M) (atPC : At pc rs) :
    At dst (setReg rs r (rs r + 1)) := by
  obtain ⟨e, reached⟩ := atPC
  have edge := verifySite_model checked (value rs e)
  rw [layout.increment (M := M) (controlBits dst) 64 (by simpa using len) r hr rs e] at edge
  exact ⟨e+1,reached.trans edge⟩

theorem jump {pc dst : String} (checked : verifySite pc (.jmp dst) = true)
    (rs : Nat → M) (atPC : At pc rs) : At dst rs := by
  obtain ⟨e,reached⟩ := atPC
  exact ⟨e, reached.trans (verifySite_model checked (value rs e))⟩

theorem dec_zero (pc nz dst : String) (r : Nat) (hr : r < 11)
    (checked : verifySite pc (.decNZ r dst nz) = true) (rs : Nat → M) (zero : rs r = 0)
    (atPC : At pc rs) : At dst rs := by
  obtain ⟨e,reached⟩ := atPC
  have edge := (verifySite_model checked).1 (value rs e)
  rw [layout.empty (controlBits pc) 64 r hr rs e zero, layout.empty (controlBits dst) 64 r hr rs e zero] at edge
  exact ⟨e,reached.trans edge⟩

theorem dec_pos (pc dst z : String) (r : Nat) (hr : r < 11) (len : dst.length ≤ 64)
    (checked : verifySite pc (.decNZ r z dst) = true) (rs : Nat → M) (nonzero : rs r ≠ 0)
    (atPC : At pc rs) : At dst (setReg rs r (rs r - 1)) := by
  obtain ⟨e,reached⟩ := atPC
  let next := setReg rs r (rs r-1)
  have edge := (verifySite_model checked).2 (value next e)
  have added : rs r - 1 + 1 = rs r :=
    tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_of_ne_zero nonzero))
  rw [layout.decrement_source (controlBits pc) 64 r hr rs e (rs r-1) added, layout.grow (controlBits dst) 64 (by simpa using len) next e] at edge
  exact ⟨e+1,reached.trans edge⟩

theorem stop {pc : String} (checked : verifySite pc .halt = true) (rs : Nat → M) (atPC : At pc rs) :
    (haltsDef machine).val.Evalb (![] : Fin 0 → M) := by
  obtain ⟨e,reached⟩ := atPC
  obtain ⟨out,q,edge⟩ := verifySite_model checked (value rs e)
  obtain ⟨time,runTo⟩ := reached.trans edge
  apply (haltsDef_eval machine).mpr
  refine ⟨time,?_⟩
  change ¬π₁ (clock machine time 0) < (276 : M)
  rw [runTo]
  cases dir : out.right <;> simp [code,pose,q,dir,fromLeft,encode]

set_option maxRecDepth 16384 in
theorem scheduler : At "" (fun _ => (0 : M)) := by
  let v : Nat → Nat := fun i => if i = 11 then 134 else 0
  have std : (frame "" 64 «variables»).decode v = schedulerFrame := by
    rfl
  have eqv : value (fun _ => (0 : M)) 134 = fun i => (v i : M) := by
    funext i
    by_cases isPad : i = 11 <;> simp [v,value,Turing.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,isPad]
  refine ⟨134,((106890 : Nat) : M),?_⟩
  unfold registerCode
  rw [eqv,layout.frame_cast,std]
  simpa only [encodeLiteral_blank,Nat.cast_zero] using
    (replay_of_run (M := M) machine blank_to_scheduler)

open Turing.Compiler

private theorem pushBit_definable (bit : Bool) : 𝚺ᴬ₁-Function₁ (pushBit (M := M) bit) :=
  (show 𝚺ᴬ₁-Function₁ (pushBit (M := M) bit) via pushBitDef bit from
    .mk fun v => by
      rw [Matrix.fun_eq_vec_two v]
      simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl] using
        pushBitDef_eval bit (v 0) (v 1)).to_definable

private theorem word_definable (xs : List Atom) (vals : Nat → (Fin 2 → M) → M)
    (hv : ∀ i, 𝚺ᴬ₁.DefinableFunction (vals i)) :
    𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => word (fun i => vals i v) xs) := by
  induction xs with
  | nil => exact .const 0
  | cons a xs ih =>
    cases a with
    | bit b =>
      letI : 𝚺ᴬ₁-Function₁ (pushBit (M := M) b) := pushBit_definable b
      exact Bounding.HierarchySymbol.DefinableFunction₁.comp (F := pushBit b) ih
    | rep i =>
      exact Bounding.HierarchySymbol.DefinableFunction₂.comp
        (F := repeatBit true) (hv i) ih

/-- The reached-frame invariant is Sigma-one definable in the model's
arithmetic, for every fixed program address and register assignment. -/
theorem at_definable (pc : String) (mapping : Nat → (Fin 12)) :
    𝚺ᴬ₁-Predicate (fun w : M => At pc (fun i => Store.ofCode w (mapping i))) := by
  let vals (i : Nat) (v : Fin 2 → M) := value (fun j => Store.ofCode (v 1) (mapping j)) (v 0) i
  have hv (i : Nat) : 𝚺ᴬ₁.DefinableFunction (vals i) := by
    by_cases pad : i = 11
    · simpa only [vals,value,Turing.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,↓reduceIte] using (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => v 0))
    · letI := Store.read_definable (M := M) (mapping i)
      simpa only [vals,value,Turing.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,↓reduceIte] using
        (Bounding.HierarchySymbol.DefinableFunction₁.comp (F := fun w : M => Store.ofCode w (mapping i)) (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => v 1)))
  let c := frame pc 64 «variables»
  have rear := word_definable c.rear vals hv
  have front := word_definable c.front vals hv
  letI : 𝚺ᴬ₁-Function₃ (encode (M := M)) := encode_definable
  have number : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => (78 : M)) := .const _
  have coded : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => registerCode pc (fun j => Store.ofCode (v 1) (mapping j)) (v 0)) := Bounding.HierarchySymbol.DefinableFunction₃.comp (F := encode) number rear front
  have reaches : 𝚺ᴬ₁-Relation (Reaches (M := M) machine) := Reaches.definable _
  have predicate := reaches.comp (Bounding.HierarchySymbol.DefinableFunction.const 0) coded
  exact predicate.exs

end I3_276.VM.Model
