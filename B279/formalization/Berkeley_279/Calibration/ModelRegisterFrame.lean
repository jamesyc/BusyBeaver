/- Adapted from I3-276 at Turing commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Calibration.ModelReplay
public import Berkeley_279.Machine.GraphHalting
public import Turing.Machine.Tape.StandardReplay
public import Turing.Search.Arithmetic.PackedFrame

open Turing.ArithmeticMachine (replay_of_run)
@[expose] public section

open Berkeley_279.Machine

open Turing

namespace Berkeley_279.Native.Model
open Turing.Machine.Packed Turing.ArithmeticMachine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev value (rs : Nat → M) (extra : M) (i : Nat) : M := layout.values rs extra i

abbrev setReg (rs : Nat → M) (r : Nat) (n : M) : Nat → M := Turing.Store.set rs r n

noncomputable def registerCode (pc : String) (rs : Nat → M) (extra : M) : M :=
  code (frame pc 55 «variables») (value rs extra)

/-- Arbitrarily many internal machine steps from blank to a register state.
The spare width may also be nonstandard. -/
def At (pc : String) (rs : Nat → M) : Prop := ∃ slack : M, Reaches mirrorMachine 0 (registerCode pc rs slack)

theorem inc (pc dst : String) (r : Nat) (hr : r < 9) (len : dst.length ≤ 55)
    (checked : verifySite pc (.inc r dst) = true) (rs : Nat → M) (atPC : At pc rs) :
    At dst (setReg rs r (rs r + 1)) := by
  obtain ⟨e, reached⟩ := atPC
  have edge := verifySite_model checked (value rs e)
  rw [layout.increment (M := M) (controlBits dst) 55 (by simpa using len) r hr rs e] at edge
  exact ⟨e+1,reached.trans edge⟩

theorem jump {pc dst : String} (checked : verifySite pc (.jmp dst) = true)
    (rs : Nat → M) (atPC : At pc rs) : At dst rs := by
  obtain ⟨e,reached⟩ := atPC
  exact ⟨e, reached.trans (verifySite_model checked (value rs e))⟩

theorem dec_zero (pc nz dst : String) (r : Nat) (hr : r < 9)
    (checked : verifySite pc (.decNZ r dst nz) = true) (rs : Nat → M) (zero : rs r = 0)
    (atPC : At pc rs) : At dst rs := by
  obtain ⟨e,reached⟩ := atPC
  have edge := (verifySite_model checked).1 (value rs e)
  rw [layout.empty (controlBits pc) 55 r hr rs e zero, layout.empty (controlBits dst) 55 r hr rs e zero] at edge
  exact ⟨e,reached.trans edge⟩

theorem dec_pos (pc dst z : String) (r : Nat) (hr : r < 9) (len : dst.length ≤ 55)
    (checked : verifySite pc (.decNZ r z dst) = true) (rs : Nat → M) (nonzero : rs r ≠ 0)
    (atPC : At pc rs) : At dst (setReg rs r (rs r - 1)) := by
  obtain ⟨e,reached⟩ := atPC
  let next := setReg rs r (rs r-1)
  have edge := (verifySite_model checked).2 (value next e)
  have added : rs r - 1 + 1 = rs r :=
    tsub_add_cancel_of_le (pos_iff_one_le.mp (pos_of_ne_zero nonzero))
  rw [layout.decrement_source (controlBits pc) 55 r hr rs e (rs r-1) added, layout.grow (controlBits dst) 55 (by simpa using len) next e] at edge
  exact ⟨e+1,reached.trans edge⟩

theorem stop {pc : String} (checked : verifySite pc .halt = true) (rs : Nat → M) (atPC : At pc rs) :
    (haltsDef mirrorMachine).val.Evalb (![] : Fin 0 → M) := by
  obtain ⟨e,reached⟩ := atPC
  obtain ⟨out,q,edge⟩ := verifySite_model checked (value rs e)
  obtain ⟨time,runTo⟩ := reached.trans edge
  apply (haltsDef_eval mirrorMachine).mpr
  refine ⟨time,?_⟩
  change ¬π₁ (clock mirrorMachine time 0) < (282 : M)
  rw [runTo]
  cases dir : out.right <;> simp [code,pose,q,dir,fromLeft,encode]

set_option maxRecDepth 16384 in
theorem startup : At (Decoder.addr 21) (fun r => if r = 6 then (2 : M) else 0) := by
  let v : Nat → Nat := fun i => if i = 9 then 126 else if i = 6 then 2 else 0
  have standard : (frame (Decoder.addr 21) 55 «variables»).decode v = Decoder.startFrame := rfl
  have castValues : value (fun r => if r = 6 then (2 : M) else 0) 126 = fun i => (v i : M) := by
    funext i
    by_cases pad : i = 9 <;> by_cases reg : i = 6 <;> simp [v,value,Turing.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,reg]
  refine ⟨126,((72604 : Nat) : M),?_⟩
  unfold registerCode
  rw [castValues,layout.frame_cast,standard]
  simpa only [encodeLiteral_blank,Nat.cast_zero] using
    (replay_of_run (M := M) mirrorMachine Decoder.blank_to_start)

end Berkeley_279.Native.Model
