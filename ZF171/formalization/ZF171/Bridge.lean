module

public import ZF171.Zipper
public import ZF171.Verification.Model

/-!
# Equality of the two machine presentations

The linear table used with Mathlib tapes and the decision tree used by the
decoder certificates give the same result on each scanned state and bit.
The executable zipper relates the two presentations step by step. A halted
port configuration drops its final write and move when projected to `none`.
-/

@[expose] public section

namespace ZF171

def portAction (a : Turing.Machine.Binary.Terminal.Transition 171) : Option (Action (Fin 171)) :=
  a.next.map fun q =>
    ⟨a.write, a.dir, q⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem table_eq_port : ∀ (q : Fin 171) (b : Bool),
    table q b = portAction (Verification.candidate.trans q b) := by
  decide +kernel

def portZipper (z : Turing.Machine.Binary.Terminal.ZConfig 171) : Option Zipper :=
  z.state.map fun q => ⟨q, z.head, z.tape.left, z.tape.cur, z.tape.right⟩

theorem port_step (z : Turing.Machine.Binary.Terminal.ZConfig 171) :
    portZipper (Verification.candidate.zstep z) = (portZipper z).bind Zipper.step := by
  rcases z with ⟨state, pos, tape⟩
  cases state with
  | none => rfl
  | some q =>
    simp only [Turing.Machine.Binary.Terminal.TM.zstep, portZipper, Option.map_some, Option.bind_some,
      Zipper.step, Turing.Machine.Binary.Zipper.step, Transition.toBinary, table_eq_port]
    generalize Verification.candidate.trans q tape.cur = a
    rcases a with ⟨w, d, nq⟩
    cases nq <;> cases d <;> rfl

theorem port_run (n : Nat) :
    portZipper (Verification.candidate.zsteps n Turing.Machine.Binary.Terminal.ZConfig.init) =
      zrun blankZipper n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Turing.Machine.Binary.Terminal.TM.zsteps_succ', port_step, h, zrun, Turing.PartialRun.advance_succ]

theorem halts_iff_port : Halts ↔ Verification.candidate.Halts := by
  rw [Turing.Machine.Binary.Terminal.TM.halts_iff_zsteps]
  apply exists_congr
  intro k
  have bridge := (zrun_projects blankZipper k).symm
  change run k = _ at bridge
  rw [← port_run] at bridge
  rw [bridge]
  simp [portZipper, Turing.Machine.Binary.Terminal.ZConfig.IsHalted]

end ZF171
