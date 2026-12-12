module
public import I3_276.Machine.DecodeEdge
public import Turing.Machine.Packed
public import Turing.Machine.Simulation
@[expose] public section

open I3_276.Shared

open Turing

namespace I3_276.VM
open Turing.Machine.Packed

theorem checkStop_sound {src} (h : checkStop src = true) (v : Nat → Nat) :
    Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) (src.decode v) := by
  cases e : replay 500 src with
  | none => simp [checkStop,e] at h
  | some out =>
    obtain ⟨n, hrun⟩ := replay_sound e v
    have hq : out.q = 276 := by simpa [checkStop,e] using h
    have state : (out.decode v).state = 276 := by
      simp [Turing.Machine.Tape.WordConfig.decode, facing, hq]; split <;> rfl
    exact ⟨n,_,hrun,by simp [step,state,show machine.workingStates = 276 from rfl]⟩

def verifySite (pc : String) : Instruction → Bool
  | .inc r dst => Header.regCheck .inc r pc.toList dst.toList
  | .decNZ r z nz => Header.regCheck .zero r pc.toList z.toList &&
      Header.regCheck .pos r pc.toList nz.toList
  | .jmp dst => Header.jumpCheck pc.toList dst.toList
  | .halt => checkStop (frame pc 64 variables)

/-- Instruction interface shared by the literal-tape and arithmetic-model interpretations. -/
def SiteSemantics (edge : WordConfig → WordConfig → Prop) (stop : WordConfig → Prop)
    (pc : String) : Instruction → Prop
  | .inc r dst =>
    edge (frame pc 64 variables) (frame dst 65 (Turing.Store.set variables r [.bit true,.rep r]))
  | .decNZ r z nz =>
    let empty := Turing.Store.set variables r []
    edge (frame pc 64 empty) (frame z 64 empty) ∧
    edge (frame pc 64 (Turing.Store.set variables r [.bit true,.rep r])) (frame nz 65 variables)
  | .jmp dst => edge (frame pc 64 variables) (frame dst 64 variables)
  | .halt => stop (frame pc 64 variables)

abbrev TracedSite := SiteSemantics Trace (fun c => checkStop c = true)
abbrev ExecutesSite := SiteSemantics Realizes (fun c => ∀ v, Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) (c.decode v))

abbrev FirstSite := SiteSemantics FirstTrace (fun c => checkStop c = true)

theorem verifySite_first {pc instr} (ok : verifySite pc instr = true) : FirstSite pc instr := by
  cases instr with
  | inc r dst =>
    simpa only [FirstSite,SiteSemantics,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.reg_sound (m := .inc) ok
  | decNZ r z nz =>
    obtain ⟨zero,pos⟩ := Bool.and_eq_true_iff.mp ok
    constructor
    · simpa only [FirstSite,SiteSemantics,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.reg_sound (m := .zero) zero
    · simpa only [FirstSite,SiteSemantics,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.reg_sound (m := .pos) pos
  | jmp dst =>
    simpa only [FirstSite,SiteSemantics,RegisterCore.input,RegisterCore.output,RegisterCore.growth,
      Nat.reduceAdd,frameNames_eq,String.ofList_toList] using Header.jump_sound ok variables
  | halt => exact ok

theorem verifySite_trace {pc instr} (ok : verifySite pc instr = true) : TracedSite pc instr := by
  have h := verifySite_first ok
  cases instr with
  | inc | jmp => exact h.trace
  | decNZ => exact ⟨h.1.trace,h.2.trace⟩
  | halt => exact h

theorem verifySite_sound {pc instr} (ok : verifySite pc instr = true) : ExecutesSite pc instr := by
  have h := verifySite_trace ok
  cases instr with
  | inc | jmp => exact h.realizes
  | decNZ => exact ⟨h.1.realizes,h.2.realizes⟩
  | halt => exact checkStop_sound h

theorem attainedEntry_instruction : ExecutesSite "0010010" (.inc 1 "001001010") :=
  verifySite_sound (by decide +kernel)

end I3_276.VM
