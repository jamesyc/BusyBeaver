module
public import ZF171.Verification.Model
public import Turing.Verification.VerifyInterval

@[expose] public section

namespace ZF171.Verification

open ZF171.VM.TreeData
open Turing.RegisterMachine.UnaryDecoder

open Turing.Machine.Binary.Terminal Turing.RegisterMachine

/-- The physical decoder check at an index in the recovered program. -/
def siteCheck (i : Nat) : Bool :=
  if h : i < registerProgramSize then
    (hardware.decoderChecks candidate 169 path).checkLiveSite
      nativeInlineRegisterProgram liveRegisterSite ⟨i, h⟩
  else true

end ZF171.Verification
