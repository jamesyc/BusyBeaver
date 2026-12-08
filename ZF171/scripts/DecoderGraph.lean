module

import ZF171.VM.TreeData
meta import ZF171.VM.TreeData

/-! Print the physical instruction and successors at every program counter.
    The independent Python decoder uses the SHA-256 of this UTF-8 output. -/

open ZF171.VM.TreeData

public def main : IO Unit := do
  for pc in List.finRange registerProgramSize do
    match nativeInlineRegisterProgram pc with
    | .halt => IO.println "H"
    | .jmp t => IO.println s!"J {t.val}"
    | .inc r t => IO.println s!"I {r.val} {t.val}"
    | .decNZ r z nz => IO.println s!"D {r.val} {nz.val} {z.val}"
