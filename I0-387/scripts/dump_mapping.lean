module
import I0_387.Comparison.Rows
meta import I0_387.Comparison.Rows

open I0_387.Comparison
open I0_387.SourceControl

public def main : IO Unit := do
  for i in [:sourceCount] do
    let (source, physical) := pairAt i
    let some op := sourceStep source
      | throw <| IO.userError s!"missing source operation at {i}"
    let line := s!"{i}\t{source}\t{physical}"
    match op with
    | .halt => IO.println s!"{line}\th-1"
    | .inc r p => IO.println s!"{line}\t+{r}\t{p}\t{child i 0}"
    | .dec r z p =>
      -- The independent literal decoder emits the positive branch first.
      IO.println s!"{line}\t-{r}\t{p}\t{child i 1}\t{z}\t{child i 0}"
