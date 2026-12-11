module
import Turing.Machine.Tape.PackedHeader

open Turing.Machine.Packed Turing.Machine.Tape.PackedHeader

-- A match at the entry has no progress requirement, even at zero fuel.
example (m : Machine f) (s : State) : fastSeek m (fun _ => true) 0 s = some s := rfl

example (m : Machine f) (s : State) : scan m (fun _ => true) 0 s = none := rfl
