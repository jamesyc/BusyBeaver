module

public import Turing.Search.Compiler.Program
public import Turing.RegisterMachine.Basic

@[expose] public section

namespace Turing.Compiler.Lexical

/-- A program boundary that exposes only its optional native instruction rows. -/
abbrev Rows := Nat → Option (Turing.RegisterMachine.Instruction Nat Nat)

abbrev Cont := Flow → Nat

def left (k : Cont) (rightPC : Nat) : Cont := fun f =>
  (f.fromLeft.map k).getD rightPC

def right (k : Cont) (entry : Nat) : Cont := fun f =>
  (f.fromRight.map k).getD entry

/-- A lexical break or continue occupies no flat instruction. A pair of
nested blocks shares the same entry and may have a backward edge. -/
inductive Placed (rows : Rows) : Program → Nat → Cont → Prop
  | inc : rows i = some (.inc r.val (k .normal)) → Placed rows (.op (.inc r)) i k
  | dec : rows i = some (.decNZ r.val (k (.escape 0)) (k .normal)) → Placed rows (.op (.decNZ r)) i k
  | escape : i = k ((Op.break_ n : Op Register).effect (fun _ => (0 : Nat))).1 → Placed rows (.op (.break_ n)) i k
  | repeatAt : i = k (.repeatAt n) → Placed rows (.op (.continue_ n)) i k
  | halt : rows i = some .halt → Placed rows (.op .halt) i k
  | seq : Placed rows p i (left k j) → Placed rows q j (right k i) → Placed rows (.seq p q) i k

end Turing.Compiler.Lexical
