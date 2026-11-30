module
public import ZF186.Machine.Startup.Chunk1
public import ZF186.Machine.Startup.Chunk2
public import ZF186.Machine.Startup.Chunk3
public import ZF186.Machine.Startup.Chunk4
public import ZF186.Machine.Startup.Chunk5
public import ZF186.Machine.Startup.Chunk6
public import ZF186.Machine.Startup.Chunk7
public import ZF186.Machine.Startup.Chunk8
public import ZF186.Machine.Startup.Chunk9
public import ZF186.Machine.Startup.Chunk10
public import ZF186.Machine.Startup.Chunk11

@[expose] public section

namespace M186.Startup
open BinaryTape

private theorem join {m n : Nat} {a b c : Packed}
    (first : packedRun m a = some b) (second : packedRun n b = some c)
    (total : Nat) (count : m + n = total) : packedRun total a = some c := by
  rw [← count, packedRun_add, first]
  exact second

/-- Exact 86,524-step run from blank to the prescribed decoder checkpoint. -/
theorem startup_exact : run literal 86524 (zc 0 [] []) = some (unpack checkpoint11) := by
  have first := join (join chunk1 chunk2 16000 rfl) (join chunk3 chunk4 16000 rfl) 32000 rfl
  have middle := join (join chunk5 chunk6 16000 rfl) (join chunk7 chunk8 16000 rfl) 32000 rfl
  have last := join (join chunk9 chunk10 16000 rfl) chunk11 22524 rfl
  have replay := join (join first middle 64000 rfl) last 86524 rfl
  exact checkedBlankRun replay

end M186.Startup
