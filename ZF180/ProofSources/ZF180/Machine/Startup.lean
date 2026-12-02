module
public import ZF180.Machine.Startup.Chunk1
public import ZF180.Machine.Startup.Chunk2
public import ZF180.Machine.Startup.Chunk3
public import ZF180.Machine.Startup.Chunk4
public import ZF180.Machine.Startup.Chunk5
public import ZF180.Machine.Startup.Chunk6
public import ZF180.Machine.Startup.Chunk7
public import ZF180.Machine.Startup.Chunk8

@[expose] public section

namespace M180.Startup
open BinaryTape

private theorem join {m n : Nat} {a b c : Packed}
    (first : packedRun m a = some b) (second : packedRun n b = some c)
    (total : Nat) (count : m + n = total) : packedRun total a = some c := by
  rw [← count, packedRun_add, first]
  exact second

/-- Exact 62,736-step run from blank to the prescribed decoder checkpoint. -/
theorem startup_exact : run literal 62736 (zc 0 [] []) = some (unpack checkpoint8) := by
  have first := join (join chunk1 chunk2 16000 rfl) (join chunk3 chunk4 16000 rfl) 32000 rfl
  have middle := join (join chunk5 chunk6 16000 rfl) chunk7 24000 rfl
  have replay := join (join first middle 56000 rfl) chunk8 62736 rfl
  exact checkedBlankRun replay

end M180.Startup
