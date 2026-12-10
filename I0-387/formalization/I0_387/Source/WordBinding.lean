module
public import I0_387.Source.ExtraWord
public import I0_387.SourceData

@[expose] public section

/-! The random-access macro words consumed by the control interpreter
are exactly the two character lists consumed by the formula decoder. -/
namespace I0_387.Source

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem compiled_word392 : (List.range 517).map SourceData.oldChar = word392 := by rfl
theorem compiled_word387 : (List.range 511).map SourceData.newChar = word387 := by rfl

end I0_387.Source
