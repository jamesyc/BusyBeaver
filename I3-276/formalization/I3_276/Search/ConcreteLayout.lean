module
public import I3_276.Search.SourceCode
public import I3_276.Search.Placement
import I3_276.Search.LayoutTactic
@[expose] public section

namespace I3_276.Search

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem concrete_layout (l : Label) : Layout sourceCode (program l) (labelPC l) sourceCode.size := by
  cases l
  · place_program entry
  · place_program context
  · place_program rows

end I3_276.Search
