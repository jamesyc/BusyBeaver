module
public import ZF180.Machine.Startup.Checkpoints

namespace M180.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk7 : packedRun 8000 checkpoint6 = some checkpoint7 := by
  decide +kernel

end M180.Startup
