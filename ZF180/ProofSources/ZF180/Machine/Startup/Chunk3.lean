module
public import ZF180.Machine.Startup.Checkpoints

namespace M180.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk3 : packedRun 8000 checkpoint2 = some checkpoint3 := by
  decide +kernel

end M180.Startup
