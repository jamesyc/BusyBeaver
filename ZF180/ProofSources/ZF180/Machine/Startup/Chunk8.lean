module
public import ZF180.Machine.Startup.Checkpoints

namespace M180.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk8 : packedRun 6736 checkpoint7 = some checkpoint8 := by
  decide +kernel

end M180.Startup
