module
public import ZF186.Machine.Startup.Checkpoints

namespace M186.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk4 : packedRun 8000 checkpoint3 = some checkpoint4 := by
  decide +kernel

end M186.Startup
