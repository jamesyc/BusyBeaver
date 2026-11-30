module
public import ZF186.Machine.Startup.Checkpoints

namespace M186.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk1 : packedRun 8000 (0, 0, 0) = some checkpoint1 := by
  decide +kernel

end M186.Startup
