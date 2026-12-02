module
public import ZF180.Machine.Startup.Checkpoints

namespace M180.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk2 : packedRun 8000 checkpoint1 = some checkpoint2 := by
  decide +kernel

end M180.Startup
