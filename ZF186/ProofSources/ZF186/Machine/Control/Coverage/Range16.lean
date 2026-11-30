module
public import ZF186.Machine.Control.Checks
public import ZF186.Machine.FiniteChecks

open M186.Control M186.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M186.Control.aligned16 : block check 4096 256 = true :=
  check_block check 4096 256
