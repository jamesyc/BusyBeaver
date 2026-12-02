module
public import ZF180.Machine.Control.Checks
public import ZF180.Machine.FiniteChecks

open M180.Control M180.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M180.Control.aligned10 : block check 2560 256 = true :=
  check_block check 2560 256
