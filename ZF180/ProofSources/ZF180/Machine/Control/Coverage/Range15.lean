module
public import ZF180.Machine.Control.Checks
public import ZF180.Machine.FiniteChecks

open M180.Control M180.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M180.Control.aligned15 : block check 3840 256 = true :=
  check_block check 3840 256
