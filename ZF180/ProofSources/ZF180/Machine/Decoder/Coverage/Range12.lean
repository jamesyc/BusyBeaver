module
public import ZF180.Machine.Decoder.Sites

open M180.Sites M180.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M180.Sites.checked12 : blockCheck 3072 256 = true :=
  check_block siteCheck 3072 256
