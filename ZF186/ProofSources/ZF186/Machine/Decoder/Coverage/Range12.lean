module
public import ZF186.Machine.Decoder.Sites

open M186.Sites M186.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M186.Sites.checked12 : blockCheck 3072 256 = true :=
  check_block siteCheck 3072 256
