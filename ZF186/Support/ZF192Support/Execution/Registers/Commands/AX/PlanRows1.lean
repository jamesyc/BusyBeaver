module
public import ZF192Support.Execution.Registers.Commands.AX.Scan

@[expose] public section
namespace ZF192Support.NativeAXSymbolic

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def assembly04 : CheckedAssembly 1354 1696 :=
  CheckedAssembly.decode 24 1354 1696 (by decide +kernel)

def assembly05 : CheckedAssembly 1696 1988 :=
  CheckedAssembly.decode 24 1696 1988 (by decide +kernel)

def assembly06 : CheckedAssembly 1988 2310 :=
  CheckedAssembly.decode 24 1988 2310 (by decide +kernel)

def assembly07 : CheckedAssembly 2310 2584 :=
  CheckedAssembly.decode 24 2310 2584 (by decide +kernel)

end ZF192Support.NativeAXSymbolic
