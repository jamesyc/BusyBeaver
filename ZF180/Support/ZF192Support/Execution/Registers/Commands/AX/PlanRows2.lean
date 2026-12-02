module
public import ZF192Support.Execution.Registers.Commands.AX.Scan

@[expose] public section
namespace ZF192Support.NativeAXSymbolic

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def assembly08 : CheckedAssembly 2584 2932 :=
  CheckedAssembly.decode 24 2584 2932 (by decide +kernel)

def assembly09 : CheckedAssembly 2932 3248 :=
  CheckedAssembly.decode 24 2932 3248 (by decide +kernel)

def assembly10 : CheckedAssembly 3248 3578 :=
  CheckedAssembly.decode 24 3248 3578 (by decide +kernel)

def assembly11 : CheckedAssembly 3578 3870 :=
  CheckedAssembly.decode 24 3578 3870 (by decide +kernel)

end ZF192Support.NativeAXSymbolic
