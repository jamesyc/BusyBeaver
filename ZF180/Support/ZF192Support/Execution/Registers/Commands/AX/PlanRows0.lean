module
public import ZF192Support.Execution.Registers.Commands.AX.Scan

@[expose] public section
namespace ZF192Support.NativeAXSymbolic

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def assembly00 : CheckedAssembly 50 396 :=
  CheckedAssembly.decode 24 50 396 (by decide +kernel)

def assembly01 : CheckedAssembly 396 752 :=
  CheckedAssembly.decode 24 396 752 (by decide +kernel)

def assembly02 : CheckedAssembly 752 1056 :=
  CheckedAssembly.decode 24 752 1056 (by decide +kernel)

def assembly03 : CheckedAssembly 1056 1354 :=
  CheckedAssembly.decode 24 1056 1354 (by decide +kernel)

end ZF192Support.NativeAXSymbolic
