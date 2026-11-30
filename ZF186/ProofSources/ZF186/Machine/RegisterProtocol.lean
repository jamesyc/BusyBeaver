module
public import ZF186.Machine.Literal
@[expose] public section

namespace M186

def copy0 : Nat := 1
def copy1 : Nat := 2
def delBegin : Nat := 3
def delTest : Nat := 4
def retS : Nat := 6
def retZ : Nat := 5
def gateArith : Nat := 7
def readSuccess : Nat := 28
def readZero : Nat := 29
def root : Nat := 105
def halt : Nat := 186

def incrementSelectors : List Nat := copy0 :: List.range' 8 10
def decrementSelectors : List Nat := delBegin :: List.range' 18 10

def ChainRows (chain:List Nat) : Prop :=
 (∀k:Fin 10,M186.literal (chain.getD (k.val+1) 0) false=some (false,false,chain.getD k.val 0)) ∧
 (∀k:Fin 10,M186.literal (chain.getD (k.val+1) 0) true=some (true,false,chain.getD (k.val+1) 0))
theorem incrementSelectors_rows : ChainRows incrementSelectors := by unfold ChainRows; decide +kernel
theorem decrementSelectors_rows : ChainRows decrementSelectors := by unfold ChainRows; decide +kernel
theorem incrementSelectors_zero : incrementSelectors.getD 0 0=copy0 := rfl
theorem decrementSelectors_zero : decrementSelectors.getD 0 0=delBegin := rfl

theorem row_copy0_0 : literal copy0 false = some (true, false, copy1) := by decide +kernel
theorem row_copy0_1 : literal copy0 true = some (true, false, copy0) := by decide +kernel
theorem row_copy1_0 : literal copy1 false = some (true, true, delTest) := by decide +kernel
theorem row_copy1_1 : literal copy1 true = some (false, false, copy0) := by decide +kernel
theorem row_delBegin_0 : literal delBegin false = some (false, true, readZero) := by decide +kernel
theorem row_delBegin_1 : literal delBegin true = some (true, false, delTest) := by decide +kernel
theorem row_delTest_0 : literal delTest false = some (false, true, retZ) := by decide +kernel
theorem row_delTest_1 : literal delTest true = some (false, true, retS) := by decide +kernel
theorem row_gateArith_0 : literal gateArith false = some (true, true, readSuccess) := by decide +kernel
theorem row_gateArith_1 : literal gateArith true = some (true, false, copy1) := by decide +kernel
theorem row_retS_0 : literal retS false = some (false, true, gateArith) := by decide +kernel
theorem row_retS_1 : literal retS true = some (true, false, retS) := by decide +kernel
theorem row_retZ_0 : literal retZ false = some (false, true, delBegin) := by decide +kernel
theorem row_retZ_1 : literal retZ true = some (true, true, retZ) := by decide +kernel
theorem row_readSuccess_1 : literal readSuccess true = some (true, true, readSuccess) := by decide +kernel
theorem row_readZero_1 : literal readZero true = some (true, true, readZero) := by decide +kernel

end M186
