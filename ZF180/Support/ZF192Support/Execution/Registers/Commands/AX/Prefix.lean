module
public import ZF192Support.Execution.Registers.Commands.AX.PlanCheck
public import ZF192Support.Execution.Registers.Commands.AX.PrefixData
public import ZF192Support.Execution.Registers.Commands.AX.Result
public import ZF192Support.Execution.Registers.Commands.Boundary
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF192Support.NativeAXSymbolic
open RegisterMachine.Source.CommandLayout
open ZF192Support.Internal (imp mem eqc all)
open ZFR.ArithmeticRepresentation ZF192Support.ModelCommands ZF192Support.NativeSource ZF192Support.NativeCommands
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem axAssemblyRealized : RealizesPlan (M := M) axEntry axOperations axGateEntry := by
  simp only [axOperations, List.append_assoc]
  exact assembly00.realizes.append <|
    assembly01.realizes.append <|
    assembly02.realizes.append <|
    assembly03.realizes.append <|
    assembly04.realizes.append <|
    assembly05.realizes.append <|
    assembly06.realizes.append <|
    assembly07.realizes.append <|
    assembly08.realizes.append <|
    assembly09.realizes.append <|
    assembly10.realizes.append <|
    assembly11.realizes.append <|
    finalAssembly.realizes

private lemma initial_spec (t a d h y x tail bottom:M) :
 materialize (valuation t a d h y x) tail bottom initial =
 ⟨t,a,d,h,modelCantor y (modelCantor x tail),bottom⟩ := by rfl
/-- The fixed AX prefix implements the symbolic operations over model-sized values. -/
theorem prepareAxiom (n tail t w d h a x y:M) :
 nativeReaches (bodyEntry (.ax a x y) n tail ⟨t,w,d,h⟩)
 (NativeAX.config axGateEntry n ⟨axGate a (d+x) (h+y),a,d+x,h+y,tail,
 (heads a (d+x) (h+y) d h ++ [t]).foldr modelCantor w⟩) := by
 have hh:=axAssemblyRealized (M:=M) initial actualResult axAssemblyResult n (valuation t a d h y x) tail w
 rw [initial_spec,actual_spec] at hh
 exact hh
end ZF192Support.NativeAXSymbolic
