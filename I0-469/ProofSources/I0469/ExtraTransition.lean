module
public import I0469.ExtraOutput
public import I0469.NativeExtra

@[expose] public section
namespace PalomarI0469.ExtraOutput
open NativeControl NativeDispatch

/-- The first emitted word is saved above the input stack. The second
word becomes the top formula. Both values are independent of the input. -/
theorem run {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (mode : r 3 = 0) (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve Handler.extra.site r (Seed.site .fresh)
      (store (store (write (write r 4 0) 5 0) choiceCode) rankCode) := by
  rw [← output r mode]
  exact NativeExtra.run nonempty r first second

end PalomarI0469.ExtraOutput
