module
public import I0469.AXCheckMiddle
public import I0469.AXCheckTail

@[expose] public section
namespace PalomarI0469.AXCheckLast
open FormulaWords AXWords

theorem checked : Checks middle body2 :=
  checks_split (blocks := body2) (atIndex := tailSplit) AXCheckMiddle.checked AXCheckTail.checked

end PalomarI0469.AXCheckLast
