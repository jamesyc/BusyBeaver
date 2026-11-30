module
public import ZF192Support.Machine.BinaryTape
public import ZF186.Palomar.HistoryDefinition
@[expose] public section
/-! The literal ZF186 table (`data/zf186.tm`): row `q` lists the actions on reading 0 and 1,
each `(write, moveRight, next)`. State 0 starts; 186 is the separate halt label. -/
namespace PalomarZF186

/-- The standalone transition table, read as a two-sided binary machine. -/
def machine : BinaryTape.TMN := fun q read =>
  let rows := PalomarZF186History.literalRows.getD q (none, none)
  if read then rows.2 else rows.1

end PalomarZF186

namespace M186
open BinaryTape
set_option maxRecDepth 100000

abbrev Row := Option (Bool × Bool × Nat)

def literalRows : List (Row × Row) := PalomarZF186History.literalRows

def literal : TMN := PalomarZF186.machine

end M186
