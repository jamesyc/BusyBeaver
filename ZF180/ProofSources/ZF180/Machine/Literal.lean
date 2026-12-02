module
public import ZF192Support.Machine.BinaryTape
public import ZF180.Palomar.HistoryDefinition
@[expose] public section
/-! The literal ZF180 table (`data/zf180.tm`): row `q` lists the actions on reading 0 and 1,
each `(write, moveRight, next)`. State 0 starts; 180 is the separate halt label. -/
namespace PalomarZF180

/-- The standalone transition table, read as a two-sided binary machine. -/
def machine : BinaryTape.TMN := fun q read =>
  let rows := PalomarZF180History.literalRows.getD q (none, none)
  if read then rows.2 else rows.1

end PalomarZF180

namespace M180
open BinaryTape
set_option maxRecDepth 100000

abbrev Row := Option (Bool × Bool × Nat)

def literalRows : List (Row × Row) := PalomarZF180History.literalRows

def literal : TMN := PalomarZF180.machine

end M180
