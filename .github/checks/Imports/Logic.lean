module
import Turing.Arithmetic.SigmaTranslation
import Turing.Logic.Completeness
import Turing.Logic.TapeFormulas

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.NamedModels Turing.Calculus.RelationEquations
  Turing.Calculus.RelationEquations.Guarded.Signature Cryptids.Zf173.Core.RMDefs ZfThirdParty.Tree
