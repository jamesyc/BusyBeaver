module
import Turing.Encoding.Words

set_option warningAsError true in
assert_not_imported Turing.Encoding.Pairing.Cantor Turing.Encoding.Words.Cantor
  Turing.Rewriting Turing.Search.Scheduler Turing.Calculus.RelationEquations
