module
public import I0469.AXOutput
public import I0469.ExtraOutput

@[expose] public section
namespace PalomarI0469.ProofWords
open NativeFormula (imp all)
open AXOutput (encoding)

/-- The proof rules implemented by the transposed native formula algebra. -/
inductive Derives : Nat → Prop where
  | truth : Derives 0
  | choice : Derives ExtraOutput.choiceCode
  | rank : Derives ExtraOutput.rankCode
  | head (a b c x f : Nat) (member : f ∈ encoding.heads a b c x) : Derives f
  | bundle (a b c : Nat) (freshA : c ≠ a) (freshB : c ≠ b) : Derives (encoding.bundle a b c)
  | gen (label f : Nat) : Derives f → Derives (all label f)
  | mp {a b : Nat} : Derives a → Derives (imp a b) → Derives b

end PalomarI0469.ProofWords
