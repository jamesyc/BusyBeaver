module
public import Turing.SetTheory.Coding.CodedElementarity
public import Turing.SetTheory.Coding.RankCollection
public import Turing.SetTheory.Coding.RelativeConstructible

@[expose] public section
namespace Turing.SetTheory.Coding

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.SetAssignments Turing.SetTheory.Coding.ZFModel

/-- An even ordinal has an even finite tail after zero or a limit. -/
def evenOrdinalDef : SetTheorySemisentence 1 :=
  f“lambda. !IsOrdinal.dfn lambda ∧ ∃ w n chain zero base,
    !isω w ∧ n ∈ w ∧ !isEmpty zero ∧ :Seq chain ∧
    !lh.dfn (!succ.dfn n) chain ∧ !znth.dfn base chain zero ∧
    !znth.dfn lambda chain n ∧ !IsOrdinal.dfn base ∧
    (∀ a ∈ base, ∃ b ∈ base, a ∈ b) ∧
    ∀ i ∈ n, ∃ a b,
      !znth.dfn a chain i ∧ !znth.dfn b chain (!succ.dfn i) ∧ !succ.dfn b (!succ.dfn a)”

/-- A proper ultrafilter on the subsets of X that belong to L(X). -/
def constructibleUltrafilterDef : SetTheorySemisentence 2 :=
  “X U. X ∈ U ∧ (∀ A ∈ U, A ⊆ X ∧ !relativeConstructibleDef X A ∧ ¬!isEmpty A) ∧
    (∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, C ⊆ A ∧ C ⊆ B) ∧
    (∀ A ∈ U, ∀ B, A ⊆ B → B ⊆ X → !relativeConstructibleDef X B → B ∈ U) ∧
    ∀ A, A ⊆ X → !relativeConstructibleDef X A →
      (A ∈ U ∨ ∃ B ∈ U, ∀ t ∈ X, t ∈ B ↔ t ∉ A)”

def ultrapowerEqDef : SetTheorySemisentence 3 :=
  “U f g. ∃ A ∈ U, ∀ t ∈ A, ∃ y, !atDef f t y ∧ !atDef g t y”

def ultrapowerMemDef : SetTheorySemisentence 3 :=
  “U f g. ∃ A ∈ U, ∀ t ∈ A, ∃ x y, !atDef f t x ∧ !atDef g t y ∧ x ∈ y”

end Turing.SetTheory.Coding
