module

/-! Axiom predicates and theory extension, independent of syntax or proof backend. -/
@[expose] public section
namespace Turing.Logic

abbrev AxiomSet (Sentence : Sort u) := Sentence → Prop

namespace AxiomSet
variable {S : Sort u} {T : Sort v}

/-- Combine any two axiom packages: individual sentences, schemas, or theories. -/
def extend (base extra : AxiomSet S) : AxiomSet S := fun p => base p ∨ extra p

def adjoin (base : AxiomSet S) (sentence : S) : AxiomSet S :=
  extend base (· = sentence)

/-- Translate every axiom through a selected syntax map. -/
def map (translate : S → T) (axioms : AxiomSet S) : AxiomSet T :=
  fun q => ∃ p, axioms p ∧ translate p = q

theorem map_extend (translate : S → T) (base extra : AxiomSet S) :
    map translate (extend base extra) = extend (map translate base) (map translate extra) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p, hp | hp, eq⟩
    · exact .inl ⟨p, hp, eq⟩
    · exact .inr ⟨p, hp, eq⟩
  · rintro (⟨p, hp, eq⟩ | ⟨p, hp, eq⟩)
    · exact ⟨p, .inl hp, eq⟩
    · exact ⟨p, .inr hp, eq⟩

theorem map_adjoin (translate : S → T) (base : AxiomSet S) (sentence : S) :
    map translate (adjoin base sentence) = adjoin (map translate base) (translate sentence) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p, hp | rfl, eq⟩
    · exact .inl ⟨p, hp, eq⟩
    · exact .inr eq.symm
  · rintro (⟨p, hp, eq⟩ | rfl)
    · exact ⟨p, .inl hp, eq⟩
    · exact ⟨sentence, .inr rfl, rfl⟩

end AxiomSet
end Turing.Logic
