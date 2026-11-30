module
public import I0469.NativeDerivation
public import CKernel.Logic
public import I0451.Logic.ImplicationBasis

@[expose] public section
namespace PalomarI0469.NativeHilbert
open I0451.Logic (AxiomEncoding ImplicationBasis implicationBasis_of_single)
open ZF207.CKernel.Generic

variable {X : Type}

def template (codes : Codes X) : AxiomEncoding X :=
  ⟨codes.imp, codes.mem, codes.all, codes.eq, codes.ex, codes.and⟩

/-- The AX rule schemes, independent of how formulas are represented. -/
structure Rules (codes : Codes X) where
  Prov : X → Prop
  implies {a b : X} : Prov a → Prov (codes.imp a b) → Prov b
  generalize (label : X) {a : X} : Prov a → Prov (codes.all label a)
  head {a b c x f : X} (member : f ∈ (template codes).heads a b c x) : Prov f
  bundle {a b c : X} : c ≠ a → c ≠ b → Prov ((template codes).bundle a b c)

namespace Rules

variable {codes : Codes X} (rules : Rules codes)

theorem implicationBasis : ImplicationBasis (P := rules.Prov) codes.imp :=
  implicationBasis_of_single codes.imp rules.implies fun a x c d =>
    rules.head (a := c) (b := d) (c := a) (x := x) (by simp [AxiomEncoding.heads, template])

def hilbert : Logic X where
  toCodes := codes
  Prov := rules.Prov
  mp := rules.implies
  gen := rules.generalize
  k := (implicationBasis rules).weakening
  s := (implicationBasis rules).distribution
  peirce := (implicationBasis rules).peirce
  r2 a b c := rules.head (a := a) (b := b) (c := c) (x := codes.bot) (by simp [AxiomEncoding.heads, template])
  h1 a b := rules.head (a := a) (b := b) (c := codes.bot) (x := codes.bot)
    (by simp [AxiomEncoding.heads, template, Codes.head1])
  h2 a b c := rules.head (a := a) (b := b) (c := c) (x := codes.bot)
    (by simp [AxiomEncoding.heads, template, Codes.head2])

local notation "L" => rules.hilbert
local infixr:55 " ⟹ " => codes.imp

theorem eq_witness (x y : X) : (L).Prov ((L).ex x ((L).eq x y)) :=
  rules.head (a := x) (b := y) (c := codes.bot) (x := codes.bot) (by simp [AxiomEncoding.heads, template, hilbert])

theorem eq_join (c a b : X) : (L).Prov ((L).eq c a ⟹ ((L).eq c b ⟹ (L).eq a b)) :=
  rules.head (a := a) (b := b) (c := c) (x := codes.bot) (by simp [AxiomEncoding.heads, template, hilbert])

theorem vac_eq {a b c : X} (ha : c ≠ a) (hb : c ≠ b) : (L).Prov ((L).eq a b ⟹ (L).all c ((L).eq a b)) := by
  have fields : (L).Ctx [] ((template codes).bundle a b c) := .thm (rules.bundle ha hb)
  exact fields.andRight.andRight.andLeft.andRight.empty

theorem vac_mem {a b c : X} (ha : c ≠ a) (hb : c ≠ b) : (L).Prov ((L).mem a b ⟹ (L).all c ((L).mem a b)) := by
  have fields : (L).Ctx [] ((template codes).bundle a b c) := .thm (rules.bundle ha hb)
  exact fields.andRight.andRight.andLeft.andLeft.empty

theorem eq_refl (x y : X) (distinct : y ≠ x) : (L).Prov ((L).eq x x) := by
  have proof : (L).Prov ((L).eq y x ⟹ (L).eq x x) :=
    (L).mp (rules.eq_join y x x) ((implicationBasis rules).contraction _ _)
  exact (Logic.Ctx.existsElim y (rules.vac_eq distinct distinct) (.thm ((L).gen _ proof))
    (.thm (rules.eq_witness _ _))).empty

theorem eq_symm (fresh : ∀ a : X, ∃ b, b ≠ a) (a b : X) : (L).Prov ((L).eq a b ⟹ (L).eq b a) := by
  obtain ⟨c, distinct⟩ := fresh a
  exact (L).mp (rules.eq_refl a c distinct) ((L).mp (rules.eq_join a b a) ((L).exchange _ _ _))

theorem eq_trans (fresh : ∀ a : X, ∃ b, b ≠ a) (a b c : X) :
    (L).Prov ((L).eq a b ⟹ ((L).eq b c ⟹ (L).eq a c)) := by
  have symmetry : (L).Ctx [(L).eq a b] ((L).eq b a) := .mp .head (.thm (rules.eq_symm fresh a b))
  exact (.mp symmetry (.thm (rules.eq_join b a c)) : (L).Ctx [(L).eq a b] _).deduction.empty

def eqLogic (fresh : ∀ a : X, ∃ b, b ≠ a) (admissible : X → Prop) : EqLogic X where
  toLogic := rules.hilbert
  E := codes.eq
  ok := admissible
  witness x y _ _ _ := (L).mp (rules.eq_witness x y) ((L).existsMono x (rules.eq_symm fresh x y))
  eVac _ _ _ ca cb _ _ _ := rules.vac_eq ca cb
  memVac _ _ _ ca cb := rules.vac_mem ca cb
  eSymm a b _ _ := rules.eq_symm fresh a b
  eTrans a b c _ _ _ := rules.eq_trans fresh a b c

end Rules

def nativeCodes : Codes Nat := ⟨NativeFormula.imp, NativeFormula.mem, NativeFormula.equal, NativeFormula.all, 1⟩

def nativeRules : Rules nativeCodes where
  Prov := ProofWords.Derives
  implies := ProofWords.Derives.mp
  generalize label := ProofWords.Derives.gen label _
  head {a b c x f} := ProofWords.Derives.head a b c x f
  bundle {a b c} := ProofWords.Derives.bundle a b c

def nativeEqLogic : EqLogic Nat := nativeRules.eqLogic (fun a => ⟨a + 1, by omega⟩) (fun _ => True)

end PalomarI0469.NativeHilbert
