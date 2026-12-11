module

public import Turing.Logic.Membership.TheorySemantics
public import Turing.Theory.ZF.Basic
public import Turing.Theory.ZF.MembershipSyntax
public import Turing.SetTheory.BinaryHistory

open Turing.SetTheory.Axioms

open Turing.Logic.Membership

/-! In every membership model of the specified ZF schemas, a relation defined
by a finite formula with finitely many parameters can be collected into a
function graph. This assertion also applies to internally finite domains
having nonstandardly many members. -/

@[expose] public section

namespace Turing.Theory.ZF.ModelGraphs

open Turing.Theory.ZF
open Turing.SetTheory.Arithmetic

variable {V : Type u} {E : V → V → Prop}

def Definable₂ (E : V → V → Prop) (P : V → V → Prop) : Prop :=
  ∃ (n : Nat) (body : Scoped (n+2)) (s : Nat → V), ∀ x y,
    eval E body.body (pushValue (pushValue s y) x) ↔ P x y

private theorem drop_prefix {p : Formula} {n : Nat}
    (h : ∀ s : Nat → V, eval E (allPrefix n p) s) (s : Nat → V) : eval E p s := by
  induction n with
  | zero => exact h s
  | succ n ih =>
    apply ih
    intro v
    have he : pushValue (v ∘ Nat.succ) (v 0) = v := by funext i; cases i <;> rfl
    exact he ▸ h (v ∘ Nat.succ) (v 0)

theorem image_of_definable (M : Model E) {P : V → V → Prop} (hP : Definable₂ E P)
    (unique : ∀ x y z, P x y → P x z → y = z) (d : V) :
    ∃ g, ∀ y, E y g ↔ ∃ x, E x d ∧ P x y := by
  obtain ⟨n, ⟨p, bound⟩, s, meaning⟩ := hP
  have hrep := drop_prefix (p := replacementFormula (rename repAIndex p)
    (rename repBIndex p) (rename repCIndex p))
    (M _ (Or.inr (Or.inr ⟨n,p,bound,rfl⟩))) s
  have renA (x y z : V) : eval E (rename repAIndex p)
      (pushValue (pushValue (pushValue s x) y) z) ↔ P x y := by
    rw [Turing.Logic.Membership.eval_rename, ← meaning x y]
    apply Iff.of_eq; apply congrArg (eval E p)
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  have renB (x y z : V) : eval E (rename repBIndex p)
      (pushValue (pushValue (pushValue s x) y) z) ↔ P x z := by
    rw [Turing.Logic.Membership.eval_rename, ← meaning x z]
    apply Iff.of_eq; apply congrArg (eval E p)
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  obtain ⟨g, hg⟩ := hrep (fun x y z ha hb =>
    unique x y z ((renA x y z).mp ha) ((renB x y z).mp hb)) d
  have renC (x y : V) : eval E (rename repCIndex p)
      (pushValue (pushValue (pushValue (pushValue s d) g) y) x) ↔ P x y := by
    rw [Turing.Logic.Membership.eval_rename, ← meaning x y]
    apply Iff.of_eq; apply congrArg (eval E p)
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  refine ⟨g, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨x, hx, hxy⟩ := (hg y).1 hy
    exact ⟨x, hx, (renC x y).mp hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact (hg y).2 ⟨x, hx, (renC x y).mpr hxy⟩

private theorem ren_bound {p : Formula} {n m : Nat} {σ : Nat → Nat}
    (hp : Bound p n) (hσ : ∀ i < n, σ i < m) : Bound (rename σ p) m := by
  induction p generalizing n m σ with
  | bot => trivial
  | mem i j | eq i j => exact ⟨hσ _ hp.1, hσ _ hp.2⟩
  | and a b ia ib | or a b ia ib | imp a b ia ib => exact ⟨ia hp.1 hσ, ib hp.2 hσ⟩
  | all a ih | ex a ih =>
    apply ih hp
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (hσ _ (Nat.lt_of_succ_lt_succ hi))

private def pairRelIndex : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => i+3

private theorem paired_definable {P : V → V → Prop} (hP : Definable₂ E P) :
    Definable₂ E (fun x p => ∃ y, P x y ∧ OrderedPair E x y p) := by
  obtain ⟨n, p, env, mean⟩ := hP
  let rel : Scoped (n+3) := ⟨rename pairRelIndex p.body, ren_bound p.bound_ok (by
    intro i hi
    rcases i with _ | ⟨_ | i⟩
    · simp [pairRelIndex]
    · simp [pairRelIndex]
    · change i+3 < n+3
      omega)⟩
  let body : Scoped (n+2) := Scoped.ex (Scoped.conj rel
    (ordPairF (1 : Fin (n+3)) 0 2))
  refine ⟨n, body, env, ?_⟩
  intro x t
  change (∃ y, eval E rel.body (pushValue (pushValue (pushValue env t) x) y) ∧
    Scoped.Holds E (pushValue (pushValue (pushValue env t) x) y)
      (ordPairF (1 : Fin (n+3)) 0 2)) ↔ _
  apply exists_congr
  intro y
  constructor
  · rintro ⟨hr, hpair⟩
    refine ⟨(mean x y).mp ?_, ?_⟩
    · have he := (Turing.Logic.Membership.eval_rename E p.body pairRelIndex _).mp hr
      have henv : pushValue (pushValue (pushValue env t) x) y ∘ pairRelIndex =
          pushValue (pushValue env y) x := by funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
      rwa [henv] at he
    · exact (holds_ordPairF _ _ _).mp hpair
  · rintro ⟨hr, hpair⟩
    refine ⟨?_, (holds_ordPairF _ _ _).mpr hpair⟩
    apply (Turing.Logic.Membership.eval_rename E p.body pairRelIndex _).mpr
    have henv : pushValue (pushValue (pushValue env t) x) y ∘ pairRelIndex =
        pushValue (pushValue env y) x := by funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
    rw [henv]
    exact (mean x y).mpr hr

private theorem pair_exists (M : Model E) (a b : V) : ∃ p, Pair E a b p := by
  have h := M fixedPair (Or.inl (by simp [FixedAxiom])) (fun _ => a) a b
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun x => ⟨(hp x).1,(hp x).2⟩⟩

private theorem pair_eq (M : Model E) {a b p q : V} (hp : Pair E a b p) (hq : Pair E a b q) :
    p = q := by
  have ext := M fixedExt (Or.inl (by simp [FixedAxiom])) (fun _ => a) p q
  exact ext (fun x hx => (hq x).mpr ((hp x).mp hx)) (fun x hx => (hp x).mpr ((hq x).mp hx))

private theorem op_exists (M : Model E) (a b : V) : ∃ p, OrderedPair E a b p := by
  obtain ⟨aa, haa⟩ := pair_exists M a a
  obtain ⟨ab, hab⟩ := pair_exists M a b
  obtain ⟨p, hp⟩ := pair_exists M aa ab
  exact ⟨p, aa, ab, haa, hab, hp⟩

private theorem op_unique (M : Model E) {a b p q : V}
    (hp : OrderedPair E a b p) (hq : OrderedPair E a b q) : p = q := by
  obtain ⟨aa, ab, h1, h2, h3⟩ := hp
  obtain ⟨cc, cd, g1, g2, g3⟩ := hq
  have eq1 := pair_eq M h1 g1
  have eq2 := pair_eq M h2 g2
  subst cc cd
  exact pair_eq M h3 g3

private theorem op_inter {a b p : V} (h : OrderedPair E a b p) (x : V) :
    (∀ y, E y p → E x y) ↔ x = a := by
  obtain ⟨aa, ab, h1, h2, h3⟩ := h
  constructor
  · intro hx
    exact ((h1 x).mp (hx aa ((h3 aa).mpr (Or.inl rfl)))).elim id id
  · rintro rfl y hy
    rcases (h3 y).mp hy with rfl | rfl
    · exact (h1 x).mpr (Or.inl rfl)
    · exact (h2 x).mpr (Or.inl rfl)

private theorem op_union {a b p : V} (h : OrderedPair E a b p) (x : V) :
    (∃ y, E y p ∧ E x y) ↔ x = a ∨ x = b := by
  obtain ⟨aa, ab, h1, h2, h3⟩ := h
  constructor
  · rintro ⟨y, hy, hx⟩
    rcases (h3 y).mp hy with rfl | rfl
    · exact Or.inl (((h1 x).mp hx).elim id id)
    · exact (h2 x).mp hx
  · intro hx
    exact ⟨ab, (h3 ab).mpr (Or.inr rfl), (h2 x).mpr hx⟩

private theorem op_injective {a b c d p : V} (h : OrderedPair E a b p)
    (g : OrderedPair E c d p) : a = c ∧ b = d := by
  have eq := (op_inter g a).mp ((op_inter h a).mpr rfl)
  subst c
  refine ⟨rfl, ?_⟩
  have hbd := (op_union g b).mp ((op_union h b).mpr (Or.inr rfl))
  have hdb := (op_union h d).mp ((op_union g d).mpr (Or.inr rfl))
  rcases hbd with rfl | he
  · exact (hdb.elim id id).symm
  · exact he

/-- Collect a definable, single-valued relation on a set-sized domain into an
actual member of the model, with its graph correct at every internal index. -/
theorem graph_of_definable (M : Model E) {P : V → V → Prop} (hP : Definable₂ E P)
    (unique : ∀ x y z, P x y → P x z → y = z) (d : V)
    (total : ∀ x, E x d → ∃ y, P x y) :
    ∃ f, FunctionOn E f d ∧ ∀ x y, At E f x y ↔ E x d ∧ P x y := by
  obtain ⟨f, hf⟩ := image_of_definable M (paired_definable hP) (by
    rintro x p q ⟨y,hy,hp⟩ ⟨z,hz,hq⟩
    have eq := unique x y z hy hz
    subst z
    exact op_unique M hp hq) d
  have char (x y : V) : At E f x y ↔ E x d ∧ P x y := by
    constructor
    · rintro ⟨p, hp, hxy⟩
      obtain ⟨t, ht, z, hz, htz⟩ := (hf p).mp hp
      obtain ⟨rfl,rfl⟩ := op_injective hxy htz
      exact ⟨ht,hz⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨p,hp⟩ := op_exists M x y
      exact ⟨p,(hf p).mpr ⟨x,hx,y,hy,hp⟩,hp⟩
  refine ⟨f, ⟨?_,?_⟩, char⟩
  · intro x hx
    obtain ⟨y,hy⟩ := total x hx
    exact ⟨y,(char _ _).mpr ⟨hx,hy⟩,fun z hz => unique x z y ((char _ _).mp hz).2 hy⟩
  · intro p hp
    obtain ⟨t, ht, z, _, htz⟩ := (hf p).mp hp
    exact ⟨t,z,ht,htz⟩

/-- A projected coordinate has a single-valued formula and the displayed value on the domain. -/
def DefinableOn (E : V → V → Prop) (dom : V) (f : V → V) : Prop :=
  ∃ P, Definable₂ E P ∧ (∀ x y z, P x y → P x z → y = z) ∧
    ∀ x, E x dom → P x (f x)

theorem collect_values (M : Model E) {d : V} {f : V → V} (h : DefinableOn E d f) :
    ∃ g, FunctionOn E g d ∧ ∀ i, E i d → At E g i (f i) := by
  obtain ⟨P, hP, hsingle, hv⟩ := h
  obtain ⟨g,hg,hchar⟩ := graph_of_definable M hP hsingle d (fun i hi => ⟨_,hv i hi⟩)
  exact ⟨g,hg,fun i hi => (hchar _ _).mpr ⟨hi,hv i hi⟩⟩

/-- Three definable coordinate functions yield a history in the model,
with any stated initial and terminal observations. -/
theorem history_of_definable_run (M : Model E) {k dom z : V} {q l r : V → V}
    {step : Turing.Logic.FirstOrder.Internal.Configuration V →
      Turing.Logic.FirstOrder.Internal.Configuration V → Prop}
    {initial : V → Turing.Logic.FirstOrder.Internal.Configuration V → Prop}
    {terminal : Turing.Logic.FirstOrder.Internal.Configuration V → Prop}
    (hk : NatObject E k) (hd : Succ E k dom) (hz : Turing.SetTheory.Arithmetic.Empty E z)
    (member0 : E z dom)
    (hq : DefinableOn E dom q) (hl : DefinableOn E dom l) (hr : DefinableOn E dom r)
    (first : initial z ⟨q z, l z, r z⟩)
    (steps : ∀ i, E i k → ∃ j, Succ E i j ∧ E j dom ∧ step ⟨q i, l i, r i⟩ ⟨q j, l j, r j⟩)
    (last : terminal ⟨q k, l k, r k⟩) :
    HaltingHistory E step initial terminal := by
  obtain ⟨qs, qFun, qAt⟩ := collect_values M hq
  obtain ⟨ls, lFun, lAt⟩ := collect_values M hl
  obtain ⟨rs, rFun, rAt⟩ := collect_values M hr
  have kmem := (hd k).mpr (Or.inr rfl)
  refine ⟨k, dom, z, qs, ls, rs, hk, hd, hz, qFun, lFun, rFun,
    ⟨_, _, _, qAt z member0, lAt z member0, rAt z member0, first⟩, ?_,
    ⟨_, _, _, qAt k kmem, lAt k kmem, rAt k kmem, last⟩⟩
  intro i hi
  obtain ⟨j, hj, hjd, edge⟩ := steps i hi
  have hid := (hd i).mpr (Or.inl hi)
  exact ⟨j, hj, _, _, _, _, _, _, qAt i hid, lAt i hid, rAt i hid, qAt j hjd, lAt j hjd, rAt j hjd, edge⟩

end Turing.Theory.ZF.ModelGraphs
