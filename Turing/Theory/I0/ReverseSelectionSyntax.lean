module
public import Turing.FirstOrder.MembershipFragment
public import Turing.SetTheory.Rank.FoundationPairCodes
public import Turing.SetTheory.Classes.FoundationElementarity

/-! Formula semantics for bounded relations and preimages inside the rank stage. -/
@[expose] public section

open Turing.SetTheory.Coding.FormulaWords Turing.OmegaInterpretation

namespace Turing.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.FirstOrder.MembershipFragment
open Turing.SetTheory.Classes Turing.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => StagePoint
abbrev rankStageMem (d : V) (x y : StagePoint d) : Prop := x.val ∈ y.val

noncomputable def rankPreimage (W g a : V) : V :=
  sep W (fun x => ∃ y ∈ a, ⟨x,y⟩ₖ ∈ g) (by definability)

theorem mem_rankPreimage {W g a x : V} : x ∈ rankPreimage W g a ↔ x ∈ W ∧ ∃ y ∈ a, ⟨x,y⟩ₖ ∈ g :=
  mem_sep_iff

def unorderedPairFormula : Formula 3 :=
  .universal (.conjunction
    (.imp (.mem 0 1) (.imp (.negation (.eq 0 2)) (.eq 0 3)))
    (.conjunction (.imp (.eq 0 2) (.mem 0 1)) (.imp (.eq 0 3) (.mem 0 1))))

theorem unorderedPairFormula_eval {d : V} (transitive : IsTransitive d) (p x y : StagePoint d) :
    unorderedPairFormula.eval (rankStageMem d) ![p,x,y] ↔ p.val = ({x.val, y.val} : V) := by
  classical
  simp only [unorderedPairFormula, Formula.eval_universal,
    Formula.eval_conjunction, Formula.eval_negation, Formula.eval]
  change (∀ z : StagePoint d,
    (z.val ∈ p.val → z ≠ x → z = y) ∧ (z = x → z.val ∈ p.val) ∧ (z = y → z.val ∈ p.val)) ↔ _
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro member
      let index : StagePoint d := ⟨z, transitive.transitive _ p.property z member⟩
      by_cases same : index = x
      · exact mem_insert.mpr (.inl (congrArg Subtype.val same))
      · have other := (h index).1 member same
        exact mem_insert.mpr (.inr (by simpa using congrArg Subtype.val other))
    · intro member
      rcases (show z = x.val ∨ z = y.val by simpa using member) with rfl | rfl
      · exact (h x).2.1 rfl
      · exact (h y).2.2 rfl
  · intro eq z
    have iffPair : z.val ∈ p.val ↔ z = x ∨ z = y := by
      rw [eq]
      simp [Subtype.ext_iff]
    exact ⟨fun h different => ((iffPair.mp h).resolve_left different),
      fun h => iffPair.mpr (.inl h), fun h => iffPair.mpr (.inr h)⟩

def orderedPairFormula : Formula 3 :=
  .ex (.ex ((rename unorderedPairFormula ![1, 3, 3]).conjunction
    ((rename unorderedPairFormula ![0, 3, 4]).conjunction (rename unorderedPairFormula ![2, 1, 0]))))

theorem orderedPairFormula_eval {D : V} (transitive : IsTransitive D) (p a b : Point D) :
    orderedPairFormula.eval (rankStageMem D) ![p, a, b] ↔ p.val = (⟨a.val, b.val⟩ₖ : V) := by
  let args (u v : Point D) : Fin 5 → Point D := Fin.cases v (Fin.cases u ![p, a, b])
  have eval (u v : Point D) (indices : Fin 3 → Fin 5) :
      (rename unorderedPairFormula indices).eval (rankStageMem D) (args u v) ↔
        (args u v (indices 0)).val = {(args u v (indices 1)).val, (args u v (indices 2)).val} := by
    rw [rename_eval, Matrix.fun_eq_vec_three (args u v ∘ indices)]
    exact unorderedPairFormula_eval transitive _ _ _
  simp only [args] at eval
  simp only [orderedPairFormula, Formula.eval_conjunction, Formula.eval, eval]
  change (∃ u v : Point D, u.val = {a.val, a.val} ∧ v.val = {a.val, b.val} ∧ p.val = {u.val, v.val}) ↔ _
  constructor
  · rintro ⟨u, v, uEq, vEq, pq⟩
    simpa [kpair, uEq, vEq] using pq
  · intro shape
    have first : ({a.val} : V) ∈ p.val := by simp [shape, kpair]
    have second : ({a.val, b.val} : V) ∈ p.val := by simp [shape, kpair]
    refine ⟨⟨_, transitive.transitive p.val p.property _ first⟩,
      ⟨_, transitive.transitive p.val p.property _ second⟩, by simp, rfl, ?_⟩
    exact shape

private theorem ext_test {D A B : V} (transitive : IsTransitive D) (inside : A ∈ D) (bounded : B ⊆ D) :
    (∀ q : Point D, (q.val ∈ A → q.val ∈ B) ∧ (q.val ∈ B → q.val ∈ A)) ↔ A = B := by
  constructor
  · intro test
    apply mem_ext_iff.mpr
    intro q
    exact ⟨fun h => (test ⟨q, transitive.transitive A inside q h⟩).1 h,
      fun h => (test ⟨q, bounded q h⟩).2 h⟩
  · rintro rfl q
    exact ⟨id, id⟩

def tagPiece (set tag : Fin 6) : Formula 6 :=
  .ex ((.mem 0 set.succ : Formula 7).conjunction (rename orderedPairFormula ![1, tag.succ, 0]))

private theorem tagPiece_eval {D : V} (transitive : IsTransitive D) (v : Fin 6 → Point D) (set tag : Fin 6) :
    (tagPiece set tag).eval (rankStageMem D) v ↔ ∃ x ∈ (v set).val, (v 0).val = (⟨(v tag).val, x⟩ₖ : V) := by
  have reads (x : Point D) : (rename orderedPairFormula (![1, tag.succ, 0] : Fin 3 → Fin 7)).eval
      (rankStageMem D) (Fin.cases x v) ↔ (v 0).val = (⟨(v tag).val, x.val⟩ₖ : V) := by
    rw [rename_eval, Matrix.fun_eq_vec_three (Fin.cases x v ∘ (![1, tag.succ, 0] : Fin 3 → Fin 7))]
    exact orderedPairFormula_eval transitive _ _ _
  simp only [tagPiece, Formula.eval, Formula.eval_conjunction, reads]
  exact ⟨fun ⟨x, present, shape⟩ => ⟨x.val, present, shape⟩, fun ⟨x, present, shape⟩ =>
    ⟨⟨x, transitive.transitive _ (v set).property x present⟩, present, shape⟩⟩

def twoTags : Formula 6 := .imp (tagPiece 2 4).negation (tagPiece 3 5)

def taggedPairShape : Formula 5 := .universal
  ((Formula.imp (.mem 0 1) twoTags).conjunction (.imp twoTags (.mem 0 1)))

private theorem taggedPairShape_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (bounded : taggedPair (v 3).val (v 4).val (v 1).val (v 2).val ⊆ D) :
    taggedPairShape.eval (rankStageMem D) v ↔ (v 0).val = taggedPair (v 3).val (v 4).val (v 1).val (v 2).val := by
  classical
  have reads (q : Point D) : twoTags.eval (rankStageMem D) (Fin.cases q v) ↔
      q.val ∈ taggedPair (v 3).val (v 4).val (v 1).val (v 2).val := by
    simp only [twoTags, Formula.eval, Formula.eval_negation, tagPiece_eval transitive, mem_taggedPair,
      imp_iff_not_or, not_not]
    rfl
  simp only [taggedPairShape, Formula.eval_universal, Formula.eval_conjunction, Formula.eval, reads]
  exact ext_test transitive (v 0).property bounded

def codeMembership (shape : Formula 5) : Formula 5 :=
  .ex ((rename shape ![0, 1, 2, 4, 5]).conjunction (.mem 0 3))

private theorem codeMembership_eval {D : V} {shape : Formula 5} {code : V} (v : Fin 5 → Point D)
    (known : code ∈ D) (test : ∀ p : Point D,
      shape.eval (rankStageMem D) ((Fin.cases p v) ∘ (![0, 1, 2, 4, 5] : Fin 5 → Fin 6)) ↔ p.val = code) :
    (codeMembership shape).eval (rankStageMem D) v ↔ code ∈ (v 2).val := by
  simp only [codeMembership, Formula.eval, Formula.eval_conjunction, rename_eval, test]
  exact ⟨fun ⟨p, eq, hp⟩ => eq ▸ hp, fun inside => ⟨⟨code, known⟩, rfl, inside⟩⟩

/-- An edge of a rank-bounded encoded relation is first-order in the
carrier's power set. Arguments are the endpoints, code and two tags. -/
def encodedEdgeFormula : Formula 5 := codeMembership taggedPairShape

theorem encodedEdgeFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (known : taggedPair (v 3).val (v 4).val (v 0).val (v 1).val ∈ D) :
    encodedEdgeFormula.eval (rankStageMem D) v ↔ taggedPair (v 3).val (v 4).val (v 0).val (v 1).val ∈ (v 2).val :=
  codeMembership_eval v known fun p => taggedPairShape_eval transitive _ (transitive.transitive _ known)

def preimageTest : Formula 5 := (.mem 0 2 : Formula 5).conjunction
  (.ex ((.mem 0 5 : Formula 6).conjunction
    (.ex ((.mem 0 5 : Formula 7).conjunction (rename orderedPairFormula ![0, 2, 1])))))

private theorem preimageTest_eval {D : V} (transitive : IsTransitive D) (t : Point D) (v : Fin 4 → Point D) :
    preimageTest.eval (rankStageMem D) (Fin.cases t v) ↔ t.val ∈ rankPreimage (v 1).val (v 2).val (v 3).val := by
  have shape (u p : Point D) : (rename orderedPairFormula (![0, 2, 1] : Fin 3 → Fin 7)).eval (rankStageMem D)
      (Fin.cases p (Fin.cases u (Fin.cases t v))) ↔ p.val = (⟨t.val, u.val⟩ₖ : V) := by
    rw [rename_eval, Matrix.fun_eq_vec_three (Fin.cases p (Fin.cases u (Fin.cases t v)) ∘ (![0, 2, 1] : Fin 3 → Fin 7))]
    exact orderedPairFormula_eval transitive p t u
  simp only [preimageTest, Formula.eval_conjunction, Formula.eval, shape]
  change (t.val ∈ (v 1).val ∧ ∃ u : Point D, u.val ∈ (v 3).val ∧ ∃ p : Point D,
    p.val ∈ (v 2).val ∧ p.val = ⟨t.val, u.val⟩ₖ) ↔ _
  rw [mem_rankPreimage]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u, hu, p, hp, eq⟩
    exact ⟨u.val, hu, eq ▸ hp⟩
  · rintro ⟨u, hu, atU⟩
    have pair := atU
    exact ⟨⟨u, transitive.transitive _ (v 3).property u hu⟩, hu,
      ⟨_, transitive.transitive _ (v 2).property _ pair⟩, pair, rfl⟩

/-- In a transitive domain, these four arguments describe the bounded
inverse image along the given set graph. -/
def preimageFormula : Formula 4 := .universal
  ((Formula.imp (.mem 0 1) preimageTest).conjunction (.imp preimageTest (.mem 0 1)))

theorem preimageFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 4 → Point D) :
    preimageFormula.eval (rankStageMem D) v ↔ (v 0).val = rankPreimage (v 1).val (v 2).val (v 3).val := by
  simp only [preimageFormula, Formula.eval_universal, Formula.eval_conjunction, Formula.eval, preimageTest_eval transitive]
  exact ext_test transitive (v 0).property fun _ h =>
    transitive.transitive _ (v 1).property _ (mem_rankPreimage.mp h).1

/-- Every input in the first argument has an edge to some element of
the carrier. The other arguments are the relation code and its two tags. -/
def rankWitnessFormula : Formula 5 := .universal (.imp (.mem 0 1)
  (.ex ((.mem 0 4 : Formula 7).conjunction (rename encodedEdgeFormula ![1, 0, 3, 5, 6]))))

theorem rankWitnessFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (known : ∀ t ∈ (v 0).val, ∀ y ∈ (v 2).val, taggedPair (v 3).val (v 4).val t y ∈ D) :
    rankWitnessFormula.eval (rankStageMem D) v ↔ ∀ t ∈ (v 0).val, ∃ y ∈ (v 2).val,
      taggedPair (v 3).val (v 4).val t y ∈ (v 1).val := by
  have reads (t y : Point D) (ht : t.val ∈ (v 0).val) (hy : y.val ∈ (v 2).val) :
      (rename encodedEdgeFormula (![1, 0, 3, 5, 6] : Fin 5 → Fin 7)).eval (rankStageMem D)
        (Fin.cases y (Fin.cases t v)) ↔ taggedPair (v 3).val (v 4).val t.val y.val ∈ (v 1).val := by
    rw [rename_eval]
    exact encodedEdgeFormula_eval transitive _ (known t.val ht y.val hy)
  simp only [rankWitnessFormula, Formula.eval_universal, Formula.eval, Formula.eval_conjunction]
  constructor
  · intro h t ht
    let input : Point D := ⟨t, transitive.transitive _ (v 0).property t ht⟩
    obtain ⟨y, hy, edge⟩ := h input ht
    exact ⟨y.val, hy, (reads input y ht hy).mp edge⟩
  · intro h t ht
    obtain ⟨y, hy, edge⟩ := h t.val ht
    let output : Point D := ⟨y, transitive.transitive _ (v 2).property y hy⟩
    exact ⟨output, hy, (reads t output ht hy).mpr edge⟩

def preimageCandidate : Formula 8 := .ex ((.mem 0 4 : Formula 9).conjunction
  ((rename preimageFormula ![0, 5, 1, 6]).conjunction (rename encodedEdgeFormula ![1, 0, 3, 7, 8])))

private theorem preimageCandidate_eval {D : V} (transitive : IsTransitive D) (v : Fin 7 → Point D) (t : Point D)
    (bounded : rankPreimage (v 3).val t.val (v 4).val ∈ (v 2).val)
    (known : taggedPair (v 5).val (v 6).val t.val (rankPreimage (v 3).val t.val (v 4).val) ∈ D) :
    preimageCandidate.eval (rankStageMem D) (Fin.cases t v) ↔
      taggedPair (v 5).val (v 6).val t.val (rankPreimage (v 3).val t.val (v 4).val) ∈ (v 1).val := by
  let out : Point D := ⟨_, transitive.transitive _ (v 2).property _ bounded⟩
  have preimage (y : Point D) :
      (rename preimageFormula (![0, 5, 1, 6] : Fin 4 → Fin 9)).eval (rankStageMem D) (Fin.cases y (Fin.cases t v)) ↔
        y.val = out.val := by
    rw [rename_eval]
    exact preimageFormula_eval transitive _
  have edge : (rename encodedEdgeFormula (![1, 0, 3, 7, 8] : Fin 5 → Fin 9)).eval
      (rankStageMem D) (Fin.cases out (Fin.cases t v)) ↔
        taggedPair (v 5).val (v 6).val t.val out.val ∈ (v 1).val := by
    rw [rename_eval]
    exact encodedEdgeFormula_eval transitive _ known
  simp only [preimageCandidate, Formula.eval, Formula.eval_conjunction, preimage]
  constructor
  · rintro ⟨y, _, same, found⟩
    have eq : y = out := Subtype.ext same
    subst y
    exact edge.mp found
  · exact fun found => ⟨out, bounded, rfl, edge.mpr found⟩

/-- This formula characterizes the measured event produced by applying
the bounded inverse-image selection to inputs from the carrier. -/
def preimageEventFormula : Formula 7 := .universal (.imp (.mem 0 3)
  ((Formula.imp (.mem 0 1) preimageCandidate).conjunction (.imp preimageCandidate (.mem 0 1))))

theorem preimageEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 7 → Point D)
    (bounded : ∀ t ∈ (v 2).val, rankPreimage (v 3).val t (v 4).val ∈ (v 2).val)
    (known : ∀ t ∈ (v 2).val,
      taggedPair (v 5).val (v 6).val t (rankPreimage (v 3).val t (v 4).val) ∈ D) :
    preimageEventFormula.eval (rankStageMem D) v ↔ ∀ t ∈ (v 2).val,
      t ∈ (v 0).val ↔ taggedPair (v 5).val (v 6).val t (rankPreimage (v 3).val t (v 4).val) ∈ (v 1).val := by
  simp only [preimageEventFormula, Formula.eval, Formula.eval_universal, Formula.eval_conjunction]
  constructor
  · intro h t ht
    let pt : Point D := ⟨t, transitive.transitive _ (v 2).property t ht⟩
    exact (Iff.intro (h pt ht).1 (h pt ht).2).trans
      (preimageCandidate_eval transitive v pt (bounded t ht) (known t ht))
  · intro h t ht
    have result := (h t.val ht).trans (preimageCandidate_eval transitive v t (bounded t.val ht) (known t.val ht)).symm
    exact ⟨result.mp, result.mpr⟩

def preimageMemCandidate : Formula 6 := .ex ((.mem 0 3 : Formula 7).conjunction
  (.ex ((.mem 0 4 : Formula 8).conjunction
    ((rename preimageFormula ![1, 5, 2, 6]).conjunction
      ((rename preimageFormula ![0, 5, 2, 7]).conjunction (.mem 1 0))))))

private theorem preimageMemCandidate_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D) (t : Point D)
    (left : rankPreimage (v 2).val t.val (v 3).val ∈ (v 1).val)
    (right : rankPreimage (v 2).val t.val (v 4).val ∈ (v 1).val) :
    preimageMemCandidate.eval (rankStageMem D) (Fin.cases t v) ↔
      rankPreimage (v 2).val t.val (v 3).val ∈ rankPreimage (v 2).val t.val (v 4).val := by
  let a : Point D := ⟨_, transitive.transitive _ (v 1).property _ left⟩
  let b : Point D := ⟨_, transitive.transitive _ (v 1).property _ right⟩
  have readsL (p q : Point D) : (rename preimageFormula (![1, 5, 2, 6] : Fin 4 → Fin 8)).eval
      (rankStageMem D) (Fin.cases q (Fin.cases p (Fin.cases t v))) ↔ p.val = a.val := by
    rw [rename_eval]
    exact preimageFormula_eval transitive _
  have readsR (p q : Point D) : (rename preimageFormula (![0, 5, 2, 7] : Fin 4 → Fin 8)).eval
      (rankStageMem D) (Fin.cases q (Fin.cases p (Fin.cases t v))) ↔ q.val = b.val := by
    rw [rename_eval]
    exact preimageFormula_eval transitive _
  simp only [preimageMemCandidate, Formula.eval, Formula.eval_conjunction, readsL, readsR]
  constructor
  · rintro ⟨p, _, q, _, pEq, qEq, member⟩
    change p.val ∈ q.val at member
    rw [pEq, qEq] at member
    exact member
  · exact fun h => ⟨a, left, b, right, rfl, rfl, h⟩

def carrierEventFormula (test : Formula 6) : Formula 5 := .universal (.imp (.mem 0 2)
  ((Formula.imp (.mem 0 1) test).conjunction (.imp test (.mem 0 1))))

private theorem carrierEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (test : Formula 6) (pred : V → Prop)
    (reads : ∀ p : Point D, p.val ∈ (v 1).val → (test.eval (rankStageMem D) (Fin.cases p v) ↔ pred p.val)) :
    (carrierEventFormula test).eval (rankStageMem D) v ↔ ∀ t ∈ (v 1).val, t ∈ (v 0).val ↔ pred t := by
  simp only [carrierEventFormula, Formula.eval, Formula.eval_universal, Formula.eval_conjunction]
  constructor
  · intro h t ht
    let p : Point D := ⟨t, transitive.transitive _ (v 1).property t ht⟩
    exact (Iff.intro (h p ht).1 (h p ht).2).trans (reads p ht)
  · intro h p hp
    have agrees := (h p.val hp).trans (reads p hp).symm
    exact ⟨agrees.mp, agrees.mpr⟩

/-- The measured event comparing two preimage representatives by membership.
Arguments are the event, carrier, lower rank and the two parameters. -/
def preimageMemEventFormula : Formula 5 := carrierEventFormula preimageMemCandidate

theorem preimageMemEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (left : ∀ t ∈ (v 1).val, rankPreimage (v 2).val t (v 3).val ∈ (v 1).val)
    (right : ∀ t ∈ (v 1).val, rankPreimage (v 2).val t (v 4).val ∈ (v 1).val) :
    preimageMemEventFormula.eval (rankStageMem D) v ↔ ∀ t ∈ (v 1).val,
      t ∈ (v 0).val ↔ rankPreimage (v 2).val t (v 3).val ∈ rankPreimage (v 2).val t (v 4).val := by
  exact carrierEventFormula_eval transitive v _ _ fun p hp =>
    preimageMemCandidate_eval transitive v p (left _ hp) (right _ hp)

/-- Read the event where a preimage takes a specified constant value. -/
def preimageConstantEventFormula : Formula 5 := carrierEventFormula (rename preimageFormula ![5, 3, 0, 4])

theorem preimageConstantEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D) :
    preimageConstantEventFormula.eval (rankStageMem D) v ↔ ∀ t ∈ (v 1).val,
      t ∈ (v 0).val ↔ (v 4).val = rankPreimage (v 2).val t (v 3).val := by
  apply carrierEventFormula_eval transitive v
  intro p _
  rw [rename_eval]
  exact preimageFormula_eval transitive _

end Turing.Theory.I0
