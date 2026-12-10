module
public import Turing.SetTheory.Classes.FoundationSatisfactionSemantics

/-! Appending nodes preserves the syntax and satisfaction of earlier nodes. -/
@[expose] public section

namespace Turing.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure FormulaPrefix (first whole : V) : Prop where
  length : lh first ⊆ lh whole
  entries : ∀ i ∈ lh first, znth whole i = znth first i

theorem FormulaPrefix.refl (word : V) : FormulaPrefix word word :=
  ⟨subset_refl _, fun _ _ => rfl⟩

theorem FormulaPrefix.trans {a b c : V} (ab : FormulaPrefix a b) (bc : FormulaPrefix b c) :
    FormulaPrefix a c :=
  ⟨subset_trans ab.length bc.length, fun i hi => (bc.entries i (ab.length i hi)).trans (ab.entries i hi)⟩

theorem FormulaPrefix.append (word record : V) (seq : Seq word) : FormulaPrefix word (word ⁀' record) := by
  constructor
  · rw [seq.lh_seqCons]
    exact fun i inside => mem_succ_iff.mpr (.inr inside)
  · intro i inside
    exact (seq.seqCons record).znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt inside).mpr (seq.znth inside))

theorem FormulaPrefix.fields {a b i : V} (front : FormulaPrefix a b) (inside : i ∈ lh a) :
    nodeArity b i = nodeArity a i ∧ nodeKind b i = nodeKind a i ∧
      firstOperand b i = firstOperand a i ∧ secondOperand b i = secondOperand a i := by
  simp [nodeArity, nodeKind, firstOperand, secondOperand, front.entries i inside]

theorem FormulaPrefix.transfersNode {a b i : V} (front : FormulaPrefix a b) (inside : i ∈ lh a)
    (formed : IsFormulaNode a i) : IsFormulaNode b i := by
  obtain ⟨arity, tag, x, y⟩ := front.fields inside
  let ordinal : IsOrdinal (lh a) := isOrdinal_lh _
  have prior (j : V) (earlier : j ∈ i) : nodeArity b j = nodeArity a j :=
    (front.fields (ordinal.toIsTransitive.transitive _ inside _ earlier)).1
  unfold IsFormulaNode
  rw [arity, tag, x, y]
  refine ⟨formed.1, ?_⟩
  rcases formed.2 with atom | eq | falsity | ⟨imp, left, right, leftArity, rightArity⟩ |
    ⟨ex, left, leftArity⟩ | ⟨bounded, left, right, leftArity⟩
  · exact .inl atom
  · exact .inr (.inl eq)
  · exact .inr (.inr (.inl falsity))
  · exact .inr (.inr (.inr (.inl ⟨imp, left, right,
      (prior _ left).trans leftArity, (prior _ right).trans rightArity⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨ex, left, (prior _ left).trans leftArity⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨bounded, left, right, (prior _ left).trans leftArity⟩))))

theorem IsFormulaWord.append {word record : V} (old : IsFormulaWord word)
    (next : IsFormulaNode (word ⁀' record) (lh word)) : IsFormulaWord (word ⁀' record) := by
  refine ⟨old.1.seqCons _, by rw [old.1.lh_seqCons]; exact ω_succ_closed old.2.1,
    fun i inside => ?_⟩
  rw [old.1.lh_seqCons] at inside
  rcases mem_succ_iff.mp inside with same | earlier
  · exact same.symm ▸ next
  · exact (FormulaPrefix.append word record old.1).transfersNode earlier (old.2.2 i earlier)

theorem FormulaPrefix.satisfaction {d before after i args : V} (front : FormulaPrefix before after)
    (oldWf : IsFormulaWord before) (newWf : IsFormulaWord after) (inside : i ∈ lh before) :
    Satisfies d before i args ↔ Satisfies d after i args := by
  obtain ⟨running, grown⟩ := evaluation_exists d newWf
  let shortened := running ↾ (lh before)
  let : IsOrdinal (lh before) := isOrdinal_lh _
  have splitLength : lh before ⊆ lh running := grown.length.symm ▸ front.length
  have ss : Seq shortened := grown.sequence.restrict splitLength
  have reads (j : V) (inPrefix : j ∈ lh before) : znth shortened j = znth running j := by
    have read := grown.sequence.znth (splitLength j inPrefix)
    exact ss.znth_eq_of_mem (kpair_mem_restrict_iff.mpr ⟨read, inPrefix⟩)
  have prefixEvaluation : EvaluationPrefix d before (lh before) shortened := by
    refine ⟨ss, grown.sequence.lh_restrict splitLength, fun j inPrefix params => ?_⟩
    obtain ⟨arity, kind, left, right⟩ := front.fields inPrefix
    have earlier (k : V) (kBefore : k ∈ j) : znth shortened k = znth running k :=
      reads k ((show IsOrdinal (lh before) from inferInstance).toIsTransitive.transitive j inPrefix k kBefore)
    have keep := NodeSatisfies.congr (d := d) (oldWf.2.2 j inPrefix) earlier (args := params)
    have same : NodeSatisfies d after j running params ↔ NodeSatisfies d before j running params := by
      simp only [NodeSatisfies, kind, left, right]
    rw [reads j inPrefix, grown.evaluates j (front.length j inPrefix), arity, same, ← keep]
  rw [Satisfies.iff_mem oldWf prefixEvaluation, Satisfies.iff_mem newWf grown, reads i inside]

theorem read_appended_node (word record : V) (seq : Seq word) :
    znth (word ⁀' record) (lh word) = record :=
  (seq.seqCons record).znth_eq_of_mem (Seq.mem_seqCons word record)

theorem appended_index {word record : V} (seq : Seq word) :
    lh word ∈ lh (word ⁀' record) := by
  rw [seq.lh_seqCons]
  exact mem_succ_self _


structure FormulaNodeAt (word index arity : V) : Prop where
  formed : IsFormulaWord word
  indexMem : index ∈ lh word
  arityEq : nodeArity word index = arity

theorem FormulaNodeAt.append_mem {word n x y : V} (old : IsFormulaWord word)
    (nNat : n ∈ (ω : V)) (hx : x ∈ n) (hy : y ∈ n) :
    FormulaNodeAt (word ⁀' nodeRecord n 0 x y) (lh word) n ∧
      ∀ {d args}, Tuple d args n →
        (Satisfies d (word ⁀' nodeRecord n 0 x y) (lh word) args ↔ znth args x ∈ znth args y) := by
  have fields := nodeRecord_fields (read_appended_node word (nodeRecord n 0 x y) old.1)
  have formed : IsFormulaNode (word ⁀' nodeRecord n 0 x y) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2]
    exact ⟨nNat, .inl ⟨rfl, hx, hy⟩⟩
  have good := old.append formed
  have here := appended_index (record := nodeRecord n 0 x y) old.1
  refine ⟨⟨good, here, fields.1⟩, fun tuple => ?_⟩
  apply Satisfies.leaf good here (fields.1.symm ▸ tuple)
  intro table
  rw [NodeSatisfies.atomic_mem fields.2.1, fields.2.2.1, fields.2.2.2]

theorem FormulaNodeAt.append_imp {word n x y : V}
    (left : FormulaNodeAt word x n) (right : FormulaNodeAt word y n) :
    FormulaNodeAt (word ⁀' nodeRecord n 3 x y) (lh word) n ∧
      ∀ {d args}, Tuple d args n →
        (Satisfies d (word ⁀' nodeRecord n 3 x y) (lh word) args ↔
          (Satisfies d word x args → Satisfies d word y args)) := by
  have old := left.formed
  have nNat : n ∈ (ω : V) := left.arityEq ▸ (old.2.2 x left.indexMem).1
  let record := nodeRecord n 3 x y
  have fields := nodeRecord_fields (read_appended_node word record old.1)
  have prefixProof := FormulaPrefix.append word record old.1
  have leftArity := (prefixProof.fields left.indexMem).1.trans left.arityEq
  have rightArity := (prefixProof.fields right.indexMem).1.trans right.arityEq
  have formed : IsFormulaNode (word ⁀' record) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2]
    exact ⟨nNat, .inr (.inr (.inr (.inl ⟨rfl, left.indexMem, right.indexMem, leftArity, rightArity⟩)))⟩
  have good := old.append formed
  have here := appended_index (record := record) old.1
  refine ⟨⟨good, here, fields.1⟩, fun tuple => ?_⟩
  have op := Satisfies.implication good here (fields.1.symm ▸ tuple) fields.2.1
  rw [fields.2.2.1, fields.2.2.2] at op
  exact op.trans ((prefixProof.satisfaction old good left.indexMem).symm.imp
    (prefixProof.satisfaction old good right.indexMem).symm)

theorem FormulaNodeAt.append_ex {word n x : V}
    (nNat : n ∈ (ω : V)) (body : FormulaNodeAt word x (succ n)) :
    FormulaNodeAt (word ⁀' nodeRecord n 4 x 0) (lh word) n ∧
      ∀ {d args}, Tuple d args n →
        (Satisfies d (word ⁀' nodeRecord n 4 x 0) (lh word) args ↔
          ∃ value ∈ d, Satisfies d word x (args ⁀' value)) := by
  have old := body.formed
  let record := nodeRecord n 4 x 0
  have fields := nodeRecord_fields (read_appended_node word record old.1)
  have prefixProof := FormulaPrefix.append word record old.1
  have bodyArity := (prefixProof.fields body.indexMem).1.trans body.arityEq
  have formed : IsFormulaNode (word ⁀' record) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1, fields.2.2.1]
    exact ⟨nNat, .inr (.inr (.inr (.inr (.inl ⟨rfl, body.indexMem, bodyArity⟩))))⟩
  have good := old.append formed
  have here := appended_index (record := record) old.1
  refine ⟨⟨good, here, fields.1⟩, fun tuple => ?_⟩
  have op := Satisfies.existential good here (fields.1.symm ▸ tuple) fields.2.1
  rw [fields.2.2.1] at op
  exact op.trans (exists_congr fun _ => and_congr_right fun _ =>
    (prefixProof.satisfaction old good body.indexMem).symm)

theorem node_transfer {a b i n : V} (front : FormulaPrefix a b) (formed : IsFormulaWord b)
    (node : FormulaNodeAt a i n) : FormulaNodeAt b i n :=
  ⟨formed,front.length i node.indexMem,(front.fields node.indexMem).1.trans node.arityEq⟩

theorem append_bot {word n : V} (wf : IsFormulaWord word) (nNat : n ∈ (ω : V)) :
    FormulaNodeAt (word ⁀' nodeRecord n 2 0 0) (lh word) n ∧
      ∀ {d args}, Tuple d args n → ¬Satisfies d (word ⁀' nodeRecord n 2 0 0) (lh word) args := by
  have fields := nodeRecord_fields (read_appended_node word (nodeRecord n 2 0 0) wf.1)
  have formed : IsFormulaNode (word ⁀' nodeRecord n 2 0 0) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1,fields.2.1]
    exact ⟨nNat,.inr (.inr (.inl rfl))⟩
  have good := wf.append formed
  have inside := appended_index (record := nodeRecord n 2 0 0) wf.1
  refine ⟨⟨good,inside,fields.1⟩,fun tuple => ?_⟩
  exact (Satisfies.leaf good inside (fields.1.symm ▸ tuple) (fun _ => NodeSatisfies.falsity fields.2.1)).mp

theorem conjunction {word li ri n : V} (left : FormulaNodeAt word li n) (right : FormulaNodeAt word ri n) :
    ∃ joined index, FormulaPrefix word joined ∧ FormulaNodeAt joined index n ∧
      ∀ d args, Tuple d args n →
        (Satisfies d joined index args ↔ Satisfies d word li args ∧ Satisfies d word ri args) := by
  have nNat : n ∈ (ω : V) := left.arityEq ▸ (left.formed.2.2 li left.indexMem).1
  obtain ⟨bottom,bottomTruth⟩ := append_bot left.formed nNat
  let f₁ := FormulaPrefix.append word (nodeRecord n 2 0 0) left.formed.1
  obtain ⟨notRight,notRightTruth⟩ := FormulaNodeAt.append_imp (node_transfer f₁ bottom.formed right) bottom
  let f₂ := FormulaPrefix.append _ (nodeRecord n 3 ri (lh word)) bottom.formed.1
  obtain ⟨implies,impliesTruth⟩ := FormulaNodeAt.append_imp (node_transfer (f₁.trans f₂) notRight.formed left) notRight
  let f₃ := FormulaPrefix.append _ (nodeRecord n 3 li (lh (word ⁀' nodeRecord n 2 0 0))) notRight.formed.1
  obtain ⟨out,outTruth⟩ := FormulaNodeAt.append_imp implies (node_transfer (f₂.trans f₃) implies.formed bottom)
  let f₄ := FormulaPrefix.append _ (nodeRecord n 3 (lh ((word ⁀' nodeRecord n 2 0 0) ⁀' nodeRecord n 3 ri (lh word))) (lh word)) implies.formed.1
  refine ⟨_,_,((f₁.trans f₂).trans f₃).trans f₄,out,?_⟩
  intro d args tuple
  have b : Satisfies d _ _ args ↔ False := iff_false_intro (bottomTruth tuple)
  have q : Satisfies d _ _ args ↔ ¬Satisfies d word ri args :=
    (notRightTruth tuple).trans ((f₁.satisfaction right.formed bottom.formed right.indexMem).symm.imp b)
  have pq : Satisfies d _ _ args ↔ (Satisfies d word li args → ¬Satisfies d word ri args) :=
    (impliesTruth tuple).trans (((f₁.trans f₂).satisfaction left.formed notRight.formed left.indexMem).symm.imp q)
  have final := (outTruth tuple).trans (pq.imp
    (((f₂.trans f₃).satisfaction bottom.formed implies.formed bottom.indexMem).symm.trans b))
  classical
  refine final.trans ⟨?_,?_⟩
  · intro h
    exact ⟨by_contradiction fun hp => h (fun p => (hp p).elim),
      by_contradiction fun hq => h (fun _ => hq)⟩
  · rintro ⟨hp,hq⟩ h
    exact h hp hq

end Turing.SetTheory.Classes
