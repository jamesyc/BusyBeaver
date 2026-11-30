module
public import I0469.AXOutput

@[expose] public section
namespace PalomarI0469.AXSemantics
open NativeFormula
open I0451.Logic (assign assign_distinct assign_same assign_current BundleModel Subset)
open AXOutput (encoding)

def Valid {V : Type} (E : V → V → Prop) (f : Nat) : Prop := ∀ s, Eval E s f

attribute [local irreducible] Eval

theorem heads_valid {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (a b c x f : Nat) (member : f ∈ encoding.heads a b c x) : Valid E f := by
  simp only [I0451.Logic.AxiomEncoding.heads, encoding, List.mem_cons, List.not_mem_nil, or_false] at member
  intro s
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_existential irrefl]
    refine ⟨s b, ?_⟩
    rw [eval_equal]
    by_cases same : b = a <;> simp [assign, same]
  · simp only [eval_imp, eval_all]
    exact fun h j v => h v (j v)
  · simp only [eval_imp, eval_equal, eval_mem]
    exact fun h mem => h ▸ mem
  · simp only [eval_imp, eval_all]
    intro proof y z
    by_cases same : a = b
    · subst b
      exact proof y z
    · rw [assign_distinct s b a (Ne.symm same) y z]
      exact proof z y
  · simp only [eval_imp, eval_equal, eval_mem]
    exact fun h mem => h ▸ mem
  · simp only [eval_imp, eval_existential irrefl, eval_all]
    rintro ⟨v, h⟩
    simpa only [assign_same, assign_current] using h (s a)
  · simp only [eval_imp, eval_equal]
    exact fun ax bx => ax.symm.trans bx
  · simp only [eval_imp]
    intro h ac _
    exact Classical.byContradiction fun nc => nc (ac (h (fun hc => (nc hc).elim)))

private abbrev literalEncoding : I0451.Logic.AxiomEncoding Nat :=
  ⟨imp, mem, all, equal, existential, conjunction⟩

private theorem eval_subset {V : Type} {E : V → V → Prop} (s : Nat → V)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) :
    Eval E s (literalEncoding.subset c a b) ↔ Subset E (s a) (s b) := by
  change Eval E s (all c (imp (mem c a) (mem c b))) ↔ Subset E (s a) (s b)
  simp only [eval_all, eval_imp, eval_mem, I0451.Logic.Subset, assign,
    ite_eq_right left, ite_eq_right right, ite_true]

private theorem extensionality_read {V : Type} {E : V → V → Prop} (s : Nat → V)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) :
    Eval E s (encoding.extensionalityCode a b c) ↔
      (Subset E (s a) (s b) → Subset E (s b) (s a) → s a = s b) := by
  change Eval E s (imp (literalEncoding.subset c a b) (imp (literalEncoding.subset c b a) (equal a b))) ↔ _
  rw [eval_imp, eval_imp, eval_equal, eval_subset s left right, eval_subset s right left]

private theorem container_read {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) (apart : a ≠ b) (s : Nat → V) :
    Eval E s (encoding.containerCode a b c) ↔
      ∃ box, E (s c) box ∧ ∀ x, E x box → (∃ w, E w box ∧ ∀ y, Subset E y x → E y w) ∧ Subset E x box := by
  simp only [I0451.Logic.AxiomEncoding.containerCode, encoding, eval_existential irrefl,
    eval_conjunction irrefl, eval_all, eval_imp, eval_mem, eval_subset _ left right,
    eval_subset _ right left, assign, ite_eq_right left, ite_eq_right right, ite_eq_right left.symm,
    ite_eq_right right.symm, ite_eq_right apart, ite_eq_right apart.symm, ite_true]
  constructor
  · rintro ⟨box, entries, point⟩
    refine ⟨box, point, fun x hx => ?_⟩
    obtain ⟨⟨bound, covers, inBox⟩, included⟩ := entries x hx
    exact ⟨⟨bound, inBox, covers⟩, included⟩
  · rintro ⟨box, point, entries⟩
    refine ⟨box, fun x hx => ?_, point⟩
    obtain ⟨⟨bound, inBox, covers⟩, included⟩ := entries x hx
    exact ⟨⟨bound, covers, inBox⟩, included⟩

private theorem container_valid {V : Type} {E : V → V → Prop} (M : BundleModel E)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) : Valid E (encoding.containerCode a b c) := by
  intro s
  obtain ⟨box, point, entries⟩ := M.container (s c)
  by_cases same : a = b
  · subst b
    simp only [I0451.Logic.AxiomEncoding.containerCode, encoding, eval_existential M.irrefl,
      eval_conjunction M.irrefl, eval_all, eval_imp, eval_mem, assign, ite_eq_right left.symm, ite_true]
    exact ⟨box, fun x hx => (M.irrefl x hx).elim, point⟩
  · exact (container_read M.irrefl left right same s).mpr ⟨box, point, entries⟩

def Reads {V : Type} (E : V → V → Prop) (a b c : Nat) (s : Nat → V) (x y : V) : Prop :=
  Eval E (assign (assign s a x) b y) c

private theorem collection_read {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) (apart : a ≠ b) (s : Nat → V) :
    Eval E s (encoding.collectionCode a b c) ↔
      ∃ image : V,
        (∀ x, E x (s b) → (∃ y, Reads E a b c s x y) → ∃ z, E z image ∧ Reads E a b c s x z) ∧
        ∀ y, E y image → ∃ x, Reads E a b c s x y := by
  simp only [I0451.Logic.AxiomEncoding.collectionCode, encoding, eval_existential irrefl,
    eval_conjunction irrefl, eval_all, eval_imp, eval_mem]
  have unchanged (image x y : V) : Eval E (assign (assign (assign s c image) a x) b y) c ↔ Reads E a b c s x y := by
    unfold Reads
    rw [assign_distinct s c a left.symm, assign_distinct (assign s a x) c b right.symm]
    exact eval_fresh E c c (Nat.le_refl _) _ image
  have swapped (image x y : V) : Eval E (assign (assign (assign s c image) b y) a x) c ↔ Reads E a b c s x y := by
    rw [assign_distinct _ b a apart.symm]
    exact unchanged image x y
  simp only [assign_same, unchanged, swapped]
  simp only [assign, ite_eq_right left, ite_eq_right right,
    ite_eq_right left.symm, ite_eq_right right.symm, ite_eq_right apart, ite_eq_right apart.symm, ite_true]
  constructor
  · rintro ⟨image, covers, range⟩
    refine ⟨image, fun x hx present => ?_, range⟩
    obtain ⟨y, atY⟩ := present
    obtain ⟨z, atZ, member⟩ := covers x hx y atY
    exact ⟨z, member, atZ⟩
  · rintro ⟨image, covers, range⟩
    refine ⟨image, fun x hx y atY => ?_, range⟩
    obtain ⟨z, member, atZ⟩ := covers x hx ⟨y, atY⟩
    exact ⟨z, atZ, member⟩

private theorem collection_valid {V : Type} {E : V → V → Prop} (M : BundleModel E)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) : Valid E (encoding.collectionCode a b c) := by
  intro s
  by_cases same : a = b
  · subst b
    simp only [I0451.Logic.AxiomEncoding.collectionCode, encoding, eval_existential M.irrefl,
      eval_conjunction M.irrefl, eval_all, eval_imp, eval_mem]
    obtain ⟨empty, noMembers⟩ := M.empty
    refine ⟨empty, fun x hx => ?_, fun y hy => ?_⟩
    · exact (M.irrefl x (by simpa [assign] using hx)).elim
    · exact (noMembers y (by simpa [assign, left.symm] using hy)).elim
  · have oldCode (env : Nat → V) :
        I0451.Logic.Eval E env (I0451.Logic.Formula.code (NativeFormula.decode c)) ↔ Eval E env c := by
      unfold Eval
      exact I0451.Logic.eval_formula E _ _
    have cover := M.collect a b (I0451.Logic.Formula.code (NativeFormula.decode c)) s (s b)
    dsimp only at cover
    simp only [oldCode] at cover
    obtain ⟨image, covers, range⟩ := cover
    refine (collection_read M.irrefl left right same s).mpr ⟨image, ?_, range⟩
    rintro x inDomain ⟨y, atY⟩
    obtain ⟨z, atZ, inImage⟩ := covers x y inDomain atY
    exact ⟨z, inImage, atZ⟩

private theorem bundle_fields {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (a b c : Nat) (s : Nat → V) :
    Eval E s (encoding.bundle a b c) ↔
      Eval E s (encoding.containerCode a b c) ∧ Eval E s (encoding.extensionalityCode a b c) ∧
      (Eval E s (imp (mem a b) (all c (mem a b))) ∧ Eval E s (imp (equal a b) (all c (equal a b)))) ∧
      Eval E s (encoding.collectionCode a b c) := by
  change Eval E s (conjunction (encoding.containerCode a b c)
    (conjunction (encoding.extensionalityCode a b c)
      (conjunction (conjunction (imp (mem a b) (all c (mem a b))) (imp (equal a b) (all c (equal a b))))
        (encoding.collectionCode a b c)))) ↔ _
  simp only [eval_conjunction irrefl]

theorem bundle_valid {V : Type} {E : V → V → Prop} (M : BundleModel E)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) : Valid E (encoding.bundle a b c) := by
  intro s
  apply (bundle_fields M.irrefl a b c s).mpr
  refine ⟨container_valid M left right s, ?_, ⟨?_, ?_⟩, collection_valid M left right s⟩
  · exact (extensionality_read s left right).mpr fun ab ba => M.extensionality _ _ fun z => ⟨ab z, ba z⟩
  · simp only [eval_imp, eval_all, eval_mem, assign, ite_eq_right left, ite_eq_right right]
    exact fun proof _ => proof
  · simp only [eval_imp, eval_all, eval_equal, assign, ite_eq_right left, ite_eq_right right]
    exact fun proof _ => proof

theorem bundle_container {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (valid : Valid E (encoding.bundle 1 2 3)) (a : V) :
    ∃ box, E a box ∧ ∀ x, E x box → (∃ w, E w box ∧ ∀ y, Subset E y x → E y w) ∧ Subset E x box := by
  let s : Nat → V := fun _ => a
  have fields := (bundle_fields irrefl 1 2 3 s).mp (valid s)
  exact (container_read (E := E) irrefl (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide) s).mp fields.1

theorem bundle_extensionality {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (valid : Valid E (encoding.bundle 1 2 3)) (x y : V) :
    (∀ z, E z x ↔ E z y) → x = y := by
  intro equivalent
  let s (i : Nat) := if i = 1 then x else y
  have fields := (bundle_fields irrefl 1 2 3 s).mp (valid s)
  have ext := (extensionality_read (E := E) s (by decide : (1 : Nat) ≠ 3) (by decide : (2 : Nat) ≠ 3)).mp fields.2.1
  simp only [s, ite_true,
    show (2 : Nat) ≠ 1 by decide, ite_false] at ext
  exact ext (fun z => (equivalent z).mp) (fun z => (equivalent z).mpr)

theorem bundle_collection {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    {c : Nat} (left : 1 ≠ c) (right : 2 ≠ c) (valid : Valid E (encoding.bundle 1 2 c))
    (s : Nat → V) :
    ∃ image : V,
      (∀ x, E x (s 2) → (∃ y, Reads E 1 2 c s x y) → ∃ z, E z image ∧ Reads E 1 2 c s x z) ∧
      ∀ y, E y image → ∃ x, Reads E 1 2 c s x y := by
  have fields := (bundle_fields irrefl 1 2 c s).mp (valid s)
  exact (collection_read irrefl left right (by decide) s).mp fields.2.2.2

end PalomarI0469.AXSemantics
