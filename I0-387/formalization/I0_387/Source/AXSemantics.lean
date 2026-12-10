module
public import I0_387.Source.NativeSemantics

@[expose] public section

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

namespace I0_387.Source.AXSemantics
open NativeSemantics

def constructors : AX.Constructors Nat := ⟨imp, mem, all, equal, 1⟩

private theorem ax_ex (a b : Nat) : AX.ex (⟨imp, mem, all, equal, 1⟩ : AX.Constructors Nat) a b = existential a b := rfl

def Valid {V : Type} (E : V → V → Prop) (f : Nat) : Prop := ∀ s, Eval E s f

attribute [local irreducible] Eval

theorem heads_valid {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (a b c x f : Nat) (member : f ∈ AX.heads constructors a b c x) : Valid E f := by
  simp only [AX.heads, constructors, ax_ex, List.mem_cons, List.not_mem_nil, or_false] at member
  intro s
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_existential irrefl]
    refine ⟨s b, ?_⟩
    rw [eval_equal]
    by_cases same : b = a <;> simp [put, same]
  · simp only [eval_imp, eval_all]
    exact fun h j v => h v (j v)
  · simp only [eval_imp, eval_equal, eval_mem]
    exact fun h mem => h ▸ mem
  · simp only [eval_imp, eval_all]
    intro proof y z
    by_cases same : a = b
    · subst b
      exact proof y z
    · rw [put_distinct s b a (Ne.symm same) y z]
      exact proof z y
  · simp only [eval_imp, eval_equal, eval_mem]
    exact fun h mem => h ▸ mem
  · simp only [eval_imp, eval_existential irrefl, eval_all]
    rintro ⟨v, h⟩
    simpa only [put_same, put_current] using h (s a)
  · simp only [eval_imp, eval_equal]
    exact fun ax bx => ax.symm.trans bx
  · simp only [eval_imp]
    intro h ac _
    exact Classical.byContradiction fun nc => nc (ac (h (fun hc => (nc hc).elim)))

def Subset {V : Type} (E : V → V → Prop) (a b : V) : Prop :=
  ∀ x, E x a → E x b

structure BundleModel {V : Type} (E : V → V → Prop) : Prop where
  irrefl : ∀ x, ¬E x x
  empty : ∃ e, ∀ x, ¬E x e
  extensionality : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  container : ∀ a, ∃ box, E a box ∧ ∀ x, E x box →
    (∃ w, E w box ∧ ∀ y, Subset E y x → E y w) ∧ Subset E x box
  collect : ∀ (a b c : Nat) (s : Nat → V) (source : V),
    ∃ image, (∀ x y, E x source → Eval E (put (put s a x) b y) c →
      ∃ z, Eval E (put (put s a x) b z) c ∧ E z image) ∧
      ∀ y, E y image → ∃ x, Eval E (put (put s a x) b y) c

private theorem ax_conj (a b : Nat) : AX.conj (⟨imp, mem, all, equal, 1⟩ : AX.Constructors Nat) a b = conjunction a b := rfl

private theorem ax_conj_named (a b : Nat) : AX.conj constructors a b = conjunction a b := rfl

attribute [local irreducible] imp mem equal all existential conjunction tagged

private theorem eval_subset {V : Type} {E : V → V → Prop} (s : Nat → V)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) :
    Eval E s (AX.subset (⟨imp, mem, all, equal, 1⟩ : AX.Constructors Nat) c a b) ↔ Subset E (s a) (s b) := by
  change Eval E s (all c (imp (mem c a) (mem c b))) ↔ Subset E (s a) (s b)
  simp only [eval_all, eval_imp, eval_mem, Subset, put,
    ite_eq_right left, ite_eq_right right, ite_true]

private theorem extensionality_read {V : Type} {E : V → V → Prop} (s : Nat → V)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) :
    Eval E s ((AX.factors constructors a b c).extensionality) ↔
      (Subset E (s a) (s b) → Subset E (s b) (s a) → s a = s b) := by
  change Eval E s (imp (AX.subset constructors c a b) (imp (AX.subset constructors c b a) (equal a b))) ↔ _
  simp only [constructors]

  rw [eval_imp, eval_imp, eval_equal, eval_subset s left right, eval_subset s right left]

private theorem container_read {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) (apart : a ≠ b) (s : Nat → V) :
    Eval E s ((AX.factors constructors a b c).container) ↔
      ∃ box, E (s c) box ∧ ∀ x, E x box → (∃ w, E w box ∧ ∀ y, Subset E y x → E y w) ∧ Subset E x box := by
  simp only [AX.factors, ax_conj, ax_ex, constructors, eval_existential irrefl,
    eval_conjunction irrefl, eval_all, eval_imp, eval_mem, eval_subset _ left right,
    eval_subset _ right left, put, ite_eq_right left, ite_eq_right right, ite_eq_right left.symm,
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
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) : Valid E ((AX.factors constructors a b c).container) := by
  intro s
  obtain ⟨box, point, entries⟩ := M.container (s c)
  by_cases same : a = b
  · subst b
    simp only [AX.factors, ax_conj, ax_ex, constructors, eval_existential M.irrefl,
      eval_conjunction M.irrefl, eval_all, eval_imp, eval_mem, put, ite_eq_right left.symm, ite_true]
    exact ⟨box, fun x hx => (M.irrefl x hx).elim, point⟩
  · exact (container_read M.irrefl left right same s).mpr ⟨box, point, entries⟩

def Reads {V : Type} (E : V → V → Prop) (a b c : Nat) (s : Nat → V) (x y : V) : Prop :=
  Eval E (put (put s a x) b y) c

private theorem collection_read {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) (apart : a ≠ b) (s : Nat → V) :
    Eval E s ((AX.factors constructors a b c).collection) ↔
      ∃ image : V,
        (∀ x, E x (s b) → (∃ y, Reads E a b c s x y) → ∃ z, E z image ∧ Reads E a b c s x z) ∧
        ∀ y, E y image → ∃ x, Reads E a b c s x y := by
  simp only [AX.factors, ax_conj, ax_ex, constructors, eval_existential irrefl,
    eval_conjunction irrefl, eval_all, eval_imp, eval_mem]
  have unchanged (image x y : V) : Eval E (put (put (put s c image) a x) b y) c ↔ Reads E a b c s x y := by
    unfold Reads
    rw [put_distinct s c a left.symm, put_distinct (put s a x) c b right.symm]
    exact eval_fresh E c c (Nat.le_refl _) _ image
  have swapped (image x y : V) : Eval E (put (put (put s c image) b y) a x) c ↔ Reads E a b c s x y := by
    rw [put_distinct _ b a apart.symm]
    exact unchanged image x y
  simp only [put_same, unchanged, swapped]
  simp only [put, ite_eq_right left, ite_eq_right right,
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
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) : Valid E ((AX.factors constructors a b c).collection) := by
  intro s
  by_cases same : a = b
  · subst b
    simp only [AX.factors, ax_conj, ax_ex, constructors, eval_existential M.irrefl,
      eval_conjunction M.irrefl, eval_all, eval_imp, eval_mem]
    obtain ⟨empty, noMembers⟩ := M.empty
    refine ⟨empty, fun x hx => ?_, fun y hy => ?_⟩
    · exact (M.irrefl x (by simpa [put] using hx)).elim
    · exact (noMembers y (by simpa [put, left.symm] using hy)).elim
  · obtain ⟨image, covers, range⟩ := M.collect a b c s (s b)
    refine (collection_read M.irrefl left right same s).mpr ⟨image, ?_, range⟩
    rintro x inDomain ⟨y, atY⟩
    obtain ⟨z, atZ, inImage⟩ := covers x y inDomain atY
    exact ⟨z, inImage, atZ⟩

attribute [local irreducible] AX.factors constructors

private theorem bundle_fields {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (a b c : Nat) (s : Nat → V) :
    Eval E s (AX.oldBundle constructors (AX.factors constructors a b c)) ↔
      Eval E s ((AX.factors constructors a b c).container) ∧
      Eval E s ((AX.factors constructors a b c).extensionality) ∧
      (Eval E s ((AX.factors constructors a b c).vacuousMem) ∧
        Eval E s ((AX.factors constructors a b c).vacuousEq)) ∧
      Eval E s ((AX.factors constructors a b c).collection) := by
  let f := AX.factors constructors a b c
  change Eval E s (AX.oldBundle constructors f) ↔ _
  unfold AX.oldBundle
  rw [ax_conj_named, eval_conjunction irrefl]
  rw [ax_conj_named, eval_conjunction irrefl]
  rw [ax_conj_named, eval_conjunction irrefl]
  rw [ax_conj_named, eval_conjunction irrefl]

theorem bundle_valid {V : Type} {E : V → V → Prop} (M : BundleModel E)
    {a b c : Nat} (left : a ≠ c) (right : b ≠ c) : Valid E (AX.oldBundle constructors (AX.factors constructors a b c)) := by
  intro s
  apply (bundle_fields M.irrefl a b c s).mpr
  refine ⟨container_valid M left right s, ?_, ⟨?_, ?_⟩, collection_valid M left right s⟩
  · exact (extensionality_read s left right).mpr fun ab ba => M.extensionality _ _ fun z => ⟨ab z, ba z⟩
  · simp only [AX.factors, constructors, eval_imp, eval_all, eval_mem, put,
      ite_eq_right left, ite_eq_right right]
    exact fun proof _ => proof
  · simp only [AX.factors, constructors, eval_imp, eval_all, eval_equal, put,
      ite_eq_right left, ite_eq_right right]
    exact fun proof _ => proof

theorem guard_valid {V : Type} {E : V → V → Prop} (M : BundleModel E)
    (order : Bool) {a b c : Nat} (left : c ≠ a) (right : c ≠ b) :
    Valid E (axGuard constructors order a b c) := by
  have old := bundle_valid M left.symm right.symm
  cases order
  · exact old
  · intro s
    obtain ⟨container, ext, ⟨vacMem, vacEq⟩, collection⟩ :=
      (bundle_fields M.irrefl a b c s).mp (old s)
    simp only [axGuard, Bool.true_eq, if_true, AX.newBundle]
    rw [ax_conj_named, eval_conjunction M.irrefl]
    rw [ax_conj_named, eval_conjunction M.irrefl]
    rw [ax_conj_named, eval_conjunction M.irrefl]
    rw [ax_conj_named, eval_conjunction M.irrefl]
    exact ⟨⟨container, ext, vacEq⟩, collection, vacMem⟩

theorem bundle_container {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (valid : Valid E (AX.oldBundle constructors (AX.factors constructors 1 2 3))) (a : V) :
    ∃ box, E a box ∧ ∀ x, E x box → (∃ w, E w box ∧ ∀ y, Subset E y x → E y w) ∧ Subset E x box := by
  let s : Nat → V := fun _ => a
  have fields := (bundle_fields irrefl 1 2 3 s).mp (valid s)
  exact (container_read (E := E) irrefl (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide) s).mp fields.1

theorem bundle_extensionality {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (valid : Valid E (AX.oldBundle constructors (AX.factors constructors 1 2 3))) (x y : V) :
    (∀ z, E z x ↔ E z y) → x = y := by
  intro equivalent
  let s (i : Nat) := if i = 1 then x else y
  have fields := (bundle_fields irrefl 1 2 3 s).mp (valid s)
  have ext := (extensionality_read (E := E) s (by decide : (1 : Nat) ≠ 3) (by decide : (2 : Nat) ≠ 3)).mp fields.2.1
  simp only [s, ite_true,
    show (2 : Nat) ≠ 1 by decide, ite_false] at ext
  exact ext (fun z => (equivalent z).mp) (fun z => (equivalent z).mpr)

theorem bundle_collection {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    {c : Nat} (left : 1 ≠ c) (right : 2 ≠ c) (valid : Valid E (AX.oldBundle constructors (AX.factors constructors 1 2 c)))
    (s : Nat → V) :
    ∃ image : V,
      (∀ x, E x (s 2) → (∃ y, Reads E 1 2 c s x y) → ∃ z, E z image ∧ Reads E 1 2 c s x z) ∧
      ∀ y, E y image → ∃ x, Reads E 1 2 c s x y := by
  have fields := (bundle_fields irrefl 1 2 c s).mp (valid s)
  exact (collection_read irrefl left right (by decide) s).mp fields.2.2.2

theorem derives_valid {V : Type} {E : V → V → Prop} (M : BundleModel E)
    {choice rank : Nat} (hChoice : Valid E choice) (hRank : Valid E rank)
    {order : Bool} {f : Nat} (proof : Derives constructors 0 choice rank order f) :
    Valid E f := by
  induction proof with
  | zero => exact eval_zero E
  | choiceAx => exact hChoice
  | rankAx => exact hRank
  | head a b c x member =>
    apply heads_valid M.irrefl a b c x
    cases order
    · exact member
    · exact (AX.reorder_perm constructors a b c x).mem_iff.mp member
  | guard a b c left right => exact guard_valid M order left right
  | gen label _ ih =>
    simp only [constructors]
    exact fun s => (eval_all E s _ _).mpr fun v => ih (put s label v)
  | mp _ _ ha himp =>
    simp only [constructors] at himp
    exact fun s => (eval_imp E s _ _).mp (himp s) (ha s)

end I0_387.Source.AXSemantics
