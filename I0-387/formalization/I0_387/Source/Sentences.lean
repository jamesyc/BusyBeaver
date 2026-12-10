module
public import I0_387.Source.ExtraWord

@[expose] public section

set_option linter.unusedSimpArgs false
namespace I0_387.Source
variable {U : Type} (E : U → U → Prop)

def subset (a b : U) := ∀ z, E z a → E z b
def graph (d g x y : U) := ∃ t, E t g ∧ E x t ∧ ∃ u, E u t ∧ E y u ∧ ¬E u d
def high (d x : U) := ∀ a, E a d → ∀ b, E b a → subset E b x
def stage (d : U) := ∃ l, E d l ∧ ∀ a, E a l → ∀ x, E x a → ∃ b, E b l ∧
  ∀ y, (E y x → E y b) ∧ (subset E y b → E y a)
def atomic (d k : U) := ∃ s, E s k ∧ ∀ g, E g s → ∀ x, E x d → ∀ y, E y d →
  ∀ z, E z d → ∀ w, E w d → graph E d g x y → graph E d g z w → (E x z ↔ E y w)
def predecessor (d f k : U) := ∀ t, E t k → ∃ s, E s k ∧ subset E f s ∧
  ∀ g, E g s → ∀ x, E x d → ∃ h, E h t ∧ subset E g h ∧
  (∃ y, E y d ∧ graph E d h y x) ∧ (∃ y, E y d ∧ graph E d h x y)
def total (d j : U) := ∀ x, E x d → ∃ y, E y d ∧ graph E d j x y
def moved (d j : U) := ∃ x, E x d ∧ ¬graph E d j x x ∧ high E d x
def extend (f j : U) := ∀ g, E g f → ∀ p, E p j → ∃ h, E h f ∧ E p h ∧ subset E g h
def upper (j : U) := ∀ p, E p j → ∀ q, E q j → ∃ h, E h j ∧ E p h ∧ E q h

variable (irr : ∀ x, ¬ E x x) (v : Nat → U)
include irr

omit irr in
private theorem negAll (α : Type) (f : α → Prop) : (¬∀ x, f x) ↔ ∃ x, ¬ f x :=
  Classical.not_forall

omit irr in
private theorem contraAll (α : Type) (p : α → Prop) (b : Prop) :
    ((∀ x, p x) → ¬b) ↔ (b → ∃ x, ¬p x) := by
  rw [← Classical.not_forall]
  exact ⟨fun h hb hp => h hp hb, fun h hp hb => h hb hp⟩

omit irr in
private theorem atomicTest (p q n : Prop) :
    (((q → p) → p ∧ ¬q) → n) ↔ (¬n → (p ↔ q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

macro "read_clause " u:ident hyp:ident : tactic => `(tactic|
  simp only [original, choice, allIn, noEdge, sub, neg, Named.eval, put, Nat.reduceEqDiff,
    ↓reduceIte, $hyp:ident, stage, subset, atomic, predecessor, total, moved, graph, high,
    extend, upper, imp_false, contraAll $u:ident, negAll $u:ident, atomicTest, Classical.not_imp, Classical.not_not, not_exists, not_and])

theorem stage_iff : original.stage.eval E v ↔ stage E (v 1) := by
  read_clause U irr

theorem atomic_iff : original.atomic.eval E v ↔ atomic E (v 1) (v 4) := by
  read_clause U irr

theorem predecessor_iff : original.predecessor.eval E v ↔ predecessor E (v 1) (v 0) (v 4) := by
  read_clause U irr

theorem total_iff : original.total.eval E v ↔ total E (v 1) (v 2) := by
  read_clause U irr

theorem noMove_iff : original.noMove.eval E v ↔ ¬ moved E (v 1) (v 2) := by
  read_clause U irr

theorem extend_iff : original.extend.eval E v ↔ extend E (v 0) (v 2) := by
  read_clause U irr

def choiceSpec := ∀ t a, (∀ x, E x t → ∃ y, E y t ∧ E x y ∧ subset E x y) →
  E a t → ∃ b, E a b ∧ subset E b t ∧ upper E b

theorem choice_iff : choice.eval E v ↔ choiceSpec E := by
  unfold choiceSpec
  read_clause U irr
  simp only [forall_and]

def env (d f k j : U) := put (put (put (put v 1 d) 0 f) 4 k) 2 j

theorem rank_iff (c : Clauses) : c.rank.eval E v ↔ ∃ d f k j,
    let w := env v d f k j
    c.stage.eval E w ∧ c.atomic.eval E w ∧ c.predecessor.eval E w ∧
    c.initial.eval E w ∧ c.total.eval E w ∧ c.extend.eval E w ∧ ¬c.noMove.eval E w := by
  simp only [Clauses.rank, Named.eval, neg, env, irr, imp_false, negAll U, Classical.not_imp]

def rankSpec (replaced : Bool) :=
  ∃ d f k j, stage E d ∧ atomic E d k ∧ predecessor E d f k ∧
    (if replaced then j = f else E d f) ∧ total E d j ∧
    (if replaced then upper E j else extend E f j) ∧ moved E d j

macro "finish_rank " e:ident h:ident : tactic => `(tactic|
  simp only [rank_iff $e:ident $h:ident, revised, stage_iff $e:ident $h:ident,
    atomic_iff $e:ident $h:ident, predecessor_iff $e:ident $h:ident, total_iff $e:ident $h:ident,
    extend_iff $e:ident $h:ident, noMove_iff $e:ident $h:ident, directed_iff $e:ident $h:ident,
    rankSpec, env, put, Nat.reduceEqDiff, ↓reduceIte, Classical.not_not, upper])

theorem rank392_iff : original.rank.eval E v ↔ rankSpec E false := by
  finish_rank E irr
  rfl

theorem rank387_iff : revised.rank.eval E v ↔ rankSpec E true := by
  finish_rank E irr
  rfl

end I0_387.Source
