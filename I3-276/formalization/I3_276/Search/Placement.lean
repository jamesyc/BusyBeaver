module
public import I3_276.Search.Layout
@[expose] public section
namespace I3_276.Search

/-- A statement with a nonlocal exit can have any normal continuation. -/
inductive Exit where
  | jump
  | fall (pc : Nat)
  deriving DecidableEq, Inhabited, Repr

def Exit.accepts : Exit → Nat → Prop
  | .jump, _ => True
  | .fall j, k => j = k

def merge : Exit → Exit → Option Exit
  | .jump, b => some b
  | a, .jump => some a
  | .fall a, .fall b => if a = b then some (.fall a) else none

private theorem merge_accepts {a b e k} (h : merge a b = some e) (accept : e.accepts k) :
    a.accepts k ∧ b.accepts k := by
  cases a <;> cases b <;> cases e <;> simp_all [merge,Exit.accepts]

/-- Follow the physical instructions in source evaluation order. The two
branches must have a common fall-through address. A loop discovers its
back edge from the physical counter test. -/
def walk (c : Code) : Nat → Stmt → Nat → Option Exit
  | 0, _, _ => none
  | fuel+1, stmt, i => do
    match stmt with
    | .inc r =>
      let some (.inc t k) := c.row i | none
      if r = t ∧ r < 12 then some (.fall k) else none
    | .halt => if c.row i = some .halt then some .jump else none
    | .go l => if i = labelPC l then some .jump else none
    | .seq [] => some (.fall i)
    | .seq [p] => walk c fuel p i
    | .seq (p::q::ps) =>
      let .fall j ← walk c fuel p i | none
      walk c fuel (.seq (q::ps)) j
    | .branch r p q =>
      let some (.decNZ t b a) := c.row i | none
      if r = t ∧ r < 12 then merge (← walk c fuel p a) (← walk c fuel q b) else none
    | .loop r false p =>
      let some (.decNZ t k a) := c.row i | none
      let e ← walk c fuel p a
      if r = t ∧ r < 12 ∧ (e = .jump ∨ e = .fall i) then some (.fall k) else none
    | .loop r true p =>
      let .fall j ← walk c fuel p i | none
      let some (.decNZ t k a) := c.row j | none
      if r = t ∧ r < 12 ∧ a = i then some (.fall k) else none

theorem walk_sound {c fuel p i e k} (h : walk c fuel p i = some e) (accept : e.accepts k) :
    Layout c p i k := by
  induction fuel generalizing p i e k with
  | zero => simp [walk] at h
  | succ n ih =>
    cases p with
    | inc r =>
      simp only [walk] at h
      split at h <;> try contradiction
      rename_i t dst hit
      split at h <;> try contradiction
      obtain ⟨rfl,hr⟩ := ‹_ ∧ _›
      obtain rfl := Option.some.inj h
      exact accept ▸ Layout.inc hr hit
    | halt =>
      simp only [walk] at h
      split at h <;> try contradiction
      exact .halt ‹_›
    | go l =>
      simp only [walk] at h
      split at h <;> try contradiction
      exact ‹i = labelPC l› ▸ Layout.go
    | seq ps =>
      cases ps with
      | nil =>
        simp only [walk, Option.some.injEq] at h
        subst e
        exact accept ▸ Layout.nil
      | cons a ps =>
        cases ps with
        | nil => exact .cons (ih (by simpa only [walk] using h) accept) .nil
        | cons b tail =>
          cases one : walk c n a i with
          | none => simp [walk, one] at h
          | some ex =>
            cases ex with
            | jump => simp [walk,one] at h
            | fall j => exact .cons (ih one rfl) (ih (by simpa [walk,one] using h) accept)
    | branch r p q =>
      simp only [walk] at h
      split at h <;> try contradiction
      rename_i t b a atI
      split at h <;> try contradiction
      obtain ⟨rfl,hr⟩ := ‹_ ∧ _›
      cases left : walk c n p a with
      | none => simp [left] at h
      | some x =>
        cases right : walk c n q b with
        | none => simp [left,right] at h
        | some y =>
          have fits := merge_accepts (a := x) (b := y) (by simpa [left,right] using h) accept
          exact .branch hr atI (ih left fits.1) (ih right fits.2)
    | loop r post p =>
      cases post with
      | false =>
        simp only [walk] at h
        split at h <;> try contradiction
        rename_i t dst a atI
        cases ex : walk c n p a with
        | none => simp [ex] at h
        | some x =>
          simp only [ex,bind,Option.bind] at h
          split at h <;> try contradiction
          obtain ⟨rfl,hr,hx⟩ := ‹_ ∧ _ ∧ _›
          obtain rfl := Option.some.inj h
          have back : x.accepts i := by rcases hx with rfl | rfl <;> trivial
          exact accept ▸ Layout.loop hr atI (ih ex back)
      | true =>
        cases ex : walk c n p i with
        | none => simp [walk,ex] at h
        | some x =>
          cases x with
          | jump => simp [walk,ex] at h
          | fall j =>
            simp only [walk,ex,bind,Option.bind] at h
            split at h <;> try contradiction
            rename_i t dst a atJ
            split at h <;> try contradiction
            obtain ⟨rfl,hr,rfl⟩ := ‹_ ∧ _ ∧ _›
            obtain rfl := Option.some.inj h
            exact accept ▸ Layout.loop hr atJ (ih ex rfl)

def fits (c : Code) (p : Stmt) (i k : Nat) : Bool :=
  match walk c 512 p i with
  | none => false
  | some .jump => true
  | some (.fall j) => j == k

theorem fits_sound {c p i k} (h : fits c p i k = true) : Layout c p i k := by
  unfold fits at h
  split at h <;> try contradiction
  · exact walk_sound (e := .jump) ‹_› trivial
  · exact walk_sound (e := .fall _) ‹_› (beq_iff_eq.mp h)

end I3_276.Search
