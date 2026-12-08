module
public import Turing.Machine.Tape.Symbolic
@[expose] public section

namespace Turing.Machine.Tape

open Turing.Machine.Packed

/-- Place a fixed mark past any leading symbolic blocks of marks. -/
def insertOne : List Atom → List Atom
  | .rep i :: xs => .rep i :: insertOne xs
  | xs => .bit true :: xs

theorem insertOne_pack (v) (xs : List Atom) :
    pack v (insertOne xs) = 2 * pack v xs + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | bit b => rfl
    | rep i => simp only [insertOne, pack, ih, ones_push]

def normalizeSide : List Atom → List Atom
  | [] => []
  | .bit true :: xs => insertOne (normalizeSide xs)
  | .bit false :: xs =>
    match normalizeSide xs with
    | [] => []
    | a :: as => .bit false :: a :: as
  | .rep i :: xs => .rep i :: normalizeSide xs

theorem normalizeSide_pack (v) (xs : List Atom) : pack v (normalizeSide xs) = pack v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | rep i => simp [normalizeSide, pack, ih]
    | bit b =>
      cases b with
      | true => simp [normalizeSide, pack, insertOne_pack, ih]
      | false =>
        cases he : normalizeSide xs with
        | nil => simp [normalizeSide, he, ← ih, pack]
        | cons a rest => simp [normalizeSide, he, ← ih, pack]

def samePose (x y : WordConfig) : Bool :=
  x.q == y.q && x.right == y.right &&
  normalizeSide x.rear == normalizeSide y.rear && normalizeSide x.front == normalizeSide y.front

theorem samePose_decode {x y} (ok : samePose x y = true) (v : Nat → Nat) :
    x.decode v = y.decode v := by
  simp only [samePose, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨qs, dirs⟩, rears⟩, fronts⟩ := ok
  simp only [WordConfig.decode, qs, dirs, ← normalizeSide_pack v x.rear,
    ← normalizeSide_pack v x.front, rears, fronts, normalizeSide_pack]

/-- A finite symbolic trace can be interpreted both on natural tapes and inside PA. -/
inductive Trace (stepConfig : WordConfig → Option WordConfig) : WordConfig → WordConfig → Prop
  | refl (a) : Trace stepConfig a a
  | step : stepConfig a = some b → Trace stepConfig a b
  | same : samePose a b = true → Trace stepConfig a b
  | trans : Trace stepConfig a b → Trace stepConfig b c → Trace stepConfig a c

/-- A symbolic trace with a first symbolic step. -/
def FirstTrace (stepConfig : WordConfig → Option WordConfig) (a b : WordConfig) : Prop := ∃ t, stepConfig a = some t ∧ Trace stepConfig t b

variable {stepConfig : WordConfig → Option WordConfig}

theorem FirstTrace.trace {a b} (h : FirstTrace stepConfig a b) : Trace stepConfig a b :=
  let ⟨_,e,p⟩ := h
  .trans (.step e) p

theorem FirstTrace.trans {a b c} (h : FirstTrace stepConfig a b) (t : Trace stepConfig b c) : FirstTrace stepConfig a c :=
  let ⟨u,e,p⟩ := h
  ⟨u,e,p.trans t⟩

theorem Trace.interpret {relation : WordConfig → WordConfig → Prop}
    (refl : ∀ c, relation c c)
    (step : ∀ {a b}, stepConfig a = some b → relation a b)
    (same : ∀ {a b}, samePose a b = true → relation a b)
    (trans : ∀ {a b c}, relation a b → relation b c → relation a c)
    {a b} (h : Trace stepConfig a b) : relation a b := by
  induction h with
  | refl => exact refl _
  | step h => exact step h
  | same h => exact same h
  | trans _ _ x y => exact trans x y

/-- Interpret a finite symbolic trace on the standard tape. -/
theorem Trace.realizes {format : RowFormat} {machine : Machine format}
    (sound : ∀ {a b}, stepConfig a = some b → Realizes machine a b)
    {a b} (h : Trace stepConfig a b) : Realizes machine a b :=
  h.interpret Realizes.refl sound
    (fun eq v => ⟨0, by rw [samePose_decode eq v]; rfl⟩) Realizes.trans

/-- Take at least one step and stop at the first selected configuration. -/
def replay (stepConfig : WordConfig → Option WordConfig) (stop : WordConfig → Bool) :
    Nat → WordConfig → Option WordConfig
  | 0, _ => none
  | fuel+1, c => do
    let t ← stepConfig c
    if stop t then some t else replay stepConfig stop fuel t

theorem replay_trace {stop n c t} (h : replay stepConfig stop n c = some t) :
    Trace stepConfig c t := by
  induction n generalizing c with
  | zero => simp [replay] at h
  | succ n ih =>
    cases hs : stepConfig c with
    | none => simp [replay, hs] at h
    | some s =>
      cases done : stop s with
      | true =>
        have eq : s = t := by simpa [replay, hs, done] using h
        subst t
        exact .step hs
      | false => exact .trans (.step hs) (ih (by simpa [replay, hs, done] using h))

def runLocal (stepConfig : WordConfig → Option WordConfig) (stop : WordConfig → Bool) : Nat → WordConfig → Option WordConfig
  | 0, _ => none
  | n+1, c => if stop c then some c else (stepConfig c).bind (runLocal stepConfig stop n)

theorem runLocal_trace
    (frameStep : ∀ {a b}, stepConfig a = some b → ∀ l r, stepConfig (extend a l r) = some (extend b l r))
    {stop n c out} (h : runLocal stepConfig stop n c = some out) (l r) :
    Trace stepConfig (extend c l r) (extend out l r) := by
  induction n generalizing c with
  | zero => simp [runLocal] at h
  | succ n ih =>
    cases done : stop c with
    | true => simp [runLocal,done] at h; subst_vars; exact .refl _
    | false =>
      cases e : stepConfig c with
      | none => simp [runLocal,done,e] at h
      | some u => exact .trans (.step (frameStep e l r)) (ih (by simpa [runLocal,done,e] using h))

end Turing.Machine.Tape
