/-
Adapted from Turing.Calculus.CGB2.Enumerator; the private upstream proof-word
lemmas must be specialized to the new AX stack before they can be reused.
Copyright (c) 2026 Google LLC. Released under Apache 2.0.
-/
module
public import Turing.Calculus.CGB2.BeforeAX.StackMacros
@[expose] public section

/-! # Compile derivations of the extended calculus to finite command words

Four extra axioms change the stack-extension counts and the GEN cleanup.
This proof keeps arbitrary stack tails and registers symbolic throughout.
-/

namespace Turing.Calculus.CGB2.BeforeAX
open Turing.Calculus.CGB2

def StackExtension : Nat → Nat → Nat → Prop
  | 0, out, original => out = original
  | k + 1, out, original => ∃ x rest, out = cPair x rest ∧ StackExtension k rest original

theorem extension_zero (W : Nat) : StackExtension 0 W W := rfl

theorem extension_cons {k out original : Nat} (x : Nat)
    (h : StackExtension k out original) : StackExtension (k + 1) (cPair x out) original :=
  ⟨x, out, rfl, h⟩

def extraStack (E : ExtraAxioms) (W : Nat) : Nat :=
  cPair E.fourth (cPair E.third (cPair E.second (cPair E.first (cPair 0 W))))

theorem extraStack_ext (E : ExtraAxioms) (W : Nat) : StackExtension 5 (extraStack E W) W :=
  extension_cons _ (extension_cons _ (extension_cons _ (extension_cons _
    (extension_cons _ (extension_zero W)))))

def popRepeated : Nat → List CCmd
  | 0 => []
  | k + 1 => popWord ++ popRepeated k

variable {E : ExtraAxioms}

theorem popRepeated_ok (noncollision : E.first ≠ cI E.second 0) (k : Nat) :
    ∀ out original t d h : Nat, StackExtension k out original →
      ∃ d' h' : Nat, TailOk E (popRepeated k) ⟨t, out, d, h⟩ ⟨t, original, d', h'⟩ := by
  induction k with
  | zero =>
    intro out original t d h heq
    subst heq
    exact ⟨d, h, tailOk_nil _⟩
  | succ k ih =>
    intro out original t d h ⟨x, rest, heq, ext⟩
    subst heq
    obtain ⟨d', h', ran⟩ := ih rest original t 0 x ext
    exact ⟨d', h', tailOk_trans (popWord_ok noncollision t x rest d h) ran⟩

theorem popStack_ok (noncollision : E.first ≠ cI E.second 0)
    (k out x W t d h : Nat) (ext : StackExtension k out (cPair x W)) :
    TailOk E (popRepeated k ++ popWord) ⟨t, out, d, h⟩ ⟨t, W, 0, x⟩ := by
  obtain ⟨d', h', ran⟩ := popRepeated_ok noncollision k out (cPair x W) t d h ext
  exact tailOk_trans ran (popWord_ok noncollision t x W d' h')

/-- Set up the original AX parameters without changing its state-dependent parser. -/
theorem axSetup (E : ExtraAxioms) (a d h u : Nat) (hu : u ≤ d) :
    ∃ cs : List CCmd, ∀ W : Nat,
      let w0 := extraStack E W
      let w1 := cPair (cQ u 0) w0
      let w2 := cPair (cAxA7 a d h u) w1
      let w3 := cPair (cAxA2 d h) w2
      let w4 := cPair (cAxA5' a d h) w3
      let w5 := cPair (cAxA16 a d h) w4
      let t := if a ≠ d ∧ a ≠ h then cAxG a d h else 0
      TailOk E cs ⟨0, W, 0, 0⟩ ⟨t, w5, 0, 0⟩ := by
  by_cases hu0 : u = 0
  · subst hu0
    refine ⟨[.ax a d h], fun W => ?_⟩
    exact tailOk_cons_some (by simp [stepCmd, prepend, cStepCmd, extraStack]) (tailOk_nil _)
  · have hne : (0 : Nat) ≠ cI 0 u := by unfold cI; omega
    have hadd : u + (d - u) = d := by omega
    refine ⟨[.mp u, .ax a (d - u) h], fun W => ?_⟩
    refine tailOk_cons_some (y := ⟨0, W, u, 0⟩) (by simp [stepCmd, cStepCmd, hne]) ?_
    exact tailOk_cons_some (by simp [stepCmd, prepend, cStepCmd, extraStack, hadd]) (tailOk_nil _)

/-- A proof word works over every stack tail, leaving only a bounded stack extension. -/
def Compiles (E : ExtraAxioms) (formula : Nat) : Prop :=
  ∃ (cs : List CCmd) (k : Nat), ∀ W : Nat, ∃ out h : Nat,
    StackExtension k out W ∧ TailOk E cs ⟨0, W, 0, 0⟩ ⟨formula, out, 0, h⟩

theorem compiles_zero : Compiles E 0 :=
  ⟨[], 0, fun W => ⟨W, 0, extension_zero W, tailOk_nil _⟩⟩

/-- The axiom stack is kept as a list until the numerical encoding boundary. -/
def axiomEntries (E : ExtraAxioms) (a d h u : Nat) : List Nat :=
  [cAxA16 a d h, cAxA5' a d h, cAxA2 d h, cAxA7 a d h u,
    cQ u 0, E.fourth, E.third, E.second, E.first]

theorem extension_fold (xs : List Nat) (W : Nat) :
    StackExtension xs.length (xs.foldr cPair W) W := by
  induction xs with
  | nil => exact extension_zero W
  | cons x xs ih => exact extension_cons x ih

/-- Extract any entry from a finite stack prefix. The bottom zero keeps the
second SHIFT from discarding the unknown tail; arbitrary incoming top and hypothesis
registers are allowed, with an earlier legitimate halt still permitted. -/
theorem extract_entry {formula : Nat} (xs : List Nat) (member : formula ∈ xs) :
    ∃ cs k, ∀ W t h, ∃ out h', StackExtension k out W ∧
      TailOk E cs ⟨t, (xs ++ [0]).foldr cPair W, 0, h⟩ ⟨formula, out, 0, h'⟩ := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | later
    · cases xs with
      | nil => exact ⟨[.shift, .shift], 0, fun W t h =>
          ⟨W, 0, extension_zero W, tailOk_shift_step (tailOk_shift_step (tailOk_nil _))⟩⟩
      | cons y ys => exact ⟨[.shift, .shift], (ys ++ [0]).length, fun W t h =>
          ⟨(ys ++ [0]).foldr cPair W, y, extension_fold _ W,
            tailOk_shift_step (tailOk_shift_step (tailOk_nil _))⟩⟩
    · obtain ⟨cs, k, run⟩ := ih later
      refine ⟨.shift :: cs, k, fun W t h => ?_⟩
      obtain ⟨out, h', ext, tail⟩ := run W h x
      exact ⟨out, h', ext, tailOk_shift_step tail⟩

theorem compiles_entry (a d h u : Nat) (hu : u ≤ d) {formula : Nat}
    (member : formula ∈ axiomEntries E a d h u) : Compiles E formula := by
  obtain ⟨wax, runAX⟩ := axSetup E a d h u hu
  obtain ⟨cs, k, run⟩ := extract_entry (E := E) _ member
  refine ⟨wax ++ cs, k, fun W => ?_⟩
  obtain ⟨out, h', ext, tail⟩ := run W (if a ≠ d ∧ a ≠ h then cAxG a d h else 0) 0
  exact ⟨out, h', ext, tailOk_trans (runAX W) tail⟩

theorem compiles_a2 (d h : Nat) : Compiles E (cAxA2 d h) :=
  compiles_entry 0 d h 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_a5 (a d h : Nat) : Compiles E (cAxA5' a d h) :=
  compiles_entry a d h 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_a16 (a d h : Nat) : Compiles E (cAxA16 a d h) :=
  compiles_entry a d h 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_a7 (a d h u : Nat) (hu : u ≤ d) : Compiles E (cAxA7 a d h u) :=
  compiles_entry a d h u hu (by simp [axiomEntries])

theorem compiles_gate (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : Compiles E (cAxG a d h) := by
  obtain ⟨wax, hwax⟩ := axSetup E a d h 0 (Nat.zero_le d)
  refine ⟨wax, 10, fun W => ?_⟩
  refine ⟨cPair (cAxA16 a d h) (cPair (cAxA5' a d h) (cPair (cAxA2 d h)
      (cPair (cAxA7 a d h 0) (cPair (cQ 0 0) (extraStack E W))))), 0,
    extension_cons _ (extension_cons _ (extension_cons _ (extension_cons _
      (extension_cons _ (extraStack_ext E W))))), ?_⟩
  have hw := hwax W
  dsimp only at hw
  rw [ite_eq_left ⟨had, hah⟩] at hw
  exact hw

theorem Compiles.mp (noncollision : E.first ≠ cI E.second 0) {a b : Nat}
    (left : Compiles E (cI a b)) (right : Compiles E a) : Compiles E b := by
  obtain ⟨w₁, k₁, hw1⟩ := left
  obtain ⟨w₂, k₂, hw2⟩ := right
  refine ⟨w₁ ++ pushWord ++ w₂ ++ (popRepeated k₂ ++ popWord) ++ [.mp b] ++ pushWord ++
    [.shift, .shift], k₁, fun W => ?_⟩
  obtain ⟨W₁, h₁, ext1, run1⟩ := hw1 W
  obtain ⟨W₂, h₂, ext2, run2⟩ := hw2 (cPair (cI a b) W₁)
  refine ⟨W₁, 0, ext1, ?_⟩
  have hA := tailOk_trans run1 (pushWord_ok noncollision (cI a b) W₁ 0 h₁)
  have hB := tailOk_trans hA run2
  have hC := tailOk_trans hB (popStack_ok noncollision k₂ W₂ (cI a b) W₁ a 0 h₂ ext2)
  have hD : TailOk E [.mp b] ⟨a, W₁, 0, cI a b⟩ ⟨b, cPair 0 W₁, b, 0⟩ :=
    tailOk_cons_some (by simp [stepCmd, cStepCmd]) (tailOk_nil _)
  have hE := tailOk_trans hC hD
  have hF := tailOk_trans hE (pushWord_ok noncollision b (cPair 0 W₁) b 0)
  exact tailOk_trans hF (tailOk_shift_step (tailOk_shift_step (tailOk_nil _)))

theorem Compiles.gen (noncollision : E.first ≠ cI E.second 0) (d : Nat) {a : Nat}
    (old : Compiles E a) : Compiles E (cQ d a) := by
  obtain ⟨wa, ka, hwa⟩ := old
  let wq : List CCmd := [.shift, .ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift]
  let wpre : List CCmd := if d = 0 then wq else .mp d :: wq
  refine ⟨wa ++ pushWord ++ wpre ++ cleanupWord, ka, fun W => ?_⟩
  obtain ⟨W₁, h₁, ext1, run1⟩ := hwa W
  refine ⟨W₁, 0, ext1, ?_⟩
  have hA := tailOk_trans run1 (pushWord_ok noncollision a W₁ 0 h₁)
  have hq : TailOk E wq ⟨0, cPair a W₁, d, 0⟩
      ⟨cQ d a, cPair E.third (cPair E.second (cPair E.first (cPair 0 W₁))), 0, E.fourth⟩ := by
    refine tailOk_shift_step ?_
    refine tailOk_cons_some
      (y := ⟨if 0 ≠ d + 0 ∧ 0 ≠ a + 0 then cAxG 0 (d + 0) (a + 0) else 0,
        cPair (cAxA16 0 (d + 0) (a + 0))
          (cPair (cAxA5' 0 (d + 0) (a + 0))
            (cPair (cAxA2 (d + 0) (a + 0))
              (cPair (cAxA7 0 (d + 0) (a + 0) d)
                (cPair (cQ d a) (extraStack E W₁))))), 0, 0⟩) rfl ?_
    exact tailOk_shift_step (tailOk_shift_step (tailOk_shift_step
      (tailOk_shift_step (tailOk_shift_step (tailOk_shift_step (tailOk_nil _))))))
  have hpre : TailOk E wpre ⟨0, cPair a W₁, 0, 0⟩
      ⟨cQ d a, cPair E.third (cPair E.second (cPair E.first (cPair 0 W₁))), 0, E.fourth⟩ := by
    by_cases hd0 : d = 0
    · subst hd0; simpa [wpre] using hq
    · have hne : (0 : Nat) ≠ cI 0 d := by unfold cI; omega
      simp only [wpre, ite_eq_right hd0]
      exact tailOk_cons_some (y := ⟨0, cPair a W₁, d, 0⟩)
        (by simp [stepCmd, cStepCmd, hne]) hq
  exact tailOk_trans (tailOk_trans hA hpre) (generalization_cleanup noncollision d a W₁)

theorem compiles_fourth : Compiles E E.fourth :=
  compiles_entry 0 0 0 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_third : Compiles E E.third :=
  compiles_entry 0 0 0 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_second : Compiles E E.second :=
  compiles_entry 0 0 0 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_first : Compiles E E.first :=
  compiles_entry 0 0 0 0 (Nat.zero_le _) (by simp [axiomEntries])

theorem compiles_of_base (noncollision : E.first ≠ cI E.second 0)
    {formula : Nat} (proof : CGB2Proof formula) : Compiles E formula := by
  induction proof with
  | ax0 => exact compiles_zero
  | axA16 a d h => exact compiles_a16 a d h
  | axA5' a d h => exact compiles_a5 a d h
  | axA2 d h => exact compiles_a2 d h
  | axA7 a d h u hu => exact compiles_a7 a d h u hu
  | axG a d h had hah => exact compiles_gate a d h had hah
  | mp _ _ left right => exact Compiles.mp noncollision left right
  | gen d _ previous => exact Compiles.gen noncollision d previous

/-- Every derivation of the extended calculus has a uniform finite proof word. -/
theorem compiles_of_derives (noncollision : E.first ≠ cI E.second 0)
    {formula : Nat} (proof : Derives E formula) : Compiles E formula := by
  induction proof with
  | base proof => exact compiles_of_base noncollision proof
  | first => exact compiles_first
  | second => exact compiles_second
  | third => exact compiles_third
  | fourth => exact compiles_fourth
  | mp _ _ left right => exact Compiles.mp noncollision left right
  | gen d _ previous => exact Compiles.gen noncollision d previous

end Turing.Calculus.CGB2.BeforeAX
