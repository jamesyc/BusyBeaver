/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import Turing.Arithmetic.BetaTraces
public import Turing.RegisterMachine.Basic

/-! Internal register states, steps, and traces in a first-order PA model. -/

@[expose] public section

namespace Turing.Arithmetic.Model

open _root_.FirstOrder _root_.FirstOrder.Language


section RMArith

/-- Register-machine state whose register contents live in an arbitrary `L_arith`-structure `A`. -/
structure ArithRMState (A : Type*) (R P : ℕ) where
  pc : Fin P
  regs : Fin R → A

/-- Interpret a standard register file in the arithmetic structure. -/
def ArithRMState.ofNat (A : Type*) [L_arith.Structure A] {R P : Nat}
    (s : Turing.RegisterMachine.State (Fin R) (Fin P)) : ArithRMState A R P :=
  ⟨s.pc, fun r => ofNatA A (s.regs r)⟩

/-- Pack a finite tuple `Fin n → A` into a single element of `A` using right-nested `cPairA`. -/
noncomputable def packFinA (A : Type*) [L_arith.Structure A] : {n : ℕ} → (Fin n → A) → A
  | 0, _ => zeroA A
  | _ + 1, f => cPairA A (f 0) (packFinA A (fun i => f i.succ))

/-- Unpack a finite tuple `Fin n → A` from a single element of `A` using `cFstA`/`cSndA`. -/
noncomputable def unpackFinA (A : Type*) [L_arith.Structure A] : (n : ℕ) → A → Fin n → A
  | 0, _ => Fin.elim0
  | n + 1, z => Fin.cons (cFstA A z) (unpackFinA A n (cSndA A z))

theorem pa_unpackFin_packFin {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) :
    ∀ {n : ℕ} (f : Fin n → A), unpackFinA A n (packFinA A f) = f := by
  intro n f
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpackFinA, packFinA, cFstA, pa_cUnpair_cPair hPA]
    · simp only [unpackFinA, packFinA, Fin.cons_succ, cSndA]
      rw [(Prod.ext_iff.mp (pa_cUnpair_cPair hPA (f 0) (packFinA A fun k => f k.succ))).2]
      exact congrFun (ih (fun k => f k.succ)) j

/-- Encode an `ArithRMState A R P` into a single element of `A` via `cPairA pc (packFinA regs)`. -/
noncomputable def encodeRMStateA (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (s : ArithRMState A R P) : A :=
  cPairA A (ofNatA A s.pc.val) (packFinA A s.regs)

theorem pa_encodeRMState_inj {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    {s₁ s₂ : ArithRMState A R P} (h : encodeRMStateA A s₁ = encodeRMStateA A s₂) : s₁ = s₂ := by
  have h1 := pa_cPair_inj hPA h
  have hpc : s₁.pc = s₂.pc := Fin.ext (pa_ofNat_inj hPA h1.1)
  have hregs : s₁.regs = s₂.regs := by
    have hu := congrArg (unpackFinA A R) h1.2
    simpa only [pa_unpackFin_packFin hPA] using hu
  cases s₁; cases s₂; cases hpc; subst hregs; rfl

/-- Single register-machine step relation in `A` (stuttering on `.halt`). -/
def ArithRMStep (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (s s' : ArithRMState A R P) : Prop :=
  match prog s.pc with
  | .halt => s' = s
  | .jmp tgt => s' = { pc := tgt, regs := s.regs }
  | .inc k nxt =>
    s' = { pc := nxt, regs := Turing.Store.set s.regs k (succA A (s.regs k)) }
  | .decNZ k zNxt nzNxt =>
    (s.regs k = zeroA A ∧ s' = { pc := zNxt, regs := s.regs }) ∨
    (∃ r' : A, s.regs k = succA A r' ∧
      s' = { pc := nzNxt, regs := Turing.Store.set s.regs k r' })

/-- Single register-machine step on `encodeRMStateA` codes inside `A`. -/
def ArithRMStepCode (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (z z' : A) : Prop :=
  ∃ s s' : ArithRMState A R P,
    z = encodeRMStateA A s ∧ z' = encodeRMStateA A s' ∧ ArithRMStep A prog s s'

/-- `k`-step `β`-sequence reachability for `prog` from `s₀` to `sₖ` inside `A`. -/
def ArithRMReaches (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (k a b : A) (s₀ sₖ : ArithRMState A R P) : Prop :=
  Turing.Arithmetic.BetaTraces.Trace (ArithRMStepCode A prog) k a b
    (encodeRMStateA A s₀) (encodeRMStateA A sₖ)

/-- `prog` reaches a `.halt` instruction from `s₀` along a `β`-coded trajectory of length `k` in
`A`. -/
def ArithRMHalts (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) (s₀ : ArithRMState A R P) : Prop :=
  ∃ (k a b : A) (sₖ : ArithRMState A R P),
    ArithRMReaches A prog k a b s₀ sₖ ∧ prog sₖ.pc = .halt

theorem arithRMStep_single_step {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    (prog : Turing.RegisterMachine.Program (Fin R) (Fin P)) {s₀ s₁ : ArithRMState A R P} (h : ArithRMStep A prog s₀ s₁) :
    ∃ a b : A, ArithRMReaches A prog (ofNatA A 1) a b s₀ s₁ := by
  exact Turing.Arithmetic.BetaTraces.single hPA ⟨s₀, s₁, rfl, rfl, h⟩

theorem arithRMReaches_trans {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : Nat}
    (p : Turing.RegisterMachine.Program (Fin R) (Fin P))
    {n a b m c d : A} {start middle finish : ArithRMState A R P}
    (first : ArithRMReaches A p n a b start middle)
    (last : ArithRMReaches A p m c d middle finish) :
    ∃ e f, ArithRMReaches A p (addA A n m) e f start finish :=
  Turing.Arithmetic.BetaTraces.trans hPA first last

end RMArith

end Turing.Arithmetic.Model
