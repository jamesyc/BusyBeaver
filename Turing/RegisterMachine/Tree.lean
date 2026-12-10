/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Adapted from the upstream Cryptids parametric binary-tree program resolver.
The original MIT notice is preserved in the Cryptids port's license records.
-/
module

public import Turing.RegisterMachine.Program
public import Turing.RegisterMachine.Bypass

/-! Resolve a finite binary tree with structured jumps to a native register program. -/

@[expose] public section

namespace Turing.RegisterMachine

/-- Primitive leaf instruction in a structured binary-tree program
with fused increment and clear forms. -/
inductive DAGPrim (R : Nat) : Type where
  | inc (reg : Fin R)
  | dec (reg : Fin R)
  | clrDec (reg : Fin R)
  | breakTo (depth : Nat)
  | continueTo (depth : Nat)
  | incContinue (reg : Fin R) (depth : Nat)
  | incBreak (reg : Fin R) (depth : Nat)
  | decCont1 (reg : Fin R)
  | jmpSib
  | jmpLR
  | jmpRZ
  | halt
  deriving DecidableEq, Repr

/-- A logical binary program tree with cached leaf counts. -/
inductive ProgramTree (R : Nat) : Type where
  | leaf (op : DAGPrim R)
  | node (leafCount : Nat) (left right : ProgramTree R)
  deriving DecidableEq, Repr

/-- Compatibility name for the logical tree accepted by the resolver. -/
abbrev DAGTree := ProgramTree

namespace DAGTree

export ProgramTree (leaf node)

def size {R : Nat} : DAGTree R → Nat
  | .leaf _ => 1
  | .node n _ _ => n

def primValid {R : Nat} : DAGPrim R → Bool
  | .inc _ | .dec _ | .clrDec _ | .decCont1 _ | .jmpSib | .jmpLR | .jmpRZ | .halt => true
  | .breakTo d | .continueTo d | .incContinue _ d | .incBreak _ d => 0 < d

def wellFormed {R : Nat} : DAGTree R → Bool
  | .leaf op => primValid op
  | .node n l r => (n == size l + size r) && wellFormed l && wellFormed r

def nthSiteAux {R : Nat} (t : DAGTree R) (i : Nat) (revPre : List Bool) :
    Option (List Bool × DAGPrim R) :=
  match t with
  | .leaf op => if i = 0 then some (revPre.reverse, op) else none
  | .node _ l r =>
    if i < size l then nthSiteAux l i (false :: revPre)
    else nthSiteAux r (i - size l) (true :: revPre)

def nthSite {R : Nat} (t : DAGTree R) (i : Nat) : Option (List Bool × DAGPrim R) :=
  t.nthSiteAux i []

def locate {R : Nat} (t : DAGTree R) (path : List Bool) (base : Nat := 0) : Option Nat :=
  match path, t with
  | [], _ => some base
  | _, .leaf _ => if path.all (!·) then some base else none
  | false :: p, .node _ l _ => locate l p base
  | true :: p, .node _ l r => locate r p (base + size l)

def succPathRev : List Bool → Option (List Bool)
  | [] => none
  | false :: p => some (true :: p)
  | true :: p => (succPathRev p).map (false :: ·)

def succPath (path : List Bool) : Option (List Bool) :=
  (succPathRev path.reverse).map List.reverse

def cutPathRev (edge : Bool) : Nat → List Bool → Option (List Bool)
  | 0, p => some p
  | _ + 1, [] => none
  | d + 1, b :: p => if b = edge then cutPathRev edge d p else cutPathRev edge (d + 1) p

def cutPath (path : List Bool) (edge : Bool) (depth : Nat) : Option (List Bool) :=
  (cutPathRev edge depth path.reverse).map List.reverse

def afterPath {R : Nat} (t : DAGTree R) (path : List Bool) : Option Nat :=
  (succPath path).bind (t.locate ·)

/-- Resolve site `i < t.size` of `t` into a concrete `Instruction (Fin R) (Fin t.size)` (with `physReg` mapping). -/
def resolveSite {R : Nat} (t : DAGTree R) (physReg : Fin R → Fin R)
    (site : List Bool × DAGPrim R) : Option (Instruction (Fin R) (Fin t.size)) :=
  let (path, op) := site
  let mkFin (k : Nat) : Option (Fin t.size) := if h : k < t.size then some ⟨k, h⟩ else none
  match op with
  | .inc r => (t.afterPath path).bind fun k => (mkFin k).map (.inc (physReg r))
  | .dec r =>
    (cutPath path false 1).bind fun scope =>
    (t.afterPath scope).bind fun z =>
    (t.afterPath path).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .clrDec r =>
    (t.afterPath path).bind fun z =>
    (t.locate path).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .breakTo d =>
    (cutPath path false d).bind fun scope =>
    (t.afterPath scope).bind fun k => (mkFin k).map .jmp
  | .continueTo d =>
    (cutPath path true d).bind fun scope =>
    (t.locate scope).bind fun k => (mkFin k).map .jmp
  | .incContinue r d =>
    (cutPath path true d).bind fun scope =>
    (t.locate scope).bind fun k => (mkFin k).map (.inc (physReg r))
  | .incBreak r d =>
    (cutPath path false d).bind fun scope =>
    (t.afterPath scope).bind fun k => (mkFin k).map (.inc (physReg r))
  | .decCont1 r =>
    (cutPath path true 2).bind fun zScope =>
    (t.afterPath zScope).bind fun z =>
    (cutPath path true 1).bind fun nzScope =>
    (t.locate nzScope).bind fun nz =>
    (mkFin z).bind fun zF =>
    (mkFin nz).map fun nzF => .decNZ (physReg r) zF nzF
  | .jmpSib =>
    if path.getLast? == some false then
      (t.locate (path.dropLast ++ [true])).bind fun k => (mkFin k).map .jmp
    else none
  | .jmpLR =>
    if !path.isEmpty then
      (t.locate (path.dropLast ++ [false, true])).bind fun k => (mkFin k).map .jmp
    else none
  | .jmpRZ =>
    if path.getLast? == some true then
      (cutPath path.dropLast true 1).bind fun scope =>
      (t.afterPath scope).bind fun k => (mkFin k).map .jmp
    else none
  | .halt => some .halt

/-- Look up a path without conflating a missing leaf with the root path. -/
def sitePath? {R : Nat} (t : DAGTree R) (pc : Nat) : Option (List Bool) :=
  (t.nthSite pc).map Prod.fst

/-- Extract the binary tree path, using the root path for a missing site. -/
def sitePath {R : Nat} (t : DAGTree R) (pc : Fin t.size) : List Bool :=
  (t.sitePath? pc.val).getD []

/-- Read and resolve a leaf. An explicit halt returns `some .halt`. -/
def instruction? {R : Nat} (t : DAGTree R) (physReg : Fin R → Fin R) (pc : Nat) :
    Option (Instruction (Fin R) (Fin t.size)) :=
  (t.nthSite pc).bind (t.resolveSite physReg)

/-- Raw total semantics. A missing or unresolved site defaults to halt.
Use the checked compilation API for evidence that a site resolves. -/
def program {R : Nat} (t : DAGTree R) (physReg : Fin R → Fin R) : Program (Fin R) (Fin t.size) :=
  fun pc => (t.instruction? physReg pc.val).getD .halt

/-- First error encountered while checking a structured register program. -/
inductive ResolutionError where
  | malformedTree
  | missingSite (pc : Nat)
  | unresolved (pc : Nat) (path : List Bool)
  deriving DecidableEq, Repr

/-- Check cached counts and primitive depths, then resolve the selected sites in PC order.
The default checks the whole program. Reachability of a selected set is a separate obligation. -/
def resolutionError? {R : Nat} (t : DAGTree R) (selected : Fin t.size → Bool := fun _ => true) :
    Option ResolutionError :=
  if t.wellFormed then
    (List.finRange t.size).findSome? fun pc =>
      if selected pc && (t.instruction? id pc.val).isNone then
        some (match t.sitePath? pc.val with
          | none => .missingSite pc.val
          | some path => .unresolved pc.val path)
      else none
  else some .malformedTree

/-- Inline `CLR` variant of `program`: when `.continueTo 1` is the right sibling of `.dec r`,
shortcut the jump to `.dec r`'s body. -/
def inlineProgram {R : Nat} (t : DAGTree R) (physReg : Fin R → Fin R) : Program (Fin R) (Fin t.size) :=
  fun pc =>
    let ins := t.program physReg pc
    match ins with
    | .jmp i =>
      if _h : i.val + 1 = pc.val then
        match t.nthSite i.val, t.nthSite pc.val with
        | some (p0, .dec _), some (p1, .continueTo 1) =>
          if p0.length == p1.length && p0.dropLast == p1.dropLast &&
              p0.getLast? == some false && p1.getLast? == some true then
            t.program physReg i
          else ins
        | _, _ => ins
      else ins
    | _ => ins

/-- Register mapping commutes with resolving a site. -/
theorem resolveSite_map {R : Nat} (t : DAGTree R) (p : Fin R → Fin R)
    (site : List Bool × DAGPrim R) :
    t.resolveSite p site = (t.resolveSite id site).map (Instruction.map p id) := by
  rcases site with ⟨path, op⟩
  cases op <;> simp [resolveSite, Option.map_bind, Function.comp_def, Instruction.map,
    apply_ite] <;> split <;> simp_all

/-- The diagnostic passes exactly when the tree is well formed and each selected leaf resolves.
This form also accepts certificates proved in smaller ranges. -/
theorem resolutionError?_eq_none_iff {R : Nat} (t : DAGTree R) (selected : Fin t.size → Bool) :
    t.resolutionError? selected = none ↔ t.wellFormed = true ∧
      ∀ pc : Fin t.size, selected pc = true → (t.instruction? id pc.val).isSome = true := by
  unfold resolutionError?
  cases hw : t.wellFormed with
  | false => simp
  | true =>
    simp only [ite_true, true_and, List.findSome?_eq_none_iff, List.mem_finRange, true_implies]
    constructor
    · intro checked pc active
      have valid := checked pc
      cases h : t.instruction? id pc.val <;> simp_all
    · intro resolved pc
      cases active : selected pc with
      | false => simp
      | true =>
        obtain ⟨instruction, h⟩ := Option.isSome_iff_exists.mp (resolved pc active)
        simp [h]

/-- Every selected site resolves to its compiled instruction under any register map. -/
theorem instruction?_of_checked {R : Nat} {t : DAGTree R} {selected : Fin t.size → Bool}
    (checked : t.resolutionError? selected = none) (p : Fin R → Fin R)
    (pc : Fin t.size) (hpc : selected pc = true) :
    t.instruction? p pc.val = some (t.program p pc) := by
  have resolved := ((t.resolutionError?_eq_none_iff selected).mp checked).2 pc hpc
  cases hs : t.nthSite pc.val with
  | none => simp [instruction?, hs] at resolved
  | some site =>
    cases hr : t.resolveSite id site with
    | none => simp [instruction?, hs, hr] at resolved
    | some ins => simp [program, instruction?, hs, resolveSite_map t p, hr]

/-- Resolve before or after applying the register map. -/
theorem program_map {R : Nat} (t : DAGTree R) (p : Fin R → Fin R) (pc : Fin t.size) :
    t.program p pc = (t.program id pc).map p id := by
  unfold program instruction?
  cases t.nthSite pc.val with
  | none => rfl
  | some site =>
    simp only [Option.bind_some, resolveSite_map t p]
    cases t.resolveSite id site <;> rfl

private theorem decrement_ne_jump {R : Nat} (t : DAGTree R) (p : Fin R → Fin R)
    (pc : Fin t.size) {path : List Bool} {r : Fin R}
    (h : t.nthSite pc.val = some (path, .dec r)) (j : Fin t.size) :
    t.program p pc ≠ .jmp j := by
  simp only [program, instruction?, h, Option.bind_some, resolveSite]
  intro hx
  rcases Option.getD_eq_iff.mp hx with h | ⟨_, e⟩
  · simp [Option.bind_eq_some_iff] at h
  · cases e

/-- Each inlined jump enters a decrement leaf, so the existing native bypass
theorem applies to the resolved program. -/
theorem inline_bypasses {R : Nat} (t : DAGTree R) (p : Fin R → Fin R) :
    Bypasses (t.program p) (t.inlineProgram p) := by
  intro pc
  unfold inlineProgram
  dsimp only
  split
  next dst jump =>
    split
    next adjacent =>
      split
      next _ _ _ dec _ =>
        split
        · exact Or.inr ⟨dst, jump, rfl, decrement_ne_jump t p dst dec⟩
        · exact Or.inl rfl
      next => exact Or.inl rfl
    next => exact Or.inl rfl
  next => exact Or.inl rfl

end DAGTree

namespace ProgramTree

export DAGTree (size wellFormed nthSiteAux nthSite sitePath? sitePath locate resolveSite afterPath
  instruction? program ResolutionError resolutionError? resolutionError?_eq_none_iff instruction?_of_checked
  resolveSite_map program_map inlineProgram inline_bypasses)

/-- Construct an internal node with the correct cached leaf count. -/
def branch {R : Nat} (left right : ProgramTree R) : ProgramTree R :=
  .node (left.size + right.size) left right

@[simp] theorem branch_size {R : Nat} (left right : ProgramTree R) :
    (branch left right).size = left.size + right.size := rfl

@[simp] theorem branch_wellFormed {R : Nat} (left right : ProgramTree R) :
    (branch left right).wellFormed = (left.wellFormed && right.wellFormed) := by
  simp [branch, DAGTree.wellFormed]

end ProgramTree
end Turing.RegisterMachine
