/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.VM.TreeData
public import Turing.RegisterMachine.Tree.Tokens

/-! The axiom-generator token dictionary and its checked decoding from the concrete tree. -/

@[expose] public section

namespace ZF171.Enumeration.AxiomTokens

open Turing.RegisterMachine (DAGTree)
open ZF171.VM.TreeData

inductive AxAtom : Type
  | inc1 | p0 | ph | pd | pa | opI | unpH | a7Head | aToT | gate
  deriving DecidableEq, Repr

/-- The concrete subtree recognized as each axiom token. -/
def atomTree : AxAtom → DAGTree registerCount
  | .inc1 => .leaf (.inc ⟨1, by decide⟩)
  | .p0 => registerNode_59
  | .ph => registerNode_63
  | .pd => registerNode_69
  | .pa => registerNode_83
  | .opI => registerNode_75
  | .unpH => registerNode_79
  | .a7Head => registerNode_86
  | .aToT => registerNode_141
  | .gate => registerNode_148

def recognizeAxAtom (tree : DAGTree registerCount) : Option AxAtom :=
  [.inc1, .p0, .ph, .pd, .pa, .opI, .unpH, .a7Head, .aToT, .gate].find?
    fun atom => decide (atomTree atom = tree)

theorem recognizeAxAtom_sound {tree : DAGTree registerCount} {atom : AxAtom}
    (recognized : recognizeAxAtom tree = some atom) : atomTree atom = tree := by
  unfold recognizeAxAtom at recognized
  exact of_decide_eq_true (List.find?_some (p := fun a => decide (atomTree a = tree)) recognized)

def parseAxAtoms : DAGTree registerCount → Option (List AxAtom) :=
  DAGTree.tokenize recognizeAxAtom

theorem parseAxAtoms_ne_nil {t : DAGTree registerCount} {xs : List AxAtom}
    (hp : parseAxAtoms t = some xs) : xs ≠ [] :=
  DAGTree.tokenize_ne_nil (recognize := recognizeAxAtom) hp

def axTk1 : List AxAtom := [.ph, .pd, .opI, .inc1, .unpH, .pa, .pd, .opI, .a7Head, .pd, .pa,
    .opI, .ph, .pa, .opI, .opI, .opI]
def axTk2 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI]
def axTk3 : List AxAtom := [.ph, .pa, .opI, .inc1, .pd, .opI, .inc1, .ph, .pd, .opI, .inc1,
    .pa, .opI, .inc1, .opI]
def axTk4a : List AxAtom := [.pa, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pd, .opI, .ph,
    .opI, .inc1]
def axTk4b : List AxAtom := [.pd, .ph, .opI, .inc1, .p0, .inc1, .inc1, .opI, .pa, .opI,
    .opI]
def axTk5 : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .pd, .ph, .opI, .inc1, .inc1, .pa,
    .opI, .inc1, .opI]
def axTk6a : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .pa, .pd, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
def axTk6b : List AxAtom := [.ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI]
def axTk6c : List AxAtom := [.pd, .ph, .opI, .inc1, .inc1, .inc1, .opI]
def axTk7 : List AxAtom := [.pa, .pa, .pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1,
    .p0, .inc1, .inc1, .opI, .opI, .ph, .opI, .inc1]
def axTk8 : List AxAtom := [.pa, .ph, .pa, .opI, .inc1, .inc1, .pd, .pa, .opI, .inc1, .inc1,
    .opI, .pa, .opI, .inc1]
def axTk9 : List AxAtom := axTk7
def axTk10 : List AxAtom := [.opI, .pd, .opI, .inc1, .p0, .inc1, .inc1, .opI, .opI, .pd,
    .opI, .inc1]
def axTk11 : List AxAtom := [.pa, .ph, .opI, .inc1, .inc1, .opI, .ph, .opI, .inc1, .p0,
    .inc1, .inc1, .opI, .opI, .pa, .opI, .inc1, .opI, .opI, .p0, .inc1, .inc1, .opI, .aToT]

def axTokensBody : List AxAtom :=
  axTk1 ++ axTk2 ++ axTk3 ++ axTk4a ++ axTk4b ++ axTk5 ++ axTk6a ++ axTk6b ++ axTk6c ++
  axTk7 ++ axTk8 ++ axTk9 ++ axTk10 ++ axTk11

def axTokensGate : List AxAtom := axTokensBody ++ [.gate]

theorem parseAxAtoms_registerNode_164 : parseAxAtoms registerNode_164 = some axTokensGate := by
  decide +kernel

end ZF171.Enumeration.AxiomTokens
