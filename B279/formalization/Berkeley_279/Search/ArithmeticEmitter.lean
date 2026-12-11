/- Adapted from the symbolic literal-prefix execution for the Berkeley-279 search tree. -/
module
public import Berkeley_279.Search.ArithmeticMacros
public import Berkeley_279.Search.EmitterSimulation
public import Turing.Calculus.CGB2.BeforeAX.Internal.Arithmetic
public import Turing.Calculus.CGB2.Emitter.Arithmetic

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open Turing.Calculus.CGB2.RegisterLayout (registers)
open FirstOrder FirstOrder.Language
open Turing.RegisterMachine (DAGTree)
open Turing.RegisterMachine.ModelTree
open Turing.ModelMachine.Sigma1
open Berkeley_279.Search.TreeData

section
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Follow the left-sibling jump inserted before a fused implication/increment. -/
theorem subExecA_skipLeft {n : Nat} {right : DAGTree 9}
    {initial final : Fin 9 → A}
    (ran : SubExecA registerDAG A right initial .norm final) :
    SubExecA registerDAG A (.node n (.leaf .jmpSib) right) initial .norm final := by
  intro pref entry atNode located target exited
  obtain ⟨rightPC, rightLocated, _, _⟩ :=
    DAGTree.exitTarget_norm_append_false registerDAG_wellFormed pref atNode entry located
  have leftAt := (DAGTree.subtree_append_node registerDAG (.leaf .jmpSib) right n pref atNode).1
  have leftLocated := (DAGTree.locate_subtree_node registerDAG (.leaf .jmpSib) right n pref
    0 entry.val atNode located).1
  have jump : registerDAG.program id entry = .jmp rightPC := by
    rw [DAGTree.program_of_leaf registerDAG_wellFormed leftLocated leftAt]
    simp [DAGTree.resolveSite, rightLocated, rightPC.isLt]
  have first : ArithRMStep A arithmeticProgram ⟨entry, initial⟩ ⟨rightPC, initial⟩ := by
    simp [ArithRMStep, arithmeticProgram, jump]
  obtain ⟨a, b, reachFirst⟩ := arithRMStep_single_step hPA arithmeticProgram first
  obtain ⟨k, c, d, reachRight⟩ := ran (pref ++ [true]) rightPC
    (DAGTree.subtree_append_node registerDAG (.leaf .jmpSib) right n pref atNode).2 rightLocated target
    (by simpa only [DAGTree.exitTarget, DAGTree.afterPath_append_true] using exited)
  obtain ⟨e, f, reach⟩ := arithRMReaches_trans hPA arithmeticProgram reachFirst reachRight
  exact ⟨addA A (ofNatA A 1) k, e, f, reach⟩
end
end Berkeley_279.Search.ArithmeticTree

namespace Berkeley_279.Source
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1

variable {A : Type} [L_arith.Structure A]

open Turing.Calculus.CGB2.Emitter

variable (hPA : A ⊨ PA)
include hPA

omit hPA in
/-- The four exact syntax trees interpreted in the same arithmetic model as the search. -/
noncomputable def extraAxiomsA : Turing.Calculus.CGB2.BeforeAX.Internal.ExtraAxioms A :=
  ⟨(Formula.expr axiom1).evalA (fun _ => zeroA A), (Formula.expr axiom2).evalA (fun _ => zeroA A),
   (Formula.expr axiom3).evalA (fun _ => zeroA A), (Formula.expr axiom4).evalA (fun _ => zeroA A)⟩

theorem emitter_outputA (t w : A) :
    executeA operations ⟨t,w⟩ =
      ⟨(extraAxiomsA (A := A)).fourth,
        pairC A extraAxiomsA.third (pairC A extraAxiomsA.second
          (pairC A extraAxiomsA.first (pairC A t w)))⟩ := by
  let ρ : Nat → A := fun i => if i = 0 then t else w
  have execution := symbolic_soundA hPA ρ operations initialSymbolic
  rw [symbolic_output] at execution
  simpa only [ρ, initialSymbolic, expectedSymbolic, Registers.evaluateA, Expr.evalA, ite_true,
    ite_eq_right (by decide : ¬ (1 : Nat) = 0), evalA_pairExpr hPA, extraAxiomsA,
    evalA_formula_independent hPA _ _ (fun _ => zeroA A)] using execution.symm

end Berkeley_279.Source

namespace Berkeley_279.Search.Emitter
open Berkeley_279.Search.TreeData (registerDAG registerDAG_wellFormed)
open Turing.RegisterMachine.ModelTree
open Turing.Calculus.CGB2.Emitter
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
open Turing.RegisterMachine (DAGTree)
open Berkeley_279.Search.ArithmeticTree

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
noncomputable def registersA (np a d h pl : A) (r : Registers A) : Fin 9 → A :=
  Turing.Calculus.CGB2.RegisterLayout.registers np r.top r.stack a d h (zeroA A) (zeroA A) pl

theorem atom_runsA (atom : Atom) (np a d h pl : A) (r : Registers A) :
    SubExecA registerDAG A atom.tree (registersA np a d h pl r) .norm
      (registersA np a d h pl (executeA atom.operations r)) := by
  have increment (r : Registers A) :
      SubExecA registerDAG A (.leaf (.inc ⟨1, by decide⟩)) (registersA np a d h pl r) .norm
        (registersA np a d h pl (executeOpA .inc r)) := by
    change SubExecA registerDAG A _ _ .norm (Turing.RegisterMachine.write (registersA np a d h pl r) ⟨1, by decide⟩ (succA A ((registersA np a d h pl r) ⟨1, by decide⟩)))
    exact
      subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ (registersA np a d h pl r)
  cases atom with
  | push => exact dagNd_59_runsA hPA np r.top r.stack a d h pl
  | imp => exact dagNd_75_runsA hPA np r.top r.stack a d h pl
  | inc => exact increment r
  | impInc =>
    exact subExecA_skipLeft hPA
      (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (dagNd_75_runsA hPA np r.top r.stack a d h pl)
        (increment (executeOpA .imp r)))

theorem parsed_runsA {tree : DAGTree 9} {atoms : List Atom}
    (parsed : DAGTree.tokenize recognize tree = some atoms)
    (np a d h pl : A) (r : Registers A) :
    SubExecA registerDAG A tree (registersA np a d h pl r) .norm
      (registersA np a d h pl (executeA (operations atoms) r)) := by
  apply DAGTree.tokenize_induction (P := fun tree atoms => ∀ r : Registers A,
    SubExecA registerDAG A tree (registersA np a d h pl r) .norm
      (registersA np a d h pl (executeA (operations atoms) r))) recognize
      (fun {tree atom} found r => ?_) (fun {n left right xs ys} _ _ _ hl hr r => ?_) parsed r
  · rw [← recognize_sound found]
    simpa only [operations, List.flatMap_singleton] using atom_runsA hPA atom np a d h pl r
  · simpa only [operations, List.flatMap_append, executeA, List.foldl_append] using
      subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (hl r) (hr (executeA (operations xs) r))

theorem prefix_runsA (np t w a d h pl : A) :
    let E := Source.extraAxiomsA (A := A)
    SubExecA registerDAG A tree (Turing.Calculus.CGB2.RegisterLayout.registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (Turing.Calculus.CGB2.RegisterLayout.registers np E.fourth (pairC A E.third (pairC A E.second (pairC A E.first (pairC A t w))))
        a d h (zeroA A) (zeroA A) pl) := by
  have ran := parsed_runsA hPA tokens_parsed np a d h pl ⟨t,w⟩
  rw [tokens_binding, Source.emitter_outputA hPA] at ran
  exact ran

end Berkeley_279.Search.Emitter
