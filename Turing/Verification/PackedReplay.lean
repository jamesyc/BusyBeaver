module

public import Turing.Machine.Packed
public meta import Turing.Machine.Packed
public meta import Lean.Elab.Tactic

namespace Turing.Verification

open Lean Meta Elab Tactic Turing.Machine.Packed

private meta def configExpr (c : Configuration) : Expr :=
  mkApp3 (mkConst ``Configuration.mk) (toExpr c.state) (toExpr c.left) (toExpr c.right)

private meta structure Segment where
  start : Configuration
  finish : Configuration
  steps : Nat
  proof : Expr

private meta def join (format machine : Expr) (left right : Segment) : Segment :=
  ⟨left.start, right.finish, left.steps + right.steps,
    mkAppN (mkConst ``join_run) #[format, machine, configExpr left.start, configExpr left.finish,
      configExpr right.finish, toExpr left.steps, toExpr right.steps, left.proof, right.proof]⟩

/-- A binary counter of adjacent segments. The head is the most recent segment.
Two blocks of equal size become one parent. The last chunk can be short. -/
private meta def pushBlock (format machine : Expr) (block : Segment) :
    List Segment → List Segment
  | [] => [block]
  | prev :: rest =>
    if prev.steps = block.steps then pushBlock format machine (join format machine prev block) rest
    else block :: prev :: rest

/-- Prove a closed packed run from the checkpoint in the goal. Native
evaluation proposes endpoints, and each chunk is checked by kernel reduction.
Append `balanced` to combine adjacent equal-sized chunks first. -/
elab "replay_segment " chunk:num balanced:(" balanced")? : tactic => do
  let bound := chunk.getNat
  if bound == 0 then throwErrorAt chunk "expected a positive chunk bound"
  liftMetaTactic fun goal => goal.withContext do
    let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq?
      | throwError "expected an equality of the form run machine steps start = some finish"
    unless lhs.isAppOfArity ``Turing.Machine.Packed.run 4 && rhs.isAppOfArity ``some 2 do
      throwError "expected an equality of the form run machine steps start = some finish"
    let #[format, machine, count, checkpoint] := lhs.getAppArgs | unreachable!
    let evaluate := mkApp2 (mkConst ``Turing.Machine.Packed.run) format machine
    let runChunk ← unsafe evalExpr (Nat → Configuration → Option Configuration)
      (← inferType evaluate) evaluate
    let steps ← unsafe evalExpr Nat (mkConst ``Nat) count
    let start ← unsafe evalExpr Configuration (mkConst ``Configuration) checkpoint
    let mut state := start
    let mut done := 0
    let zero : Segment := ⟨start, start, 0, ← mkEqRefl (← mkAppM ``some #[configExpr start])⟩
    let mut blocks : List Segment := []
    while done < steps do
      let size := min bound (steps - done)
      let some next := runChunk size state
        | throwError "machine halted before completing the chunk at offset {done}"
      let result ← mkAppM ``some #[configExpr next]
      let runExpr := mkApp2 evaluate (toExpr size) (configExpr state)
      let edge ← mkAuxTheorem (← mkEq runExpr result) (← mkEqRefl result)
      let segment : Segment := ⟨state, next, size, edge⟩
      if balanced.isSome then
        blocks := pushBlock format machine segment blocks
      else
        blocks := [join format machine (blocks.headD zero) segment]
      state := next
      done := done + size
    let finish := rhs.appArg!
    unless ← withTransparency .all (isDefEq finish (configExpr state)) do
      throwError "replay endpoint was {repr state}, which does not match the goal"
    let proof := match blocks.reverse with
      | [] => zero
      | first :: rest => rest.foldl (join format machine) first
    goal.assign proof.proof
    pure []

end Turing.Verification
