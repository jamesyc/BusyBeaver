module
import Lean

open Lean

/-! Inspect every exported declaration of the requested components. There is no
curated facade: a consumer may import any component. Lean 4.36 records transitive
axioms in exportedAxiomsExt before erasing theorem bodies; loadExts is essential. -/

private def strings (xs : Array String) : Json := .arr (xs.map Json.str)

/-- Emit structurally equal subexpressions once. Children are encoded before their
parents and the root is last. The table does not depend on pointer sharing. -/
private structure TypeEncoding where
  seen : ExprStructMap Nat := {}
  nodes : Array Json := #[]

private partial def encodeExpr (expr : Expr) : StateM TypeEncoding Nat := do
  let key : ExprStructEq := ⟨expr⟩
  if let some index := (← get).seen[key]? then
    return index
  let child : Expr → StateM TypeEncoding Json := fun e => return toJson (← encodeExpr e)
  let reprJson := fun {α} [Repr α] (value : α) => Json.str (reprStr value)
  let node : Array Json ← match expr with
    | .bvar i => pure #["bvar", toJson i]
    | .fvar id => pure #["fvar", reprJson id.name]
    | .mvar id => pure #["mvar", reprJson id.name]
    | .sort level => pure #["sort", reprJson level]
    | .const name levels => pure #["const", reprJson name, reprJson levels]
    | .app fn arg => pure #["app", ← child fn, ← child arg]
    | .lam name domain body binder =>
      pure #["lam", reprJson name, ← child domain, ← child body, reprJson binder]
    | .forallE name domain body binder =>
      pure #["forall", reprJson name, ← child domain, ← child body, reprJson binder]
    | .letE name type value body nonDep =>
      pure #["let", reprJson name, ← child type, ← child value, ← child body, toJson nonDep]
    | .lit literal => pure #["literal", reprJson literal]
    | .mdata metadata body => pure #["metadata", reprJson metadata, ← child body]
    | .proj name index target => pure #["projection", reprJson name, toJson index, ← child target]
  let index := (← get).nodes.size
  modify fun state => { nodes := state.nodes.push (.arr node), seen := state.seen.insert key index }
  return index

private def contract (mod : Name) (env : Environment) : CoreM Json := do
  let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
  let mut declarations := #[]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for info in env.header.moduleData[idx.toNat]!.constants do
    if (`Turing).isPrefixOf info.name then
      let axioms ← collectAxioms info.name
      let unexpected := axioms.filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "{mod}: {info.name} uses forbidden axioms {unexpected}"
      let privateDependencies := info.type.getUsedConstants.filter fun name =>
        name.toString.startsWith "_private."
      declarations := declarations.push <| Json.mkObj [
        ("name", .str info.name.toString),
        ("universes", strings (info.levelParams.toArray.map Name.toString)),
        ("type", .arr ((encodeExpr info.type).run {}).2.nodes),
        ("axioms", strings (axioms.map Name.toString)),
        ("private_type_dependencies", strings (privateDependencies.map Name.toString))]
  let aliases := (aliasExtension.getModuleEntries env idx).map fun (alias, target) =>
    Json.mkObj [("name", .str alias.toString), ("target", .str target.toString)]
  return Json.mkObj [("module", .str mod.toString),
    ("declarations", .arr declarations), ("aliases", .arr aliases)]

public unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Usage: lake env lean --run .github/checks/ModuleContracts.lean MODULE ..."
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modules := args.toArray.map String.toName
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true) (level := .exported)
  for mod in modules do
    let record ← (contract mod env).toIO' { fileName := "<module-contracts>", fileMap := default } { env }
    IO.println record.compress
  return 0
