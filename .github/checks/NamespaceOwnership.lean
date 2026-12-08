import Lean

open Lean

private def libraryModules : IO (Array Name) := do
  let mut modules := #[]
  for path in ← System.FilePath.walkDir "Turing" do
    if path.extension == some "lean" then
      modules := modules.push (← moduleNameOfFileName path none)
  if modules.isEmpty then throw <| IO.userError "No Turing modules found"
  return modules.qsort Name.quickLt

private def foundationParent? (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name.getPrefix
  let owner := env.header.moduleNames[idx.toNat]!
  guard ((`Foundation).isPrefixOf owner)
  return owner

/-- Check the signature against a helper Lean can produce from the dependency alone.
The public olean may erase theorem bodies. Its universe parameters and type survive. -/
private def isDependencyHelper (decl : ConstantInfo) : CoreM Bool := do
  let name := decl.name
  unless isReservedName (← getEnv) name do return false
  unless (← getEnv).contains name do
    try executeReservedNameAction name catch _ => return false
  let some original := (← getEnv).find? name | return false
  return original.levelParams == decl.levelParams && original.type == decl.type

/-- Audit only the public olean of each selected module, including its export aliases.
With no arguments, discover every module in the root Turing library. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules ← if args.isEmpty then libraryModules else pure (args.toArray.map String.toName)
  let env ← importModules (modules.map ({ module := · })) {} (level := .exported)
  let mut errors := #[]
  let mut candidates := #[]
  let mut owners := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"Missing module {mod}"
    for (alias, target) in aliasExtension.getModuleEntries env idx do
      if (`FFL).isPrefixOf alias then
        errors := errors.push s!"{mod} exports {alias} as an alias of {target}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      if (`FFL).isPrefixOf decl.name then
        if let some owner := foundationParent? env decl.name then
          if !owners.contains owner then owners := owners.push owner
          candidates := candidates.push (mod, decl)
        else
          errors := errors.push s!"{mod} declares {decl.name}"
  if !candidates.isEmpty then
    enableInitializersExecution
    let reference ← importModules (owners.map ({ module := · })) {} (loadExts := true)
    let check := do
      let mut failures := #[]
      for (mod, decl) in candidates do
        unless ← isDependencyHelper decl do
          failures := failures.push s!"{mod} declares {decl.name}"
      return failures
    errors := errors ++ (← check.toIO' { fileName := "<ownership>", fileMap := default } { env := reference })
  for msg in errors.qsort (· < ·) do IO.eprintln msg
  if !errors.isEmpty then return 1
  IO.println s!"Checked public declarations and export aliases of {modules.size} modules."
  return 0
