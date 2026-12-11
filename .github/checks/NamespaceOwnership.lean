module
public import Lean

open Lean

elab "ownershipSourceFile" : term => return mkStrLit (← getFileName)

private def libraryModules : IO (Array Name) := do
  let mut modules := #[]
  for path in ← System.FilePath.walkDir "Turing" do
    if path.extension == some "lean" then
      modules := modules.push (← moduleNameOfFileName path none)
  if modules.isEmpty then throw <| IO.userError "No Turing modules found"
  return modules.qsort (fun a b => a.toString < b.toString)

private def dependencyParent? (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name.getPrefix
  let owner := env.header.moduleNames[idx.toNat]!
  guard (!(`Turing).isPrefixOf owner)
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

/-- Audit only the public olean of each selected module, including its export aliases. -/
private unsafe def auditBatch (modules : Array Name) : IO UInt32 := do
  let env ← importModules (modules.map ({ module := · })) {} (level := .exported)
  let mut errors := #[]
  let mut candidates := #[]
  let mut owners := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"Missing module {mod}"
    for (alias, target) in aliasExtension.getModuleEntries env idx do
      if !(`Turing).isPrefixOf alias then
        errors := errors.push s!"{mod} exports {alias} as an alias of {target}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      let ownPrivate := decl.name.toString.startsWith s!"_private.{mod}."
      if !(`Turing).isPrefixOf decl.name && !ownPrivate then
        if let some owner := dependencyParent? env decl.name then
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

/-- With no arguments, audit every Turing module. Each child process releases its
imported environment before the next batch begins. -/
public unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules ← if args.isEmpty then libraryModules else pure (args.toArray.map String.toName)
  let batchSize := 48
  if modules.size ≤ batchSize then return ← auditBatch modules
  let lean ← IO.appPath
  let mut failed := false
  for i in [:((modules.size + batchSize - 1) / batchSize)] do
    let batch := modules.extract (i * batchSize) ((i + 1) * batchSize)
    let result ← IO.Process.output {
      cmd := lean.toString
      args := #["-j1", "--run", ownershipSourceFile] ++ batch.map Name.toString
    }
    if result.exitCode != 0 then
      IO.eprint result.stderr
      IO.eprintln s!"Namespace ownership batch beginning with {batch[0]!} exited with code {result.exitCode}."
      failed := true
  if failed then return 1
  IO.println s!"Checked public declarations and export aliases of {modules.size} modules."
  return 0
