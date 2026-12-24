module

import Lean

/-!
# Audit of all stored local declaration records

Because a declaration name can occur in more than one independently compiled
module while the merged environment retains a single entry, this post-build
audit scans the unmerged module records as well and inspects every body for
every reached name, including opaque bodies and recursor equations. It runs
independently of `scripts/Interface.lean` and never participates in proof
elaboration.
-/

open Lean

private def owned (m : Name) : Bool :=
  m == `Solution || (`BH).isPrefixOf m || (`Mott).isPrefixOf m

private abbrev Records := Std.HashMap Name (Array (Name × ConstantInfo))

/-- Keep the complete list just for repeated names. -/
private def inventory (env : Environment) : IO (Array Name × Records × Nat) := do
  let mut names : Std.HashSet Name := {}
  let mut repeated : Std.HashSet Name := {}
  let mut roots := #[]
  let mut modules := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Challenge then throw (IO.userError "Unexpected Challenge in proof dependencies")
    unless data.constNames.size == data.constants.size do
      throw (IO.userError s!"Invalid record count in {m}")
    let ours := owned m
    if ours then modules := modules + 1
    for n in data.constNames, c in data.constants do
      unless n == c.name do throw (IO.userError s!"Invalid index for {n} in {m}")
      if names.contains n then repeated := repeated.insert n
      names := names.insert n
      if ours then roots := roots.push n
  let mut records : Records := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    for n in data.constNames, c in data.constants do
      if repeated.contains n then
        records := records.insert n ((records.getD n #[]).push (m, c))
  IO.println s!"Local modules {modules}, raw entries {roots.size}, distinct local names {(Std.HashSet.ofArray roots).size}"
  IO.println s!"Import closure including libraries: {names.size} distinct names, {repeated.size} repeated names"
  unless roots.size > 0 && records.size == repeated.size do
    throw (IO.userError "Invalid inventory")
  return (roots, records, names.size)

/-- Include all dependencies of each record and all members of inductive families. -/
private def references (c : ConstantInfo) : Array Name := Id.run do
  let mut refs := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then refs := refs ++ v.getUsedConstants
  match c with
  | .inductInfo d => refs := refs ++ d.ctors.toArray ++ d.all.toArray
  | .ctorInfo d => refs := refs.push d.induct
  | .recInfo d =>
    refs := refs ++ d.all.toArray
    for r in d.rules do refs := (refs.push r.ctor) ++ r.rhs.getUsedConstants
  | _ => pure ()
  return refs

private def inspect (env : Environment) : IO Unit := do
  let (roots, records, bound) ← inventory env
  let mut seen := Std.HashSet.ofArray roots
  let mut queue := seen.toArray
  let mut actual : Std.HashSet Name := {}
  let mut localCount := 0
  let mut extra := 0
  let mut count := 0
  for i in [:bound] do
    if i ≥ queue.size then break
    let n := queue[i]!
    let some c := env.constants.map₁[n]? | throw (IO.userError s!"Unresolved dependency {n}")
    let raw := records.getD n #[(Name.anonymous, c)]
    if raw.size > 1 then
      extra := extra + (raw.size - 1)
      if raw.any (fun entry => owned entry.1) then
        localCount := localCount + (raw.size - 1)
        for (m, entry) in raw do
          unless owned m && entry.toConstantVal == c.toConstantVal && entry.isTheorem do
            throw (IO.userError s!"Unexpected shared declaration {n} in {m}")
        let same := raw.all (fun r => r.2.value? (allowOpaque := true) == c.value? (allowOpaque := true))
        IO.println s!"Shared theorem {n} in {raw.map Prod.fst}, same proof expression: {same}"
    for (_, entry) in raw do
      count := count + 1
      if entry.isUnsafe || entry.isPartial then
        throw (IO.userError s!"Non-total dependency {n}")
      if let .axiomInfo _ := entry then
        unless #[`propext, `Classical.choice, `Quot.sound].contains n do
          throw (IO.userError s!"Unexpected assumption {n}")
        actual := actual.insert n
      for ref in references entry do
        if !seen.contains ref then
          seen := seen.insert ref
          queue := queue.push ref
  unless seen.size ≤ bound && count == seen.size + extra &&
      localCount + (Std.HashSet.ofArray roots).size == roots.size do
    throw (IO.userError "Incomplete traversal")
  IO.println s!"Extra stored local records {localCount}, all with the same theorem type as the selected record"
  IO.println s!"Reached {seen.size} distinct names, {count} stored records, including {extra} extra occurrences"
  IO.println s!"Reached assumptions {actual.toArray.qsort Name.lt}"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "Expected Solution or its base modules")
  let imports : Array Import := args.toArray.map (fun m => { module := m.toName })
  withImporting do
    let (_, s) ← (importModulesCore imports).run
    let env ← finalizeImport s imports {} (leakEnv := false) (loadExts := false)
    inspect env
