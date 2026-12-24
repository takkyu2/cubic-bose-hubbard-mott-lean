module

import Lean
import Lake.Check.Util

/-!
# Dependency-route trace for the public theorems

Reads full declarations from a compiled build and traverses their types and
proof bodies (including private lemmas) to verify which core estimates and
generated window certificates each public theorem invokes. Kernel replay and
the exhaustive declaration audit are handled separately.
-/

open Lean

private structure Targets where
  solution_module : String
  theorem_names : Array String
  deriving FromJson

private abbrev Graph := Std.HashMap Name (Array Name)
private abbrev Map := Std.HashMap Name Name

private def collect (env : Environment) : IO (Graph × Map) := do
  let mut owner : Map := {}
  let mut repeats := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Challenge then throw <| IO.userError "The solution imports Challenge"
    if mod == `Solution || (`Mott).isPrefixOf mod || (`BH).isPrefixOf mod then
      for n in data.constNames do
        if let some prev := owner[n]? then
          if repeats < 3 then IO.println s!"Shared declaration name {n} in {prev}, {mod}"
          repeats := repeats+1
        owner := owner.insert n mod
  IO.println s!"Local declaration entries {owner.size+repeats} including {repeats} repeated names"
  let mut graph : Graph := {}
  for (n, _) in owner do
    let some c := env.constants.map₁[n]? | throw <| IO.userError s!"Missing {n}"
    if c.isPartial || c.isUnsafe then throw <| IO.userError s!"Non-total implementation {n}"
    match c with
    | .axiomInfo _ | .quotInfo _ => throw <| IO.userError s!"Primitive {n}"
    | _ => pure ()
    let refs : StateM (Array Name) Unit := Lake.Check.runForUsedConsts c fun r => do
      if r != n && owner.contains r then modify (·.push r)
    graph := graph.insert n ((refs.run #[]).2.qsort Name.lt)
  return (graph, owner)

/-- Breadth-first traversal stores one shortest local dependency chain. -/
private def search (graph : Graph) (root : Name) : Map := Id.run do
  let mut queue := #[root]
  let mut prev : Map := {}
  prev := prev.insert root root
  for i in [:graph.size] do
    if i ≥ queue.size then break
    let n := queue[i]!
    for dep in graph[n]! do
      if !prev.contains dep then
        prev := prev.insert dep n
        queue := queue.push dep
  return prev

private def path (parents : Map) (dep : Name) : String := Id.run do
  let mut chain := [dep.toString]
  let mut n := dep
  for _ in [:parents.size] do
    let p := parents[n]!
    if p == n then break
    chain := p.toString :: chain
    n := p
  return String.intercalate " -> " chain

private def requirePath (parents : Map) (root dep : Name) (showPath : Bool) : IO Unit := do
  unless parents.contains dep do
    throw <| IO.userError s!"No local dependency from {root} to {dep}"
  if showPath then IO.println (path parents dep)

private def ends : Array Name := #[`Mott.Walk.Plan.Grid.FarLow.certified,
    `Mott.Walk.Plan.Grid.FarHigh.certified, `Mott.Walk.Plan.Grid.Low.certified,
    `Mott.Walk.Plan.Grid.High.certified]

private def refined : Array Name := #[`Mott.mott_plateau, `Mott.mott_clustering,
    `Mott.mott_response, `Mott.unit_filling_transition]

private def describe (graph : Graph) (owner : Map) (root : Name) (publicTarget : Bool) :
    IO Unit := do
  unless graph.contains root do throw <| IO.userError s!"Unknown local declaration {root}"
  let parents := search graph root
  let mut modules : Std.HashSet Name := {}
  let mut packets : Std.HashSet Name := {}
  for (n, _) in parents do
    let mod := owner[n]!
    modules := modules.insert mod
    if (`Mott.Generated).isPrefixOf mod then packets := packets.insert mod
  IO.println s!"{root} local declarations {parents.size}, modules {modules.size}, generated modules {packets.size}"
  let need := requirePath parents root
  if publicTarget then
    if refined.contains root then
      for n in ends do need n (root == `Mott.mott_plateau)
      for n in #[`Mott.checked_windows, `Mott.Bath.insertions, `Mott.Gas.physical_lines,
          `Mott.Refined.R8_rates, `Mott.Walk.Lanes.stencil, `Mott.Walk.Plan.Grid.close] do
        need n (root == `Mott.mott_plateau)
      unless packets.size > 0 do throw <| IO.userError s!"Missing windows at {root}"
    else
      unless packets.isEmpty do throw <| IO.userError s!"Unexpected window dependency of {root}"
    if root == `Mott.unbounded_plateau then
      need `Mott.Bath.Plain.L12 true
      need `Mott.Bath.insertions true
    if root == `Mott.exact_gaps then
      need `Mott.Rep.strict_convex true
      need `Mott.Rep.excited_bound true
    if #[`Mott.phase_separation, `Mott.conducting_response, `Mott.unit_filling_transition].contains root then
      need `BH.uniform_order true
  if root == `Mott.Bath.Plain.L12 || root == `Mott.Refined.Windows.mott_plateau then
    need `Mott.Bath.insertions true
    unless packets.isEmpty do throw <| IO.userError s!"Unexpected window dependency of {root}"
  if ends.contains root then
    need `Mott.Walk.Plan.Grid.close true
    need `Mott.Walk.Lanes.stencil true

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (mod, targets, checkPublic) ← match args with
    | [cfg] => do
      let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile cfg))
      let c : Targets ← IO.ofExcept (fromJson? doc)
      unless c.solution_module == "Solution" && !c.theorem_names.isEmpty do
        throw <| IO.userError "Invalid public configuration"
      pure (`Solution, c.theorem_names.map String.toName, true)
    | [] => throw <| IO.userError "Expected config or module and roots"
    | mod :: r :: roots => pure (mod.toName, (r :: roots).toArray.map String.toName, false)
  let (graph, owner) ← withImporting do
    let imports : Array Import := #[{module := mod}]
    let (_, s) ← (importModulesCore imports).run
    let env ← finalizeImport s imports {} (leakEnv := false) (loadExts := false)
    collect env
  IO.println s!"Loaded {graph.size} local declarations from {mod} and its imports"
  for t in targets do describe graph owner t checkPublic
  IO.println s!"Matched dependency routes for {targets.size} roots"
