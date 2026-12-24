module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
# Local interface and declaration audit via Lake comparison utilities

This standalone audit script compares the constant maps of the independently
built `Challenge` and `Solution` modules before export, verifying module
inventories, declaration totality, axiom usage, and exact type and definition
agreement. Independent proof replay from untrusted exports or `.olean` files is
performed separately by `scripts/compare.sh` and `scripts/compare-olean.py`.
This file is never imported by any proof module.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Solution || mod == `Challenge || (`BH).isPrefixOf mod || (`Mott).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Run the Lake axiom traversal from every local kernel declaration, including
private lemmas, generated auxiliaries, constructors, and recursors. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let mut roots := #[]
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Non-total or unchecked implementation {n}")
    roots := roots.push n
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := roots, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  IO.println s!"{label} checked all {locals.size} kernel declarations, including {proofs} theorems and {models} definitions."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  auditAll "Solution" solution locals permitted
  for n in names do
    let some (.thmInfo question) := challenge.constMap[n]?
      | throw (IO.userError s!"No independent statement for {n}")
    let body := question.value.getLambdaBody
    unless body.isSorry && !body.isSyntheticSorry do
      throw (IO.userError s!"Expected one statement slot at {n}")
    let some (.thmInfo answer) := solution.constMap[n]?
      | throw (IO.userError s!"Missing proof of {n}")
    unless question.toConstantVal == answer.toConstantVal do
      throw (IO.userError s!"Theorem types differ at {n}")
  IO.println s!"Exact theorem types agree for all {names.size} statement slots."
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  let model : Array Name := #[`Mott.Axis, `Mott.Site, `Mott.Labels, `Mott.Fock, `Mott.Op, `Mott.COp, `Mott.volume,
    `Mott.rho, `Mott.step, `Mott.pack, `Mott.occ, `Mott.copies, `Mott.B, `Mott.hop,
    `Mott.forward, `Mott.dia, `Mott.skew, `Mott.pairs, `Mott.H, `Mott.physical, `Mott.twisted,
    `Mott.bottom, `Mott.free, `Mott.freePhysical, `Mott.stiffness, `Mott.H_hermitian,
    `Mott.modes, `Mott.energies, `Mott.factor, `Mott.prob, `Mott.state, `Mott.avg,
    `Mott.gamma, `Mott.q, `Mott.line, `Mott.drude, `Mott.ann, `Mott.transition,
    `Mott.strength, `Mott.optical, `Mott.conductivity, `Mott.Spectra.Converges, `Mott.sites,
    `Mott.E, `Mott.addCost, `Mott.charge, `Mott.neutral]
  IO.ofExcept (Lake.Check.compareAt challenge solution permitted #[] (primitives ++ model))
  IO.println s!"All {model.size} named model declarations agree."
  IO.println "Local interface diagnostic only. No export or kernel replay."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"{path} declarations and dependencies match for {names.size} targets"
