import Lean
import Lean.Util.CollectAxioms

open Lean

/-- The verifier executable imports only the release toolchain at elaboration time. -/
private def whitelist : List Name := [`propext, `Classical.choice, `Quot.sound]

private def collectTheorems (names : Array Name) : CollectAxioms.M Unit := do
  for n in names do CollectAxioms.collect n

def main (args : List String) : IO Unit := do
  let top :: targets := args | throw <| IO.userError "expected module and theorem names"
  if targets.isEmpty then throw <| IO.userError "missing theorem name"
  initSearchPath (← findSysroot)
  let module := top.toName
  let env ← importModules #[{module}] {} 0 (loadExts := false)
  let projectRoot := module.getRoot
  let mut localAxioms : Array Name := #[]
  let mut unsafeAxioms : Array Name := #[]
  let mut theorems : Array Name := #[]
  let mut specials : Array Name := #[]
  let mut declCount := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == projectRoot then
      for ci in data.constants do
        declCount := declCount + 1
        if ci.isUnsafe || ci.isPartial then specials := specials.push ci.name
        if ci matches .thmInfo _ then theorems := theorems.push ci.name
        if ci matches .axiomInfo _ then
          if ci.isUnsafe then unsafeAxioms := unsafeAxioms.push ci.name
          else localAxioms := localAxioms.push ci.name
  IO.println s!"project declaration records {declCount}; unsafe/partial records {specials.size}"
  IO.println s!"unsafe axiom records outside proof kernel {unsafeAxioms.toList}"
  let (_, total) := ((collectTheorems theorems).run env).run {}
  let globalAxioms := (total.axioms.qsort Name.lt).toList
  IO.println s!"all {theorems.size} project theorem records; axioms {globalAxioms}"
  if globalAxioms.any (fun ax => !whitelist.contains ax) then
    throw <| IO.userError s!"unapproved axiom among project theorems: {globalAxioms}"
  let mut passed := true
  for label in targets do
    let n := label.toName
    let some (.thmInfo _) := env.checked.get.find? n
      | throw <| IO.userError s!"missing theorem declaration {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"unknown origin: {n}"
    if env.header.moduleNames[idx.toNat]!.getRoot != projectRoot then
      throw <| IO.userError s!"foreign theorem {n}"
    let (_, state) := ((CollectAxioms.collect n).run env).run {}
    let axioms := (state.axioms.qsort Name.lt).toList
    let unapproved := axioms.filter (fun ax => !whitelist.contains ax)
    IO.println s!"theorem {n}; axioms {axioms}; reachable constants {state.visited.size}"
    if !unapproved.isEmpty then
      IO.eprintln s!"unapproved axiom dependencies: {unapproved}"
      passed := false
    for special in specials do
      if state.visited.contains special then
        IO.eprintln s!"reachable project unsafe/partial declaration: {special}"
        passed := false
  if !localAxioms.isEmpty then
    IO.eprintln s!"project axiom declarations: {localAxioms.toList}"
    passed := false
  unless passed do throw <| IO.userError "trust check failed"
  IO.println "TRUST CHECK PASSED"
