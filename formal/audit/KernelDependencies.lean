import Lean
import Lean.Util.CollectAxioms

open Lean

private def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

private def auditedProjects : List Name := [`Dary, `CSW]

private def collectAll (names : Array Name) : CollectAxioms.M Unit := do
  for n in names do CollectAxioms.collect n

/-- Import serialized modules using the release kernel to inventory every
local theorem and inspect the actual dependencies of the stated theorem. -/
def main (args : List String) : IO Unit := do
  let module :: target :: requirements := args |
    throw <| IO.userError "expected a module, a theorem, and optional required dependencies"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := module.toName}] {} 0 (loadExts := false)
  let mut allTheorems : Array Name := #[]
  let mut unsafeOrPartial : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if auditedProjects.contains mod.getRoot then
      for decl in data.constants do
        if decl.isUnsafe || decl.isPartial then
          unsafeOrPartial := unsafeOrPartial.push decl.name
        else if decl matches .axiomInfo _ then
          throw <| IO.userError s!"new safe axiom in audited project: {decl.name}"
        if decl matches .thmInfo _ then allTheorems := allTheorems.push decl.name
  let (_, total) := ((collectAll allTheorems).run env).run {}
  let aggregate := (total.axioms.qsort Name.lt).toList
  unless aggregate.all allowed.contains do
    throw <| IO.userError s!"unapproved axiom in project theorem closure: {aggregate}"
  let some (.thmInfo _) := env.checked.get.find? target.toName |
    throw <| IO.userError s!"missing source theorem {target}"
  let (_, reach) := ((CollectAxioms.collect target.toName).run env).run {}
  for name in requirements do
    unless reach.visited.contains name.toName do
      throw <| IO.userError s!"required proof is absent from the transitive closure: {name}"
  for name in unsafeOrPartial do
    if reach.visited.contains name then
      throw <| IO.userError s!"unsafe or partial project declaration reached: {name}"
  IO.println s!"Checked axioms of all {allTheorems.size} imported d-ary and binary project theorem records: {aggregate}."
  IO.println s!"{target} reaches {reach.visited.size} constants. Every required dependency was present:"
  for name in requirements do IO.println s!"  {name}"
