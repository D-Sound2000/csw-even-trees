import CSW.MathlibInterface
import Lean
import Lean.Replay
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut count := 0
  let mut safe := 0
  let mut modules := 0
  for (modName, md) in env.header.moduleNames.zip env.header.moduleData do
    if modName.getRoot == `CSW then
      for d in md.imports do
        if d.module.getRoot == `CSW && !visited.contains d.module then
          throwError "project dependency not yet replayed: {d.module}"
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for c in md.constants do
        decls := decls.insert c.name c
        if !c.isUnsafe && !c.isPartial then
          safe := safe + 1
          if let .axiomInfo _ := c then throwError "fresh project axiom: {c.name}"
      let base ← liftIO <| importModules md.imports {} 0
      let checked ← liftIO <| Environment.replay decls base
      for c in md.constants do
        if !c.isUnsafe && !c.isPartial && !checked.contains c.name then
          throwError "replayed environment lacks {c.name}"
      visited := visited.insert modName
      count := count + decls.size
      modules := modules + 1
      logInfo m!"replayed {modName}: {decls.size} declarations"
  unless visited.contains `CSW.Theorem && visited.contains `CSW.MathlibInterface do
    throwError "project endpoints missing"
  logInfo m!"kernel replay: modules={modules}, collected={count}, safe nonpartial={safe}, new safe axioms=0"
