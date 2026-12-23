import Lean.Replay
import Lean.Util.Sorry

/-! Replay the compiled project declarations in a new kernel environment
containing their external imports. Run through verify.py for the module list.
This uses the same Lean kernel as the build. -/
set_option autoImplicit false
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.contains `Kagome do throw <| IO.userError "Missing package root"
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut data : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    unless (`Kagome).isPrefixOf m do throw <| IO.userError s!"Unexpected module {m}"
    let (src, _) ← readModuleData (← findOLean m)
    for dep in src.imports do
      if (`Kagome).isPrefixOf dep.module then
        unless mods.contains dep.module do throw <| IO.userError s!"Missing dependency {dep.module}"
      else if !seen.contains dep.module then
        seen := seen.insert dep.module
        deps := deps.push dep
    for c in src.constants do
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Non-replayable {c.name}"
      if c matches .axiomInfo _ then throw <| IO.userError s!"Project postulate {c.name}"
      if c.type.hasSorry || (c.value? true).any Expr.hasSorry then
        throw <| IO.userError s!"Unfinished declaration {c.name}"
      if data.contains c.name then throw <| IO.userError s!"Duplicate declaration {c.name}"
      data := data.insert c.name c
  let base ← importModules deps {} (trustLevel := 0)
  for m in base.header.moduleNames do
    if (`Kagome).isPrefixOf m then throw <| IO.userError s!"Unexpected preloaded module {m}"
  for (n, c) in data do
    if let some old := base.find? n then
      -- The simplifier may generate the same auxiliary theorem twice.
      unless n == `Pi.uniqueOfIsEmpty.congr_simp && c.type == old.type &&
          c.levelParams == old.levelParams && (c matches .thmInfo _) &&
          (old matches .thmInfo _) && c.value? == old.value? do
        throw <| IO.userError s!"Conflicting imports for {n}"
      IO.println s!"PASS  Shared helper {n} has the same type and proof."
      data := data.erase n
  let checked ← Environment.replay data base
  for (n, _) in data do
    unless checked.contains n do throw <| IO.userError s!"Missing replayed declaration {n}"
  IO.println s!"PASS  Kernel replay of {data.size} declarations from {mods.length} project modules."
