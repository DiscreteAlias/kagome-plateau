import Lean

/-! Read the actual compiled definition without evaluating the source
elaborator or invoking the indexing functions. This executable is an
external provenance check. It contributes no premise to the proof. -/
set_option autoImplicit false
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (source, target) ← match args with
    | [] => pure (`Kagome.Certificate.Vector, `Kagome.Local29.witness)
    | ["--heisenberg"] => pure (`Kagome.Heisenberg.Vector, `Kagome.Isotropic.stateTree)
    | _ => throw <| IO.userError "usage: DumpWitness.lean [--heisenberg]"
  let (data, _) ← readModuleData (← findOLean source)
  let some info := data.constants.find? (·.name == target)
    | throw <| IO.userError "missing witness"
  let some root := info.value? | throw <| IO.userError "missing constructor data"
  let mut stack : List (Expr × Nat × Nat) := [(root,0,0)]
  let mut output := ""
  repeat
    let (e,depth,mask) :: rest := stack | break
    stack := rest
    if e.isConstOf `Kagome.Local29.Tree.absent then
      continue
    if e.isAppOfArity `Kagome.Local29.Tree.fork 2 && depth < 29 then
      let lo := e.appFn!.appArg!
      let hi := e.appArg!
      stack := (hi,depth+1,mask+2^depth) :: (lo,depth+1,mask) :: stack
      continue
    unless depth == 29 && e.isAppOfArity `Kagome.Local29.Tree.value 1 do
      throw <| IO.userError s!"unexpected node at depth {depth}"
    let v := e.appArg!
    unless v.isAppOfArity `Int.ofNat 1 || v.isAppOfArity `Int.negSucc 1 do
      throw <| IO.userError "expected an integer constructor"
    let .lit (.natVal n) := v.appArg! | throw <| IO.userError "missing literal"
    let a := if v.isAppOf `Int.ofNat then Int.ofNat n else Int.negSucc n
    output := output ++ s!"{mask} {a}\n"
  IO.print output
