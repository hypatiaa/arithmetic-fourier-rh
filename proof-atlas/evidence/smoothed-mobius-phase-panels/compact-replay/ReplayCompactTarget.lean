/-
Adapted from LeanChecker.lean (Kim Morrison, Sebastian Ullrich),
copyright 2023 Kim Morrison, under Apache 2.0.
-/
import Lean.CoreM
import Lean.Replay

open Lean

/-- Replay one module's actual private declarations with its normal exported imports. -/
unsafe def replayCompactTarget (target : Name) : IO Unit := do
  let file ← findOLean target
  let server := OLeanLevel.server.adjustFileName file
  let privateFile := OLeanLevel.private.adjustFileName file
  unless (← privateFile.pathExists) do
    throw (IO.userError s!"missing target proof body file {privateFile}")
  let parts ← readModuleDataParts #[file, server, privateFile]
  let some (publicData, _) := parts[0]? | throw (IO.userError "missing public module data")
  unless publicData.isModule do
    throw (IO.userError s!"expected a module-mode target, got {target}")
  let (_, imports) ← (importModulesCore publicData.imports (globalLevel := .exported)).run
  let env ← finalizeImport imports publicData.imports {} 0 false false
    (level := .exported) (isModule := true)
  let some (targetData, _) := parts.back? | throw (IO.userError "missing target module data")
  let mut proofConstants : Std.HashMap Name ConstantInfo := {}
  for name in targetData.constNames, info in targetData.constants do
    proofConstants := proofConstants.insert name info
  unless proofConstants.size > 0 do
    throw (IO.userError s!"target {target} has no declarations to replay")
  discard <| env.toKernelEnv.replay proofConstants
  IO.println s!"Kernel checked {proofConstants.size} target declarations with exported imports"
  env.freeRegions

unsafe def main (args : List String) : IO Unit := do
  let [target] := args | throw (IO.userError "expected one target module name")
  initSearchPath (← findSysroot)
  replayCompactTarget target.toName
  IO.println s!"Target-module kernel replay PASS: {target}"
