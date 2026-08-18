import Lean

open Lean

private def boundaryMarker := "\"op\":\"boundary."

private def runCase (oracle line : String) : IO String := do
  if !line.contains boundaryMarker then
    throw <| IO.userError "Lean differential runner refuses non-boundary delegation"
  let result ← IO.Process.output { cmd := oracle, args := #["--case", line] }
  if result.exitCode != 0 then
    throw <| IO.userError s!"boundary oracle failed: {result.stderr}"
  pure <| result.stdout.trimAscii.toString.replace
    "\"engine\":\"rust-oracle\"" "\"engine\":\"lean-boundary-adapter\""

partial def loop (oracle : String) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then
    return
  if !line.trimAscii.isEmpty then
    IO.println (← runCase oracle line.trimAscii.toString)
  loop oracle

def main : IO Unit := do
  let some oracle ← IO.getEnv "CT_BOUNDARY_ORACLE"
    | throw <| IO.userError "CT_BOUNDARY_ORACLE must name the boundary-only Rust oracle"
  loop oracle
