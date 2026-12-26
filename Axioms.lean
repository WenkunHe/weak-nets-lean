module

import Lean

/-!
Check every result in a single Lean session. The directory names supply the
imports and theorem names, so adding a result needs no central list.
-/

run_cmd do
  let mut results := #[]
  for entry in ← (System.FilePath.mk "WeakNets").readDir do
    if ← entry.path.isDir then
      unless entry.fileName.toList.all (fun c => c.isAlphanum || c == '_') do
        throwError "Invalid result name {entry.fileName}"
      for file in ["Statement.lean", "Proof.lean"] do
        unless ← (entry.path / file).pathExists do
          throwError "Missing {entry.path / file}"
      results := results.push entry.fileName
  if results.isEmpty then
    throwError "No results found in WeakNets"

  results := results.qsort (· < ·)
  let imports := results.map fun r => s!"import WeakNets.{r}.Proof"
  let checks := results.map fun r =>
    s!"example : WeakNets.{r}.P.Target := WeakNets.{r}.P.main\n#print axioms WeakNets.{r}.P.main"
  let input := String.intercalate "\n" (imports ++ checks).toList
  let out ← IO.Process.output { cmd := "lean", args := #["--stdin"] } (some input)
  unless out.exitCode == 0 do
    throwError "{out.stdout}{out.stderr}"
  Lean.logInfo out.stdout.trimAscii.toString
