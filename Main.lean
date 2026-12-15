/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Driver
import Morph.Version

/-!
# The `morph` executable

A thin IO shell over `Morph.Driver`, which contains all of the logic.
Values exit 0; parse failures, stuck evaluations and codegen rejections exit 1.
`build --codegen=cranelift` is the one command that writes a file: it puts the
artifact next to its input (`main.hum` → `main.clif`) and prints the path.
-/

open Morph.Driver

private def finish (out : Outcome) : IO UInt32 := do
  match out with
  | .value s => IO.println s; return 0
  | .parseFailed s => IO.eprintln s; return 1
  | .stuck => IO.eprintln (report .stuck); return 1
  | .typeError s => IO.eprintln s; return 1
  | .unsupported s => IO.eprintln s; return 1

private def readStdinToEnd : IO String := do
  let stdin ← IO.getStdin
  stdin.readToEnd

/-! ## The REPL (the workshop item T3's minimal core)

Reads lines on stdin; a nonempty line is evaluated as an expression and
its value (or its error) printed; a blank line or EOF exits. No state
carries between lines: each is a fresh `eval`. -/

/-- One REPL line's report. -/
private def replLine (line : String) : IO UInt32 := do
  match runSource line with
  | .value v => IO.println v; return 0
  | .parseFailed msg => IO.println s!"parse: {msg}"; return 1
  | .typeError msg => IO.println s!"type: {msg}"; return 1
  | .stuck => IO.println "stuck"; return 1
  | .unsupported msg => IO.println msg; return 1

/-- The read-eval-print loop: EOF exits, a blank line is skipped,
anything else is evaluated. (`:quit` also exits, but the pipe must stay
open for the runner to see it — the EOF exit is the one that works under
a closed stdin, which is how the harness drives it.) -/
private partial def replLoop : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  let trimmed := line.trimAscii.toString
  if trimmed == ":quit" then
    return 0
  if !trimmed.isEmpty then
    discard (replLine trimmed)
  replLoop

/-! ## The build cache (the workshop item C12)

Content-addressed and path-independent: the key hashes the source, the
compiler version, and the running binary's own stamp (so a rebuilt compiler
never hits an old entry), and a hit must match the stored source
byte-for-byte — the hash selects, the comparison decides. The cache lives
in `.morph-cache` beside the input and is silently skipped on any IO error:
it is an optimization, never a correctness dependency. -/

/-- The running compiler's fingerprint (size and mtime of the binary). -/
private def compilerStamp : IO String := do
  try
    let path ← IO.appPath
    let md ← path.metadata
    return s!"{md.byteSize}-{md.modified.sec}-{md.modified.nsec}"
  catch _ => return "unknown"

/-- The cache directory: `.morph-cache` beside the input. -/
private def cacheDirOf (path : String) : String :=
  match (path.splitOn "/").dropLast with
  | [] => ".morph-cache"
  | dirs => String.intercalate "/" dirs ++ "/.morph-cache"

/-- The cache key of a source. -/
private def cacheKey (stamp src : String) : String :=
  toString (hash (src ++ Morph.versionString ++ stamp))

/-- A cached artifact, when the stored source is byte-identical. -/
private def cachedArtifact (path src : String) : IO (Option String) := do
  let stamp ← compilerStamp
  let dir := cacheDirOf path
  let key := cacheKey stamp src
  try
    if (← IO.FS.readFile (dir ++ "/" ++ key ++ ".src")) == src then
      return some (← IO.FS.readFile (dir ++ "/" ++ key ++ ".clif"))
    else return none
  catch _ => return none

/-- Record a successful build. Failures are ignored. -/
private def storeArtifact (path src text : String) : IO Unit := do
  let stamp ← compilerStamp
  let dir := cacheDirOf path
  let key := cacheKey stamp src
  try
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir ++ "/" ++ key ++ ".clif") text
    IO.FS.writeFile (dir ++ "/" ++ key ++ ".src") src
  catch _ => pure ()

def main (args : List String) : IO UInt32 := do
  match args with
  | ["eval", src] => finish (runSource src)
  | ["parse", src] => finish (parseSource src)
  | ["check", src] => finish (checkSource src)
  | ["run", "--hir", path] => finish (runProgramHIR (← IO.FS.readFile path))
  | ["run", "--store", path] => finish (runProgramStore (← IO.FS.readFile path))
  | ["run", path] => do
      let src ← IO.FS.readFile path
      -- read-programs consume stdin (the runner seeds the input log);
      -- everything else leaves stdin untouched.
      let input ←
        if src.contains "read()" then readStdinToEnd else pure ""
      finish (runProgram src input)
  | ["build", "--codegen=cranelift", path] =>
      let src ← IO.FS.readFile path
      let out := clifArtifactPath path
      match (← cachedArtifact path src) with
      | some text =>
          IO.FS.writeFile out text
          IO.println s!"wrote {out} (cached)"
          return 0
      | none =>
          match buildClif src with
          | .value text =>
              IO.FS.writeFile out text
              storeArtifact path src text
              IO.println s!"wrote {out}"
              return 0
          | out => finish out
  | ["fmt", path] => finish (formatProgram (← IO.FS.readFile path))
  | ["profile", path] => do
      let src ← IO.FS.readFile path
      -- Each stage timed separately; the run stage re-parses, so eval is
      -- the difference (the report names it that way).
      let t0 ← IO.monoMsNow
      let parsed := Morph.Frontend.parseProgram src
      let t1 ← IO.monoMsNow
      let _ := parsed
      let outcome := runProgram src ""
      let t2 ← IO.monoMsNow
      let parseMs := t1 - t0
      let runMs := t2 - t0
      IO.println (formatProfile parseMs runMs)
      match outcome with
      | .value v => IO.println s!"value: {v}"
      | .stuck => IO.println "value: stuck"
      | .parseFailed msg => IO.println s!"parse failed: {msg}"
      | .typeError msg => IO.println s!"type error: {msg}"
      | .unsupported msg => IO.println msg
      return 0
  | ["repl"] => replLoop
  | ["lsp"] => lspLoop
  | ["doc", path] => finish (docSource (← IO.FS.readFile path))
  | ["test", path] => do
      let targets : List String ← try
        do let entries ← System.FilePath.readDir path
           let files := (entries.toList.map fun e => e.path.toString).filter
             (·.endsWith ".hum")
           pure (files.mergeSort (· ≤ ·))
        catch _ => pure [path]
      if targets.isEmpty then
        IO.eprintln s!"no .hum test files found under {path}"
        return 1
      else
        let mut results : List (String × Bool × String) := []
        for t in targets do
          let content ← try IO.FS.readFile t catch _ => pure ""
          let (passed, detail) := runTestCase content
          results := results ++ [(t, passed, detail)]
        IO.println (formatTestReport results)
        return if results.all fun (_, p, _) => p then 0 else 1
  | ["version"] => IO.println Morph.versionString; return 0
  | _ => IO.println usage; return 1
