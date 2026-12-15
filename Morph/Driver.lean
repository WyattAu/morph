/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Frontend.Parser
import Morph.Executable
import Morph.Interp
import Morph.Frontend.HIRLower
import Morph.Frontend.HIRInterp
import Morph.Frontend.DocComment
import Morph.StoreEval
import Morph.StoreLower
import Morph.TypeChecker
import Morph.ClifEmit
import Morph.HIRFunc
import Morph.HIRToMIRBranch
import Morph.ClifCfgEncode
import Morph.Specs.MorphLanguage.Spec

/-!
# The Morph driver

The first end-to-end implementation on top of the verified pipeline: source
text in, evaluated result out, with every stage a component the specification
modules already prove total.

- `Morph.Frontend.parse` — the total, fuel-bounded parser (loops 9 and 39);
- `Morph.Executable.run` — the total, fuel-seeded evaluator (loop 38).

`runSource` is therefore total by construction: it cannot crash, diverge, or
throw. A parse failure or a stuck evaluation is a *value* (`Outcome`), never an
exception — the driver's only failure mode is the process exit code chosen by
the CLI in `Main.lean`.

`Main.lean` (the `morph` executable) is a thin IO shell over this module; all
logic is here so the tests can exercise the pipeline without touching IO.
-/

namespace Morph.Driver

open Morph.Core Morph.Syntax

/-- The driver's value rendering: the interpreter's own (the print
builtin renders with the same function, so `morph run`'s printed lines
and its final value are one rendering). -/
def renderValue : Value → String := Morph.Interp.renderValue

/-- What one pipeline run produced. Every outcome is a value; nothing throws. -/
inductive Outcome where
  | value : String → Outcome
  | parseFailed : String → Outcome
  | stuck : Outcome
  | typeError : String → Outcome
  | unsupported : String → Outcome
  deriving Repr, BEq

def isValue : Outcome → Bool | .value _ => true | _ => false
def isParseFailed : Outcome → Bool | .parseFailed _ => true | _ => false
def isStuck : Outcome → Bool | .stuck => true | _ => false
def isTypeError : Outcome → Bool | .typeError _ => true | _ => false
def isUnsupported : Outcome → Bool | .unsupported _ => true | _ => false

/-- Render parse errors as `line l, col c: message` lines. -/
def renderErrors (errs : List Morph.Frontend.ParseError) : String :=
  String.intercalate "\n"
    (errs.map fun e => s!"line {e.line}, col {e.col}: {e.message}")

/-- **The pipeline**: parse, then evaluate, then render.
Total by construction — both stages are proved-total components. -/
def runSource (src : String) : Outcome :=
  match Morph.Frontend.parse src with
  | .ok e =>
      match Executable.run e with
      | some (.lit v) => .value (renderValue v)
      | some e' => .value (reprStr e')
      | none => .stuck
  | .error errs => .parseFailed (renderErrors errs)

/-- Parse only; the AST in `repr` form. For `morph parse`. -/
def parseSource (src : String) : Outcome :=
  match Morph.Frontend.parse src with
  | .ok e => .value (reprStr e)
  | .error errs => .parseFailed (renderErrors errs)

/-- **The typecheck pipeline** (loop 82): parse, then synthesize a type.
A success reports the inferred type; a failure reports the checker's
message (`formatTypeError`). The dummy `.unitType` expectation never
surfaces: without an annotation, only the cannot-infer branch (which
ignores it) is reachable. For `morph check`. -/
def checkSource (src : String) : Outcome :=
  match Morph.Frontend.parse src with
  | .ok e =>
    match Morph.TypeChecker.synthType [] [] e with
    | some τ => .value (reprStr τ)
    | none => .typeError (Morph.TypeChecker.formatTypeError [] [] e .unitType)
  | .error errs => .parseFailed (renderErrors errs)

/-- **The store runner** (ADR-043's surface half): evaluate each statement's
expression through `evalStore` (for ref-bearing expressions) or `eval`
(for pure ones), threading the store and the environment. The sequence's
value is its last expression statement. This is the Lean-side oracle for
the store corpus: the compiled artifact's `morph_ref_*` calls must produce
the same results. -/
def runProgramStore (src : String) : Outcome :=
  match Morph.Frontend.parseProgram src with
  | .error errs => .parseFailed (renderErrors errs)
  | .ok prog =>
      let rec go (store : Memory) (env : List (String × Expr))
          (stmts : List Morph.Syntax.Stmt) (acc : Option Expr) :
          Option (Expr × Memory) :=
        match stmts with
        | [] =>
            match acc with
            | some v => some (v, store)
            | none => some (.lit .unit, store)
        | .exprStmt e :: rest =>
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (Morph.StoreLower.desugarRef e) with
            | some (v, store') => go store' env rest (some v)
            | none => none
        | .varDecl x _ init :: rest =>
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (Morph.StoreLower.desugarRef init) with
            | some (v, store') =>
                go store' ((x.name, v) :: env) rest (some v)
            | none => none
        | .assign x e :: rest =>
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (Morph.StoreLower.desugarRef e) with
            | some (v, store') =>
                go store' (Morph.Interp.updateBinding env x.name v) rest (some v)
            | none => none
        | .returnStmt e :: _ =>
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (Morph.StoreLower.desugarRef e) with
            | some (v, store') => some (v, store')
            | none => none
        | _ :: rest => go store env rest acc
      match go Memory.empty [] prog.stmts none with
      | some (.lit v, _) => .value (renderValue v)
      | some (e, _) => .value (reprStr e)
      | none => .stuck

/-- **The statement pipeline** (loop 74): parse a statement sequence, run it.
The sequence's value is its last expression statement; `return` short-circuits.
Total by construction, like `runSource`. -/
def runProgram (src : String) (input : String) : Outcome :=
  match Morph.Frontend.parseProgram src with
  | .ok prog =>
      -- The print builtin's output log rides in the environment; the
      -- outcome is the printed lines ahead of the program's value — the
      -- same order the native runner prints in (the differential
      -- compares the two streams byte for byte).
      let ran := Morph.Interp.runStmts 1024
        [(Morph.Interp.readLogKey, .lit (.string input))] prog.stmts
        (.value (.lit .unit))
      let prints := match (ran.2.find? fun p => p.1 == Morph.Interp.printLogKey) with
        | some (_, .lit (.string s)) => s
        | _ => ""
      match ran.1 with
      | .value (.lit v) => .value (prints ++ renderValue v)
      | .value e => .value (prints ++ reprStr e)
      | .returned (.lit v) => .value (prints ++ renderValue v)
      | .returned e => .value (prints ++ reprStr e)
      | _ => .stuck
  | .error errs => .parseFailed (renderErrors errs)

/-- **The HIR statement pipeline** (loop 87): parse, lower to the HIR
fragment, run the HIR statement interpreter. Programs that leave the
fragment report `unsupported` rather than running. For `morph run --hir`. -/
def runProgramHIR (src : String) : Outcome :=
  match Morph.Frontend.parseProgram src with
  | .ok prog =>
      match Morph.Frontend.HIRLower.toHIRProgram prog with
      | some hprog =>
          match Morph.Frontend.HIRInterp.runHIRProgram hprog with
          | .value (.lit v) => .value (renderValue v)
          | .value e => .value (reprStr e)
          | .returned (.lit v) => .value (renderValue v)
          | .returned e => .value (reprStr e)
          | _ => .stuck
      | none => .unsupported
          "program leaves the HIR fragment (--hir runs first-order let/match/while programs only)"
  | .error errs => .parseFailed (renderErrors errs)

def usage : String :=
  "usage: morph <command> [argument]\n" ++
  "  eval <expr>   parse and evaluate an expression\n" ++
  "  parse <expr>  print the parsed AST\n" ++
  "  check <expr>  print the inferred type or the type error\n" ++
  "  run <file>    run the statement program in a file\n" ++
  "  run --hir <file>  run the file through the HIR lowering\n" ++
  "  run --store <file>  run the file through the store evaluator\n" ++
  "  build --codegen=cranelift <file>  emit a CLIF artifact for the file\n" ++
  "  fmt <file>    format the statement program in a file\n" ++
  "  profile <file>  time the pipeline's stages over the file\n" ++
  "  doc <file>    render the file's /// docs as Markdown\n" ++
  "  repl          read expressions on stdin, evaluate each (blank line or EOF exits)\n" ++
  "  lsp           run the Language Server (parse diagnostics over stdio JSON-RPC)\n" ++
  "  test <file|dir>  run .hum test files through the HIR interpreter\n" ++
  "  version       print the Morph version\n"

/-- **The test pipeline** (Stage C, item C9): run one in-source test case
through the HIR statement interpreter (`runHIRStmts` via `runHIRProgram`).
No new semantics — parse, lower to the HIR fragment, run. A case passes when
the program terminates with a value (a `return` counts as termination); every
other outcome fails with a one-line reason, so the CLI can report per-case
pass/fail. -/
def runTestCase (src : String) : Bool × String :=
  match Morph.Frontend.parseProgram src with
  | .error errs => (false, "parse error: " ++ renderErrors errs)
  | .ok prog =>
      match Morph.Frontend.HIRLower.toHIRProgram prog with
      | none => (false, "program leaves the HIR fragment")
      | some hprog =>
          match Morph.Frontend.HIRInterp.runHIRProgram hprog with
          | .value _ => (true, "ok")
          | .returned _ => (true, "ok")
          | .stuck => (false, "stuck: evaluation got stuck or exhausted its fuel")
          | .broke => (false, "broke: top-level break")
          | .continued => (false, "continued: top-level continue")

/-- Render per-case results plus a `passed/total` summary line. -/
def formatTestReport (results : List (String × Bool × String)) : String :=
  let lines := results.map fun (name, passed, detail) =>
    if passed then s!"ok {name}" else s!"FAIL {name}: {detail}"
  let passed := (results.filter fun (_, p, _) => p).length
  String.intercalate "\n" (lines ++ [s!"{passed}/{results.length} tests passed"])

/-- **The formatter** (loop 90): parse a statement program, print the
canonical `hum` rendering. Fails exactly when the program fails to parse,
with the same report `run` would print. -/
def formatProgram (src : String) : Outcome :=
  match Morph.Frontend.parseProgram src with
  | .ok prog => .value (Morph.Specs.MorphLanguage.renderCode prog .hum)
  | .error errs => .parseFailed (renderErrors errs)

/-- **The doc renderer** (loop 90): extract the file's `///` entries
(`Morph.Frontend.DocComment`) and render them as Markdown. Pure text
processing — it never fails, even on unparseable files. -/
def docSource (src : String) : Outcome :=
  .value (Morph.Frontend.DocComment.renderMarkdown
    (Morph.Frontend.DocComment.extract src))

/-- **The profile report** (T4): the pipeline's two real stages — parse and
run — as one line each. The numbers are produced by the caller (they need a
clock); this renders them, so the format is golden-testable. -/
def formatProfile (parseMs runMs : Nat) : String :=
  "parse: " ++ toString parseMs ++ " ms\n" ++
    "run (parse + eval): " ++ toString runMs ++ " ms\n" ++
    "eval: " ++ toString (runMs - parseMs) ++ " ms"

/-- **The codegen pipeline** (stage B, item B6): source text in, CLIF text out.

Parse, lower to the HIR fragment, lower to a single-block MIR function, encode
the block, render. It is `run --hir`'s front end with `Morph.Codegen.emitClif`
in place of the interpreter, so totality is inherited from the same components:
every stage returns an `Option`/`Outcome`, and nothing here can diverge.

The three rejections are distinct on purpose — they mean different things to a
user, and each is golden-tested:

- outside the HIR fragment (closures, stores, control flow beyond the
  straight-line fragment): stage A's gate;
- outside the stage-B MIR fragment: `lowerProgram` returned `none`;
- inside MIR but not encodable: `blockEncode` returned `none`, which is exactly
  the D-4 subset's reject list (`docs/STAGEB-SCOPE.md` §3). -/
def buildClif (src : String) : Outcome :=
  match Morph.Frontend.parseProgram src with
  | .error errs => .parseFailed (renderErrors errs)
  | .ok prog =>
      -- ADR-043 slice 5: the store fragment. Ref-bearing programs lower
      -- AST→MIR directly (HIR has no ref constructors); the evidence is
      -- the store corpus's native agreement. Programs without ref forms
      -- keep the proved Stage-B path's provenance below.
      let dprog := Morph.StoreLower.desugarProg prog
      if Morph.StoreLower.progHasRef dprog then
        match Morph.StoreLower.lowerProgram dprog with
        | none => .unsupported
            "codegen: program is outside the store fragment (straight-line let/assign/expression statements over int and the ref forms; casts only as statements)"
        | some mfunc =>
            match Morph.Codegen.emitClif mfunc with
            | some text => .value text
            | none => .unsupported
                "codegen: the store fragment cannot encode this program (int literals and arithmetic, the five ref forms; effect-only program values refuse the print gate)"
      else
      match Morph.Frontend.HIRLower.toHIRProgram prog with
      | none => .unsupported
          "codegen: program leaves the HIR fragment (stage B compiles first-order let/assign/return programs only)"
      | some hprog =>
          match Morph.HIRToMIR.lowerProgram hprog with
          | none =>
              -- Stage C: control flow does not lower to a single block, so a
              -- straight-line refusal falls through to the CFG lowering rather
              -- than reporting unsupported. Straight-line programs keep the
              -- proved Stage B path (`lowerProgram` + `emitClif`); only the
              -- branching one takes this branch, and its text is checked by
              -- C6's native rows until C4b's theorem lands.
              match Morph.HIRToMIRCorrect.lowerProgramCFGDesugared hprog with
              | none =>
                  -- Stage C item C8 / build-first item 1: the call fragment.
                  -- Top-level `fn` declarations become the function table,
                  -- and statement-level calls to them lower to a
                  -- multi-function MIR program emitted whole (D-7 option C
                  -- slice D2).
                  match Morph.HIRFunc.toCallProg hprog with
                  | none => .unsupported
                      "codegen: program is outside the branch fragment (straight-line statements, if, and single-level while; no match statements or declarations inside loop bodies; see docs/STAGEC-SCOPE.md §3)"
                  | some cprog =>
                      match Morph.HIRFunc.lowerCallProg cprog with
                      | none => .unsupported
                          "codegen: program is outside the call fragment (statement-level calls to top-level functions; callee bodies call-free; no function named main)"
                      | some mprog =>
                          match Morph.Codegen.emitProg mprog with
                          | some text => .value text
                          | none => .unsupported
                              "codegen: the emitted call program is not renderable (unit-typed bodies, unslotted results)"
              | some (Sum.inl func) =>
                  match Morph.Clif.Cfg.emitCfg func with
                  | some text => .value text
                  | none => .unsupported
                      "codegen: the CLIF block subset cannot encode this program (switch, non-leading phi, missing edge argument, bool constants)"
              | some (Sum.inr msg) => .unsupported msg
          | some func =>
              match Morph.Codegen.emitClif func with
              | some text => .value text
              | none => .unsupported
                  "codegen: the CLIF subset cannot encode this program (unit-valued programs, div/mod, bitwise andb/orb/xorb, bool constants, copy, memory, calls)"

/-- Where `build` writes its artifact: the input's extension replaced by `clif`
(`main.hum` → `main.clif`), or `.clif` appended when the name has no extension.
Only the last path component is consulted, so dots in directory names survive. -/
def clifArtifactPath (path : String) : String :=
  match (path.splitOn "/").reverse with
  | [] => path ++ ".clif"
  | base :: dirs =>
      let stem :=
        match base.splitOn "." with
        | [] => base
        | [_] => base
        | segs => String.intercalate "." segs.dropLast
      String.intercalate "/" (dirs.reverse ++ [stem ++ ".clif"])

/-- The text the CLI prints for an outcome (the exit code is `Main.lean`'s
decision: values exit 0, everything else exits 1). -/
def report (out : Outcome) : String :=
  match out with
  | .value s => s
  | .parseFailed s => s
  | .stuck => "stuck: evaluation got stuck or exhausted its fuel"
  | .typeError s => s
  | .unsupported s => s

/-! ## The LSP server (the workshop item T1's MVP: diagnostics)

A minimal Language Server Protocol server over stdio: Content-Length
framing, hand-rolled JSON (no dependencies), diagnostics for parse
errors — the structured `ParseError` positions map directly to LSP
ranges. Type errors have no positions yet (the checker's messages are
unpositioned), so the MVP publishes parse diagnostics only; the
limitation is documented in the demo doc.

Protocol subset: `initialize` (the capabilities: full sync, no
providers yet), `initialized` and unknown notifications ignored,
`textDocument/didOpen` and `textDocument/didChange` publish the
document's parse diagnostics, `shutdown` responds null, `exit` quits.
-/

/-- Escape a string for JSON: the two mandatory escapes plus the
whitespace controls an editor sends. -/
def jsonEscape (s : String) : String :=
  s.data.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c => acc ++ String.singleton c) ""

/-- One parse error as an LSP diagnostic. LSP positions are 0-based;
the parser's line/col are 1-based. -/
def diagnosticJson (e : Morph.Frontend.ParseError) : String :=
  let line := e.line - 1
  let col := e.col - 1
  let pos := "{\"line\":" ++ toString line ++ ",\"character\":" ++ toString col ++ "}"
  "{\"range\":{\"start\":" ++ pos ++ ",\"end\":" ++ pos ++ "},\"severity\":1,\"message\":\"" ++ jsonEscape e.message ++ "\"}"

/-- The diagnostics array for a document: the parse errors, in order. -/
def charPrefixOf (needle chars : List Char) : Bool :=
  match needle, chars with
  | [], _ => true
  | _ :: _, [] => false
  | n :: ns, c :: cs => n == c && charPrefixOf ns cs

/-- Consume the JSON string-body's chars until the closing quote,
passing the two-char escapes through. -/
def takeJsonChars : List Char → List Char
  | [] => []
  | '\\' :: c :: rest' => '\\' :: c :: takeJsonChars rest'
  | '"' :: _ => []
  | c :: rest' => c :: takeJsonChars rest'

/-- After the `"key"` match: skip whitespace, expect the colon, skip
whitespace, expect the opening quote; return the rest. -/
def afterColon (chars : List Char) : Option (List Char) :=
  match chars with
  | [] => none
  | c :: rest' =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' then afterColon rest'
      else if c == '"' then some rest'
      else none

def afterKey (chars : List Char) : Option (List Char) :=
  match chars with
  | [] => none
  | c :: rest' =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' then afterKey rest'
      else if c == ':' then afterColon rest'
      else none

/-- Find `"key": "value"` in a JSON body (whitespace-tolerant around the
colon) and return the raw (still escaped) value. Char-list search —
good enough for the flat shapes this server consumes. -/
partial def jsonStrFieldRaw (body : String) (key : String) : Option String :=
  let keyChars := ("\"" ++ key ++ "\"").data
  let rec go (chars : List Char) : Option String :=
    if charPrefixOf keyChars chars then
      match afterKey (chars.drop keyChars.length) with
      | some rest' => some (String.ofList (takeJsonChars rest'))
      | none => go (chars.drop keyChars.length)
    else
      match chars with
      | [] => none
      | _ :: rest' => go rest'
  go body.data

/-- Unescape the JSON string escapes the MVP's writer emits. -/
def jsonUnescapeChars (chars : List Char) : List Char :=
  match chars with
  | [] => []
  | '\\' :: c :: rest' =>
      let ch := match c with
        | 'n' => '\n' | 'r' => '\r' | 't' => '\t'
        | other => other
      ch :: jsonUnescapeChars rest'
  | c :: rest' => c :: jsonUnescapeChars rest'

/-- The body's `method` field. -/
def extractMethod (body : String) : Option String :=
  (jsonStrFieldRaw body "method").map (fun raw => String.ofList (jsonUnescapeChars raw.data))

/-- The body's numeric `id` field (requests only). -/
def digitsAfterColon (chars : List Char) : Option String :=
  match chars with
  | [] => none
  | c :: rest' =>
      if c == ' ' || c == '\t' || c == '\r' || c == '\n' then digitsAfterColon rest'
      else if c == ':' then digitsAfterColon rest'
      else if c.isDigit then
        some (String.ofList ((c :: rest').takeWhile fun ch => ch.isDigit))
      else none

/-- The body's numeric `id` field (requests only). -/
def extractId (body : String) : Option String :=
  let keyChars := "\"id\"".data
  let rec go (chars : List Char) : Option String :=
    if charPrefixOf keyChars chars then
      digitsAfterColon (chars.drop keyChars.length)
    else
      match chars with
      | [] => none
      | _ :: rest' => go rest'
  go body.data

/-- The didOpen/didChange params' uri and the document's text (from the
full-sync change). -/
def extractDoc (body : String) : Option (String × String) := do
  let uri ← jsonStrFieldRaw body "uri"
  let text ← jsonStrFieldRaw body "text"
  pure (String.ofList (jsonUnescapeChars uri.data),
        String.ofList (jsonUnescapeChars text.data))

/-- Read the LSP header block (the lines up to the empty one) and
return the Content-Length value, or none at EOF. -/
private partial def readHeaders (stdin : IO.FS.Stream) : IO (Option Nat) := do
  let rec go : IO (Option Nat) := do
    let line ← stdin.getLine
    if line == "" then
      return none
    let t := line.trim
    if t == "" then
      return some 0
    match t.splitOn ": " with
    | ["Content-Length", n] =>
        let rest ← go
        match rest with
        | some 0 => return some n.toNat!
        | other => return other
    | _ => go
  go

def respondInitialize (id : String) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":{\"capabilities\":{\"textDocumentSync\":1,\"hoverProvider\":true,\"definitionProvider\":true}}}"

/-- The shutdown response: null result. -/
def respondNull (id : String) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":null}"

/-- Frame a message body with the Content-Length header the protocol
requires. -/
def diagnosticsJson (src : String) : String :=
  match Morph.Frontend.parseProgram src with
  | .error errs =>
      "[" ++ String.intercalate "," (errs.map diagnosticJson) ++ "]"
  | .ok _ => "[]"
def frame (body : String) : String :=
  "Content-Length: " ++ toString body.length ++ "\r\n\r\n" ++ body

/-- The char-prefix test. -/
def publishDiagnostics (uri : String) (diags : String) : String :=
  "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{\"uri\":\"" ++ jsonEscape uri ++ "\",\"diagnostics\":" ++ diags ++ "}}"

/-- The symbol's hover text: the let-bound variable's name and where it
was declared (1-based, as `morph run` prints positions). -/
def hoverText (name : String) (line : Nat) : String :=
  s!"let-bound variable `{name}` (declared at line {line})"

/-- The identifier token under a 0-based LSP position, if any. -/
def symbolAt (src : String) (line : Nat) (character : Nat) :
    Option Morph.Frontend.Token :=
  (Morph.Frontend.tokenize src).find? fun t =>
    match t.kind with
    | .identifier =>
        t.line >= 1 && t.line - 1 == line &&
          character >= t.col - 1 && character < t.col - 1 + t.lexeme.length
    | _ => false

/-- The first `let`-binding of `name`: the `let` keyword followed by the
identifier, as 0-based position. -/
def definitionPos (src : String) (name : String) : Option (Nat × Nat) :=
  let rec go (prevLet : Bool) : List Morph.Frontend.Token → Option (Nat × Nat)
    | [] => none
    | t :: rest =>
        match t.kind with
        | .keyword k =>
            if k == "let" then go true rest else go false rest
        | .identifier =>
            if prevLet && t.lexeme == name then
              some (t.line - 1, t.col - 1)
            else
              go false rest
        | _ => go false rest
  go false (Morph.Frontend.tokenize src)

/-- A hover response for the symbol under the cursor, or null when the
cursor is not on an identifier. -/
def hoverResponse (id : String) (name : String) (line : Nat)
    (character : Nat) (declLine : Nat) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":{\"contents\":{\"kind\":\"plaintext\",\"value\":\"" ++
    jsonEscape (hoverText name declLine) ++
    "\"},\"range\":{\"start\":{\"line\":" ++ toString line ++
    ",\"character\":" ++ toString character ++ "},\"end\":{\"line\":" ++
    toString line ++ ",\"character\":" ++ toString (character + name.length) ++ "}}}}"

/-- A definition response: the declaration site's location in the
current document, or null. -/
def definitionResponse (id : String) (uri : String) (line : Nat) (col : Nat) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":{\"uri\":\"" ++
    jsonEscape uri ++
    "\",\"range\":{\"start\":{\"line\":" ++ toString line ++
    ",\"character\":" ++ toString col ++ "},\"end\":{\"line\":" ++
    toString line ++ ",\"character\":" ++ toString col ++ "}}}}"

/-- The capabilities with hover and definition providers. -/
def respondInitializeFull (id : String) : String :=
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":{\"capabilities\":{\"textDocumentSync\":1,\"hoverProvider\":true,\"definitionProvider\":true}}}"

/-- The body's numeric field (whitespace-tolerant around the colon). -/
def jsonNumField (body : String) (key : String) : Option Nat :=
  let keyChars := ("\"" ++ key ++ "\"").data
  let rec go (chars : List Char) : Option Nat :=
    if charPrefixOf keyChars chars then
      match digitsAfterColon (chars.drop keyChars.length) with
      | some ds => some ds.toNat!
      | none => none
    else
      match chars with
      | [] => none
      | _ :: rest' => go rest'
  go body.data

/-- The hover request's params: the document uri, the 0-based position. -/
def extractPosition (body : String) : Option (String × Nat × Nat) := do
  let line ← jsonNumField body "line"
  let character ← jsonNumField body "character"
  let uri ← jsonStrFieldRaw body "uri"
  pure (uri, line, character)

/-- The server's open-document store: the uri to the text. -/
abbrev DocStore := IO.Ref (List (String × String))

def docStoreGet (store : DocStore) (uri : String) : IO (Option String) := do
  let docs ← store.get
  pure (docs.lookup uri)

def docStoreSet (store : DocStore) (uri : String) (text : String) : IO Unit := do
  let docs ← store.get
  store.set ((uri, text) :: (docs.filter fun p => p.1 != uri))

/-- The LSP loop: frame, dispatch, repeat until `exit` or EOF. -/
partial def lspLoop : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let store ← IO.mkRef ([] : List (String × String))
  -- An interactive client keeps the pipe open: every frame must be
  -- flushed, or the editor never sees it.
  let emit (msg : String) : IO Unit := do
    stdout.write msg.toUTF8
    stdout.flush
  let rec go : IO UInt32 := do
    let mL ← readHeaders stdin
    match mL with
    | none => return 0
    | some 0 => go
    | some len =>
        let bytes ← stdin.read (len.toUSize)
        let body := String.fromUTF8! bytes
        match extractMethod body with
        | some "initialize" =>
            emit (frame (respondInitialize (extractId body |>.getD "0")))
            go
        | some "shutdown" =>
            emit (frame (respondNull (extractId body |>.getD "0")))
            go
        | some "exit" => return 0
        | some "textDocument/didOpen" | some "textDocument/didChange" =>
            match extractDoc body with
            | some (uri, text) => do
                docStoreSet store uri text
                emit (frame (publishDiagnostics uri (diagnosticsJson text)))
                go
            | none => go
        | some "textDocument/hover" =>
            match extractPosition body with
            | some (uri, line, character) => do
                let srcOpt ← docStoreGet store uri
                let id := extractId body |>.getD "0"
                let res :=
                  match srcOpt with
                  | none => respondNull id
                  | some text =>
                      match symbolAt text line character with
                      | none => respondNull id
                      | some tok =>
                          match definitionPos text tok.lexeme with
                          | some (dl, _) =>
                              hoverResponse id tok.lexeme line character (dl + 1)
                          | none => respondNull id
                emit (frame res)
                go
            | none => go
        | some "textDocument/definition" =>
            match extractPosition body with
            | some (uri, line, character) => do
                let srcOpt ← docStoreGet store uri
                let id := extractId body |>.getD "0"
                let res :=
                  match srcOpt with
                  | none => respondNull id
                  | some text =>
                      match symbolAt text line character with
                      | none => respondNull id
                      | some tok =>
                          match definitionPos text tok.lexeme with
                          | some (dl, dc) =>
                              definitionResponse id uri dl dc
                          | none => respondNull id
                emit (frame res)
                go
            | none => go
        | _ => go
  go

end Morph.Driver
