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

/-- The surface-to-AST desugaring for the five ref forms (ADR-043):
the parser produces `app (fvar "refCreate") [size, cap, typ]` — the store
evaluator expects `.refCreate size cap typ`. The capability and type
arguments are surface fvars that map to the AST's direct values. -/
def capOfFvar : Expr → Option Capability
  | .fvar "iso" => some .iso
  | .fvar "val" => some .val
  | .fvar "ref" => some .ref
  | _ => none

def typOfFvar : Expr → Option Typ
  | .fvar "int" => some .intType
  | .fvar "bool" => some .boolType
  | .fvar "string" => some .stringType
  | _ => none

def desugarRef : Expr → Expr
  | .app (.fvar "refCreate") [size, cap, typ] =>
      match capOfFvar cap, typOfFvar typ with
      | some c, some t => .refCreate (desugarRef size) c t
      | _, _ => .app (.fvar "refCreate") [desugarRef size, cap, typ]
  | .app (.fvar "refLoad") [loc] => .refLoad (desugarRef loc)
  | .app (.fvar "refStore") [loc, val, typ] =>
      match typOfFvar typ with
      | some t => .refStore (desugarRef loc) (desugarRef val) t
      | none => .app (.fvar "refStore") [desugarRef loc, desugarRef val, typ]
  | .app (.fvar "refFree") [loc] => .refFree (desugarRef loc)
  | .app (.fvar "refCast") [loc, cap] =>
      match capOfFvar cap with
      | some c => .refCast (desugarRef loc) c
      | none => .app (.fvar "refCast") [desugarRef loc, cap]
  | .app f args => .app (desugarRef f) (args.map desugarRef)
  | .binop op a b => .binop op (desugarRef a) (desugarRef b)
  | .unop op a => .unop op (desugarRef a)
  | .let_ init body => .let_ (desugarRef init) (desugarRef body)
  | .ifThenElse c t f =>
      .ifThenElse (desugarRef c) (desugarRef t) (desugarRef f)
  | e => e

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
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (desugarRef e) with
            | some (v, store') => go store' env rest (some v)
            | none => none
        | .varDecl x _ init :: rest =>
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (desugarRef init) with
            | some (v, store') =>
                go store' ((x.name, v) :: env) rest (some v)
            | none => none
        | .assign x e :: rest =>
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (desugarRef e) with
            | some (v, store') =>
                go store' (Morph.Interp.updateBinding env x.name v) rest (some v)
            | none => none
        | .returnStmt e :: _ =>
            match Morph.StoreEval.evalStore 512 store (Morph.Interp.ctxOf env) (desugarRef e) with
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
              match Morph.HIRToMIRCorrect.lowerProgramCFG hprog with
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
              | some func =>
                  match Morph.Clif.Cfg.emitCfg func with
                  | some text => .value text
                  | none => .unsupported
                      "codegen: the CLIF block subset cannot encode this program (switch, non-leading phi, missing edge argument, bool constants)"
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

end Morph.Driver
