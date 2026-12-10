/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Core
import Morph.Syntax
import Morph.Specs.TypeSystem.Spec
import Morph.Specs.Subtyping.Spec

namespace Morph.TypeChecker

open Morph.Core
open Morph.Syntax
open Morph.Specs.TypeSystem
open Morph.Specs.Subtyping

/-!
# Type Checker — Certified Executable Extraction

Extracts the type-checking algorithm from the formal `HasType` specification
in `Morph.Specs.TypeSystem.Spec` into executable functions.

## Components
- `synthType`: Bottom-up type synthesis (no annotations needed)
- `checkType`: Verify an expression against an expected type
- `unify`: Structural type unification for inference
- `typeCheckBlock`: Type-check an entire AST block (entry point)

See ADR-004 for bidirectional typing design.
-/

/-! ## Type Synthesis -/

/-- Synthesize the type of an expression in the given environment.
    Returns `none` if the expression is ill-typed or type cannot be determined
    (e.g., lambdas without annotations).

    For lambdas, bidirectional typing is needed; use `checkType` with an
    expected function type to infer lambda parameter types. -/
def synthType (bvs : List Typ) (env : TypEnv) (e : Expr) : Option Typ :=
  inferType bvs env e

/-! ## Type Checking -/

/-! Check that an expression has the expected type in the given environment.
    For lambdas, this performs bidirectional checking: given an expected
    function type, the parameter types are used to extend the de Bruijn
    context and check the body.

    For a `linearFunctionType` expectation (ADR-014) the parameters are pushed
    as plain types and each parameter must occur exactly once in the body
    (`countUses`).

    Checking mode also covers the *ambiguous constructs* whose synthesis is
    impossible by design (research loop 11, after Dunfield-Krishnaswami
    "Bidirectional Typing", ACM Computing Surveys 2021):
    - `.none_` accepts any `.optionType` expectation (rule `none_type`),
    - `.ok_ e` checks the body against the success component (rule `ok_type`),
    - `.err_ e` checks the body against the error component (rule `err_type`),
    - `.match_` synthesizes the scrutinee type and checks every arm against
      the expected result type (rules `match_type`/`ArmsTyped`).

    `.refCast` deliberately has NO checking rule: the judgment has no
    `refCast` rule either (capability casts are store-typed only, ADR-010
    amendment), so accepting one would be unsound.

    Soundness contract (proven as `Morph.Specs.TypeSystem.checkType_sound`,
    research program P13): `checkType bvs env e expected = true` implies
    `HasType bvs env e expected`. -/

mutual
/-- Check that an expression has the expected type in the given environment
    (bidirectional; see the module docstring above for the checking-mode
    coverage and the soundness contract). -/
def checkType (bvs : List Typ) (env : TypEnv) (e : Expr) (expected : Typ) : Bool :=
  match e with
  | .lam n body =>
    match expected with
    | .functionType paramTys retTy =>
      if _h : n = paramTys.length then
        checkType (paramTys.reverse ++ bvs) env body retTy
      else false
    | .linearFunctionType paramTys retTy =>
      if _h : n = paramTys.length then
        checkType (paramTys.reverse ++ bvs) env body retTy &&
          (List.range paramTys.length).all (fun i => countUses body i == 1)
      else false
    | _ => false
  | .none_ =>
    match expected with
    | .optionType _ => true
    | _ => false
  | .ok_ body =>
    match expected with
    | .resultType okTy _ => checkType bvs env body okTy
    | _ => false
  | .err_ body =>
    match expected with
    | .resultType _ errTy => checkType bvs env body errTy
    | _ => false
  | .match_ scrut arms =>
    match inferType bvs env scrut with
    | some tyScrut => checkArms bvs env tyScrut arms expected
    | none => false
  | _ =>
    match inferType bvs env e with
    | some t => decide (t = expected)
    | none => false
termination_by sizeOf e

/-- Executable pattern typing (loop 76): the bound types a pattern
    introduces against a scrutinee type, or `none` on a shape mismatch —
    the executable mirror of `PatTyped`. -/
def patTypes : Typ → Pattern → Option (List Typ)
  | _, .wild => some []
  | tyScrut, .var_ _ => some [tyScrut]
  | tyScrut, .lit_ l =>
    match litPatType l with
    | some τ => if decide (τ = tyScrut) then some [] else none
    | none => none
  | .optionType _, .none_ => some []
  | .optionType τ, .some_ p => patTypes τ p
  | .resultType τ _, .ok_ p => patTypes τ p
  | .resultType _ ε, .err_ p => patTypes ε p
  | _, _ => none

/-- Check every `match_` arm against the expected result type, with the arm's
    pattern-bound types in context — the executable mirror of
    `ArmsTyped`. An empty arm list yields `unitType` (rule `ArmsTyped.nil`). -/
def checkArms (bvs : List Typ) (env : TypEnv) (tyScrut : Typ)
    (arms : List (Pattern × Expr)) (expected : Typ) : Bool :=
  match arms with
  | [] => decide (expected = .unitType)
  | (pat, body) :: rest =>
    match patTypes tyScrut pat with
    | some tys =>
      checkType (tys ++ bvs) env body expected &&
      checkArms bvs env tyScrut rest expected
    | none => false
termination_by sizeOf arms
end

/-- **Subtyping-aware acceptance.** The exact check, or else a top-level
subtype of the inferred type.

The recursion inside `checkType` stays exact: function types are invariant in
this system (the subtyping relation is `neverType` bottom, `unitType` top, and
covariance only in `optionType`/`resultType`/`arrayType`), so a structural
sub-check has a determined expected type and subtyping would have nothing to
vary. Subtyping applies at the acceptance boundary, where the checker's leaf
compares the inferred type against the caller's expectation.

Soundness (`checkTypeAs_sound`, `Morph.Specs.TypeSystem`) yields a type the
expression *actually* has together with the subtyping witness, rather than
pretending `HasType` is subsumption-closed: the judgment is exact by design, and
adding subsumption to it would falsify the inversion lemmas (e.g. `boolType <:
unitType` would make "a bool literal has type `boolType`" false). -/
def checkTypeAs (bvs : List Typ) (env : TypEnv) (e : Expr) (expected : Typ) : Bool :=
  checkType bvs env e expected ||
    match inferType bvs env e with
    | some t => isSubtype t expected
    | none => false


/-! ## Equations as rewrite rules

`checkType` and `checkArms` are defined by well-founded recursion (they call
each other on structurally smaller arguments), so `simp [checkType]` cannot
unfold them on its own: the equation compiler's lemmas are not simp rules by
default. Marking them `[simp]` makes both the definitional unfolding *and* the
side conditions (the "this constructor does not match" hypotheses) usable by
`simp`/`rw`, which is what every soundness proof and test here needs. -/
attribute [simp] TypeChecker.checkType.eq_1 TypeChecker.checkType.eq_2
  TypeChecker.checkType.eq_3 TypeChecker.checkType.eq_4 TypeChecker.checkType.eq_5
  TypeChecker.checkType.eq_6 TypeChecker.checkType.eq_7 TypeChecker.checkType.eq_8
  TypeChecker.checkType.eq_9 TypeChecker.checkType.eq_10 TypeChecker.checkType.eq_11
  TypeChecker.checkArms.eq_1 TypeChecker.checkArms.eq_2

/-! ## Type Unification -/

/-- Structural unification of two types. Returns the most general unifier
    or `none` if unification fails.

    Unification rules:
    - Identical types unify trivially.
    - Array types unify if their element types and sizes match.
    - Function types unify if their parameter lists and return types match.
    - All other cases fail.

    This is a simple structural unifier — no type variables are introduced
    in the current type system. If type variables are added (e.g., for
    polymorphism), extend this with substitution.

    **Totality.** This used to be `partial`. The parameter sub-unifications sit
    inside a `zip`-`all` walk, which the structural termination checker cannot
    see through, so totality is by fuel: each recursive call consumes one unit
    and recurses into strict subterms. `tS` (the shipped type measure) counts
    every constructor as one, and the fuel consumed on a pair `(a, b)` is at
    most `tS a + tS b` by induction on the type (array nodes cost 1 plus their
    element; function nodes cost 1 plus the disjoint parameter/return
    budgets). `unify` seeds the recursion with `tS t1 + tS t2 + 1`, so the
    fuel can never run out on any pair of types; exhaustion would return
    conservative `none` instead of divergence. -/
def unifyFuel : Nat → Typ → Typ → Option Typ
  | 0, _, _ => none
  | fuel + 1, t1, t2 =>
    if t1 == t2 then some t1
    else
      match t1, t2 with
      | .arrayType e1 s1, .arrayType e2 s2 =>
        if s1 == s2 then
          match unifyFuel fuel e1 e2 with
          | some _ => some t1
          | none => none
        else none
      | .functionType ps1 r1, .functionType ps2 r2 =>
        if ps1.length == ps2.length then
          let paramOk :=
            (ps1.zip ps2).all (fun (p1, p2) => (unifyFuel fuel p1 p2).isSome)
          let retOk := (unifyFuel fuel r1 r2).isSome
          if paramOk && retOk then some t1 else none
        else none
      | _, _ => none

def unify (t1 t2 : Typ) : Option Typ :=
  unifyFuel (tS t1 + tS t2 + 1) t1 t2

/-! ## Block Type Checking -/

/-- Type-check an entire expression block. Returns `true` if every expression
    in the block is well-typed (i.e., `synthType` succeeds for each).

    The overall type of the block is the type of the last expression
    (or `unitType` if empty). -/
def typeCheckBlock (bvs : List Typ) (env : TypEnv) (exprs : List Expr) : Bool :=
  exprs.all (fun e => (synthType bvs env e).isSome)

/-! ## Error Reporting -/

/-- A compact rendering of an expression for diagnostic text. -/
def brief (e : Expr) : String :=
  let s : String := s!"{repr e}"
  if s.length <= 80 then s else (s.take 77).toString ++ "..."

mutual
/-- Best-effort explanation of a synthesis failure (the error corpus's
producer): the deepest failing subexpression and the local reason.
Falls back to a generic message where the checker's rule has no local
diagnosis. -/
def explainType (bvs : List Typ) (env : TypEnv) (e : Expr) : String :=
  match e with
  | .bvar n =>
    if n < bvs.length then s!"no type rule for the bound variable #{n}"
    else s!"unbound de Bruijn index {n} (the context has {bvs.length} binders)"
  | .fvar name =>
    match lookupTyp env name with
    | none => s!"unbound variable '{name}'"
    | some _ => s!"no type rule for variable '{name}'"
  | .lit v => s!"no type rule for the literal {repr v}"
  | .unop op a =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τ =>
      match op with
      | .not =>
        if τ = .boolType then s!"no type rule for {brief e}"
        else s!"operator not expects a bool, but {brief a} has type {repr τ}"
      | .notb | .sub =>
        if τ = .intType then s!"no type rule for {brief e}"
        else s!"operator {repr op} expects an int, but {brief a} has type {repr τ}"
      | _ => s!"no type rule for operator {repr op}"
  | .binop op a b =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some ta =>
      match inferType bvs env b with
      | none => explainType bvs env b
      | some tb =>
        s!"operator {repr op} cannot combine {repr ta} and {repr tb} ({brief a} and {brief b})"
  | .app fn args =>
    match inferType bvs env fn with
    | none => explainType bvs env fn
    | some τ =>
      match τ with
      | .functionType ps _ =>
        match explainArgs bvs env args with
        | some msg => msg
        | none =>
          s!"the call does not match the function type {repr τ}: {ps.length} parameter(s), {args.length} argument(s)"
      | .linearFunctionType ps _ =>
        match explainArgs bvs env args with
        | some msg => msg
        | none =>
          s!"the call does not match the function type {repr τ}: {ps.length} parameter(s), {args.length} argument(s)"
      | _ => s!"applying {brief fn}, which has type {repr τ}, not a function"
  | .lam _ _ =>
    "a lambda has no synthesized type; it needs an expected function type (annotate the call site)"
  | .let_ init body =>
    match inferType bvs env init with
    | none => explainType bvs env init
    | some τ1 => explainType (τ1 :: bvs) env body
  | .ifThenElse c t f =>
    match inferType bvs env c with
    | none => explainType bvs env c
    | some tc =>
      if tc = .boolType then
        match inferType bvs env t with
        | none => explainType bvs env t
        | some tt =>
          match inferType bvs env f with
          | none => explainType bvs env f
          | some tf =>
            s!"the branches have different types: {repr tt} and {repr tf}"
      else s!"the condition must be a bool, but {brief c} has type {repr tc}"
  | .forLoop start stop body =>
    match inferType bvs env start with
    | none => explainType bvs env start
    | some ts =>
      if ts = .intType then
        match inferType bvs env stop with
        | none => explainType bvs env stop
        | some te =>
          if te = .intType then
            match inferTypes (.intType :: bvs) env body with
            | some [.unitType] => s!"no type rule for {brief e}"
            | some _ => "the loop body must be a single unit expression"
            | none =>
              match explainArgs (.intType :: bvs) env body with
              | some msg => msg
              | none => "the loop body has no type"
          else s!"the loop bound must be an int, but {brief stop} has type {repr te}"
      else s!"the loop start must be an int, but {brief start} has type {repr ts}"
  | .block es =>
    match explainArgs bvs env es with
    | some msg => msg
    | none => "the empty block has no type"
  | .match_ scrut _ =>
    match inferType bvs env scrut with
    | none => explainType bvs env scrut
    | some _ =>
      "a match expression has no synthesized type; give it an expected type (an annotation or a checking context)"
  | .field_ a name =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τ =>
      match τ with
      | .structType _ fields =>
        match structFieldType fields name with
        | some _ => s!"no type rule for {brief e}"
        | none => s!"the struct {repr τ} has no field '{name}'"
      | _ => s!"field access on {brief a}, which has type {repr τ}, not a struct"
  | .pipe a f =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τa =>
      match inferType bvs env f with
      | none => explainType bvs env f
      | some (.functionType [τarg] _) =>
        if τa = τarg then s!"no type rule for {brief e}"
        else s!"the piped value has type {repr τa}, but the function takes {repr τarg}"
      | some τf =>
        s!"the right side of |> must be a one-argument function, but it has type {repr τf}"
  | .typeAsc a τ =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τ' =>
      s!"the annotation {repr τ} does not match the expression's type {repr τ'}"
  | .some_ a =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some _ => s!"no type rule for {brief e}"
  | .none_ | .ok_ _ | .err_ _ =>
    "this form has no synthesized type; it needs an expected type (an annotation or a checking context)"
  | .nullCoalesce a b =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τ1 =>
      match τ1 with
      | .optionType τa =>
        match inferType bvs env b with
        | none => explainType bvs env b
        | some τ2 =>
          match τ2 with
          | .optionType τb =>
            s!"the ?? operands are options of different types: {repr τa} and {repr τb}"
          | _ => s!"the right side of ?? must be an option, but it has type {repr τ2}"
      | _ => s!"the left side of ?? must be an option, but it has type {repr τ1}"
  | .tuple_ es =>
    match explainArgs bvs env es with
    | some msg => msg
    | none => s!"no type rule for {brief e}"
  | .arrayLit es =>
    match explainArgs bvs env es with
    | some msg => msg
    | none =>
      match es with
      | [] => "an empty array has no element type"
      | _ => "the array's elements have different types"
  | .arrayIndex arr idx =>
    match inferType bvs env arr with
    | none => explainType bvs env arr
    | some τ =>
      match τ with
      | .arrayType _ _ =>
        match inferType bvs env idx with
        | none => explainType bvs env idx
        | some τi =>
          s!"the index must be an int, but it has type {repr τi}"
      | _ => s!"indexing {brief arr}, which has type {repr τ}, not an array"
  | .refCreate a cap τ =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τ' =>
      s!"the refCreate annotation {repr τ} does not match the value's type {repr τ'}"
  | .refLoad a =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τ =>
      match τ with
      | .refType _ _ => s!"no type rule for {brief e}"
      | _ => s!"refLoad needs a reference, but {brief a} has type {repr τ}"
  | .refStore a v τ =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τa =>
      match τa with
      | .refType cap τ' =>
        if cap = .val then
          "refStore needs an exclusive reference, but the capability is 'val'"
        else if τ' = τ then
          match inferType bvs env v with
          | none => explainType bvs env v
          | some τv =>
            s!"the stored value has type {repr τv}, but the reference holds {repr τ}"
        else s!"the reference holds {repr τ'}, but the annotation says {repr τ}"
      | _ => s!"refStore needs a reference, but {brief a} has type {repr τa}"
  | .refFree a =>
    match inferType bvs env a with
    | none => explainType bvs env a
    | some τ =>
      match τ with
      | .refType cap _ =>
        if cap = .iso then s!"no type rule for {brief e}"
        else s!"refFree needs an exclusive ('iso') reference, but the capability is {repr cap}"
      | _ => s!"refFree needs a reference, but {brief a} has type {repr τ}"
  | .refCast _ _ =>
    "a capability cast is store-typed only; it has no type rule"
  termination_by sizeOf e

/-- The first argument whose type fails to synthesize, explained. -/
def explainArgs (bvs : List Typ) (env : TypEnv) (args : List Expr) :
    Option String :=
  match args with
  | [] => none
  | a :: rest =>
    match inferType bvs env a with
    | none => some (explainType bvs env a)
    | some _ => explainArgs bvs env rest
  termination_by sizeOf args
end

def formatTypeError (bvs : List Typ) (env : TypEnv) (e : Expr) (expected : Typ) : String :=
  match synthType bvs env e with
  | some actual =>
    s!"Type mismatch: expected {repr expected}, found {repr actual} in {repr e}"
  | none =>
    s!"Type error: {explainType bvs env e}"

/-! ## Utility: Infer Type of List of Expressions -/

def inferTypes (bvs : List Typ) (env : TypEnv) (exprs : List Expr) : Option (List Typ) :=
  exprs.foldlM (init := []) (fun acc e =>
    match synthType bvs env e with
    | some t => some (acc ++ [t])
    | none => none)

end Morph.TypeChecker
