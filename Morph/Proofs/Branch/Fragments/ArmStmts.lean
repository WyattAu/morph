/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.HIRToMIRCore
import Morph.HIRToMIRTotal

/-! ## Arm statement embedding and the flow helper (split from `Fragments`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- Variable-free expressions: no `.var` anywhere (deep). A loop-body binding
(`var`/`assign`) with a `.var` right-hand side would alias the source register,
which the header phis then overwrite on behalf of the carried id — the HIR
keeps the old value while the MIR reads the new one. Literals and operations
allocate fresh registers, so only `.var` aliases. Statement conditions and
discards only read, so they need no restriction. -/
inductive VarFree : HIR.Expr → Prop where
  | lit (v : Value) : VarFree (.lit v)
  | unop (op : Operator) (e : HIR.Expr) : VarFree e → VarFree (.unop op e)
  | binop (op : Operator) (a b : HIR.Expr) :
      VarFree a → VarFree b → VarFree (.binop op a b)
  | let_ (id : HIR.Id) (init body : HIR.Expr) :
      VarFree init → VarFree body → VarFree (.let id init body)
  | block (es : List HIR.Expr) :
      (∀ e ∈ es, VarFree e) → VarFree (.block es)

/-- Statement lists an `if` arm may contain: no `varDecl`, no `assign` (see the
module note). `return` is allowed and is terminal, like everywhere else.
`break`/`continue` are allowed here so an arm inside a loop body can leave it:
validity is enforced by the lowering (under `loop = none` they refuse, making
those theorem cases vacuous), not by the predicate. -/
inductive ArmStmts (budget : Nat) : List HIR.Stmt → Prop where
  | nil : ArmStmts budget []
  | exprStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → ArmStmts budget rest →
      ArmStmts budget (.exprStmt e :: rest)
  | nop (rest : List HIR.Stmt) : ArmStmts budget rest → ArmStmts budget (.nop :: rest)
  | ifStmt (c : HIR.Expr) (th el : List HIR.Stmt) (rest : List HIR.Stmt) :
      IsStraight c → SLWeight c < budget →
      ArmStmts budget th → ArmStmts budget el → ArmStmts budget rest →
      ArmStmts budget (.ifStmt c th el :: rest)
  | returnStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → ArmStmts budget (.returnStmt e :: rest)
  | breakStmt (rest : List HIR.Stmt) :
      ArmStmts budget rest → ArmStmts budget (.break :: rest)
  | continueStmt (rest : List HIR.Stmt) :
      ArmStmts budget rest → ArmStmts budget (.continue :: rest)

/-- Binding arms (C2c Phase A): `ArmStmts` plus `varDecl`/`assign`, for
TOP-LEVEL `if` arms only. `ArmStmts` itself stays binding-free on purpose:
`LoopStmts.ifStmtBreak` tails and every loop-body arm rely on the
binding-free gate (an arm `break` skips the tail while the static exit env
still mentions its registers), so the gate cannot move. Top-level arms are
different: there is no `break`/`continue` outside a loop (the lowering
refuses them when `loop = none`), and a `return`-arm exits the function
without claiming the tail env, while fall-through arms always run the tail
(which then materializes every bound register). The join therefore merges
the two arm-exit envs (`mergeIds`/`mkMergePhis`) and lowers the tail under
the merged env (Phase B: loop-keyed lowering switch plus the top-level C3
rework; this fragment is pure addition until then). Binders mirror
`LoopStmts` (including the `VarFree` RHS side condition the spine-literal
lemmas need). `break`/`continue` constructors are kept so the inclusion
below is total; under `loop = none` the lowering refuses them, making those
cases vacuous. -/
inductive BindArmStmts (budget : Nat) : List HIR.Stmt → Prop where
  | nil : BindArmStmts budget []
  | exprStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → BindArmStmts budget rest →
      BindArmStmts budget (.exprStmt e :: rest)
  | varDecl (id : HIR.Id) (τ : Typ) (init : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight init → SLWeight init < budget → BindArmStmts budget rest →
      VarFree init →
      BindArmStmts budget (.varDecl id τ init :: rest)
  | assign (id : HIR.Id) (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → BindArmStmts budget rest →
      VarFree e →
      BindArmStmts budget (.assign id e :: rest)
  | nop (rest : List HIR.Stmt) : BindArmStmts budget rest →
      BindArmStmts budget (.nop :: rest)
  | ifStmt (c : HIR.Expr) (th el : List HIR.Stmt) (rest : List HIR.Stmt) :
      IsStraight c → SLWeight c < budget →
      ArmStmts budget th → ArmStmts budget el → BindArmStmts budget rest →
      BindArmStmts budget (.ifStmt c th el :: rest)
  | returnStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      IsStraight e → SLWeight e < budget → BindArmStmts budget (.returnStmt e :: rest)
  | breakStmt (rest : List HIR.Stmt) :
      BindArmStmts budget rest → BindArmStmts budget (.break :: rest)
  | continueStmt (rest : List HIR.Stmt) :
      BindArmStmts budget rest → BindArmStmts budget (.continue :: rest)

/-- Every binding-free arm is a binding arm: constructor-for-constructor map.
Loop-body call sites keep `ArmStmts` (the gate); only the top-level `if`
will widen to `BindArmStmts` in Phase B. Nested `if` arms stay `ArmStmts`:
the lowering threads only one stale-`lastVal` fix per level, so an arm run
can reset its accumulator to `.unit` but cannot fix a nested arm's entry. -/
theorem ArmStmts_to_BindArmStmts {budget : Nat} :
    ∀ {ss : List HIR.Stmt}, ArmStmts budget ss → BindArmStmts budget ss
  | _, .nil => .nil
  | _, .exprStmt e rest h1 h2 h3 =>
      .exprStmt e rest h1 h2 (ArmStmts_to_BindArmStmts h3)
  | _, .nop rest h => .nop rest (ArmStmts_to_BindArmStmts h)
  | _, .ifStmt c th el rest h1 h2 hath hael h =>
      .ifStmt c th el rest h1 h2 hath hael (ArmStmts_to_BindArmStmts h)
  | _, .returnStmt e rest h1 h2 => .returnStmt e rest h1 h2
  | _, .breakStmt rest h => .breakStmt rest (ArmStmts_to_BindArmStmts h)
  | _, .continueStmt rest h => .continueStmt rest (ArmStmts_to_BindArmStmts h)

/-- Break-free arms: no `.break` anywhere (deep through nested arm `if`s).
`continue` is allowed (it recurses, so the exit env stays reachable) as are
`return` (propagates) and straight-line steps. A loop-body `if` with
break-free arms may bind after it (top-level `break` is terminal in the
lowering, so the exit env is exact); an `if` whose arms may break must have
a binding-free tail (see `LoopStmts.ifStmtBreak`), because an arm `break`
skips the tail while the static exit env still mentions its registers. -/
inductive ArmNoBreak : List HIR.Stmt → Prop where
  | nil : ArmNoBreak []
  | exprStmt (e : HIR.Expr) (rest : List HIR.Stmt) :
      ArmNoBreak rest → ArmNoBreak (.exprStmt e :: rest)
  | nop (rest : List HIR.Stmt) : ArmNoBreak rest → ArmNoBreak (.nop :: rest)
  | ifStmt (c : HIR.Expr) (th el : List HIR.Stmt) (rest : List HIR.Stmt) :
      ArmNoBreak th → ArmNoBreak el → ArmNoBreak rest →
      ArmNoBreak (.ifStmt c th el :: rest)
  | returnStmt (e : HIR.Expr) (rest : List HIR.Stmt) : ArmNoBreak (.returnStmt e :: rest)
  | continueStmt (rest : List HIR.Stmt) :
      ArmNoBreak rest → ArmNoBreak (.continue :: rest)

/-- Break-free arms never produce `.broke`: the only HIR step that yields it
is `.break` itself, which has no `ArmNoBreak` constructor. Arms run from a
value accumulator (every caller passes `.unit`), so the `nil` case cannot
inherit a `.broke` either. The loop-body worker uses this to discharge the
`broke` subcase of a break-free-arm `if`.
Replacing the accumulator never produces `.broke`: a value stays a value
and every other flow is untouched (the `.broke` case itself is absurd). -/
theorem HFlow_replace_ne_broke {acc : HFlow} (u : HIR.Expr) (h : acc ≠ .broke) :
    acc.replace u ≠ .broke := by
  cases acc with
  | value _ => simp [HFlow.replace]
  | broke => exact absurd rfl h
  | returned _ => simp [HFlow.replace]
  | continued => simp [HFlow.replace]
  | stuck => simp [HFlow.replace]


end Morph.HIRToMIRCorrect
