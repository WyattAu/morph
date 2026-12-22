/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.HIRToMIRLower
import Morph.Frontend.HIRInterp
/-! ## `runHIRStmts` equations (split from `Equations`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-! ## `runHIRStmts` equations -/

/-- Zero fuel: stuck without touching the environment. -/
@[simp] theorem runHIRStmts_zero (env : HEnv) (ss : List HIR.Stmt)
    (acc : HFlow) :
    runHIRStmts 0 env ss acc = ((.stuck, env) : HRan) := by
  simp only [runHIRStmts] <;> rfl

/-- Successor fuel on the empty list: the accumulator is the outcome. -/
@[simp] theorem runHIRStmts_nil (fuel : Nat) (env : HEnv) (acc : HFlow) :
    runHIRStmts (fuel + 1) env [] acc = (acc, env) := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_nop (fuel : Nat) (env : HEnv)
    (rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.nop :: rest) acc =
      runHIRStmts fuel env rest acc := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_exprStmt (fuel : Nat) (env : HEnv)
    (e : HIR.Expr) (rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.exprStmt e :: rest) acc =
      match evalHIR 256 env e with
      | none => ((.stuck, env) : HRan)
      | some v => runHIRStmts fuel env rest (.value v) := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_varDecl (fuel : Nat) (env : HEnv)
    (id : HIR.Id) (τ : Typ) (init : HIR.Expr) (rest : List HIR.Stmt)
    (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.varDecl id τ init :: rest) acc =
      match evalHIR 256 env init with
      | none => ((.stuck, env) : HRan)
      | some v => runHIRStmts fuel ((id, v) :: env) rest acc := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_assign (fuel : Nat) (env : HEnv)
    (id : HIR.Id) (e : HIR.Expr) (rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.assign id e :: rest) acc =
      match evalHIR 256 env e with
      | none => ((.stuck, env) : HRan)
      | some v => runHIRStmts fuel (updateHEnv env id v) rest acc := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_return (fuel : Nat) (env : HEnv)
    (e : HIR.Expr) (rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.returnStmt e :: rest) acc =
      match evalHIR 256 env e with
      | none => ((.stuck, env) : HRan)
      | some v => ((.returned v, env) : HRan) := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_break (fuel : Nat) (env : HEnv)
    (rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.break :: rest) acc =
      ((.broke, env) : HRan) := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_continue (fuel : Nat) (env : HEnv)
    (rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.continue :: rest) acc =
      ((.continued, env) : HRan) := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_while (fuel : Nat) (env : HEnv)
    (cond : HIR.Expr) (body rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.whileLoop cond body :: rest) acc =
      match runHIRWhile fuel env cond body with
      | (.value u, env') => runHIRStmts fuel env' rest (acc.replace u)
      | (f, env') => ((f, env') : HRan) := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_if (fuel : Nat) (env : HEnv)
    (cond : HIR.Expr) (th el rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.ifStmt cond th el :: rest) acc =
      match evalHIR 256 env cond with
      | some (.lit (.bool true)) =>
        match runHIRStmts fuel env th (.value (.lit .unit)) with
        | (.value u, env') => runHIRStmts fuel env' rest (acc.replace u)
        | (f, env') => ((f, env') : HRan)
      | some (.lit (.bool false)) =>
        match runHIRStmts fuel env el (.value (.lit .unit)) with
        | (.value u, env') => runHIRStmts fuel env' rest (acc.replace u)
        | (f, env') => ((f, env') : HRan)
      | _ => ((.stuck, env) : HRan) := by
  simp only [runHIRStmts] <;> rfl

@[simp] theorem runHIRStmts_match (fuel : Nat) (env : HEnv)
    (scrut : HIR.Expr) (arms : List (HIR.Pattern × List HIR.Stmt))
    (rest : List HIR.Stmt) (acc : HFlow) :
    runHIRStmts (fuel + 1) env (.matchStmt scrut arms :: rest) acc =
      match evalHIR 256 env scrut with
      | none => ((.stuck, env) : HRan)
      | some v =>
        match runHIRMatchArms fuel env v arms with
        | (.value u, env') => runHIRStmts fuel env' rest (acc.replace u)
        | (f, env') => ((f, env') : HRan) := by
  simp only [runHIRStmts] <;> rfl


end Morph.HIRToMIRCorrect
