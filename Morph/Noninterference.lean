/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Runtime

/-!
# Noninterference: the evaluator-agreement engine (the D5 groundwork)

`docs/STAGED-SCOPE.md` §2's D5 sketches the taint-noninterference and
OCap bridges: two runs of the evaluator that agree on the
attacker-observable part of the state cannot be distinguished on the
attacker-observable part of the result. This module lands the engine
both bridges consume:

* `CtxAgree` — the two-context agreement (the bound-variable stacks
  equal, the free-variable bindings pairwise equal per name);
* `eval_agree` — **the two-run agreement**: for agreeing contexts, the
  evaluator returns the same value for the same expression, at the
  same fuel. Proved by induction on the fuel (the evaluator's
  recursion is genuinely non-structural: the `forLoop` and `match_`
  arms recurse at the same term-size, so the fuel induction is what
  carries the argument).

The taint-side specialization (the low-restricted agreement over the
first-order fragment — static reference-tracking is unsound for
higher-order closures, since a closure's free references resolve at
the call site) and the OCap side (the store semantics are D-9
placeholders) are the next slices; both consume `eval_agree`
verbatim.
-/

namespace Morph.Noninterference

open Morph.Runtime Morph.Executable Morph.Syntax

/-! ## The context agreement -/

/-- The two-context agreement: the bound-variable stacks equal, the
free-variable bindings pairwise equal (per name). -/
def CtxAgree (ctx1 ctx2 : Morph.Executable.Context) : Prop :=
  ctx1.bvs = ctx2.bvs ∧ ∀ n, ctx1.getFv? n = ctx2.getFv? n

theorem CtxAgree_pushBv {ctx1 ctx2 : Morph.Executable.Context}
    (hag : CtxAgree ctx1 ctx2) (v : Expr) :
    CtxAgree (ctx1.pushBv v) (ctx2.pushBv v) := by
  refine ⟨?_, ?_⟩
  · show v :: ctx1.bvs = v :: ctx2.bvs
    exact congrArg (fun bvs => v :: bvs) hag.1
  · intro n
    exact hag.2 n

theorem CtxAgree_pushBvs {ctx1 ctx2 : Morph.Executable.Context}
    (hag : CtxAgree ctx1 ctx2) (vs : List Expr) :
    CtxAgree (ctx1.pushBvs vs) (ctx2.pushBvs vs) := by
  refine ⟨?_, ?_⟩
  · show vs.reverse ++ ctx1.bvs = vs.reverse ++ ctx2.bvs
    exact congrArg (fun bvs => vs.reverse ++ bvs) hag.1
  · intro n
    exact hag.2 n

/-! ## The congruences -/

/-- The Option-bind congruence: pointwise-equal continuations give
equal binds. -/
theorem bind_congr {α β : Type} {x y : Option α} (h : x = y)
    {f g : α → Option β} (hfg : ∀ v, f v = g v) :
    (x >>= f) = (y >>= g) := by
  subst h
  cases x with
  | none => rfl
  | some a => exact hfg a

/-- The mapM congruence: pointwise-eval-agreeing element lists give
equal mapM results. -/
theorem mapM_agree {fuel : Nat} {ctx1 ctx2 : Morph.Executable.Context}
    (h : ∀ e : Expr, evalWithFuel fuel ctx1 e = evalWithFuel fuel ctx2 e)
    {es : List Expr} :
    es.mapM (evalWithFuel fuel ctx1) = es.mapM (evalWithFuel fuel ctx2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons]
      rw [h e]
      cases h2 : evalWithFuel fuel ctx2 e with
      | none => rfl
      | some v => rw [ih]

/-! ## The two-run agreement -/

/-- **The two-run agreement** (the D5 engine): for agreeing contexts,
the evaluator returns the same value for the same expression, at the
same fuel. The fuel induction is what carries the `forLoop` and
`match_` arms (their recursions are non-structural). -/
theorem eval_agree (fuel : Nat) :
    ∀ {ctx1 ctx2 : Morph.Executable.Context}, CtxAgree ctx1 ctx2 →
      ∀ e : Expr, evalWithFuel fuel ctx1 e = evalWithFuel fuel ctx2 e := by
  induction fuel with
  | zero => intro ctx1 ctx2 hag e; simp [evalWithFuel]
  | succ fuel ih =>
      intro ctx1 ctx2 hag e
      cases e with
      | bvar n => simp [evalWithFuel, Context.getBv?, hag.1]
      | fvar name => simp only [evalWithFuel, Context.getFv?]; exact hag.2 name
      | lit v => rfl
      | unop op a =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun v => rfl)
      | binop op a b =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun _ => bind_congr (ih hag b) (fun v => rfl))
      | app fn args =>
          simp only [evalWithFuel]
          refine bind_congr (ih hag fn) ?_
          intro fnVal
          cases fnVal with
          | lam n body =>
              dsimp only
              exact congrArg
                (fun doBody => if args.length ≠ n then none else doBody)
                (bind_congr (mapM_agree (ih hag)) (fun argVals =>
                  ih hag (substAll argVals.reverse body)))
          | _ => rfl
      | lam n body => rfl
      | let_ a b =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun v =>
            ih (CtxAgree_pushBv hag v) b)
      | ifThenElse c t f =>
          simp only [evalWithFuel]
          refine bind_congr (ih hag c) ?_
          intro cv
          cases cv with
          | lit v =>
              cases v with
              | bool b =>
                  cases b with
                  | true => exact ih hag t
                  | false => exact ih hag f
              | _ => rfl
          | _ => rfl
      | forLoop start stop body =>
          simp only [evalWithFuel]
          refine bind_congr (ih hag start) ?_
          intro sv
          refine bind_congr (ih hag stop) ?_
          intro ev
          cases sv with
          | lit v =>
              cases v with
              | int n =>
                  cases ev with
                  | lit w =>
                      cases w with
                      | int k =>
                          simp only
                          split
                          · rfl
                          · exact bind_congr
                              (ih (CtxAgree_pushBv hag (.lit (.int n))) (.block body))
                              (fun _ =>
                                ih hag (.forLoop (.lit (.int (n + 1)))
                                  stop body))
                      | _ => rfl
                  | _ => rfl
              | _ => rfl
          | _ => rfl
      | block exprs =>
          simp only [evalWithFuel]
          rw [mapM_agree (ih hag)]
      | match_ scrut branches =>
          simp only [evalWithFuel]
          refine bind_congr (ih hag scrut) ?_
          intro sv
          cases branches with
          | nil => rfl
          | cons b rest =>
              obtain ⟨pat, body⟩ := b
              simp only
              split
              · rename_i vs hmp
                exact ih (CtxAgree_pushBvs hag vs) body
              · rename_i hmp
                exact ih hag (.match_ sv rest)
      | field_ a _ => exact ih hag a
      | pipe a f =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun v => ih hag (.app f [v]))
      | typeAsc a _ => exact ih hag a
      | none_ => rfl
      | some_ a =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun v => by cases v <;> rfl)
      | ok_ a =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun v => by cases v <;> rfl)
      | err_ a =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun v => by cases v <;> rfl)
      | nullCoalesce a b =>
          simp only [evalWithFuel]
          refine bind_congr (ih hag a) ?_
          intro v
          cases v with
          | lit inner =>
              cases inner with
              | some _ => rfl
              | none => exact ih hag b
              | _ => rfl
          | none_ => exact ih hag b
          | _ => rfl
      | tuple_ elems =>
          simp only [evalWithFuel]
          rw [mapM_agree (ih hag)]
      | arrayLit elems =>
          simp only [evalWithFuel]
          rw [mapM_agree (ih hag)]
      | arrayIndex arr idx =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag arr) (fun _ => bind_congr (ih hag idx) (fun v => rfl))
      | refCreate a _ _ =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun _ => rfl)
      | refLoad a =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun _ => rfl)
      | refStore a v _ =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun _ => bind_congr (ih hag v) (fun _ => rfl))
      | refFree a =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun _ => rfl)
      | refCast a _ =>
          simp only [evalWithFuel]
          exact bind_congr (ih hag a) (fun _ => rfl)

/-! ## Pins -/

/-- Two contexts with pairwise-equal free-variable bindings evaluate a
program to the same value (the executable agreement pin). -/
example (fuel : Nat) (e : Expr)
    (ctx1 ctx2 : Morph.Executable.Context)
    (h : ∀ n, ctx1.getFv? n = ctx2.getFv? n)
    (hb : ctx1.bvs = ctx2.bvs) :
    evalWithFuel fuel ctx1 e = evalWithFuel fuel ctx2 e :=
  eval_agree fuel ⟨hb, h⟩ e

/-- The executable agreement pin: pairwise-equal free-variable bindings
give the same evaluation result, for any program and any fuel. -/
example (fuel : Nat) (e : Expr)
    (ctx1 ctx2 : Morph.Executable.Context)
    (h : ∀ n, ctx1.getFv? n = ctx2.getFv? n)
    (hb : ctx1.bvs = ctx2.bvs) :
    evalWithFuel fuel ctx1 e = evalWithFuel fuel ctx2 e :=
  eval_agree fuel ⟨hb, h⟩ e

end Morph.Noninterference
