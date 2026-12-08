/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Runtime
import Morph.Specs.TaintFlow.Lemmas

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
    {es : List Expr}
    (h : ∀ e, e ∈ es → evalWithFuel fuel ctx1 e = evalWithFuel fuel ctx2 e) :
    es.mapM (evalWithFuel fuel ctx1) = es.mapM (evalWithFuel fuel ctx2) := by
  induction es with
  | nil => rfl
  | cons a as ih =>
      simp only [List.mapM_cons]
      rw [h a (List.mem_cons.mpr (Or.inl rfl))]
      cases h2 : evalWithFuel fuel ctx2 a with
      | none => rfl
      | some v =>
          rw [ih (fun e he => h e (List.mem_cons.mpr (Or.inr he)))]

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
                (bind_congr (mapM_agree (fun e _ => ih hag e)) (fun argVals =>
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
          rw [mapM_agree (fun e _ => ih hag e)]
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
          rw [mapM_agree (fun e _ => ih hag e)]
      | arrayLit elems =>
          simp only [evalWithFuel]
          rw [mapM_agree (fun e _ => ih hag e)]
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

/-! ## The taint-side: the first-order noninterference -/

/-- The low-agreement: the bound-variable stacks equal, the `pub`
bindings pairwise equal. The confidentiality policy `l` labels each
free-variable name (`Label.le (l n) pub`: the `n`-binding is
attacker-observable). -/
def CtxAgreeLow (l : String → Morph.Specs.TaintFlow.Label)
    (ctx1 ctx2 : Morph.Executable.Context) : Prop :=
  ctx1.bvs = ctx2.bvs ∧ ∀ n, Morph.Specs.TaintFlow.Label.le (l n)
    Morph.Specs.TaintFlow.Label.pub → ctx1.getFv? n = ctx2.getFv? n

theorem CtxAgreeLow_pushBv {l : String → Morph.Specs.TaintFlow.Label}
    {ctx1 ctx2 : Morph.Executable.Context}
    (hag : CtxAgreeLow l ctx1 ctx2) (v : Expr) :
    CtxAgreeLow l (ctx1.pushBv v) (ctx2.pushBv v) := by
  refine ⟨?_, ?_⟩
  · exact congrArg (fun bvs => v :: bvs) hag.1
  · intro n hn
    simpa [Context.pushBv] using hag.2 n hn

mutual
/-- The free-variable references of an expression (the names whose
bindings the evaluation reads). -/
def fvars : Expr → List String
  | .bvar _ => []
  | .fvar n => [n]
  | .lit _ => []
  | .unop _ a => fvars a
  | .binop _ a b => fvars a ++ fvars b
  | .app f args => fvars f ++ fvarsList args
  | .lam _ body => fvars body
  | .let_ a b => fvars a ++ fvars b
  | .ifThenElse c t f => fvars c ++ fvars t ++ fvars f
  | .forLoop s e body => fvars s ++ fvars e ++ fvarsList body
  | .block es => fvarsList es
  | .match_ scrut bs => fvars scrut ++ fvarsBranches bs
  | .field_ a _ => fvars a
  | .pipe a f => fvars a ++ fvars f
  | .typeAsc a _ => fvars a
  | .none_ => []
  | .some_ a => fvars a
  | .ok_ a => fvars a
  | .err_ a => fvars a
  | .nullCoalesce a b => fvars a ++ fvars b
  | .tuple_ es => fvarsList es
  | .arrayLit es => fvarsList es
  | .arrayIndex a i => fvars a ++ fvars i
  | .refCreate a _ _ => fvars a
  | .refLoad a => fvars a
  | .refStore a v _ => fvars a ++ fvars v
  | .refFree a => fvars a
  | .refCast a _ => fvars a
def fvarsList : List Expr → List String
  | [] => []
  | e :: es => fvars e ++ fvarsList es
def fvarsBranches : List (Pattern × Expr) → List String
  | [] => []
  | (_, b) :: rest => fvars b ++ fvarsBranches rest
end


theorem fvarsList_mem {n : String} {es : List Expr}
    (hn : n ∈ fvarsList es) : ∃ x, x ∈ es ∧ n ∈ fvars x := by
  induction es with
  | nil => exact absurd hn (by simp [fvarsList])
  | cons e es ih =>
      simp only [fvarsList, List.mem_append, List.mem_cons] at hn
      rcases hn with hn | hn
      · exact ⟨e, List.mem_cons.mpr (Or.inl rfl), hn⟩
      · obtain ⟨x, hx, hnx⟩ := ih hn
        exact ⟨x, List.mem_cons.mpr (Or.inr hx), hnx⟩

theorem fvarsList_mpr {n : String} {x : Expr} {es : List Expr}
    (hx : x ∈ es) (hnx : n ∈ fvars x) : n ∈ fvarsList es := by
  induction es with
  | nil => exact absurd hx (by simp)
  | cons e es ih =>
      simp only [fvarsList, List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx'
      · exact Or.inl hnx
      · exact Or.inr (ih hx')


/-- **The first-order fragment**: no closures, no applications, no
pipes, no pattern-binding. The closure-soundness finding (the module
docstring) is what excludes `lam`/`app`/`pipe` — a closure's free
references resolve at the call site, so the static references do not
bound the reads; `match_` is excluded because the pattern bindings
carry the scrutinee VALUE's taint (dynamic). The for-loop's counter
(the pushed value is the literal counter, identical in both runs) and
the `let_` binding (the pushed value is the sub-evaluation's result,
equal across the runs by the sub-agreement) are sound and stay. -/
inductive FirstOrder : Expr → Prop where
  | bvar (n : Nat) : FirstOrder (.bvar n)
  | fvar (name : String) : FirstOrder (.fvar name)
  | lit (v : Morph.Core.Value) : FirstOrder (.lit v)
  | unop (op : Morph.Core.Operator) (a : Expr) :
      FirstOrder a → FirstOrder (.unop op a)
  | binop (op : Morph.Core.Operator) (a b : Expr) :
      FirstOrder a → FirstOrder b → FirstOrder (.binop op a b)
  | let_ (a b : Expr) : FirstOrder a → FirstOrder b → FirstOrder (.let_ a b)
  | ifThenElse (c t f : Expr) :
      FirstOrder c → FirstOrder t → FirstOrder f →
      FirstOrder (.ifThenElse c t f)
  | forLoop (s e : Expr) (body : List Expr) :
      FirstOrder s → FirstOrder e → (∀ x ∈ body, FirstOrder x) →
      FirstOrder (.forLoop s e body)
  | block (es : List Expr) :
      (∀ x ∈ es, FirstOrder x) → FirstOrder (.block es)
  | field_ (a : Expr) (name : String) :
      FirstOrder a → FirstOrder (.field_ a name)
  | typeAsc (a : Expr) (t : Morph.Core.Typ) :
      FirstOrder a → FirstOrder (.typeAsc a t)
  | none_ : FirstOrder .none_
  | some_ (a : Expr) : FirstOrder a → FirstOrder (.some_ a)
  | ok_ (a : Expr) : FirstOrder a → FirstOrder (.ok_ a)
  | err_ (a : Expr) : FirstOrder a → FirstOrder (.err_ a)
  | nullCoalesce (a b : Expr) :
      FirstOrder a → FirstOrder b → FirstOrder (.nullCoalesce a b)
  | tuple_ (es : List Expr) :
      (∀ x ∈ es, FirstOrder x) → FirstOrder (.tuple_ es)
  | arrayLit (es : List Expr) :
      (∀ x ∈ es, FirstOrder x) → FirstOrder (.arrayLit es)
  | arrayIndex (a i : Expr) :
      FirstOrder a → FirstOrder i → FirstOrder (.arrayIndex a i)
  | refCreate (a : Expr) (cap : Morph.Core.Capability) (t : Morph.Core.Typ) :
      FirstOrder a → FirstOrder (.refCreate a cap t)
  | refLoad (a : Expr) : FirstOrder a → FirstOrder (.refLoad a)
  | refStore (a v : Expr) (t : Morph.Core.Typ) :
      FirstOrder a → FirstOrder v → FirstOrder (.refStore a v t)
  | refFree (a : Expr) : FirstOrder a → FirstOrder (.refFree a)
  | refCast (a : Expr) (cap : Morph.Core.Capability) :
      FirstOrder a → FirstOrder (.refCast a cap)

/-- **First-order noninterference** (the D5 statement): two runs of the
evaluator on a first-order program whose references are all `pub`,
from contexts agreeing on the `pub` bindings, return the same value —
the high bindings are unobservable. The pushed-binding arms (`let_`,
`forLoop`) upgrade to the full agreement (the pushed values are equal
across the runs by the sub-agreement), where `eval_agree` carries the
bodies. -/
theorem eval_low_agree (l : String → Morph.Specs.TaintFlow.Label)
    (fuel : Nat) {μ1 μ2 : Morph.Executable.Context}
    (hlow : CtxAgreeLow l μ1 μ2)
    (e : Expr) (hfo : FirstOrder e)
    (hrefs : ∀ n ∈ fvars e, Morph.Specs.TaintFlow.Label.le (l n)
      Morph.Specs.TaintFlow.Label.pub) :
    evalWithFuel fuel μ1 e = evalWithFuel fuel μ2 e := by
  induction fuel generalizing μ1 μ2 e hfo hrefs with
  | zero => simp [evalWithFuel]
  | succ fuel ih =>
      cases hfo with
      | bvar n => simp [evalWithFuel, Context.getBv?, hlow.1]
      | fvar name =>
          simp only [evalWithFuel, Context.getFv?]
          exact hlow.2 name (hrefs name (by simp [fvars]))
      | lit v => rfl
      | unop op a ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn)) (fun v => rfl)
      | binop op a b ha hb =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]; exact Or.inl hn)))
            (fun _ =>
              bind_congr (ih hlow b hb
                (fun n hn => hrefs n (by
                  simp [fvars, List.mem_append]; exact Or.inr hn)))
                (fun v => rfl))
      | let_ a b ha hb =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]; exact Or.inl hn)))
            (fun v =>
              ih (CtxAgreeLow_pushBv hlow v) b hb
                (fun n hn => hrefs n (by
                  simpa [fvars] using List.mem_append.mpr (Or.inr hn))))
      | ifThenElse c t f hc ht hf =>
          simp only [evalWithFuel]
          refine bind_congr (ih hlow c hc
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]; exact Or.inl hn))) ?_
          intro cv
          cases cv with
          | lit v =>
              cases v with
              | bool b =>
                  cases b with
                  | true =>
                      exact ih hlow t ht (fun n hn => hrefs n (by
                        simp [fvars, List.mem_append]
                        exact Or.inr (Or.inl hn)))
                  | false =>
                      exact ih hlow f hf (fun n hn => hrefs n (by
                        simp [fvars, List.mem_append]
                        exact Or.inr (Or.inr hn)))
              | _ => rfl
          | _ => rfl
      | forLoop s stop body hs he hb =>
          simp only [evalWithFuel]
          refine bind_congr (ih hlow s hs
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]; exact Or.inl hn))) ?_
          intro sv
          refine bind_congr (ih hlow stop he
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]
              exact Or.inr (Or.inl hn)))) ?_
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
                              (ih (CtxAgreeLow_pushBv hlow (.lit (.int n)))
                                (.block body) (FirstOrder.block body hb)
                                (fun m hm => by
                                  rcases fvarsList_mem hm with ⟨x, hxb, hnx⟩
                                  exact hrefs m (by
                                    simp only [fvars]
                                    exact List.mem_append.mpr
                                      (Or.inr (fvarsList_mpr hxb hnx)))))
                              (fun _ =>
                                ih hlow
                                  (.forLoop (.lit (.int (n + 1))) stop body)
                                  (FirstOrder.forLoop (.lit (.int (n + 1)))
                                    stop body (FirstOrder.lit _) he hb)
                                  (fun m hm => hrefs m (by
                                    simp only [fvars, List.mem_append,
                                      List.nil_append] at hm ⊢
                                    exact Or.elim hm
                                      (fun hb => Or.inl (Or.inr hb))
                                      (fun hc => Or.inr hc))))
                      | _ => rfl
                  | _ => rfl
              | _ => rfl
          | _ => rfl
      | block es hall =>
          simp only [evalWithFuel]
          rw [mapM_agree (fun x hx => ih hlow x (hall x hx)
            (fun n hn => hrefs n (by simpa [fvars] using fvarsList_mpr hx hn)))]
      | field_ a name ha =>
          exact ih hlow a ha
            (fun n hn => hrefs n (by simpa [fvars] using hn))
      | typeAsc a t ha =>
          exact ih hlow a ha
            (fun n hn => hrefs n (by simpa [fvars] using hn))
      | none_ => rfl
      | some_ a ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn))
            (fun v => by cases v <;> rfl)
      | ok_ a ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn))
            (fun v => by cases v <;> rfl)
      | err_ a ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn))
            (fun v => by cases v <;> rfl)
      | nullCoalesce a b ha hb =>
          simp only [evalWithFuel]
          refine bind_congr (ih hlow a ha
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]; exact Or.inl hn))) ?_
          intro v
          cases v with
          | lit inner =>
              cases inner with
              | some _ => rfl
              | none =>
                  exact ih hlow b hb
                    (fun n hn => hrefs n (by
                      simpa [fvars] using List.mem_append.mpr (Or.inr hn)))
              | _ => rfl
          | none_ =>
              exact ih hlow b hb
                (fun n hn => hrefs n (by
                  simpa [fvars] using List.mem_append.mpr (Or.inr hn)))
          | _ => rfl
      | tuple_ es hall =>
          simp only [evalWithFuel]
          rw [mapM_agree (fun x hx => ih hlow x (hall x hx)
            (fun n hn => hrefs n (by simpa [fvars] using fvarsList_mpr hx hn)))]
      | arrayLit es hall =>
          simp only [evalWithFuel]
          rw [mapM_agree (fun x hx => ih hlow x (hall x hx)
            (fun n hn => hrefs n (by simpa [fvars] using fvarsList_mpr hx hn)))]
      | arrayIndex a i ha hi =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]; exact Or.inl hn)))
            (fun _ =>
              bind_congr (ih hlow i hi
                (fun n hn => hrefs n (by
                  simp [fvars, List.mem_append]; exact Or.inr hn)))
                (fun v => rfl))
      | refCreate a cap t ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn)) (fun _ => rfl)
      | refLoad a ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn)) (fun _ => rfl)
      | refStore a v t ha hv =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n (by
              simp [fvars, List.mem_append]; exact Or.inl hn)))
            (fun _ =>
              bind_congr (ih hlow v hv
                (fun n hn => hrefs n (by
                  simp [fvars, List.mem_append]; exact Or.inr hn)))
                (fun _ => rfl))
      | refFree a ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn)) (fun _ => rfl)
      | refCast a cap ha =>
          simp only [evalWithFuel]
          exact bind_congr (ih hlow a ha
            (fun n hn => hrefs n hn)) (fun _ => rfl)

/-! ## The first-order noninterference pins -/

/-- The executable noninterference pin: a `pub`-referencing arithmetic
program under the constant-`pub` policy (the agreement is full). -/
example (fuel : Nat)
    (ctx1 ctx2 : Morph.Executable.Context)
    (h : ∀ n, ctx1.getFv? n = ctx2.getFv? n)
    (hb : ctx1.bvs = ctx2.bvs) :
    evalWithFuel fuel ctx1
      (.binop .add (.fvar "x") (.lit (.int 1))) =
    evalWithFuel fuel ctx2
      (.binop .add (.fvar "x") (.lit (.int 1))) :=
  eval_low_agree (fun _ => Morph.Specs.TaintFlow.Label.pub) fuel
    ⟨hb, fun n _ => h n⟩
    (.binop .add (.fvar "x") (.lit (.int 1)))
    (FirstOrder.binop .add (.fvar "x") (.lit (.int 1))
      (FirstOrder.fvar "x") (FirstOrder.lit _))
    (by
      intro n hn
      have hx : n = "x" := by simpa [fvars] using hn
      subst hx
      exact Morph.Specs.TaintFlow.le_refl _)


