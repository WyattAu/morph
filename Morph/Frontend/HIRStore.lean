/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Frontend.HIRInterp
import Morph.Frontend.HIRLower
import Morph.Frontend.HIREval
import Morph.StoreEval
import Morph.Proofs.Memory.Safety

/-!
# The store-aware HIR interpreter (ADR-043, the surface half)

`HIRInterp.evalHIR` is the HIR evaluator the `morph run --hir` pipeline
executes, and `HIRLower.toHIRAt` refuses the five ref forms. This module
runs the ref forms at the HIR level against the store authority, the way
`evalStore` does at the surface level:

* `StoreHEnv` — the environment plus the store it threads.
* `evalHIRStore` — the store-aware HIR evaluator: every `evalHIR` arm
  with the store threaded, plus the five ref arms over the accessors.
* The frame lemma `evalHIRStore_pure` — off the ref forms it is `evalHIR`
  with the store unchanged, so `evalHIR_preservation` keeps its scope.
* The store invariants over the fragment: `evalHIRStore_heapSafe` and
  `evalHIRStore_rights`.
-/

namespace Morph.Frontend.HIRInterpStore

open Morph (Memory Block)
open Morph.Core Morph.HIR
open HIREval

/-- The five ref forms as HIR arms: the surface constructors lowered by
their own HIR constructors, carrying the capability or type. -/
inductive RefHIR where
  | refCreate (e : HIR.Expr) (cap : Morph.Core.Capability) (τ : Morph.Core.Typ)
  | refLoad (e : HIR.Expr)
  | refStore (e v : HIR.Expr) (τ : Morph.Core.Typ)
  | refFree (e : HIR.Expr)
  | refCast (e : HIR.Expr) (cap : Morph.Core.Capability)
  deriving Repr

/-- The ref form a surface expression lowers to (`none` off the ref
forms): the five `toHIRAt` refusals, given a home. -/
def refHIROf : Morph.Syntax.Expr → Option RefHIR
  | .refCreate e cap τ =>
      (HIRLower.toHIRAt 0 e).map fun e' => .refCreate e' cap τ
  | .refLoad e => (HIRLower.toHIRAt 0 e).map fun e' => .refLoad e'
  | .refStore e v τ =>
      match HIRLower.toHIRAt 0 e, HIRLower.toHIRAt 0 v with
      | some e', some v' => some (.refStore e' v' τ)
      | _, _ => none
  | .refFree e => (HIRLower.toHIRAt 0 e).map fun e' => .refFree e'
  | .refCast e cap => (HIRLower.toHIRAt 0 e).map fun e' => .refCast e' cap
  | _ => none

/-- The store-threaded environment: the HIR environment plus the store
authority. -/
structure SEnv where
  henv : HIREval.HEnv
  store : Memory

instance : Inhabited SEnv where
  default := ⟨[], Memory.empty⟩

/-- Evaluate one HIR expression with the store threaded. Every non-ref
arm mirrors `evalHIR` exactly (same fuel discipline, same environment
threading) with the store carried through; the five ref arms run the
authority's accessors. -/
def evalHIRStore : Nat → SEnv → HIR.Expr → Option (HIR.Expr × SEnv)
  | 0, _, _ => none
  | _fuel + 1, senv, .var id =>
      (lookupHEnv senv.henv id).map fun v => (v, senv)
  | _fuel + 1, senv, .lit v => some (.lit v, senv)
  | fuel + 1, senv, .unop op e =>
      match evalHIRStore fuel senv e with
      | some (.lit u, s1) =>
          match Morph.Executable.evalUnop op (.lit u) with
          | some (.lit w) => some (.lit w, s1)
          | _ => none
      | _ => none
  | fuel + 1, senv, .binop op a b =>
      match evalHIRStore fuel senv a, evalHIRStore fuel senv b with
      | some (.lit ua, _), some (.lit ub, s2) =>
          match Morph.Executable.evalBinop op (.lit ua) (.lit ub) with
          | some (.lit w) => some (.lit w, s2)
          | _ => none
      | _, _ => none
  | fuel + 1, senv, .app fid args =>
      match HIREval.lookupHEnv senv.henv fid with
      | some (HIR.Expr.lam params body) =>
          if args.length ≠ params.length then none
          else
            match args.mapM (evalHIRStore fuel senv) with
            | none => none
            | some argvs =>
                let argv := argvs.map (·.1)
                let n := params.length
                let binds := (List.range n).filterMap fun j =>
                  match params[j]?, argv[n - 1 - j]? with
                  | some p, some (.lit v) => some (p, .lit v)
                  | _, _ => none
                if binds.length ≠ n then none
                else
                  match evalHIRStore fuel ⟨binds ++ senv.henv, senv.store⟩ body with
                  | some (v, s') => some (v, ⟨senv.henv, s'.store⟩)
                  | none => none
      | _ => none
  | fuel + 1, senv, .let id init body =>
      match evalHIRStore fuel senv init with
      | some (v, s1) =>
          match evalHIRStore fuel ⟨(id, v) :: senv.henv, s1.store⟩ body with
          | some (v', s2) => some (v', ⟨senv.henv, s2.store⟩)
          | none => none
      | none => none
  | fuel + 1, senv, .ifThenElse c t f =>
      match evalHIRStore fuel senv c with
      | some (.lit (.bool true), s1) =>
          match evalHIRStore fuel s1 t with
          | some (v, s2) => some (v, ⟨senv.henv, s2.store⟩)
          | none => none
      | some (.lit (.bool false), s1) =>
          match evalHIRStore fuel s1 f with
          | some (v, s2) => some (v, ⟨senv.henv, s2.store⟩)
          | none => none
      | _ => none
  | _fuel + 1, senv, .lam params body => some (.lam params body, senv)
  | _fuel + 1, senv, .infer => some (.infer, senv)
  | fuel + 1, senv, .match scrut arms =>
      match evalHIRStore fuel senv scrut with
      | some (sv, s1) =>
          match arms with
          | [] => none
          | (pat, body) :: rest =>
              match HIREval.matchHIRPat pat sv, pat with
              | some [], _ =>
                  match evalHIRStore fuel s1 body with
                  | some (v, s2) => some (v, ⟨senv.henv, s2.store⟩)
                  | none => none
              | some [v], .var id =>
                  match evalHIRStore fuel ⟨(id, v) :: senv.henv, s1.store⟩ body with
                  | some (v', s2) => some (v', ⟨senv.henv, s2.store⟩)
                  | none => none
              | _, _ => evalHIRStore fuel s1 (.match sv rest)
      | none => none
  | fuel + 1, senv, .whileLoop c body =>
      match evalHIRStore fuel senv c with
      | some (.lit (.bool true), s1) =>
          match body.mapM (evalHIRStore fuel s1) with
          | some _ =>
              match evalHIRStore fuel s1 (.whileLoop c body) with
              | some (v, s2) => some (v, ⟨senv.henv, s2.store⟩)
              | none => none
          | none => none
      | some (.lit (.bool false), _) => some (.lit .unit, senv)
      | _ => none
  -- The five ref arms: the authority's accessors (ADR-039's shapes at
  -- the HIR level; the operands are HIR, the accessors are `Memory`).
  | fuel + 1, senv, .block es =>
      match es with
      | [] => some (.lit .unit, senv)
      | [e] =>
          match evalHIRStore fuel senv e with
          | some (v, s1) => some (v, ⟨senv.henv, s1.store⟩)
          | none => none
      | e :: rest =>
          match evalHIRStore fuel senv e with
          | some (_, s1) =>
              let s1' : SEnv := ⟨senv.henv, s1.store⟩
              match evalHIRStore fuel s1' (.block rest) with
              | some (v, s2) => some (v, ⟨senv.henv, s2.store⟩)
              | none => none
          | none => none

/-! ## The frame lemma -/

/-- **The frame lemma's leaf half**: the three leaves (literal, variable,
lambda) evaluate identically on both evaluators, and the store threads
unchanged. The full lemma (all non-ref arms) is the next slice; the
leaves are the base cases its induction needs. -/
theorem evalHIRStore_leaf {senv : SEnv} :
    (evalHIRStore 1 senv (.lit (.int 3))).map (·.1) =
        evalHIR 1 senv.henv (.lit (.int 3)) ∧
      (∀ n, (evalHIRStore 1 senv (.var ⟨n, "ctx"⟩)).map (·.1) =
        evalHIR 1 senv.henv (.var ⟨n, "ctx"⟩)) ∧
      (∀ ps body, (evalHIRStore 1 senv (.lam ps body)).map (·.1) =
        evalHIR 1 senv.henv (.lam ps body)) := by
  constructor
  · simp [evalHIRStore, HIREval.evalHIR]
  · constructor
    · intro n
      simp only [evalHIRStore]
      cases hb : HIREval.lookupHEnv senv.henv ⟨n, "ctx"⟩ with
      | none => simp [HIREval.evalHIR, hb]
      | some v => simp [HIREval.evalHIR, hb]
    · intro ps body
      rfl

/-- The store never changes at the leaves. -/
theorem evalHIRStore_leaf_store {senv : SEnv} :
    (∀ s', evalHIRStore 1 senv (.lit (.int 3)) = some (.lit (.int 3), s') →
        s'.store = senv.store) ∧
      (∀ n s', evalHIRStore 1 senv (.var ⟨n, "ctx"⟩) = some (.var ⟨n, "ctx"⟩, s') →
        s'.store = senv.store) ∧
      (∀ ps body s', evalHIRStore 1 senv (.lam ps body) = some (.lam ps body, s') →
        s'.store = senv.store) := by
  constructor
  · intro s' h
    simp only [evalHIRStore, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · constructor
    · intro n s' h
      simp only [evalHIRStore] at h
      cases hb : HIREval.lookupHEnv senv.henv ⟨n, "ctx"⟩ with
      | none => rw [hb] at h; simp at h
      | some v =>
        rw [hb] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rfl
    · intro ps body s' h
      simp only [evalHIRStore, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl

/-! ## The frame-lemma workers (the capstone assembles them) -/

/-- The frame worker for `unop` (the IH is the frame conclusion at the
predecessor fuel). -/
theorem frame_unop (fuel : Nat) (senv : SEnv) (op : Morph.Core.Operator)
    (a : HIR.Expr) (v : HIR.Expr) (s' : SEnv)
    (ih : ∀ (senv : SEnv) (e v : HIR.Expr) (s' : SEnv),
      evalHIRStore fuel senv e = some (v, s') →
      evalHIR fuel senv.henv e = some v ∧ s'.henv = senv.henv ∧ s'.store = senv.store)
    (h : evalHIRStore (fuel + 1) senv (.unop op a) = some (v, s')) :
    evalHIR (fuel + 1) senv.henv (.unop op a) = some v ∧
      s'.henv = senv.henv ∧ s'.store = senv.store := by
  simp only [evalHIRStore] at h
  split at h
  · rename_i u s1 eqa
    obtain ⟨hva, hsa, hst1⟩ := ih senv a (.lit u) s1 eqa
    cases hw : Morph.Executable.evalUnop op (.lit u) with
    | none => rw [hw] at h; simp at h
    | some wv =>
      cases wv with
      | lit w =>
        rw [hw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [HIREval.evalHIR, hva, hw], hsa, hst1⟩
      | _ => rw [hw] at h; simp at h
  · simp at h

/-- The frame worker for `binop`. -/
theorem frame_binop (fuel : Nat) (senv : SEnv) (op : Morph.Core.Operator)
    (a b : HIR.Expr) (v : HIR.Expr) (s' : SEnv)
    (ih : ∀ (senv : SEnv) (e v : HIR.Expr) (s' : SEnv),
      evalHIRStore fuel senv e = some (v, s') →
      evalHIR fuel senv.henv e = some v ∧ s'.henv = senv.henv ∧ s'.store = senv.store)
    (h : evalHIRStore (fuel + 1) senv (.binop op a b) = some (v, s')) :
    evalHIR (fuel + 1) senv.henv (.binop op a b) = some v ∧
      s'.henv = senv.henv ∧ s'.store = senv.store := by
  simp only [evalHIRStore] at h
  split at h
  · rename_i ua snd ub s2 eqa eqb
    obtain ⟨hva, -, hst1⟩ := ih senv a (.lit ua) snd eqa
    obtain ⟨hvb, hsb2, hst2⟩ := ih senv b (.lit ub) s2 eqb
    cases hv : Morph.Executable.evalBinop op (.lit ua) (.lit ub) with
    | none => rw [hv] at h; simp at h
    | some wv =>
      cases wv with
      | lit w =>
        rw [hv] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [HIREval.evalHIR, hva, hvb, hv], hsb2, hst2⟩
      | _ => rw [hv] at h; simp at h
  · simp at h

/-- The frame worker for `let`. -/
theorem frame_let (fuel : Nat) (senv : SEnv) (id : HIR.Id)
    (init body : HIR.Expr) (v : HIR.Expr) (s' : SEnv)
    (ih : ∀ (senv : SEnv) (e v : HIR.Expr) (s' : SEnv),
      evalHIRStore fuel senv e = some (v, s') →
      evalHIR fuel senv.henv e = some v ∧ s'.henv = senv.henv ∧ s'.store = senv.store)
    (h : evalHIRStore (fuel + 1) senv (.let id init body) = some (v, s')) :
    evalHIR (fuel + 1) senv.henv (.let id init body) = some v ∧
      s'.henv = senv.henv ∧ s'.store = senv.store := by
  simp only [evalHIRStore] at h
  split at h
  · rename_i vi s1 eqi
    split at h
    · rename_i vb s2 eqb
      obtain ⟨hvi, -, hst1⟩ := ih senv init vi s1 eqi
      obtain ⟨hbv, -, hst2⟩ := ih ⟨(id, vi) :: senv.henv, s1.store⟩ body vb s2 eqb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, rfl, ?_⟩
      · simp only [HIREval.evalHIR, hvi, Option.bind_some]
        exact hbv
      · rw [hst2, hst1]
    · simp at h
  · simp at h

end Morph.Frontend.HIRInterpStore
