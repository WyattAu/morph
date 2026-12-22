/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.HIRToMIRLower
import Morph.Frontend.HIRInterp
/-! ## `lowerStmtsCFG` equations (split from `Equations`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-! ## `lowerStmtsCFG` equations -/

/-- Nil under `arm = false`: the `(false, _)` pair always takes the
catch-all, so `hasVal` and `loop` stay free. -/
@[simp] theorem lowerStmtsCFG_nil_false (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId)) (supply nextB : Nat)
    (lastVal : ValId) (hasVal : Bool) (loop : Option LoopInfo) :
    lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop [] =
      some ⟨[], (match cont with | none => .return_ lastVal | some t => .goto t),
        [], lastVal, ρ, supply, nextB⟩ := by
  simp only [lowerStmtsCFG.eq_def]
  rfl

/-- Nil under `arm = true` with no value yet: the arm must still deliver
HIR `unit`, so it materializes `const unit` instead of leaking `lastVal`. -/
@[simp] theorem lowerStmtsCFG_nil_true_false (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId)) (supply nextB : Nat)
    (lastVal : ValId) (loop : Option LoopInfo) :
    lowerStmtsCFG bId cont true ρ supply nextB lastVal false loop [] =
      some ⟨[.const supply .unit],
        (match cont with | none => .return_ supply | some t => .goto t),
        [], supply, ρ, supply + 1, nextB⟩ := by
  simp only [lowerStmtsCFG.eq_def]
  rfl

/-- Nil under `arm = true` with a value: the pass-through record. -/
@[simp] theorem lowerStmtsCFG_nil_true_true (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId)) (supply nextB : Nat)
    (lastVal : ValId) (loop : Option LoopInfo) :
    lowerStmtsCFG bId cont true ρ supply nextB lastVal true loop [] =
      some ⟨[], (match cont with | none => .return_ lastVal | some t => .goto t),
        [], lastVal, ρ, supply, nextB⟩ := by
  simp only [lowerStmtsCFG.eq_def]
  rfl

@[simp] theorem lowerStmtsCFG_nop (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (loop : Option LoopInfo) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal loop
        (.nop :: rest) =
      lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal loop rest := by
  simp only [lowerStmtsCFG] <;> rfl

@[simp] theorem lowerStmtsCFG_exprStmt (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (loop : Option LoopInfo) (e : HIR.Expr) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal loop
        (.exprStmt e :: rest) =
      match lowerExpr ρ supply e with
      | some (v, ie, s1) =>
          match lowerStmtsCFG bId cont arm ρ s1 nextB v true loop rest with
          | some L => some { L with instrs := ie ++ L.instrs }
          | none => none
      | none => none := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `varDecl` under `loop = some`: refused in both arm modes (the `arm`
flag stays free; the equation holds by casing on it). -/
@[simp] theorem lowerStmtsCFG_varDecl_some (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool) (info : LoopInfo)
    (id : HIR.Id) (τ : Typ) (init : HIR.Expr) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal (some info)
        (.varDecl id τ init :: rest) = none := by
  cases arm <;> simp only [lowerStmtsCFG] <;> rfl

/-- `varDecl` under `loop = none`: binds in both arm modes. -/
@[simp] theorem lowerStmtsCFG_varDecl_none (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (id : HIR.Id) (τ : Typ) (init : HIR.Expr) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal none
        (.varDecl id τ init :: rest) =
      match lowerExpr ρ supply init with
      | some (vb, ib, s1) =>
          match lowerStmtsCFG bId cont arm ((id, vb) :: ρ) s1 nextB lastVal
              true none rest with
          | some L => some { L with instrs := ib ++ L.instrs }
          | none => none
      | none => none := by
  cases arm <;> simp only [lowerStmtsCFG] <;> rfl

/-- `assign` under `arm = true`, `loop = some`: refused (the loop-worker
gate). -/
@[simp] theorem lowerStmtsCFG_assign_true_some (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId)) (supply nextB : Nat)
    (lastVal : ValId) (hasVal : Bool) (info : LoopInfo) (id : HIR.Id)
    (e : HIR.Expr) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont true ρ supply nextB lastVal hasVal (some info)
        (.assign id e :: rest) = none := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `assign` under `arm = true`, `loop = none`: top-level arms may rebind
(Phase B). -/
@[simp] theorem lowerStmtsCFG_assign_true_none (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId)) (supply nextB : Nat)
    (lastVal : ValId) (hasVal : Bool) (id : HIR.Id) (e : HIR.Expr)
    (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont true ρ supply nextB lastVal hasVal none
        (.assign id e :: rest) =
      match lowerExpr ρ supply e with
      | some (v, ie, s1) =>
          match lowerStmtsCFG bId cont true (updAssoc ρ id v) s1 nextB lastVal
              true none rest with
          | some L => some { L with instrs := ie ++ L.instrs }
          | none => none
      | none => none := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `assign` under `arm = false`: no loop check (loop bodies rebind carried
registers), so `loop` stays free. -/
@[simp] theorem lowerStmtsCFG_assign_false (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (ρ : List (HIR.Id × ValId)) (supply nextB : Nat)
    (lastVal : ValId) (hasVal : Bool) (loop : Option LoopInfo) (id : HIR.Id)
    (e : HIR.Expr) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont false ρ supply nextB lastVal hasVal loop
        (.assign id e :: rest) =
      match lowerExpr ρ supply e with
      | some (v, ie, s1) =>
          match lowerStmtsCFG bId cont false (updAssoc ρ id v) s1 nextB lastVal
              true loop rest with
          | some L => some { L with instrs := ie ++ L.instrs }
          | none => none
      | none => none := by
  simp only [lowerStmtsCFG] <;> rfl

@[simp] theorem lowerStmtsCFG_returnStmt (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (loop : Option LoopInfo) (e : HIR.Expr) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal loop
        (.returnStmt e :: rest) =
      match lowerExpr ρ supply e with
      | some (v, ie, s1) => some ⟨ie, .return_ v, [], v, ρ, s1, nextB⟩
      | none => none := by
  simp only [lowerStmtsCFG] <;> rfl

@[simp] theorem lowerStmtsCFG_ifStmt (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (loop : Option LoopInfo) (c : HIR.Expr) (th el rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal loop
        (.ifStmt c th el :: rest) =
      match lowerExpr ρ supply c with
      | none => none
      | some (vc, ic, s1) =>
          match lowerStmtsCFG nextB (some (nextB + 2)) true ρ s1 (nextB + 3)
              lastVal false loop th with
          | none => none
          | some lt =>
              match lowerStmtsCFG (nextB + 1) (some (nextB + 2)) true ρ
                  lt.supply lt.next lastVal false loop el with
              | none => none
              | some le =>
                  match mergeIds ρ lt.ρ le.ρ with
                  | [] =>
                      match lowerStmtsCFG (nextB + 2) cont arm ρ (le.supply + 1)
                          le.next le.supply true loop rest with
                      | none => none
                      | some lr =>
                          some { instrs := ic
                                 term := .branch vc nextB (nextB + 1)
                                 blocks := lt.blocks ++ [⟨nextB, lt.instrs, lt.term⟩]
                                           ++ le.blocks ++ [⟨nextB + 1, le.instrs, le.term⟩]
                                           ++ [⟨nextB + 2,
                                               [.phi le.supply ((lt.blocks.getLast?.map (fun b => b.id)).getD nextB) lt.val,
                                                .phi le.supply ((le.blocks.getLast?.map (fun b => b.id)).getD (nextB + 1)) le.val] ++ lr.instrs,
                                               lr.term⟩] ++ lr.blocks
                                 val := lr.val
                                 ρ := lr.ρ
                                 supply := lr.supply
                                 next := lr.next + 1 }
                  | mids =>
                      match mkMergePhis ρ lt.ρ le.ρ (le.supply + 1)
                          ((lt.blocks.getLast?.map (fun b => b.id)).getD nextB)
                          ((le.blocks.getLast?.map (fun b => b.id)).getD (nextB + 1))
                          mids with
                      | none => none
                      | some (mphis, s2, ρm) =>
                          match lowerStmtsCFG (nextB + 2) cont arm ρm s2 le.next
                              le.supply true loop rest with
                          | none => none
                          | some lr =>
                              some { instrs := ic
                                     term := .branch vc nextB (nextB + 1)
                                     blocks := lt.blocks ++ [⟨nextB, lt.instrs, lt.term⟩]
                                               ++ le.blocks ++ [⟨nextB + 1, le.instrs, le.term⟩]
                                               ++ [⟨nextB + 2,
                                                   [.phi le.supply ((lt.blocks.getLast?.map (fun b => b.id)).getD nextB) lt.val,
                                                    .phi le.supply ((le.blocks.getLast?.map (fun b => b.id)).getD (nextB + 1)) le.val] ++ mphis ++ lr.instrs,
                                                   lr.term⟩] ++ lr.blocks
                                     val := lr.val
                                     ρ := lr.ρ
                                     supply := lr.supply
                                     next := lr.next + 1 } := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `break` outside a loop: refuses. -/
@[simp] theorem lowerStmtsCFG_break_none (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal none
        (.break :: rest) = none := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `break` inside a loop: snapshots carried registers, jumps to the exit. -/
@[simp] theorem lowerStmtsCFG_break_some (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool) (info : LoopInfo)
    (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal (some info)
        (.break :: rest) =
      match carryCopies ρ info.carried with
      | none => none
      | some copies =>
          some ⟨copies, .goto info.exit, [], lastVal, ρ, supply, nextB⟩ := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `continue` outside a loop: refuses. -/
@[simp] theorem lowerStmtsCFG_continue_none (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal none
        (.continue :: rest) = none := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `continue` inside a loop: snapshots carried registers, jumps to the header. -/
@[simp] theorem lowerStmtsCFG_continue_some (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool) (info : LoopInfo)
    (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal (some info)
        (.continue :: rest) =
      match carryCopies ρ info.carried with
      | none => none
      | some copies =>
          some ⟨copies, .goto info.header, [], lastVal, ρ, supply, nextB⟩ := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `while` under `loop = some`: no nesting. -/
@[simp] theorem lowerStmtsCFG_while_some (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool) (info : LoopInfo)
    (c : HIR.Expr) (body rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal (some info)
        (.whileLoop c body :: rest) = none := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `while` under `loop = none`: entry/header/body/exit allocation. -/
@[simp] theorem lowerStmtsCFG_while_none (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool) (c : HIR.Expr)
    (body rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal none
        (.whileLoop c body :: rest) =
      match mkCarried ρ supply
          ((dedupIds (assignedIds body)).filterMap
            (fun id => (rhoLookup ρ id).map (fun _ => id))) with
      | none => none
      | some (carried, sA, ρb) =>
          match lowerExpr ρb sA c with
          | none => none
          | some (vc, ic, s1) =>
              match lowerStmtsCFG (nextB + 2) (some nextB) false ρb (s1 + 1)
                  (nextB + 3) s1 true
                  (loop := some ⟨nextB, nextB + 1, carried⟩) body with
              | none => none
              | some lb =>
                  match lowerStmtsCFG (nextB + 1) cont arm ρb
                      (lb.supply + 1) lb.next lb.supply true none rest with
                  | none => none
                  | some lr =>
                      match mkHeaderPhis ρ bId carried
                          ((lb.blocks.getLast?.map fun b => b.id).getD
                            (nextB + 2))
                          lb.ρ
                          (backEdgePreds lb nextB) with
                      | none => none
                      | some phis =>
                          some { instrs := []
                                 term := .goto nextB
                                 blocks := lb.blocks ++
                                           [⟨nextB + 2,
                                             .const s1 .unit :: lb.instrs,
                                             lb.term⟩] ++
                                           [⟨nextB,
                                             phis ++ ic,
                                             .branch vc (nextB + 2)
                                               (nextB + 1)⟩] ++
                                           [⟨nextB + 1,
                                             .const lb.supply .unit ::
                                               lr.instrs,
                                             lr.term⟩] ++ lr.blocks
                                 val := lr.val
                                 ρ := lr.ρ
                                 supply := lr.supply
                                 next := lr.next } := by
  simp only [lowerStmtsCFG] <;> rfl

/-- `matchStmt` falls in the catch-all: the lowering has no match support. -/
@[simp] theorem lowerStmtsCFG_matchStmt (bId : MIR.BlockId)
    (cont : Option MIR.BlockId) (arm : Bool) (ρ : List (HIR.Id × ValId))
    (supply nextB : Nat) (lastVal : ValId) (hasVal : Bool)
    (loop : Option LoopInfo) (scrut : HIR.Expr)
    (arms : List (HIR.Pattern × List HIR.Stmt)) (rest : List HIR.Stmt) :
    lowerStmtsCFG bId cont arm ρ supply nextB lastVal hasVal loop
        (.matchStmt scrut arms :: rest) = none := by
  simp only [lowerStmtsCFG] <;> rfl


end Morph.HIRToMIRCorrect
