/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.TopLevel.FuelBound

/-! ## The lowered CFG runs (split from `TopLevel`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

/-- Top corollary (C3 exit): a closed lowered program runs the oracle's value.
C7 cites this: HIR success (`runHIRProgram = value`) is MIR success
(`execFuncFrom = some`), with executor fuel `blockBound 1024`. The entry
block's `const 0 unit` prologue peels first (supply starts at 1, so register
0 is free); the worker then runs from `L.instrs`. Succeed-direction only:
C7 must not contrapose this for failure. -/
theorem lowerProgramCFG_correct (budget : Nat) (prog : HIR.Program)
    (f : Func) (progM : Program) (hlower : lowerProgramCFG prog = some f)
    (hss : BranchStmts budget prog.stmts) (w : Value)
    (hrun : runHIRProgram prog = .value (.lit w)) :
    execFuncFrom (blockBound 1024 prog.stmts) f
      ⟨fun _ => none, Store.empty⟩ = some w := by
  unfold lowerProgramCFG at hlower
  cases hc : lowerStmtsCFG 0 none false [] 1 1 0 false none prog.stmts with
  | none =>
      simp [hc] at hlower
  | some L =>
      simp [hc] at hlower
      obtain rfl := hlower
      obtain ⟨hmn, hms, hbnd, hnodr⟩ :=
        lowerStmtsCFG_branch_inv budget 0 none [] 1 1 0 false none prog.stmts
          L hc hss
      have hsub : ∀ b ∈ L.blocks, b ∈ (⟨"main", [],
          (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse, 0, .unitType⟩ : Func).blocks := by
        intro b hb
        exact List.Mem.tail _ (List.mem_reverse.mpr hb)
      have hrev : ∀ (l : List Block), (l.map Block.id).Nodup →
          (l.reverse.map Block.id).Nodup := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons b rest ih =>
            intro h
            rw [List.map_cons, List.nodup_cons] at h
            obtain ⟨hnotin, hnod⟩ := h
            have ihr := ih hnod
            rw [List.reverse_cons, List.map_append, List.map_singleton,
              List.nodup_append]
            refine ⟨ihr, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
            intro a ha x hx
            simp only [List.mem_singleton] at hx
            subst hx
            intro hcon
            have ha' : a ∈ rest.map Block.id := by
              obtain ⟨c, hc_mem, hc_id⟩ := List.mem_map.mp ha
              exact List.mem_map.mpr
                ⟨c, List.mem_reverse.mp hc_mem, hc_id⟩
            exact hnotin (hcon ▸ ha')
      have hmap0 : (((⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
          L.blocks.reverse).map Block.id) =
          0 :: L.blocks.reverse.map Block.id := rfl
      have hnodf : (((⟨"main", [],
          (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse, 0, .unitType⟩ : Func).blocks).map
          Block.id).Nodup := by
        show (((⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
          L.blocks.reverse).map Block.id).Nodup
        rw [hmap0]
        refine List.nodup_cons.mpr ⟨?_, hrev _ hnodr⟩
        intro hm
        obtain ⟨b, hb, hbid⟩ := List.mem_map.mp hm
        obtain ⟨hlo, -⟩ := hbnd b (List.mem_reverse.mp hb)
        rw [hbid] at hlo
        exact absurd hlo (by decide)
      have hmem_entry : (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ∈
          (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse :=
        List.Mem.head _
      have hfind_entry : findBlock
          ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse, 0, .unitType⟩ 0 =
          some (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) :=
        findBlock_of_nodup_mem hnodf hmem_entry
      cases hp : runHIRStmts 1024 [] prog.stmts (.value (.lit .unit)) with
      | mk out henv' =>
          have hout : out = .value (.lit w) := by
            have h1 : (runHIRStmts 1024 [] prog.stmts
                (.value (.lit .unit))).1 = .value (.lit w) := hrun
            rw [hp] at h1
            simp only [] at h1
            exact h1
          have hfresh : FreshAbove ([] : List (HIR.Id × ValId)) 1 := by
            intro j u hmem
            exact absurd hmem (by simp)
          have hrel : RelEnv ([] : HEnv) []
              (Env.update (fun _ => none) 0 .unit) := by
            intro id u hlook
            exact absurd hlook (by simp [rhoLookup])
          have hacc : Env.update (fun _ => none : Morph.MIR.Env) 0 .unit 0 =
              some .unit := by
            simp [Env.update]
          have hexec0 : execInstrsFullFromIn progM none
              ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩
              [.const 0 .unit] =
              some (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                Store.empty⟩ : FullEnv) := rfl
          have happ : execInstrsFullFromIn progM none
              ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩
              ([.const 0 .unit] ++ L.instrs) =
              execInstrsFullFromIn progM none
                (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                  Store.empty⟩ : FullEnv) L.instrs := by
            rw [execInstrsFullFromIn_append, hexec0]
          cases hF : blockBound 1024 prog.stmts with
          | zero =>
              have h1 : blockBound 1024 prog.stmts ≥ 1 := by
                rw [blockBound]; omega
              omega
          | succ F' =>
              have hpeel : execBlockFromIn progM (F' + 1)
                  ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                    Block) :: L.blocks.reverse, 0, .unitType⟩ none
                  (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block)
                  ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩ =
                  execBlockFromIn progM (F' + 1)
                    ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                      Block) :: L.blocks.reverse, 0, .unitType⟩ none
                    ⟨0, L.instrs, L.term⟩
                    (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                      Store.empty⟩ : FullEnv) :=
                execBlockFromIn_instrs_prefix progM F'
                  ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                    Block) :: L.blocks.reverse, 0, .unitType⟩ none 0
                  [.const 0 .unit] L.instrs L.term _ _ happ
              have hrunF : execFuncFrom (F' + 1)
                  ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                    Block) :: L.blocks.reverse, 0, .unitType⟩
                  ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩ =
                  execBlockFromIn progM (F' + 1)
                    ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                      Block) :: L.blocks.reverse, 0, .unitType⟩ none
                    (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block)
                    ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩ := by
                rw [execFuncFrom_eq _ _ _ _ hfind_entry,
                  ← execBlockFromIn_eq]
              obtain ⟨w_u, hu, heq⟩ :=
                (lowerStmtsCFG_total_bound budget 0 [] 1 1 0 false prog.stmts
                  L hc hss hfresh (by decide) (by decide) .unit []
                  (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                    Store.empty⟩ : FullEnv) hrel hacc 1024 henv'
                  out hp progM _ none hsub hnodf (.lit w)).1 hout
              have hw : w = w_u := HIR.Expr.lit.inj hu
              subst hw
              rw [hF] at heq
              exact hrunF.trans (hpeel.trans heq)

/-! ## The lowered CFG runs -/
/-- Top program corollary for a binding-arm `if` head (C2c): a closed lowered
program whose statements are `.ifStmt c th el :: rest` with binding arms runs
the oracle's value. Mirrors `lowerProgramCFG_correct`, citing
`bindArm_if_top_inv` for `hbnd`/`hnodf` and `bindArm_if_closed_bound` for the
run. Succeed-direction only. -/
theorem lowerProgramCFG_bindArm_if_correct (budget : Nat) (prog : HIR.Program)
    (c : HIR.Expr) (th el rest : List HIR.Stmt)
    (hshape : prog.stmts = .ifStmt c th el :: rest)
    (f : Func) (progM : Program) (hlower : lowerProgramCFG prog = some f)
    (hstr : IsStraight c) (hlt : SLWeight c < budget)
    (hTh : BindArmStmts budget th) (hEl : BindArmStmts budget el)
    (hrs : BranchStmts budget rest) (w : Value)
    (hrun : runHIRProgram prog = .value (.lit w)) :
    execFuncFrom (blockBound 1024 prog.stmts) f
      ⟨fun _ => none, Store.empty⟩ = some w := by
  unfold lowerProgramCFG at hlower
  rw [hshape] at hlower
  cases hc : lowerStmtsCFG 0 none false [] 1 1 0 false none
      (.ifStmt c th el :: rest) with
  | none =>
      simp [hc] at hlower
  | some L =>
      simp [hc] at hlower
      obtain rfl := hlower
      obtain ⟨hmn, hms, hbnd, hnodr⟩ :=
        lowerStmtsCFG_bindArm_if_top_inv budget 0 [] 1 1 0 false c th el
          rest L hc hTh hEl hrs
      have hsub : ∀ b ∈ L.blocks, b ∈ (⟨"main", [],
          (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse, 0, .unitType⟩ : Func).blocks := by
        intro b hb
        exact List.Mem.tail _ (List.mem_reverse.mpr hb)
      have hrev : ∀ (l : List Block), (l.map Block.id).Nodup →
          (l.reverse.map Block.id).Nodup := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons b rest ih =>
            intro h
            rw [List.map_cons, List.nodup_cons] at h
            obtain ⟨hnotin, hnod⟩ := h
            have ihr := ih hnod
            rw [List.reverse_cons, List.map_append, List.map_singleton,
              List.nodup_append]
            refine ⟨ihr, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
            intro a ha x hx
            simp only [List.mem_singleton] at hx
            subst hx
            intro hcon
            have ha' : a ∈ rest.map Block.id := by
              obtain ⟨c, hc_mem, hc_id⟩ := List.mem_map.mp ha
              exact List.mem_map.mpr
                ⟨c, List.mem_reverse.mp hc_mem, hc_id⟩
            exact hnotin (hcon ▸ ha')
      have hmap0 : (((⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
          L.blocks.reverse).map Block.id) =
          0 :: L.blocks.reverse.map Block.id := rfl
      have hnodf : (((⟨"main", [],
          (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse, 0, .unitType⟩ : Func).blocks).map
          Block.id).Nodup := by
        show (((⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
          L.blocks.reverse).map Block.id).Nodup
        rw [hmap0]
        refine List.nodup_cons.mpr ⟨?_, hrev _ hnodr⟩
        intro hm
        obtain ⟨b, hb, hbid⟩ := List.mem_map.mp hm
        obtain ⟨hlo, -⟩ := hbnd b (List.mem_reverse.mp hb)
        rw [hbid] at hlo
        exact absurd hlo (by decide)
      have hmem_entry : (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ∈
          (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse :=
        List.Mem.head _
      have hfind_entry : findBlock
          ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) ::
            L.blocks.reverse, 0, .unitType⟩ 0 =
          some (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block) :=
        findBlock_of_nodup_mem hnodf hmem_entry
      cases hp : runHIRStmts 1024 [] prog.stmts (.value (.lit .unit)) with
      | mk out henv' =>
          rw [hshape] at hp
          have hout : out = .value (.lit w) := by
            have h1 : (runHIRStmts 1024 [] prog.stmts
                (.value (.lit .unit))).1 = .value (.lit w) := hrun
            rw [hshape] at h1
            rw [hp] at h1
            simp only [] at h1
            exact h1
          have hfresh : FreshAbove ([] : List (HIR.Id × ValId)) 1 := by
            intro j u hmem
            exact absurd hmem (by simp)
          have hrel : RelEnv ([] : HEnv) []
              (Env.update (fun _ => none) 0 .unit) := by
            intro id u hlook
            exact absurd hlook (by simp [rhoLookup])
          have hacc : Env.update (fun _ => none : Morph.MIR.Env) 0 .unit 0 =
              some .unit := by
            simp [Env.update]
          have hexec0 : execInstrsFullFromIn progM none
              ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩
              [.const 0 .unit] =
              some (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                Store.empty⟩ : FullEnv) := rfl
          have happ : execInstrsFullFromIn progM none
              ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩
              ([.const 0 .unit] ++ L.instrs) =
              execInstrsFullFromIn progM none
                (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                  Store.empty⟩ : FullEnv) L.instrs := by
            rw [execInstrsFullFromIn_append, hexec0]
          cases hF : blockBound 1024 (.ifStmt c th el :: rest) with
          | zero =>
              have h1 : blockBound 1024 (.ifStmt c th el :: rest) ≥ 1 := by
                rw [blockBound]; omega
              omega
          | succ F' =>
              have hpeel : execBlockFromIn progM (F' + 1)
                  ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                    Block) :: L.blocks.reverse, 0, .unitType⟩ none
                  (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block)
                  ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩ =
                  execBlockFromIn progM (F' + 1)
                    ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                      Block) :: L.blocks.reverse, 0, .unitType⟩ none
                    ⟨0, L.instrs, L.term⟩
                    (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                      Store.empty⟩ : FullEnv) :=
                execBlockFromIn_instrs_prefix progM F'
                  ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                    Block) :: L.blocks.reverse, 0, .unitType⟩ none 0
                  [.const 0 .unit] L.instrs L.term _ _ happ
              have hrunF : execFuncFrom (F' + 1)
                  ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                    Block) :: L.blocks.reverse, 0, .unitType⟩
                  ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩ =
                  execBlockFromIn progM (F' + 1)
                    ⟨"main", [], (⟨0, .const 0 .unit :: L.instrs, L.term⟩ :
                      Block) :: L.blocks.reverse, 0, .unitType⟩ none
                    (⟨0, .const 0 .unit :: L.instrs, L.term⟩ : Block)
                    ⟨(fun _ => none : Morph.MIR.Env), Store.empty⟩ := by
                rw [execFuncFrom_eq _ _ _ _ hfind_entry,
                  ← execBlockFromIn_eq]
              obtain ⟨w_u, hu, heq⟩ :=
                (lowerStmtsCFG_bindArm_if_closed_bound budget 0 [] 1 1 0
                  false c th el rest L hc hstr hlt hTh hEl hrs hfresh
                  (by decide) (by decide) .unit []
                  (⟨Env.update (fun _ => none : Morph.MIR.Env) 0 .unit,
                    Store.empty⟩ : FullEnv) hrel hacc rfl 1024 henv'
                  out hp progM _ none hsub hnodf (.lit w)).1 hout
              have hw : w = w_u := HIR.Expr.lit.inj hu
              subst hw
              rw [hF] at heq
              rw [hshape, hF]
              exact hrunF.trans (hpeel.trans heq)


end Morph.HIRToMIRCorrect
