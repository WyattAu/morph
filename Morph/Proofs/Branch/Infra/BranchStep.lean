/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.Proofs.Branch.Infra.BranchInv

/-! ## BranchStep (split from `Infra`) -/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR
open Morph.Frontend.HIREval
open Morph.Frontend.HIRInterp

theorem BranchStep_assign {budget : Nat} {id : HIR.Id} {e : HIR.Expr}
    (h : BranchStep budget (.assign id e)) :
    IsStraight e ∧ SLWeight e < budget := by
  cases h with
  | assign _ _ hs hb => exact ⟨hs, hb⟩

theorem BranchStep_if {budget : Nat} {c : HIR.Expr} {th el : List HIR.Stmt}
    (h : BranchStep budget (.ifStmt c th el)) :
    IsStraight c ∧ SLWeight c < budget ∧
      ArmStmts budget th ∧ ArmStmts budget el := by
  cases h with
  | ifStmt _ _ _ hs hb ht he => exact ⟨hs, hb, ht, he⟩

theorem BranchStmts_exprStmt {budget : Nat} {e : HIR.Expr} {rest : List HIR.Stmt}
    (h : BranchStmts budget (.exprStmt e :: rest)) :
    IsStraight e ∧ SLWeight e < budget ∧ BranchStmts budget rest := by
  cases h with
  | cons hs hrs =>
      obtain ⟨hstr, hb⟩ := BranchStep_exprStmt hs
      exact ⟨hstr, hb, hrs⟩

theorem BranchStmts_varDecl {budget : Nat} {id : HIR.Id} {τ : Typ}
    {init : HIR.Expr} {rest : List HIR.Stmt}
    (h : BranchStmts budget (.varDecl id τ init :: rest)) :
    IsStraight init ∧ SLWeight init < budget ∧ BranchStmts budget rest := by
  cases h with
  | cons hs hrs =>
      obtain ⟨hstr, hb⟩ := BranchStep_varDecl hs
      exact ⟨hstr, hb, hrs⟩

theorem BranchStmts_assign {budget : Nat} {id : HIR.Id} {e : HIR.Expr}
    {rest : List HIR.Stmt} (h : BranchStmts budget (.assign id e :: rest)) :
    IsStraight e ∧ SLWeight e < budget ∧ BranchStmts budget rest := by
  cases h with
  | cons hs hrs =>
      obtain ⟨hstr, hb⟩ := BranchStep_assign hs
      exact ⟨hstr, hb, hrs⟩

theorem BranchStmts_nop {budget : Nat} {rest : List HIR.Stmt}
    (h : BranchStmts budget (.nop :: rest)) : BranchStmts budget rest := by
  cases h with
  | cons hs hrs =>
      cases hs with
      | nop => exact hrs

theorem BranchStmts_returnStmt {budget : Nat} {e : HIR.Expr} {rest : List HIR.Stmt}
    (h : BranchStmts budget (.returnStmt e :: rest)) :
    IsStraight e ∧ SLWeight e < budget := by
  cases h with
  | cons hs _ => cases hs
  | returnStmt _ _ hs hb => exact ⟨hs, hb⟩

theorem BranchStmts_if {budget : Nat} {c : HIR.Expr} {th el rest : List HIR.Stmt}
    (h : BranchStmts budget (.ifStmt c th el :: rest)) :
    IsStraight c ∧ SLWeight c < budget ∧
      ArmStmts budget th ∧ ArmStmts budget el ∧ BranchStmts budget rest := by
  cases h with
  | cons hs hrs =>
      obtain ⟨hstr, hb, ht, he⟩ := BranchStep_if hs
      exact ⟨hstr, hb, ht, he, hrs⟩

theorem ArmStmts_exprStmt {budget : Nat} {e : HIR.Expr} {rest : List HIR.Stmt}
    (h : ArmStmts budget (.exprStmt e :: rest)) :
    IsStraight e ∧ SLWeight e < budget ∧ ArmStmts budget rest := by
  cases h with
  | exprStmt _ _ hs hb hr => exact ⟨hs, hb, hr⟩

theorem ArmStmts_nop {budget : Nat} {rest : List HIR.Stmt}
    (h : ArmStmts budget (.nop :: rest)) : ArmStmts budget rest := by
  cases h with
  | nop _ hr => exact hr

theorem ArmStmts_if {budget : Nat} {c : HIR.Expr} {th el rest : List HIR.Stmt}
    (h : ArmStmts budget (.ifStmt c th el :: rest)) :
    IsStraight c ∧ SLWeight c < budget ∧
      ArmStmts budget th ∧ ArmStmts budget el ∧ ArmStmts budget rest := by
  cases h with
  | ifStmt _ _ _ _ hs hb ht he hr => exact ⟨hs, hb, ht, he, hr⟩

theorem ArmStmts_returnStmt {budget : Nat} {e : HIR.Expr} {rest : List HIR.Stmt}
    (h : ArmStmts budget (.returnStmt e :: rest)) :
    IsStraight e ∧ SLWeight e < budget := by
  cases h with
  | returnStmt _ _ hs hb => exact ⟨hs, hb⟩

/-- One block, `return` terminator: run the instructions, read the register. -/
theorem execBlockFromIn_return (prog : Program) (F : Nat) (f : Func)
    (prev : Option MIR.BlockId) (id : MIR.BlockId) (is : List Instr) (v : ValId)
    (fenv fenv' : FullEnv)
    (hexec : execInstrsFullFromIn prog prev fenv is = some fenv') :
    execBlockFromIn prog (F + 1) f prev ⟨id, is, .return_ v⟩ fenv =
      fenv'.env v := by
  have hstep : execBlockFromIn prog (F + 1) f prev ⟨id, is, .return_ v⟩ fenv =
      (match execInstrsFullFromIn prog prev fenv is with
       | none => none
       | some fenv' => fenv'.env v) := rfl
  rw [hstep, hexec]

/-- One block, `goto` terminator: run the instructions, continue at the target
with the block as the predecessor edge. -/
theorem execBlockFromIn_goto (prog : Program) (F : Nat) (f : Func)
    (prev : Option MIR.BlockId) (id : MIR.BlockId) (is : List Instr)
    (t : MIR.BlockId) (fenv fenv' : FullEnv) (b' : Block)
    (hexec : execInstrsFullFromIn prog prev fenv is = some fenv')
    (hfind : findBlock f t = some b') :
    execBlockFromIn prog (F + 1) f prev ⟨id, is, .goto t⟩ fenv =
      execBlockFromIn prog F f (some id) b' fenv' := by
  have hstep : execBlockFromIn prog (F + 1) f prev ⟨id, is, .goto t⟩ fenv =
      (match execInstrsFullFromIn prog prev fenv is with
       | none => none
       | some fenv' =>
           match findBlock f t with
           | some b' => execBlockFromIn prog F f (some id) b' fenv'
           | none => none) := rfl
  rw [hstep, hexec, hfind]

/-- Replacing an entry block's instruction prefix with its result: when the
prefix runs to `fenv1`, the block runs the same as the suffix block from
`fenv1`. The worker uses it to peel expression code (`ie`) off the front of
an entry block, leaving the rest segment's entry for the induction
hypothesis. -/
theorem execBlockFromIn_instrs_prefix (prog : Program) (F : Nat) (f : Func)
    (prev : Option MIR.BlockId) (id : MIR.BlockId)
    (pre suf : List Instr) (t : Terminator) (fenv fenv1 : FullEnv)
    (happ : execInstrsFullFromIn prog prev fenv (pre ++ suf) =
      execInstrsFullFromIn prog prev fenv1 suf) :
    execBlockFromIn prog (F + 1) f prev ⟨id, pre ++ suf, t⟩ fenv =
      execBlockFromIn prog (F + 1) f prev ⟨id, suf, t⟩ fenv1 := by
  simp only [execBlockFromIn, happ]

/-- One block, `branch` terminator, condition true: continue at `t`. -/
theorem execBlockFromIn_branch_true (prog : Program) (F : Nat) (f : Func)
    (prev : Option MIR.BlockId) (id : MIR.BlockId) (is : List Instr)
    (c : ValId) (t e : MIR.BlockId) (fenv fenv' : FullEnv) (b' : Block)
    (hexec : execInstrsFullFromIn prog prev fenv is = some fenv')
    (hbool : fenv'.boolOf c = some true)
    (hfind : findBlock f t = some b') :
    execBlockFromIn prog (F + 1) f prev ⟨id, is, .branch c t e⟩ fenv =
      execBlockFromIn prog F f (some id) b' fenv' := by
  have hstep : execBlockFromIn prog (F + 1) f prev ⟨id, is, .branch c t e⟩ fenv =
      (match execInstrsFullFromIn prog prev fenv is with
       | none => none
       | some fenv' =>
           match fenv'.boolOf c with
           | some true =>
               match findBlock f t with
               | some b' => execBlockFromIn prog F f (some id) b' fenv'
               | none => none
           | some false =>
               match findBlock f e with
               | some b' => execBlockFromIn prog F f (some id) b' fenv'
               | none => none
           | none => none) := rfl
  rw [hstep, hexec]
  simp only [hbool, hfind]

/-- One block, `branch` terminator, condition false: continue at `e`. -/
theorem execBlockFromIn_branch_false (prog : Program) (F : Nat) (f : Func)
    (prev : Option MIR.BlockId) (id : MIR.BlockId) (is : List Instr)
    (c : ValId) (t e : MIR.BlockId) (fenv fenv' : FullEnv) (b' : Block)
    (hexec : execInstrsFullFromIn prog prev fenv is = some fenv')
    (hbool : fenv'.boolOf c = some false)
    (hfind : findBlock f e = some b') :
    execBlockFromIn prog (F + 1) f prev ⟨id, is, .branch c t e⟩ fenv =
      execBlockFromIn prog F f (some id) b' fenv' := by
  have hstep : execBlockFromIn prog (F + 1) f prev ⟨id, is, .branch c t e⟩ fenv =
      (match execInstrsFullFromIn prog prev fenv is with
       | none => none
       | some fenv' =>
           match fenv'.boolOf c with
           | some true =>
               match findBlock f t with
               | some b' => execBlockFromIn prog F f (some id) b' fenv'
               | none => none
           | some false =>
               match findBlock f e with
               | some b' => execBlockFromIn prog F f (some id) b' fenv'
               | none => none
           | none => none) := rfl
  rw [hstep, hexec]
  simp only [hbool, hfind]

/-- The join's phi pair on the taken edge: arriving from `p` fires the
`p`-phi, skips the other edge's phi, and runs the rest of the block with the
merged register bound. The miss side needs the edges distinct, which the
worker has from the exit-id ranges. -/
theorem execInstrsFullFromIn_phis_hit (prog : Program) (p : MIR.BlockId)
    (fenv : FullEnv) (vm : ValId) (te ee : MIR.BlockId) (tv ev : ValId)
    (ris : List Instr) (wv : Value)
    (hte : te = p) (hne : ee ≠ p) (hsrc : fenv.env tv = some wv) :
    execInstrsFullFromIn prog (some p) fenv
        ([.phi vm te tv, .phi vm ee ev] ++ ris) =
      execInstrsFullFromIn prog (some p)
        ⟨fenv.env.update vm wv, fenv.store⟩ ris := by
  simp only [List.cons_append, List.nil_append]
  rw [execInstrsFullFromIn_eq, execInstrsFullFromIn_eq,
    execInstrsFullFrom_phi_hit _ _ _ _ _ _ hte, hsrc]
  simp only [execInstrsFullFrom_phi_miss _ _ _ _ _ _ hne]

/-- A pure instruction is never a phi: the worker feeds this to the bridge
below for every expression-emitted instruction. -/
theorem IsPure_not_phi {i : Instr} (h : IsPure i) (dst : ValId)
    (pred : MIR.BlockId) (src : ValId) : i ≠ .phi dst pred src := by
  cases h with
  | const _ _ => simp
  | copy _ _ => simp
  | unop _ _ _ _ => simp
  | binop _ _ _ _ _ => simp

/-- Edge-aware execution agrees with straight-line execution on phi-free
instruction lists: the program parameter is inert (that is
`execInstrsFullFromIn_eq`) and the edge parameter only matters to phis. The
worker uses it to run `lowerExpr` code inside blocks via `lower_total.1`. -/
theorem execInstrsFullFromIn_of_noPhi (prog : Program) (prev : Option MIR.BlockId)
    (fenv : FullEnv) (is : List Instr)
    (h : ∀ dst pred src, .phi dst pred src ∉ is) :
    execInstrsFullFromIn prog prev fenv is = execInstrsFull fenv is := by
  rw [execInstrsFullFromIn_eq]
  induction is generalizing fenv with
  | nil => rfl
  | cons i rest ih =>
      have hhead : ∀ dst pred src, i ≠ .phi dst pred src := by
        intro dst pred src hphi
        exact h dst pred src (hphi ▸ List.mem_cons_self)
      rw [execInstrsFullFrom_nonphi prev fenv hhead]
      cases he : evalInstrFull fenv i with
      | none => simp only [execInstrsFull, he]
      | some fenv' =>
          simp only [execInstrsFull, he]
          exact ih fenv'
            (fun d p s hm => h d p s (List.mem_cons_of_mem _ hm))

/-- A boolean register reads back through `boolOf`. -/
theorem boolOf_of_lit (fenv : FullEnv) (c : ValId) (b : Bool)
    (h : fenv.env c = some (Value.bool b)) : fenv.boolOf c = some b := by
  simp only [FullEnv.boolOf, h]

/-- Edge-aware execution splits over instruction append: run the prefix,
then run the suffix from the resulting environment. The worker uses it to
separate expression code (run env-explicitly via `lower_total.1`) from the
rest of an entry block. -/
theorem execInstrsFullFrom_append (prev : Option MIR.BlockId) (fenv : FullEnv)
    (l₁ l₂ : List Instr) :
    execInstrsFullFrom prev fenv (l₁ ++ l₂) =
      match execInstrsFullFrom prev fenv l₁ with
      | none => none
      | some fenv1 => execInstrsFullFrom prev fenv1 l₂ := by
  induction l₁ generalizing fenv with
  | nil => simp [execInstrsFullFrom]
  | cons i rest ih =>
      by_cases hi : ∃ dst pred src, i = .phi dst pred src
      · obtain ⟨dst, pred, src, rfl⟩ := hi
        cases prev with
        | none =>
            simp only [List.cons_append]
            rw [execInstrsFullFrom_phi_none, execInstrsFullFrom_phi_none, ih]
        | some p =>
            by_cases hp : pred = p
            · cases hsrc : fenv.env src with
              | none =>
                  have h1 : execInstrsFullFrom (some p) fenv
                      (.phi dst pred src :: (rest ++ l₂)) = none := by
                    rw [execInstrsFullFrom_phi_hit _ _ _ _ _ _ hp, hsrc]
                  have h2 : execInstrsFullFrom (some p) fenv
                      (.phi dst pred src :: rest) = none := by
                    rw [execInstrsFullFrom_phi_hit _ _ _ _ _ _ hp, hsrc]
                  simp only [List.cons_append]
                  rw [h1, h2]
              | some v =>
                  have h1 : execInstrsFullFrom (some p) fenv
                      (.phi dst pred src :: (rest ++ l₂)) =
                      execInstrsFullFrom (some p)
                        ⟨fenv.env.update dst v, fenv.store⟩ (rest ++ l₂) := by
                    rw [execInstrsFullFrom_phi_hit _ _ _ _ _ _ hp, hsrc]
                  have h2 : execInstrsFullFrom (some p) fenv
                      (.phi dst pred src :: rest) =
                      execInstrsFullFrom (some p)
                        ⟨fenv.env.update dst v, fenv.store⟩ rest := by
                    rw [execInstrsFullFrom_phi_hit _ _ _ _ _ _ hp, hsrc]
                  simp only [List.cons_append]
                  rw [h1, h2, ih]
            · have h1 : execInstrsFullFrom (some p) fenv
                    (.phi dst pred src :: (rest ++ l₂)) =
                    execInstrsFullFrom (some p) fenv (rest ++ l₂) :=
                execInstrsFullFrom_phi_miss _ _ _ _ _ _ hp
              have h2 : execInstrsFullFrom (some p) fenv
                    (.phi dst pred src :: rest) =
                    execInstrsFullFrom (some p) fenv rest :=
                execInstrsFullFrom_phi_miss _ _ _ _ _ _ hp
              simp only [List.cons_append]
              rw [h1, h2, ih]
      · have hnp : ∀ dst pred src, i ≠ .phi dst pred src :=
          fun d p s h => hi ⟨d, p, s, h⟩
        simp only [List.cons_append]
        rw [execInstrsFullFrom_nonphi prev fenv hnp]
        cases he : evalInstrFull fenv i with
        | none =>
            have h1 : execInstrsFullFrom prev fenv (i :: rest) = none := by
              rw [execInstrsFullFrom_nonphi prev fenv hnp, he]
            rw [h1]
        | some fenv' =>
            have h1 : execInstrsFullFrom prev fenv (i :: rest) =
                execInstrsFullFrom prev fenv' rest := by
              rw [execInstrsFullFrom_nonphi prev fenv hnp, he]
            rw [h1]
            simp only [ih]

/-- Program-aware execution splits too: the program parameter is inert. -/
theorem execInstrsFullFromIn_append (prog : Program)
    (prev : Option MIR.BlockId) (fenv : FullEnv) (l₁ l₂ : List Instr) :
    execInstrsFullFromIn prog prev fenv (l₁ ++ l₂) =
      match execInstrsFullFromIn prog prev fenv l₁ with
      | none => none
      | some fenv1 => execInstrsFullFromIn prog prev fenv1 l₂ := by
  simp only [execInstrsFullFromIn_eq, execInstrsFullFrom_append]


end Morph.HIRToMIRCorrect
