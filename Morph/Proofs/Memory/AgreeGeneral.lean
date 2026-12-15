/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.Proofs.Memory.Agree

/-!
# The general-policy two-axis theorem (M3 slice 3's tail)

`MemAgreeFrom n0 P` agrees on the attacker-visible blocks and on every
id minted during the run. The naive statement is FALSE (the pins in
`Morph/Tests/StoreEvalExec.lean`): a ref hidden inside a container goes
through the placeholder path and yields location 0 regardless of the
policy, so a hidden block 0 diverges. The fix is the **address
discipline**:

* `refOperands e` collects every ref arm's operand, recursively;
* `LocPub l a` classifies an address expression: a pub-classified free
  variable (its location is zone-clean by `CtxLocOK`) or a
  `refCreate`-chain (its location is minted in-run, hence at or above
  `n0`);
* the theorem takes `∀ a ∈ refOperands e, LocPub l a`, and its
  conclusion carries `LocPub l e → ValZone n0 P v1` so an address's
  minted-ness composes outward.
-/

namespace Morph.Proofs.Memory.Agree

open Morph Morph.StoreEval Morph.Noninterference Morph.Executable

/-! ## The operand collector -/

mutual
/-- Every ref arm's operand, recursively (the address positions). -/
def refOperands : Syntax.Expr → List Syntax.Expr
  | .bvar _ => []
  | .fvar _ => []
  | .lit _ => []
  | .unop _ a => refOperands a
  | .binop _ a b => refOperands a ++ refOperands b
  | .app f args => refOperands f ++ refOperandsList args
  | .lam _ body => refOperands body
  | .let_ a b => refOperands a ++ refOperands b
  | .ifThenElse c t f => refOperands c ++ refOperands t ++ refOperands f
  | .forLoop s e body => refOperands s ++ refOperands e ++ refOperandsList body
  | .block es => refOperandsList es
  | .match_ scrut bs => refOperands scrut ++ refOperandsBranches bs
  | .field_ a _ => refOperands a
  | .pipe a f => refOperands a ++ refOperands f
  | .typeAsc a _ => refOperands a
  | .none_ => []
  | .some_ a => refOperands a
  | .ok_ a => refOperands a
  | .err_ a => refOperands a
  | .nullCoalesce a b => refOperands a ++ refOperands b
  | .tuple_ es => refOperandsList es
  | .arrayLit es => refOperandsList es
  | .arrayIndex a i => refOperands a ++ refOperands i
  | .refCreate a _ _ => a :: refOperands a
  | .refLoad a => a :: refOperands a
  | .refStore a v _ => a :: v :: (refOperands a ++ refOperands v)
  | .refFree a => a :: refOperands a
  | .refCast a _ => a :: refOperands a
def refOperandsList : List Syntax.Expr → List Syntax.Expr
  | [] => []
  | e :: es => refOperands e ++ refOperandsList es
def refOperandsBranches : List (Syntax.Pattern × Syntax.Expr) → List Syntax.Expr
  | [] => []
  | (_, b) :: rest => refOperands b ++ refOperandsBranches rest
end

/-! ## The address classification -/

/-- An address expression: a pub-classified free variable (zone-clean
by the context discipline) or a `refCreate`-chain (minted in-run, at or
above `n0`). -/
inductive LocPub (l : String → Morph.Specs.TaintFlow.Label) : Syntax.Expr → Prop where
  | fvar {n : String} :
      Morph.Specs.TaintFlow.Label.le (l n) Morph.Specs.TaintFlow.Label.pub →
      LocPub l (.fvar n)
  | refCreate {a : Syntax.Expr} {cap : Core.Capability} {t : Core.Typ} :
      LocPub l (.refCreate a cap t)
  | refCast {a : Syntax.Expr} {cap : Core.Capability} :
      LocPub l a → LocPub l (.refCast a cap)

/-! ## The cast agreement, zoned -/

/-- The cast agrees on zone addresses: the same operand value means the
same location, the zone makes the block's rights-test agree, and the
narrowing update preserves the agreement (in-zone by the same block,
out-of-zone by the update's locality). -/
theorem castAt_agree_zone (n0 : Nat) (P : Core.BlockId → Bool)
    (m1 m2 : Memory) (hmem : MemAgreeFrom n0 P m1 m2)
    (av : Syntax.Expr) (cap : Core.Capability)
    (hz : ∀ id, av = .lit (.loc id.id) →
      (id.id < n0 ∧ P id = true) ∨ n0 ≤ id.id)
    (v1 v2 : Syntax.Expr) (m1' m2' : Memory)
    (h1 : castAt av m1 cap = some (v1, m1'))
    (h2 : castAt av m2 cap = some (v2, m2')) :
    v1 = v2 ∧ MemAgreeFrom n0 P m1' m2' := by
  obtain ⟨hle, hctr, hfind⟩ := hmem
  unfold castAt at h1 h2
  cases av with
  | lit l =>
      cases l with
      | loc id =>
          simp at h1 h2
          have hzid : ((⟨id⟩ : Core.BlockId).id < n0 ∧ P ⟨id⟩ = true)
              ∨ n0 ≤ (⟨id⟩ : Core.BlockId).id :=
            hz ⟨id⟩ rfl
          have hlook := hfind ⟨id⟩ hzid
          rw [← hlook] at h2
          cases hmb : m1.getBlock? ⟨id⟩ with
          | none =>
              rw [hmb] at h1 h2
              simp at h1 h2
          | some b =>
              rw [hmb] at h1 h2
              dsimp only at h1 h2
              cases hg : b.rights.contains cap with
              | false =>
                  rw [hg] at h1 h2
                  simp at h1 h2
              | true =>
                  rw [hg] at h1 h2
                  simp at h1 h2
                  obtain ⟨rfl, rfl⟩ := h1
                  obtain ⟨rfl, rfl⟩ := h2
                  refine ⟨rfl, hle, hctr, ?_⟩
                  intro id' hz'
                  have hmb2 : m2.getBlock? ⟨id⟩ = some b := by
                    rw [← hlook]; exact hmb
                  by_cases hI : (⟨id⟩ : Core.BlockId) = id'
                  · subst hI
                    show Memory.findBlock? (Memory.updateBlock m1.blocks ⟨id⟩
                          ({ b with rights := [cap] } : Block)) ⟨id⟩
                        = Memory.findBlock? (Memory.updateBlock m2.blocks ⟨id⟩
                          ({ b with rights := [cap] } : Block)) ⟨id⟩
                    rw [findBlock?_updateBlock_self m1.blocks ⟨id⟩
                        ({ b with rights := [cap] } : Block) ⟨b, hmb⟩,
                        findBlock?_updateBlock_self m2.blocks ⟨id⟩
                        ({ b with rights := [cap] } : Block) ⟨b, hmb2⟩]
                  · show Memory.findBlock? (Memory.updateBlock m1.blocks ⟨id⟩
                          ({ b with rights := [cap] } : Block)) id'
                        = Memory.findBlock? (Memory.updateBlock m2.blocks ⟨id⟩
                          ({ b with rights := [cap] } : Block)) id'
                    rw [findBlock?_updateBlock_ne m1.blocks ⟨id⟩ id'
                        ({ b with rights := [cap] } : Block) (by simpa using hI),
                        findBlock?_updateBlock_ne m2.blocks ⟨id⟩ id'
                        ({ b with rights := [cap] } : Block) (by simpa using hI)]
                    exact hfind id' hz'
      | _ =>
          simp at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨rfl, hle, hctr, hfind⟩
  | _ =>
      simp at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, hle, hctr, hfind⟩

/-! ## The main theorem -/

/-- The frame's store-threading, as an equation: the map's memory result is the
memory threaded in. -/
theorem evalWithFuel_map_mem {fuel : Nat}
    {ctx : Morph.Executable.Context} {e : Syntax.Expr}
    {m : Memory} {v : Syntax.Expr} {m' : Memory}
    (h : (evalWithFuel (fuel + 1) ctx e).map (fun x => (x, m)) = some (v, m')) :
    m' = m := by
  cases hw : evalWithFuel (fuel + 1) ctx e with
  | none => rw [hw] at h; simp at h
  | some w => rw [hw] at h; simp at h; exact h.2.symm

/-- The catch-all arms' value agreement: the pure evaluator decides the
value (`eval_low_agree`), the store threads unchanged. -/
theorem evalWithFuel_value_agree {fuel : Nat}
    (l : String → Morph.Specs.TaintFlow.Label)
    (ctx1 ctx2 : Morph.Executable.Context) (hlow : CtxAgreeLow l ctx1 ctx2)
    {e : Syntax.Expr} (hfo : FirstOrder e)
    (hrefs : ∀ n ∈ fvars e, Morph.Specs.TaintFlow.Label.le (l n)
      Morph.Specs.TaintFlow.Label.pub)
    (m1 m2 : Memory) (v1 v2 : Syntax.Expr) (m1' m2' : Memory)
    (h1 : (evalWithFuel (fuel + 1) ctx1 e).map (fun x => (x, m1)) = some (v1, m1'))
    (h2 : (evalWithFuel (fuel + 1) ctx2 e).map (fun x => (x, m2)) = some (v2, m2')) :
    v1 = v2 := by
  cases hw1 : evalWithFuel (fuel + 1) ctx1 e with
  | none => rw [hw1] at h1; simp at h1
  | some w1 =>
      rw [hw1] at h1
      rw [← eval_low_agree l (fuel + 1) hlow e hfo hrefs, hw1] at h2
      have h1' : Option.map (fun x => (x, m1)) (some w1) = some (v1, m1') := h1
      have h2' : Option.map (fun x => (x, m2)) (some w1) = some (v2, m2') := h2
      simp only [Option.map_some] at h1' h2'
      simp at h1' h2'
      obtain ⟨rfl, -⟩ := h1'
      obtain ⟨rfl, -⟩ := h2'
      rfl

/-- **The two-axis theorem, general policy.** Over the store fragment of
`FirstOrder` with every ref operand in `LocPub`, two runs from contexts
agreeing on the attacker-visible bindings (with the state context
location-clean) and stores agreeing on the visible blocks plus the
initial-counter zone return the same value, leave the stores in the
agreement, and any address-shaped result is zone-clean. -/
theorem evalStore_low_agree_general (fuel : Nat)
    (l : String → Morph.Specs.TaintFlow.Label)
    (ctx1 ctx2 : Morph.Executable.Context) (hlow : CtxAgreeLow l ctx1 ctx2)
    (n0 : Nat) (P : Core.BlockId → Bool) (hctx : CtxLocOK n0 P ctx1) :
    ∀ (e : Syntax.Expr), FirstOrder e →
      (∀ n ∈ fvars e, Morph.Specs.TaintFlow.Label.le (l n)
        Morph.Specs.TaintFlow.Label.pub) →
      (∀ a ∈ refOperands e, LocPub l a) →
      ∀ (m1 m2 : Memory), MemAgreeFrom n0 P m1 m2 →
        ∀ v1 v2 : Syntax.Expr, ∀ m1' m2' : Memory,
          evalStore fuel m1 ctx1 e = some (v1, m1') →
          evalStore fuel m2 ctx2 e = some (v2, m2') →
          v1 = v2 ∧ MemAgreeFrom n0 P m1' m2' ∧
            (LocPub l e → ValZone n0 P v1) := by
  induction fuel generalizing ctx1 ctx2 with
  | zero =>
      intro e hfo hrefs haddr m1 m2 hmem v1 v2 m1' m2' h1 h2
      simp [evalStore] at h1
  | succ fuel ih =>
      intro e hfo hrefs haddr m1 m2 hmem v1 v2 m1' m2' h1 h2
      cases e with
      | bvar n =>
          simp only [evalStore] at h1 h2
          have hbv : Morph.Executable.Context.getBv? ctx1 n
              = Morph.Executable.Context.getBv? ctx2 n :=
            congrArg
              (fun bvs => (⟨bvs, ctx1.fvs⟩ : Morph.Executable.Context).getBv? n)
              hlow.1
          rw [hbv] at h1
          cases hw : Morph.Executable.Context.getBv? ctx2 n with
          | none => rw [hw] at h1 h2; simp at h1 h2
          | some w =>
              rw [hw] at h1 h2
              simp only [Option.map_some, Option.some_inj, Prod.mk.injEq] at h1 h2
              refine ⟨h1.1.symm.trans h2.1, ?_, fun hh => by cases hh⟩
              rw [← h1.2, ← h2.2]
              exact hmem
      | fvar name =>
          simp only [evalStore] at h1 h2
          have hfv : ctx1.getFv? name = ctx2.getFv? name :=
            hlow.2 name (hrefs name (by simp [fvars]))
          rw [hfv] at h1
          cases hw : ctx2.getFv? name with
          | none => rw [hw] at h1 h2; simp at h1 h2
          | some w =>
              rw [hw] at h1 h2
              simp only [Option.map_some, Option.some_inj, Prod.mk.injEq] at h1 h2
              refine ⟨h1.1.symm.trans h2.1, ?_, ?_⟩
              · rw [← h1.2, ← h2.2]
                exact hmem
              intro hl
              rw [← h1.1]
              exact hctx name w (by rw [hfv]; exact hw)
      | lit v =>
          simp only [evalStore] at h1 h2
          simp at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨rfl, hmem, fun hh => by cases hh⟩
      | none_ =>
          simp only [evalStore] at h1 h2
          simp at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨rfl, hmem, fun hh => by cases hh⟩
      | lam n body => cases hfo
      | refCreate a cap t =>
          cases hfo with
          | refCreate _ _ _ hsub =>
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree, _⟩ :=
                        ih ctx1 ctx2 hlow hctx a hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_cons_of_mem _ hx))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit lv =>
                          dsimp only at h1 h2
                          simp only [Option.some_inj, Prod.mk.injEq] at h1 h2
                          obtain ⟨rfl, rfl⟩ := h1
                          obtain ⟨rfl, rfl⟩ := h2
                          have hid : ({ id := nm1.nextBlockId } : Core.BlockId)
                              = { id := nm2.nextBlockId } := by
                            rw [hmagree.2.1]
                          refine ⟨?_, MemAgreeFrom_allocate n0 P nm1 nm2 _ _ hmagree, ?_⟩
                          · exact congrArg
                              (fun bid => Syntax.Expr.lit (Core.Value.loc bid.id)) hid
                          · intro _
                            intro id hloc
                            have h' : nm1.nextBlockId = id.id :=
                              (Core.Value.loc.injEq _ _).mp
                                ((Syntax.Expr.lit.injEq _ _).mp hloc)
                            exact Or.inr (by rw [← h']; exact hmagree.1)
                      | _ => simp at h1 h2
      | refLoad a =>
          cases hfo with
          | refLoad _ hsub =>
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree, hzone⟩ :=
                        ih ctx1 ctx2 hlow hctx a hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_cons_of_mem _ hx))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit l =>
                          cases l with
                          | loc id =>
                              dsimp only at h1 h2
                              have hlp : LocPub l a :=
                                haddr _ (by
                                  simp only [refOperands]
                                  exact List.mem_cons_self ..)
                              have hzid : ((⟨id⟩ : Core.BlockId).id < n0
                                    ∧ P (⟨id⟩ : Core.BlockId) = true)
                                  ∨ n0 ≤ (⟨id⟩ : Core.BlockId).id :=
                                hzone hlp (⟨id⟩ : Core.BlockId) rfl
                              have hread : nm1.readByte ⟨id⟩ 0
                                  = nm2.readByte ⟨id⟩ 0 :=
                                MemAgreeFrom_readByte n0 P nm1 nm2 ⟨id⟩ 0 hmagree hzid
                              rw [hread] at h1
                              cases hr : nm2.readByte ⟨id⟩ 0 with
                              | none => rw [hr] at h1 h2; simp at h1 h2
                              | some b =>
                                  rw [hr] at h1 h2
                                  simp at h1 h2
                                  obtain ⟨rfl, rfl⟩ := h1
                                  obtain ⟨rfl, rfl⟩ := h2
                                  exact ⟨rfl, hmagree, fun hh => by cases hh⟩
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | refStore a v t =>
          cases hfo with
          | refStore _ _ _ hsuba hsubv =>
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree, _⟩ :=
                        ih ctx1 ctx2 hlow hctx a hsuba
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact List.mem_append.mpr (Or.inl hn)))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hx)))))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit l =>
                          cases l with
                          | loc id =>
                              cases hsub3 : evalStore fuel nm1 ctx1 v with
                              | none => rw [hsub3] at h1; simp at h1
                              | some p3 =>
                                  obtain ⟨vv1, nm3⟩ := p3
                                  rw [hsub3] at h1
                                  simp only [Bind.bind, Option.bind_some] at h1
                                  cases hsub4 : evalStore fuel nm2 ctx2 v with
                                  | none => rw [hsub4] at h2; simp at h2
                                  | some p4 =>
                                      obtain ⟨vv2, nm4⟩ := p4
                                      rw [hsub4] at h2
                                      simp only [Bind.bind, Option.bind_some] at h2
                                      obtain ⟨hvv, hmagree2, _⟩ :=
                                        ih ctx1 ctx2 hlow hctx v hsubv
                                          (fun n hn => hrefs n (by
                                            simp only [fvars]; exact List.mem_append.mpr (Or.inr hn)))
                                          (fun x hx => haddr x (by
                                            simp only [refOperands]
                                            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hx)))))
                                          nm1 nm2 hmagree vv1 vv2 nm3 nm4 hsub3 hsub4
                                      rw [← hvv] at h2
                                      cases vv1 with
                                      | lit w =>
                                          dsimp only at h1 h2
                                          obtain ⟨rfl, rfl⟩ := h1
                                          obtain ⟨rfl, rfl⟩ := h2
                                          exact ⟨rfl,
                                            MemAgreeFrom_writeByte n0 P nm3 nm4
                                              ⟨id⟩ 0 (valueToByte w) hmagree2,
                                            fun hh => by cases hh⟩
                                      | _ => simp at h1 h2
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | refFree a =>
          cases hfo with
          | refFree _ hsub =>
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree, _⟩ :=
                        ih ctx1 ctx2 hlow hctx a hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_cons_of_mem _ hx))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases av1 with
                      | lit l =>
                          cases l with
                          | loc id =>
                              dsimp only at h1 h2
                              obtain ⟨rfl, rfl⟩ := h1
                              obtain ⟨rfl, rfl⟩ := h2
                              exact ⟨rfl,
                                MemAgreeFrom_free n0 P nm1 nm2 ⟨id⟩ hmagree,
                                fun hh => by cases hh⟩
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | refCast a cap =>
          cases hfo with
          | refCast _ _ hsub =>
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree, hzone⟩ :=
                        ih ctx1 ctx2 hlow hctx a hsub
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact hn))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_cons_of_mem _ hx))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      obtain ⟨hcast, hmagree2⟩ :=
                        castAt_agree_zone n0 P nm1 nm2 hmagree av1 cap
                          (fun id hid => hzone
                            (haddr _ (by
                              simp only [refOperands]
                              exact List.mem_cons_self ..)) id hid)
                          v1 v2 m1' m2' h1 h2
                      refine ⟨hcast, hmagree2, ?_⟩
                      intro hlp
                      have hv1 : v1 = av1 := (castAt_spec h1).1
                      rw [hv1]
                      have hlpA : LocPub l a := by
                        cases hlp with
                        | refCast h' => exact h'
                      exact hzone hlpA
      | let_ a b =>
          cases hfo with
          | let_ _ _ hsubA hsubB =>
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 a with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨av1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 a with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨av2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree, _⟩ :=
                        ih ctx1 ctx2 hlow hctx a hsubA
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact List.mem_append.mpr (Or.inl hn)))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_append.mpr (Or.inl hx)))
                          m1 m2 hmem av1 av2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      have hlow2 : CtxAgreeLow l (ctx1.pushBv av1) (ctx2.pushBv av1) :=
                        CtxAgreeLow_pushBv hlow av1
                      have hctx2 : CtxLocOK n0 P (ctx1.pushBv av1) := CtxLocOK_pushBv hctx
                      obtain ⟨hval, hmem', _⟩ :=
                        ih _ _ hlow2 hctx2 b hsubB
                          (fun n hn => hrefs n (by
                            simp only [fvars]; exact List.mem_append.mpr (Or.inr hn)))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_append.mpr (Or.inr hx)))
                          nm1 nm2 hmagree v1 v2 m1' m2' h1 h2
                      exact ⟨hval, hmem', fun hh => by cases hh⟩
      | ifThenElse c t f =>
          cases hfo with
          | ifThenElse _ _ _ hsubC hsubT hsubF =>
              simp only [evalStore] at h1 h2
              cases hsub1 : evalStore fuel m1 ctx1 c with
              | none => rw [hsub1] at h1; simp at h1
              | some p1 =>
                  obtain ⟨cv1, nm1⟩ := p1
                  rw [hsub1] at h1
                  simp only [Bind.bind, Option.bind_some] at h1
                  cases hsub2 : evalStore fuel m2 ctx2 c with
                  | none => rw [hsub2] at h2; simp at h2
                  | some p2 =>
                      obtain ⟨cv2, nm2⟩ := p2
                      rw [hsub2] at h2
                      simp only [Bind.bind, Option.bind_some] at h2
                      obtain ⟨hav, hmagree, _⟩ :=
                        ih ctx1 ctx2 hlow hctx c hsubC
                          (fun n hn => hrefs n (by
                            simp only [fvars]
                            exact List.mem_append.mpr
                              (Or.inl (List.mem_append.mpr (Or.inl hn)))))
                          (fun x hx => haddr x (by
                            simp only [refOperands]
                            exact List.mem_append.mpr
                              (Or.inl (List.mem_append.mpr (Or.inl hx)))))
                          m1 m2 hmem cv1 cv2 nm1 nm2 hsub1 hsub2
                      rw [← hav] at h2
                      cases cv1 with
                      | lit v =>
                          cases v with
                          | bool bl =>
                              cases bl
                              · obtain ⟨hval, hmem', _⟩ :=
                                  ih ctx1 ctx2 hlow hctx f hsubF
                                    (fun n hn => hrefs n (by
                                      simp only [fvars]
                                      exact List.mem_append.mpr (Or.inr hn)))
                                    (fun x hx => haddr x (by
                                      simp only [refOperands]
                                      exact List.mem_append.mpr (Or.inr hx)))
                                    nm1 nm2 hmagree v1 v2 m1' m2' h1 h2
                                exact ⟨hval, hmem', fun hh => by cases hh⟩
                              · obtain ⟨hval, hmem', _⟩ :=
                                  ih ctx1 ctx2 hlow hctx t hsubT
                                    (fun n hn => hrefs n (by
                                      simp only [fvars]
                                      exact List.mem_append.mpr
                                        (Or.inl (List.mem_append.mpr (Or.inr hn)))))
                                    (fun x hx => haddr x (by
                                      simp only [refOperands]
                                      exact List.mem_append.mpr
                                        (Or.inl (List.mem_append.mpr (Or.inr hx)))))
                                    nm1 nm2 hmagree v1 v2 m1' m2' h1 h2
                                exact ⟨hval, hmem', fun hh => by cases hh⟩
                          | _ => simp at h1 h2
                      | _ => simp at h1 h2
      | _ =>
          simp only [evalStore] at h1 h2
          have hm1 : m1' = m1 := evalWithFuel_map_mem h1
          have hm2 : m2' = m2 := evalWithFuel_map_mem h2
          exact ⟨evalWithFuel_value_agree l ctx1 ctx2 hlow hfo hrefs
            m1 m2 v1 v2 m1' m2' h1 h2, by rw [hm1, hm2]; exact hmem,
            fun hh => by cases hh⟩

end Morph.Proofs.Memory.Agree
