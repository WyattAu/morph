/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.MIR

/-!
# The borrow judgment (ADR-013, stage 1)

An Oxide-shaped formulation of borrow checking as a substructural typing
judgment over MIR (Weiss et al., *Oxide: The Essence of Rust*,
arXiv:1903.00982): places, loans, provenances, and one rule per MIR
instruction, with progress and preservation theorems.

**Stage-1 scope.** The judgment *checks* accesses against an outstanding
loan set; it does not yet *create* or *kill* loans — there is no reborrow
instruction in `MIR.Instr`, and loan-kill is NLL liveness work (ADR-013
non-goals). Consequently the transfer function is the identity on
`Provenances`, which is what makes stage-1 preservation provable: checking
never disturbs the invariant.

The executable half (`overlapsBool`, `noConflictingLoanBool`) is the
predicate a real checker evaluates; `noConflictingLoanBool_sound` proves the
checker sound: an "accept" verdict implies the judgment's premise holds.
-/

namespace Morph.Borrows

open Morph.MIR
open Morph.Core (Capability)

/-! ## Places -/

/-- A place: a path through the value graph. `base vid` is SSA register
`vid`; `deref p` is the location `p` points to. -/
inductive Place where
  | base  : ValId → Place
  | deref : Place → Place
  deriving Repr, BEq, DecidableEq

/-! ## Loans and provenances -/

/-- A loan: an outstanding borrow of a place at a capability, introduced at
some lifetime level (de Bruijn; stage 2 gives levels meaning). -/
structure Loan where
  place    : Place
  cap      : Capability
  lifetime : Nat
  deriving Repr, BEq, DecidableEq

/-- Structural extensionality for loans. -/
theorem Loan.ext {p₁ p₂ : Place} {c₁ c₂ : Capability} {l₁ l₂ : Nat}
    (h₁ : p₁ = p₂) (h₂ : c₁ = c₂) (h₃ : l₁ = l₂) :
    ({ place := p₁, cap := c₁, lifetime := l₁ } : Loan) =
      { place := p₂, cap := c₂, lifetime := l₂ } := by
  cases h₁; cases h₂; cases h₃; rfl

/-- The set of outstanding loans at a program point. -/
abbrev Provenances : Type := List Loan

/-! ## Overlap (syntactic alias approximation) -/

/-- Two places overlap. This is the *syntactic* approximation of aliasing:
registers alias iff equal; `*p` and `*q` alias iff `p` and `q` alias; a
register and a dereference chain never overlap syntactically (resolving
`*p` to a heap cell is exactly the undecidable part — ADR-013
consequences). -/
def Overlaps : Place → Place → Prop
  | .base i,  .base j  => (i == j) = true
  | .base _,  .deref _ => False
  | .deref _, .base _  => False
  | .deref p, .deref q => Overlaps p q

/-- `Overlaps` is decidable (structural recursion on places). -/
instance overlapDecidable : (p q : Place) → Decidable (Overlaps p q)
  | .base i, .base j => inferInstanceAs (Decidable ((i == j) = true))
  | .base _, .deref _ => isFalse fun h => h
  | .deref _, .base _ => isFalse fun h => h
  | .deref p, .deref q =>
      match overlapDecidable p q with
      | isTrue h => isTrue h
      | isFalse h => isFalse fun hd => h hd

/-! ## Conflict -/

/-- A loan conflicts with an access at capability `cap` to place `p`:
the places overlap, and it is *not* the case that both the access is a
read (`cap = .val`) and the loan is shared (`loan.cap = .val`). So:
* a read access conflicts with any *mutable* loan; while
* a write access (`cap = .ref` / `.iso`) conflicts with *every* loan.
This is Rust's rule: mutable borrows exclude everything; shared borrows
exclude only mutable ones. Stated without `match` so the definition stays
reducible for tactics. -/
@[reducible]
def conflictWith (loan : Loan) (p : Place) (cap : Capability) : Prop :=
  Overlaps loan.place p ∧ ¬ (cap = .val ∧ loan.cap = .val)

/-- No loan in `π` conflicts with a `cap`-access to `p`. -/
def NoConflictingLoan (π : Provenances) (p : Place) (cap : Capability) : Prop :=
  ∀ l ∈ π, ¬ conflictWith l p cap

/-- No loan at all covers `p` (the write-exclusivity requirement). -/
def NoLoans (π : Provenances) (p : Place) : Prop :=
  ∀ l ∈ π, ¬ Overlaps l.place p

/-! ## Loan creation (ADR-012 §4) -/

/-- The loans a closure over `captures` creates: one per captured place, at
    the environment capability `κ`, at the closure's own lifetime level. -/
def closureLoans (_fn : FnId) (captures : List ValId) (κ : Capability) (level : Nat) : Provenances :=
  captures.map fun c => { place := .base c, cap := κ, lifetime := level }

/-- A capture set is admissible at capability `κ` when no capture is
    already covered by a conflicting loan — the same no-conflict test used
    for `load`, generalized to the whole capture list. -/
def CaptureOK (π : Provenances) (captures : List ValId) (κ : Capability) : Prop :=
  ∀ c ∈ captures, NoConflictingLoan π (.base c) κ

/-! ## The judgment -/

/-- `Borrows fenv π i π'`: instruction `i` checks in environment `fenv`
with outstanding loans `π`, producing `π'`. Stage 1: every rule keeps `π`
(check-only; loan creation/kill comes with stage-2 reborrows/NLL). -/
inductive Borrows : FullEnv → Provenances → Instr → Provenances → Prop where
  | const : ∀ fenv π dst v,
      Borrows fenv π (.const dst v) π
  | copy : ∀ fenv π dst src,
      Borrows fenv π (.copy dst src) π
  | unop : ∀ fenv π dst op src τ,
      Borrows fenv π (.unop dst op src τ) π
  | binop : ∀ fenv π dst op l r τ,
      Borrows fenv π (.binop dst op l r τ) π
  | load : ∀ fenv π dst loc cap,
      NoConflictingLoan π (.base loc) cap →
      Borrows fenv π (.load dst loc cap) π
  | store : ∀ fenv π loc src cap,
      NoLoans π (.base loc) →
      Borrows fenv π (.store loc src cap) π
  | alloc : ∀ fenv π dst cap τ,
      Borrows fenv π (.alloc dst cap τ) π
  | free : ∀ fenv π loc,
      NoLoans π (.base loc) →
      Borrows fenv π (.free loc) π
  | call : ∀ fenv π dst fn args,
      Borrows fenv π (.call dst fn args) π
  | phi : ∀ fenv π dst pred src,
      Borrows fenv π (.phi dst pred src) π
  /-- ADR-042's attenuation is a check-only transfer. -/
  | cast : ∀ fenv π dst loc cap,
      Borrows fenv π (.cast dst loc cap) π
  /-- ADR-012/ADR-013 stage 2: closure creation *creates* loans. Each
      captured register becomes borrowed at the environment's capability for
      as long as the closure lives. This is the first rule whose transfer
      grows `π`. -/
  | allocClosure : ∀ fenv π dst fn captures κ,
      κ ≠ .val →
      CaptureOK π captures κ →
      Borrows fenv π (.allocClosure dst fn captures) (π ++ closureLoans fn captures κ 0)
  /-- ADR-012: dispatch through a closure reads the closure cell and passes
      the captured environment to `fn`. -/
  | callClosure : ∀ fenv π dst clo args,
      NoConflictingLoan π (.base clo) .val →
      Borrows fenv π (.callClosure dst clo args) π

/-! ## The borrow invariant -/

/-- Stage-1 borrow invariant: the loan set has no exact duplicates.
The judgment's transfer never adds loans, so preservation holds because
checking cannot introduce a duplicate. -/
def WFBorrow (π : Provenances) : Prop :=
  ∀ l₁ ∈ π, ∀ l₂ ∈ π, l₁ ≠ l₂ →
    ¬ (l₁.place = l₂.place ∧ l₁.cap = l₂.cap ∧ l₁.lifetime = l₂.lifetime)

/-- Stage-2 invariant, stated over an ordered loan list: the set is
    duplicate-free. The append in `allocClosure` can only break this by
    duplicating a *newly created* loan, which `CaptureOK` excludes (a
    capture that already carries an identical loan would conflict at `κ`).
    Preserved as a separate theorem below. -/
def WFBorrowApp (π extra : Provenances) : Prop :=
  ∀ l₁ ∈ π, ∀ l₂ ∈ extra, ¬ (l₁ = l₂)

/-! ## Progress -/

/-- Pure instructions always check. -/
theorem borrow_progress_pure (fenv : FullEnv) (π : Provenances) (i : Instr)
    (h : match i with
         | .const .. | .copy .. | .unop .. | .binop .. | .alloc .. => True
         | _ => False) :
    ∃ π', Borrows fenv π i π' := by
  cases i with
  | const dst v => exact ⟨π, .const fenv π dst v⟩
  | copy dst src => exact ⟨π, .copy fenv π dst src⟩
  | unop dst op src τ => exact ⟨π, .unop fenv π dst op src τ⟩
  | binop dst op l r τ => exact ⟨π, .binop fenv π dst op l r τ⟩
  | alloc dst cap τ => exact ⟨π, .alloc fenv π dst cap τ⟩
  | load dst loc cap => exact h.elim
  | store loc src cap => exact h.elim
  | free loc => exact h.elim
  | cast dst loc cap => exact h.elim
  | call dst fn args => exact h.elim
  | phi dst pred src => exact h.elim
  | allocClosure dst fn captures => exact h.elim
  | callClosure dst clo args => exact h.elim

/-- A read checks iff no mutable loan conflicts — the progress direction
for `load`. -/
theorem borrow_progress_load (fenv : FullEnv) (π : Provenances) (dst loc : ValId)
    (h : NoConflictingLoan π (.base loc) .val) :
    ∃ π', Borrows fenv π (.load dst loc .val) π' :=
  ⟨π, .load fenv π dst loc .val h⟩

/-- A write checks iff the place is loan-free — the progress direction
for `store`. -/
theorem borrow_progress_store (fenv : FullEnv) (π : Provenances) (loc src : ValId)
    (h : NoLoans π (.base loc)) :
    ∃ π', Borrows fenv π (.store loc src .ref) π' :=
  ⟨π, .store fenv π loc src .ref h⟩

/-! ## Preservation -/

/-- Specification of `closureLoans`: a loan is in the generated set exactly
    when it is the loan created for some capture in the list. -/
theorem closureLoans_spec (fn : FnId) (captures : List ValId) (κ : Capability)
    (level : Nat) (l : Loan) :
    l ∈ closureLoans fn captures κ level ↔
      ∃ d, d ∈ captures ∧ l = { place := .base d, cap := κ, lifetime := level } := by
  simp only [closureLoans, List.mem_map]
  constructor
  · rintro ⟨d, hd, heq⟩
    exact ⟨d, hd, heq.symm⟩
  · rintro ⟨d, hd, heq⟩
    exact ⟨d, hd, heq.symm⟩

/-- `CaptureOK` makes loan creation *fresh*: a loan `closureLoans` generates
    is not already outstanding. An existing loan on the capture's place
    would conflict with capturing it at `κ`, so `CaptureOK` rules it out.
    This is the step that lets `allocClosure` grow the loan set without
    breaking the duplicate-free invariant (ADR-012 §4: the preservation
    restrengthening obligation). -/
theorem closureLoans_fresh (π : Provenances) (fn : FnId) (captures : List ValId)
    (κ : Capability) (level : Nat) (hκ : κ ≠ .val)
    (hcap : CaptureOK π captures κ) (l : Loan)
    (hl : l ∈ closureLoans fn captures κ level) :
    l ∉ π := by
  intro hmem
  obtain ⟨d, hdmem, heq⟩ := (closureLoans_spec fn captures κ level l).mp hl
  have hplace : l.place = .base d := by rw [heq]
  have hloan : l.cap = κ := by rw [heq]
  -- `CaptureOK` forbids a conflicting loan on the captured place. With a
  -- *mutable* `κ` (`.ref`/`.iso`), every outstanding loan conflicts, so an
  -- existing loan on `base d` is impossible.
  refine hcap d hdmem l hmem ⟨?_, ?_⟩
  · rw [hplace]; simp [Overlaps]
  · rw [hloan]; intro hp; exact hκ hp.1

/-- An old loan and a freshly-created one cannot be structurally equal. -/
theorem fresh_ne_old (π : Provenances) (fn : FnId) (captures : List ValId)
    (κ : Capability) (hκ : κ ≠ .val) (hcap : CaptureOK π captures κ)
    (l₁ : Loan) (hl₁ : l₁ ∈ π) (l₂ : Loan) (hl₂ : l₂ ∈ closureLoans fn captures κ 0) :
    l₁ ≠ l₂ := by
  intro heq
  -- if l₁ = l₂, then l₁ is one of the fresh loans, so it is not in π
  exact (closureLoans_fresh π fn captures κ 0 hκ hcap l₁ (by
    rw [heq]; exact hl₂)) hl₁

/-- The `allocClosure` case, stated so its premises are explicit: appending
    freshly-created loans preserves the duplicate-free invariant. -/
theorem borrow_preservation_allocClosure (hinv : WFBorrow π) (fn : FnId)
    (captures : List ValId) (κ : Capability) (hκ : κ ≠ .val)
    (hcap : CaptureOK π captures κ) :
    WFBorrow (π ++ closureLoans fn captures κ 0) := by
  intro l₁ hl₁ l₂ hl₂ hne hdup
  rw [List.mem_append] at hl₁ hl₂
  rcases hl₁ with hl₁ | hl₁ <;> rcases hl₂ with hl₂ | hl₂
  · exact hinv l₁ hl₁ l₂ hl₂ hne hdup
  · -- l₁ ∈ π, l₂ fresh, hdup says l₁'s fields = l₂'s fields. Since loans are
    -- structures of exactly (place, cap, lifetime), hdup IS l₁ = l₂ — which
    -- `fresh_ne_old` rules out.
    exact fresh_ne_old π fn captures κ hκ hcap l₁ hl₁ l₂ hl₂ (by
      cases l₁; cases l₂; simp_all)
  · exact fresh_ne_old π fn captures κ hκ hcap l₂ hl₂ l₁ hl₁ (by
      cases l₁; cases l₂; simp_all)
  · -- both new: the loan structure pins each to its capture; identical
    -- structures mean the captures agree, so the loans are equal
    obtain ⟨d₁, hdc₁, he₁⟩ := (closureLoans_spec fn captures κ 0 l₁).mp hl₁
    obtain ⟨d₂, hdc₂, he₂⟩ := (closureLoans_spec fn captures κ 0 l₂).mp hl₂
    -- hdup (after pinning the structures) forces `base d₁ = base d₂`, hence
    -- d₁ = d₂, hence l₁ = l₂ — contradicting `hne`.
    rw [he₁, he₂] at hdup
    have hd₁₂ : d₁ = d₂ := by injection hdup.1
    refine absurd ?_ hne
    rw [he₁, he₂, hd₁₂]

/-- Checking preserves the borrow invariant: `WFBorrow π → WFBorrow π'`.
    Identity-transfer rules keep `π`; `allocClosure` appends only fresh
    loans, so the duplicate-free invariant survives loan creation. -/
theorem borrow_preservation (fenv : FullEnv) (π π' : Provenances) (i : Instr)
    (hinv : WFBorrow π) (hj : Borrows fenv π i π') :
    WFBorrow π' := by
  cases hj with
  | const => exact hinv
  | copy => exact hinv
  | unop => exact hinv
  | binop => exact hinv
  | alloc => exact hinv
  | call => exact hinv
  | phi => exact hinv
  | cast => exact hinv
  | load _ _ hprem => exact hinv
  | store _ _ hprem => exact hinv
  | free _ hprem => exact hinv
  | callClosure _ _ hprem => exact hinv
  | allocClosure _ _ _ _ _ _ =>
      exact borrow_preservation_allocClosure hinv _ _ _ ‹_› ‹_›

/-! ## Loan kill (NLL liveness)

Loans end when their scope exits. Stage 2 models this with an explicit
`killLoans` transfer: at a scope boundary (a `return`, a block exit, or a
`callClosure` that consumes its environment) every loan introduced at or
below the given lifetime level is dropped from the provenance set. This is
the NLL kill rule ADR-013 listed as a non-goal for stage 1 and ADR-012
named as the reason preservation had to be restrengthened. -/

/-- Drop every loan at or below `level`: the loans whose scope has ended. -/
def killLoans (π : Provenances) (level : Nat) : Provenances :=
  π.filter fun l => l.lifetime > level

/-- Killing is idempotent. -/
theorem killLoans_idem (π : Provenances) (level : Nat) :
    killLoans (killLoans π level) level = killLoans π level := by
  simp [killLoans]

/-- Killing never introduces a loan. -/
theorem killLoans_subset (π : Provenances) (level : Nat) (l : Loan)
    (h : l ∈ killLoans π level) : l ∈ π := by
  have h' : l ∈ List.filter (fun x => x.lifetime > level) π := h
  exact (List.mem_filter.mp h').1

/-- Killing preserves the duplicate-free invariant. -/
theorem killLoans_preserves (π : Provenances) (level : Nat)
    (hinv : WFBorrow π) : WFBorrow (killLoans π level) := by
  intro l₁ hl₁ l₂ hl₂ hne hdup
  exact hinv l₁ (killLoans_subset _ _ _ hl₁) l₂ (killLoans_subset _ _ _ hl₂) hne hdup

/-! ## The executable checker -/

/-- Boolean overlap decision. -/
def overlapsBool : Place → Place → Bool
  | .base i,  .base j  => i == j
  | .base _,  .deref _ => false
  | .deref _, .base _  => false
  | .deref p, .deref q => overlapsBool p q

theorem overlapsBool_spec : ∀ p q : Place, overlapsBool p q = true ↔ Overlaps p q := by
  intro p q
  induction p generalizing q with
  | base i =>
      cases q with
      | base j => exact Iff.rfl
      | deref _ => simp [overlapsBool, Overlaps]
  | deref p ih =>
      cases q with
      | base _ => simp [overlapsBool, Overlaps]
      | deref q => exact ih q

/-- Structural soundness of the derived `BEq` on `Capability`. -/
theorem capabilityBEq_sound : ∀ a b : Capability, (a == b) = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first
  | rfl
  | exact absurd h (by decide)

/-- Boolean conflict decision (the predicate a real checker evaluates):
overlap, and not (read access with a shared loan). -/
def conflictBool (loan : Loan) (p : Place) (cap : Capability) : Bool :=
  overlapsBool loan.place p && !(cap == .val && loan.cap == .val)

theorem conflictBool_spec : ∀ (l : Loan) (p : Place) (cap : Capability),
    conflictBool l p cap = true ↔ conflictWith l p cap := by
  intro l p cap
  constructor
  · intro h
    rw [conflictBool, Bool.and_eq_true] at h
    refine And.intro ((overlapsBool_spec l.place p).mp h.1) ?_
    intro hboth
    obtain ⟨he1, he2⟩ := hboth
    rw [he1, he2] at h
    have hv : (Capability.val == Capability.val) = true := by decide
    rw [hv] at h
    exact absurd h.2 (by decide)
  · intro hpair
    obtain ⟨hover, hne⟩ := hpair
    rw [conflictBool, (overlapsBool_spec l.place p).mpr hover]
    cases he1 : cap with
    | val =>
        cases he2 : l.cap with
        | val => exact absurd ⟨he1, he2⟩ hne
        | ref => decide
        | iso => decide
    | ref =>
        cases he2 : l.cap with
        | val => decide
        | ref => decide
        | iso => decide
    | iso =>
        cases he2 : l.cap with
        | val => decide
        | ref => decide
        | iso => decide

/-- Executable no-conflict check over a whole provenance set. -/
def noConflictingLoanBool (π : Provenances) (p : Place) (cap : Capability) : Bool :=
  π.all (fun l => !conflictBool l p cap)

/-- Checker soundness: an "accept" verdict means the judgment's premise
holds. (Completeness holds too, but soundness is the ADR-013 obligation.) -/
theorem noConflictingLoanBool_sound (π : Provenances) (p : Place) (cap : Capability)
    (h : noConflictingLoanBool π p cap = true) :
    NoConflictingLoan π p cap := by
  intro l hl hconf
  rw [noConflictingLoanBool, List.all_eq_true] at h
  have hall := h l hl
  have hno : conflictBool l p cap = false := by
    cases hz : conflictBool l p cap with
    | false => rfl
    | true => rw [hz] at hall; exact Bool.noConfusion hall
  rw [(conflictBool_spec l p cap).mpr hconf] at hno
  exact Bool.noConfusion hno

/-- `Overlaps` is symmetric (the syntactic approximation's symmetry). -/
theorem Overlaps_comm {p q : Place} (h : Overlaps p q) : Overlaps q p := by
  induction p generalizing q with
  | base i =>
      cases q with
      | base j =>
          simp only [Overlaps] at h ⊢
          rw [beq_iff_eq] at h ⊢
          exact h.symm
      | deref q => exact h.elim
  | deref p ih =>
      cases q with
      | base j => exact h.elim
      | deref q =>
          simp only [Overlaps] at h ⊢
          exact ih h

/-- **The stage-2 borrow invariant** (NLL): the live loan set is pairwise
conflict-free — no two distinct loans overlap at incompatible
capabilities. This is the invariant `WFBorrow` (stage 1) approximates
vacuously: its content arrives when lifetimes make the set the LIVE set,
which `killLoans` maintains. -/
def WFBorrow2 (π : Provenances) : Prop :=
  ∀ l₁ ∈ π, ∀ l₂ ∈ π, l₁ ≠ l₂ →
    ¬ (Overlaps l₁.place l₂.place ∧
      ¬ (l₁.cap = .val ∧ l₂.cap = .val))

/-- Killing preserves the stage-2 invariant: the live set shrinks. -/
theorem WFBorrow2_kill {π : Provenances} (h : WFBorrow2 π) (level : Nat) :
    WFBorrow2 (killLoans π level) := by
  intro l₁ h₁ l₂ h₂ hne
  exact h l₁ (killLoans_subset π level l₁ h₁)
    l₂ (killLoans_subset π level l₂ h₂) hne

/-- **The checker's admission maintains the stage-2 invariant**: a new
loan whose place/capability passes `noConflictingLoanBool` against the
live set extends it without conflicts. -/
theorem WFBorrow2_admit {π : Provenances} {p : Place} {cap : Capability}
    (h : WFBorrow2 π) (hacc : noConflictingLoanBool π p cap = true)
    {lt : Nat} : WFBorrow2 ({ place := p, cap := cap, lifetime := lt } :: π) := by
  intro l₁ h₁ l₂ h₂ hne hconf
  rw [List.mem_cons] at h₁ h₂
  obtain ⟨hconfO, hconfC⟩ := hconf
  rcases h₁ with rfl | h₁'
  · rcases h₂ with rfl | h₂'
    · exact hne rfl
    · -- the new loan against an old one: the checker's verdict,
      -- with the overlap's symmetry
      exact noConflictingLoanBool_sound π p cap hacc l₂ h₂'
        ⟨Overlaps_comm hconfO, hconfC⟩
  · rcases h₂ with rfl | h₂'
    · -- an old loan against the new one
      exact noConflictingLoanBool_sound π p cap hacc l₁ h₁'
        ⟨hconfO, fun hh => hconfC ⟨hh.2, hh.1⟩⟩
    · exact h l₁ h₁' l₂ h₂' hne ⟨hconfO, hconfC⟩

/-- Non-vacuity: two shared borrows of one place coexist. -/
example : WFBorrow2
    [{ place := .base 0, cap := .val, lifetime := 1 },
     { place := .base 0, cap := .val, lifetime := 2 }] := by
  intro l₁ h₁ l₂ h₂ hne hconf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact hne rfl
  · exact hconf.2 ⟨rfl, rfl⟩
  · exact hconf.2 ⟨rfl, rfl⟩
  · exact hne rfl

/-- Non-vacuity: a mutable and a shared borrow of one place do NOT coexist. -/
example : ¬ WFBorrow2
    [{ place := .base 0, cap := .iso, lifetime := 1 },
     { place := .base 0, cap := .val, lifetime := 2 }] := by
  intro h
  have := h { place := .base 0, cap := .iso, lifetime := 1 }
    (by simp) { place := .base 0, cap := .val, lifetime := 2 } (by simp)
    (by intro hh; cases hh)
  exact this ⟨by simp [Overlaps], fun hh => by cases hh.1⟩

/-! ## The executable borrow checker (M7 slice 1)

The `Borrows` judgment's Bool-level mirror: one instruction's transfer
as a total function, `none` on a conflict, `some π'` on the (possibly
loan-growing) continuation. The conflict checks are the executable
halves the soundness lemmas already bridge (`noConflictingLoanBool_sound`
for loads and closure dispatch). -/

/-- No live loan overlaps the place: the store/free precondition at the
Bool level. -/
def noLoansBool (π : Provenances) (p : Place) : Bool :=
  π.all (fun l => !(overlapsBool l.place p))

/-- A capture set is admissible at the Bool level: every capture passes
the no-conflict test at capability `κ`. -/
def captureOKBool (π : Provenances) (captures : List ValId) (κ : Capability) : Bool :=
  captures.all (fun c => noConflictingLoanBool π (.base c) κ)

/-- One instruction's borrow-check transfer. -/
def borrowCheckInstr (π : Provenances) (i : Instr) : Option Provenances :=
  match i with
  | .const _ _ | .copy _ _ | .unop _ _ _ _ | .binop _ _ _ _ _
  | .alloc _ _ _ | .call _ _ _ | .phi _ _ _ | .cast _ _ _ => some π
  | .load _ loc cap =>
      if noConflictingLoanBool π (.base loc) cap then some π else none
  | .store loc _ _ | .free loc =>
      if noLoansBool π (.base loc) then some π else none
  | .allocClosure _ fn captures =>
      if captureOKBool π captures .iso then
        some (π ++ closureLoans fn captures .iso 0)
      else none
  | .callClosure _ clo _ =>
      if noConflictingLoanBool π (.base clo) .val then some π else none

/-- A whole instruction sequence: the first conflict refuses the rest. -/
def borrowCheckSeq (π : Provenances) (is : List Instr) : Option Provenances :=
  match is with
  | [] => some π
  | i :: rest =>
      match borrowCheckInstr π i with
      | none => none
      | some π' => borrowCheckSeq π' rest


/-- **The checker's loan-growing arm preserves the stage-2 invariant**:
appending the closure's fresh loans at any `κ ≠ .val` keeps every pair
non-conflicting, given the captures' no-conflict premise. For
`κ ≠ .val` the capability conjunct of each conflict shape is
satisfied-then-refuted by the κ side, so the shapes differ only in
conjunct order (bridged by swapping) and in `Overlaps`'s argument order
(`Overlaps_comm`). -/
theorem WFBorrow2_allocClosure (π : Provenances) (fn : FnId)
    (captures : List ValId) (κ : Capability) (hκ : κ ≠ .val)
    (hcap : CaptureOK π captures κ) (hw : WFBorrow2 π) :
    WFBorrow2 (π ++ closureLoans fn captures κ 0) := by
  intro l₁ hl₁ l₂ hl₂ hne
  rw [List.mem_append] at hl₁ hl₂
  rcases hl₁ with hl₁ | hl₁ <;> rcases hl₂ with hl₂ | hl₂
  · exact hw l₁ hl₁ l₂ hl₂ hne
  · -- l₁ ∈ π, l₂ fresh: reduce the conflict to the overlap
    obtain ⟨c, hc, heq⟩ := (closureLoans_spec fn captures κ 0 l₂).mp hl₂
    have hp : l₂.place = .base c := by rw [heq]
    have hq : l₂.cap = κ := by rw [heq]
    intro hconf
    rw [hp, hq] at hconf
    exact hcap c hc l₁ hl₁ ⟨hconf.1, fun hh => hconf.2 ⟨hh.2, hh.1⟩⟩
  · -- l₁ fresh, l₂ ∈ π: symmetric through Overlaps_comm
    obtain ⟨c, hc, heq⟩ := (closureLoans_spec fn captures κ 0 l₁).mp hl₁
    have hp : l₁.place = .base c := by rw [heq]
    have hq : l₁.cap = κ := by rw [heq]
    intro hconf
    rw [hp, hq] at hconf
    exact hcap c hc l₂ hl₂ ⟨Overlaps_comm hconf.1, hconf.2⟩
  · -- both fresh: equal captures would make the loans equal
    obtain ⟨c₁, hc₁, heq₁⟩ := (closureLoans_spec fn captures κ 0 l₁).mp hl₁
    obtain ⟨c₂, hc₂, heq₂⟩ := (closureLoans_spec fn captures κ 0 l₂).mp hl₂
    have hp1 : l₁.place = .base c₁ := by rw [heq₁]
    have hp2 : l₂.place = .base c₂ := by rw [heq₂]
    have hcne : c₁ ≠ c₂ := by
      intro hcc
      apply hne
      rw [heq₁, heq₂, hcc]
    intro hconf
    rw [hp1, hp2] at hconf
    have hov : Overlaps (.base c₁) (.base c₂) := hconf.1
    simp only [Overlaps] at hov
    rw [show (c₁ == c₂) = false by
      exact (beq_eq_false_iff_ne).mpr hcne] at hov
    exact absurd hov (by simp)

/-- No overlapping loan, at the Bool level: the sound counterpart. -/
theorem noLoansBool_sound (π : Provenances) (p : Place)
    (h : noLoansBool π p = true) : NoLoans π p := by
  intro l hl hov
  have hall : (π.all fun l => !(overlapsBool l.place p)) = true := h
  have hovb : overlapsBool l.place p = true := (overlapsBool_spec l.place p).mpr hov
  have hnot : (!(overlapsBool l.place p)) = true := List.all_eq_true.mp hall l hl
  rw [hovb] at hnot
  exact absurd hnot (by simp)

/-- **The judgment preserves the stage-2 invariant**: every `Borrows` rule
is check-only (the loan set unchanged) except `allocClosure`, which is the
proven loan-growing lemma. -/
theorem Borrows_preserves_WFBorrow2 {fenv : FullEnv} {π π' : Provenances}
    {i : Instr} (h : Borrows fenv π i π') (hw : WFBorrow2 π) :
    WFBorrow2 π' := by
  cases h with
  | const => exact hw
  | copy => exact hw
  | unop => exact hw
  | binop => exact hw
  | load => exact hw
  | store => exact hw
  | alloc => exact hw
  | free => exact hw
  | call => exact hw
  | phi => exact hw
  | cast => exact hw
  | allocClosure =>
      exact WFBorrow2_allocClosure _ _ _ _ ‹_› ‹_› hw
  | callClosure => exact hw

/-- **The checker's bridge**: an accept verdict is a `Borrows` derivation.
The checker's Bool premises are the judgment's premises through the
existing soundness lemmas. -/
theorem borrowCheckInstr_bridge (fenv : FullEnv) (π : Provenances)
    (i : Instr) (π' : Provenances)
    (h : borrowCheckInstr π i = some π') : Borrows fenv π i π' := by
  cases i with
  | const dst v =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .const fenv π dst v
  | copy dst src =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .copy fenv π dst src
  | unop dst op src τ =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .unop fenv π dst op src τ
  | binop dst op l r τ =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .binop fenv π dst op l r τ
  | alloc dst cap τ =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .alloc fenv π dst cap τ
  | call dst fn args =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .call fenv π dst fn args
  | phi dst pred src =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .phi fenv π dst pred src
  | cast dst loc cap =>
      unfold borrowCheckInstr at h
      change some π = some π' at h
      obtain rfl := Option.some_inj.mp h
      exact .cast fenv π dst loc cap
  | load dst loc cap =>
      unfold borrowCheckInstr at h
      change (if noConflictingLoanBool π (.base loc) cap = true
        then some π else none) = some π' at h
      by_cases hacc : noConflictingLoanBool π (.base loc) cap = true
      · rw [if_pos hacc] at h
        obtain rfl := Option.some_inj.mp h
        exact .load fenv π dst loc cap
          (noConflictingLoanBool_sound π (.base loc) cap hacc)
      · rw [if_neg hacc] at h
        simp at h
  | store loc src cap =>
      unfold borrowCheckInstr at h
      change (if noLoansBool π (.base loc) = true
        then some π else none) = some π' at h
      by_cases hacc : noLoansBool π (.base loc) = true
      · rw [if_pos hacc] at h
        obtain rfl := Option.some_inj.mp h
        exact .store fenv π loc src cap (noLoansBool_sound π (.base loc) hacc)
      · rw [if_neg hacc] at h
        simp at h
  | free loc =>
      unfold borrowCheckInstr at h
      change (if noLoansBool π (.base loc) = true
        then some π else none) = some π' at h
      by_cases hacc : noLoansBool π (.base loc) = true
      · rw [if_pos hacc] at h
        obtain rfl := Option.some_inj.mp h
        exact .free fenv π loc (noLoansBool_sound π (.base loc) hacc)
      · rw [if_neg hacc] at h
        simp at h
  | allocClosure dst fn captures =>
      unfold borrowCheckInstr at h
      change (if captureOKBool π captures .iso = true
        then some (π ++ closureLoans fn captures .iso 0) else none) = some π' at h
      by_cases hcap : captureOKBool π captures .iso = true
      · rw [if_pos hcap] at h
        obtain rfl := Option.some_inj.mp h
        refine .allocClosure fenv π dst fn captures .iso (by intro hh; cases hh) ?_
        intro c hc
        exact noConflictingLoanBool_sound π (.base c) .iso
          (List.all_eq_true.mp (by simpa [captureOKBool] using hcap) c hc)
      · rw [if_neg hcap] at h
        simp at h
  | callClosure dst clo args =>
      unfold borrowCheckInstr at h
      change (if noConflictingLoanBool π (.base clo) .val = true
        then some π else none) = some π' at h
      by_cases hacc : noConflictingLoanBool π (.base clo) .val = true
      · rw [if_pos hacc] at h
        obtain rfl := Option.some_inj.mp h
        exact .callClosure fenv π dst clo args
          (noConflictingLoanBool_sound π (.base clo) .val hacc)
      · rw [if_neg hacc] at h
        simp at h

theorem borrowCheckInstr_sound (fenv : FullEnv) (π : Provenances)
    (i : Instr) (π' : Provenances)
    (h : borrowCheckInstr π i = some π') (hw : WFBorrow2 π) :
    WFBorrow2 π' :=
  Borrows_preserves_WFBorrow2 (borrowCheckInstr_bridge fenv π i π' h) hw

/-- The sequence's soundness: every accepted prefix keeps the invariant. -/
theorem borrowCheckSeq_sound (fenv : FullEnv) (π : Provenances)
    (is : List Instr) (π' : Provenances)
    (h : borrowCheckSeq π is = some π') (hw : WFBorrow2 π) :
    WFBorrow2 π' := by
  induction is generalizing π with
  | nil =>
      simp only [borrowCheckSeq] at h
      obtain rfl := Option.some_inj.mp h
      exact hw
  | cons i rest ih =>
      simp only [borrowCheckSeq] at h
      cases hb : borrowCheckInstr π i with
      | none => rw [hb] at h; simp at h
      | some π1 =>
          rw [hb] at h
          exact ih π1 h (borrowCheckInstr_sound fenv π i π1 hb hw)

/-- The checker's pins (the expectations read off the evaluator). -/

example :
    (borrowCheckInstr []
      (.load 5 0 .iso)) = some [] := by native_decide

/-- The conflict pin: a `.store` to a place holding an outstanding
`iso` loan refuses — the write-exclusivity check fires. -/
example :
    (borrowCheckInstr [{ place := .base 1, cap := .iso, lifetime := 0 }]
      (.store 1 2 .iso)) = none := by native_decide

/-- The sequence pin: a load of a never-allocated place passes the
no-conflict check (the checker's scope is the loan discipline, not the
allocation's provenance — the load's refusal there is the runtime's). -/
example :
    (borrowCheckSeq [] [.alloc 1 .iso .intType,
      .load 3 1 .val]) = some [] := by native_decide

/-! ### Checker-agreement pins

The executable checker's accept/reject verdicts on whole sequences,
mirroring the store corpus's shapes (roundtrip, cast chain, freed
access, closure capture). Accept cases land in `some []` (no loans
outstanding), so `WFBorrow2` of the result is the empty case proved
below; the general preservation is `borrowCheckSeq_sound`. -/

/-- Roundtrip accept: alloc → store → load → free on a fresh place,
the `store_roundtrip.hum` shape at MIR level. -/
example :
    (borrowCheckSeq [] [.alloc 1 .iso .intType, .store 1 2 .iso,
      .load 3 1 .val, .free 1]) = some [] := by native_decide

/-- The accept pin's invariant: the result carries no loans, so
`WFBorrow2` holds vacuously — the base case `borrowCheckSeq_sound`
generalizes. -/
example : WFBorrow2 ([] : Provenances) := by
  intro l₁ h₁
  simp at h₁

/-- Cast-chain accept: alloc → cast (attenuate) → load. -/
example :
    (borrowCheckSeq [] [.alloc 1 .iso .intType, .cast 2 1 .val,
      .load 3 1 .val]) = some [] := by native_decide

/-- Mid-sequence refusal: a passing prefix does not rescue a later
conflicting store; the first refusal refuses the rest. -/
example :
    (borrowCheckSeq [{ place := .base 1, cap := .iso, lifetime := 0 }]
      [.const 4 (.int 0), .store 1 2 .iso]) = none := by native_decide

/-- Closure capture conflict: capturing a place under an outstanding
`iso` loan refuses at the `allocClosure` itself. -/
example :
    (borrowCheckSeq [{ place := .base 1, cap := .iso, lifetime := 0 }]
      [.allocClosure 7 "f" [1]]) = none := by native_decide

/-- Closure loan then store: the captured place carries the closure's
`iso` loan, so a direct store afterwards refuses. -/
example :
    (borrowCheckSeq [] [.allocClosure 7 "f" [1],
      .store 1 2 .iso]) = none := by native_decide

end Morph.Borrows
