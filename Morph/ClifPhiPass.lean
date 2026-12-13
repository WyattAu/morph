/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.MIR

/-! # The identity-phi pass (the branch-native rows' unblock)

The `if` lowering's join merges the arms' values through a phi per edge —
faithful to the runner, but when an arm's value is the incoming
accumulator (the arms are assignments), the phi's sources name the
prologue's register 0, which the emitted text drops (the D-4 contract:
nothing reads register 0). The reader then rejects the undefined operand
and every branch program fails natively.

This pass drops such phis: a run of leading phis sharing a destination
whose sources all name the same register defines that destination to
that register on every incoming path — the phi is a definitional no-op.
Its block parameter and its edge arguments drop, and every later use
reads the shared register. Two facts make the global rename sound:

1. **The lowering's registers are single-assignment by construction**
   (the supply threading: every register is written by exactly one
   instruction or phi), so a destination has no other definition the
   rename could capture.
2. **The collapse propagates**: the join's value register becomes the
   shared source, so an enclosing merge whose sources were that
   destination collapses in turn — until a real value (an expression
   statement) breaks the chain, or the program's value is the entry's
   unit, which the emit gate refuses (`return v0`), exactly the D-4
   contract.

Singleton phi runs do not collapse: a phi with a single edge leaves the
destination undefined on the other edges, and dropping it would turn
those reads from stalled into defined — a semantic change, not a
no-op. The lowering produces two-edge groups only (the `if` join and
the loop headers), so the conservative gate costs nothing.

The pass is trusted-compiler optimization code, gated by the
differential corpus's branch rows — the same class as the frontend's
own desugars. -/

namespace Morph.ClifPhiPass

open Morph.MIR

/-- The register a phi run's sources all name, when they agree and the
run has at least two edges (the lowering's groups; a singleton run's
drop would change the undefined-edge semantics). -/
def runAllEq (ps : List (BlockId × ValId)) : Option ValId :=
  match ps.map Prod.snd with
  | [] => none
  | s :: rest =>
      if rest.isEmpty then none
      else if rest.all (fun r => r == s) then some s else none

/-- The register rename map applied to one operand. -/
def renameReg : List (ValId × ValId) → ValId → ValId
  | [], v => v
  | (d, r) :: rest, v => if d == v then r else renameReg rest v

/-- The rename over one instruction's uses (never its destination: the
lowered registers are single-assignment, so a destination cannot be a
renamed phi). -/
def renameInstr (m : List (ValId × ValId)) : Instr → Instr
  | .copy dst src => .copy dst (renameReg m src)
  | .unop dst op src τ => .unop dst op (renameReg m src) τ
  | .binop dst op l r τ => .binop dst op (renameReg m l) (renameReg m r) τ
  | .load dst loc cap => .load dst (renameReg m loc) cap
  | .store loc src cap => .store (renameReg m loc) (renameReg m src) cap
  | .free loc => .free (renameReg m loc)
  | .call dst fn args => .call dst fn (args.map (renameReg m))
  | .callClosure dst clo args =>
      .callClosure dst (renameReg m clo) (args.map (renameReg m))
  | .allocClosure dst fn captures =>
      .allocClosure dst fn (captures.map (renameReg m))
  | i => i

/-- The rename over one terminator's uses. -/
def renameTerm (m : List (ValId × ValId)) : Terminator → Terminator
  | .return_ src => .return_ (renameReg m src)
  | .branch c tt ff => .branch (renameReg m c) tt ff
  | .switch scrut targets default =>
      .switch (renameReg m scrut) targets default
  | t => t

/-- The leading phis of an instruction list, and the rest. -/
def takePhis : List Instr → List Instr × List Instr
  | i :: rest => match i with
    | .phi d p src =>
        let (phis, rest') := takePhis rest
        (Instr.phi d p src :: phis, rest')
    | _ => ([], i :: rest)
  | [] => ([], [])

/-- Flush an open phi run: the identity groups drop and map; the real
groups survive with their sources renamed. The identity check runs on
the RENAMED sources — an inner join's collapse (its destination mapped
to the shared register) can make an enclosing merge's sources agree.
`none` = the unrepresentable merge: the sources mix the prologue's
register (the unit value the text cannot carry) with real registers —
the lowering's fragment gate, deliberately and visibly like the D-4's
other narrowings. -/
def flushRun (m : List (ValId × ValId)) (d : ValId)
    (ps : List (BlockId × ValId)) : Option (List Instr × List (ValId × ValId)) :=
  let renamed := ps.map fun p => (p.1, renameReg m p.2)
  match runAllEq renamed with
  | some r => some ([], (d, r) :: m)
  | none =>
      if renamed.any (fun p => p.2 == 0) then none
      else some (ps.map fun p => Instr.phi d p.1 (renameReg m p.2), m)

/-- The identity-phi pass over a block's leading phis. `cur` is the open
run (destination, the accumulated edges, in order); a phi joining the
run extends it, a phi with a different destination flushes it, and the
first non-phi ends the prefix. -/
def phiPrefixPass (m : List (ValId × ValId)) :
    List Instr → Option (ValId × List (BlockId × ValId)) →
    Option (List Instr × List (ValId × ValId))
  | [], none => some ([], m)
  | [], some (d, ps) => flushRun m d ps
  | (.phi d p src) :: rest, cur =>
      match cur with
      | none => phiPrefixPass m rest (some (d, [(p, src)]))
      | some (d', ps) =>
          if d == d' then phiPrefixPass m rest (some (d', ps ++ [(p, src)]))
          else
            match flushRun m d' ps with
            | none => none
            | some (kept, m') =>
                match phiPrefixPass m' rest (some (d, [(p, src)])) with
                | none => none
                | some (kept2, m'') => some (kept ++ kept2, m'')
  | i :: rest, cur =>
      -- the prefix ends: the open run flushes, and the map applies to
      -- the rest of the block (the caller renamed the terminator)
      match cur with
      | none => some (renameInstr m i :: rest.map (renameInstr m), m)
      | some (d, ps) =>
          match flushRun m d ps with
          | none => none
          | some (kept, m') =>
              some (kept ++ (renameInstr m' i :: rest.map (renameInstr m')),
                m')

/-- One block through the pass: the leading phis collapse or survive,
the map applies to the rest of the block and the terminator, and the
map threads to the following blocks (the collapse propagates). -/
def blockPass (m : List (ValId × ValId)) (b : Block) :
    Option (Block × List (ValId × ValId)) :=
  let (phis, rest) := takePhis b.instrs
  match phiPrefixPass m phis none with
  | none => none
  | some (phis', m') =>
      some (⟨b.id, phis' ++ rest.map (renameInstr m'),
        renameTerm m' b.terminator⟩, m')

/-- The whole function through the pass, the rename map threading in
block order (the lowering assembles joins after their arms, so an inner
join's collapse reaches the enclosing merge's sources in time). -/
def dropIdentityPhis (f : Func) : Option Func :=
  f.blocks.foldl (fun (acc : Option (List Block × List (ValId × ValId))) b =>
    match acc with
    | none => none
    | some (blocks, m) =>
        match blockPass m b with
        | none => none
        | some (b', m') => some (blocks ++ [b'], m')) (some ([], [])) |>
    (fun o => o.map fun (blocks, _) => { f with blocks := blocks })

/-- The registers a terminator reads. -/
def termReads : Terminator → List ValId
  | .return_ src => [src]
  | .branch c _ _ => [c]
  | .switch scrut _ _ => [scrut]
  | _ => []

/-- The dead-unit-const pass: a `const dst (.unit)` whose register is
read nowhere in the function drops. The while's value is the runner's
`unit`, which the text cannot carry; the consts materializing it are
dead when nothing reads them (the rest overwrites the accumulator). The
drop is sound unconditionally: a never-read definition cannot change
any execution, and the encoder refuses the unit constant outright. -/
def dropDeadUnitConsts (f : Func) : Func :=
  let used :=
    f.blocks.flatMap fun b =>
      (b.instrs.flatMap MIR.usesOf ++ termReads b.terminator)
  let strip (b : Block) : Block :=
    ⟨b.id,
      b.instrs.filter fun i =>
        match i with
        | .const dst (.unit) => used.contains dst
        | _ => true,
      b.terminator⟩
  { f with blocks := f.blocks.map strip }

end Morph.ClifPhiPass
