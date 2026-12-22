/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.HIRToMIRCore
import Morph.HIRToMIRTotal

/-!
# HIR-to-MIR phi helpers (definitions)

The arm-merge, loop-header phi and loop-carried allocation helpers,
moved out of the proof modules `Morph.Proofs.Branch.Merge` and
`Morph.Proofs.Branch.LoopAlloc` so the lowering (`Morph.HIRToMIRLower`)
can use them without importing proofs. The proof modules import this
file and keep their theorems.

LEAN-PKG LP-9: definitions live below the proof layer.
-/

namespace Morph.HIRToMIRCorrect

open Morph.Core
open Morph.HIRToMIR
open Morph.MIR

/-- Ids rebound in either arm exit env relative to the pre-branch env, in
pre-branch order, without duplicates. -/
def mergeIds (ρ ltρ leρ : List (HIR.Id × ValId)) : List HIR.Id :=
  (ρ.map Prod.fst).foldl (fun acc j =>
    if acc.contains j then acc
    else if rhoLookup ltρ j != rhoLookup ρ j ||
            rhoLookup leρ j != rhoLookup ρ j then acc ++ [j]
    else acc) []

/-- Allocate one fresh merged register per id with merge phis from both arm
exits. `none` when an arm exit lacks a merged id (impossible for
lowering-produced envs, which only grow — the `none` branch keeps the
definition total). -/
def mkMergePhis (ρ ltρ leρ : List (HIR.Id × ValId)) (s : Nat)
    (predT predE : MIR.BlockId) : List HIR.Id →
    Option (List Instr × Nat × List (HIR.Id × ValId))
  | [] => some ([], s, ρ)
  | id :: ids =>
      match rhoLookup ltρ id with
      | none => none
      | some srcT =>
          match rhoLookup leρ id with
          | none => none
          | some srcE =>
              match mkMergePhis ρ ltρ leρ (s + 1) predT predE ids with
              | none => none
              | some (phis, s', ρ') =>
                  some ([.phi s predT srcT, .phi s predE srcE] ++ phis, s',
                    (id, s) :: ρ')

/-- Header phis for the carried registers: one entry edge plus one edge per
back-predecessor. The fall-through end reads its sources from the body's exit
env; every trampoline (`continue`) edge reads the carried registers
themselves, which that block's copies just snapshotted. -/
def mkHeaderPhis (ρ : List (HIR.Id × ValId)) (entryPred : MIR.BlockId)
    (carried : List (HIR.Id × ValId)) (fallEnd : MIR.BlockId)
    (ρout : List (HIR.Id × ValId)) (tramps : List MIR.BlockId) :
    Option (List Instr) :=
  carried.foldl (fun acc p =>
    match acc with
    | none => none
    | some phis =>
        match rhoLookup ρ p.1, rhoLookup ρout p.1 with
        | some entrySrc, some backSrc =>
            some (phis ++ [.phi p.2 entryPred entrySrc, .phi p.2 fallEnd backSrc]
              ++ tramps.map (.phi p.2 · p.2))
        | _, _ => none)
    (some [])
/-- Registers assigned anywhere in a statement list. -/
def assignedIds : List HIR.Stmt → List HIR.Id
  | [] => []
  | .assign id _ :: rest => id :: assignedIds rest
  | .ifStmt _ th el :: rest => assignedIds th ++ assignedIds el ++ assignedIds rest
  | .whileLoop _ body :: rest => assignedIds body ++ assignedIds rest
  | _ :: rest => assignedIds rest

/-- Duplicate-free assigned ids (order of first occurrence). `List.eraseDup`
is absent from this toolchain, so fold it locally. -/
def dedupIds (ids : List HIR.Id) : List HIR.Id :=
  ids.foldl (fun acc id => if acc.contains id then acc else acc ++ [id]) []

/-- Loop context for body lowering: `header`/`exit` are the `continue`/`break`
targets, and `carried` pairs each loop-carried id with the register the next
iteration reads. `none` outside any loop body. -/
structure LoopInfo where
  header : MIR.BlockId
  exit : MIR.BlockId
  carried : List (HIR.Id × ValId)

/-- Snapshot every carried register into itself. `none` when a carried id is
unmapped (cannot happen for lowering-produced `carried`, which is filtered by
`rhoLookup`-presence — the `none` branch keeps the definition total). -/
def carryCopies (ρ : List (HIR.Id × ValId)) : List (HIR.Id × ValId) →
    Option (List Instr)
  | [] => some []
  | (id, r) :: rest =>
      match rhoLookup ρ id with
      | none => none
      | some s => (carryCopies ρ rest).map (.copy r s :: ·)

/-- Allocate loop-carried registers: one fresh `r` per assigned id present in
`ρ`, starting at `s`. Returns the carried pairs, the bumped supply, and the
body-entry env. `none` when an id is unmapped (the call site filters those
out, so the `none` branch is dead there — but the definition stays total). -/
def mkCarried (ρ : List (HIR.Id × ValId)) (s : Nat) : List HIR.Id →
    Option (List (HIR.Id × ValId) × Nat × List (HIR.Id × ValId))
  | [] => some ([], s, ρ)
  | id :: ids =>
      match rhoLookup ρ id with
      | none => none
      | some _ =>
          match mkCarried (updAssoc ρ id s) (s + 1) ids with
          | none => none
          | some (cs, s', ρ') => some ((id, s) :: cs, s', ρ')

