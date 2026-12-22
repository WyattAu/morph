/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/
import Morph.HIRToMIRCore
import Morph.HIRToMIRTotal
import Morph.Proofs.Branch.Merge
import Morph.Proofs.Branch.Fragments
import Morph.Proofs.Branch.Fuel
import Morph.Proofs.Branch.LoopAlloc
import Morph.Proofs.Branch.Assembly
import Morph.Proofs.Branch.Equations
import Morph.HIRToMIRLower
import Morph.Proofs.Branch.Infra
import Morph.Proofs.Branch.ArmTotal
import Morph.Proofs.Branch.ArmBroke
import Morph.Proofs.Branch.ArmContinued
import Morph.Proofs.Branch.LoopBodyRun
import Morph.Proofs.Branch.Oracle
import Morph.Proofs.Branch.BindArm
import Morph.Proofs.Branch.LoopLookup.StmtLookup
import Morph.Proofs.Branch.LoopLookup.ControlLookup
import Morph.Proofs.Branch.LoopLookup.Carried
import Morph.Proofs.Branch.LoopLookup.CarriedExcl
import Morph.Proofs.Branch.LoopLookup.RhoPreserv

/-!
# Loop-body lookup under the store-threaded lowering

Split into a chain by declaration family: `StmtLookup`, `ControlLookup`, `Carried`, `CarriedExcl`, `RhoPreserv`.
This module re-exports all parts for existing consumers.
-/
