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
import Morph.Proofs.Branch.Infra.ArmInv
import Morph.Proofs.Branch.Infra.LoopBodyInv
import Morph.Proofs.Branch.Infra.Freshness
import Morph.Proofs.Branch.Infra.BranchFresh
import Morph.Proofs.Branch.Infra.BranchInv
import Morph.Proofs.Branch.Infra.BranchStep
import Morph.Proofs.Branch.Infra.InstrsPure
import Morph.Proofs.Branch.Infra.JoinPrefix
import Morph.Proofs.Branch.Infra.JoinPrefixExec

/-!
# C3 infrastructure

Split into a chain by declaration family: `ArmInv`, `LoopBodyInv`, `Freshness`, `BranchFresh`, `BranchInv`, `BranchStep`, `InstrsPure`, `JoinPrefix`, `JoinPrefixExec`.
This module re-exports all parts for existing consumers.
-/
