/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Proofs.Branch.Oracle.WhileCorrect
import Morph.Proofs.Branch.Oracle.Membership
import Morph.Proofs.Branch.Oracle.ArmLookup
import Morph.Proofs.Branch.Oracle.ArmDiff
import Morph.Proofs.Branch.Oracle.BindArmBinds

/-!
# The Branch oracle: while-run facts and membership helpers

Split into a chain by declaration family: `WhileCorrect`, `Membership`,
`ArmLookup`, `ArmDiff`, `BindArmBinds`. This module re-exports all parts
for existing consumers.
-/
