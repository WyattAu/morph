/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Proofs.Branch.TopLevel.FuelBound
import Morph.Proofs.Branch.TopLevel.LoweredRuns

/-!
# Stage C top-level: the branch-`if` integration

Split by section: `FuelBound` (the fuel bound and closed programs),
`LoweredRuns` (the lowered CFG runs and the bind-arm theorem). This
module re-exports both for existing consumers.
-/
