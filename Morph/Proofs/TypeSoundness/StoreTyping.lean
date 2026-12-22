/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0 -/

import Morph.Proofs.TypeSoundness.StoreTyping.Basics
import Morph.Proofs.TypeSoundness.StoreTyping.Progress
import Morph.Proofs.TypeSoundness.StoreTyping.Soundness

/-!
# Store-aware typing judgment

Split by theorem family: `Basics` (judgment, syntactic facts,
inversion, store-unchanged), `Progress` (progress and preservation),
`Soundness` (memory-safety corollaries, frozen locations, end-to-end
soundness, store bridge). This module re-exports all three.
-/
