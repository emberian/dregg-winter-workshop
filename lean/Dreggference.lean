-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.OuterLabState
import Dreggference.ColDispute
import Dreggference.DarkFbaFarkas
import Dreggference.VaultInvariants

/-!
# `dreggference` Lean 4 Formal Verification Suite (`v4.36.0`)

Umbrella module importing the shared tactics toolkit and all four protocol verification pillars:
- `Dreggference.Tactics`: Fixed-width LE codec injectivity, pure-`omega` `UInt32`/`UInt64`
  arithmetic (zero `bv_decide`), binary Merkle uniqueness, and guard-splitting tactics.
- `Dreggference.OuterLabState`: Chunked `ProofBuffer` (`59 B`) + `VerifyStateHeader` (`86 B`)
  + frozen trailer (`32 B`) equivalence, anti-TOCTOU collision extraction, and cross-job replay rejection.
- `Dreggference.ColDispute`: Shipped `PTJ1` (`198 B`) / 40-tile `PTC1` (`1,205 B`) dispute court,
  `signed_i40` / `strip_dot` `i64` exactness, `K ∈ {5120, 17408, 34816}` `i128` bounds, honest
  non-slashing, forged-cell slash completeness, and framing falsifiers.
- `Dreggference.DarkFbaFarkas`: Shipped `FBA1` (`77 B`) `first_cross` Walrasian equilibrium,
  `opcode 2` FIFO reconstruction, Farkas Strong Duality global surplus optimality, and MEV underfill falsifier.
- `Dreggference.VaultInvariants`: Shipped `OperatorBond` (`148 B`) / `PromptJob` (`1,741 B`)
  conservation (`70/15/15`, `85/15/0`, `50/50`), 3-committee challenge non-evasion & `OPEN_COLUMN_CASE`
  settlement pause, `epochs_clean` 4× Sybil cap, hardened `POST_LIVENESS` / `1,072 B` `ErasureReceipt`
  unforgeability, and 1-of-3 honest refresh bijection.
-/
