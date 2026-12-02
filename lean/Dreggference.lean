-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.OuterLabState
import Dreggference.ColDispute
import Dreggference.DarkFbaFarkas
import Dreggference.VaultInvariants
import Dreggference.BatchSumcheckSound

/-!
# `dreggference` Lean 4 Formal Verification Suite (`v4.36.0`)

Umbrella module importing the shared tactics toolkit and all five protocol verification pillars:
- `Dreggference.Tactics`: Fixed-width LE codec injectivity, pure-`omega` `UInt32`/`UInt64`
  arithmetic (zero `bv_decide`), binary Merkle uniqueness, and guard-splitting tactics.
- `Dreggference.OuterLabState`: Chunked `ProofBuffer` (`59 B`) + `VerifyStateHeader` (`86 B`)
  + frozen trailer (`32 B`) equivalence, `OuterLabVerifyState` (`OLVS`) checkpoint serialization
  and 10-phase transition graph, standalone `(crs_seed, lane_seed, rhs)` Fiat-Shamir absorption,
  anti-TOCTOU collision extraction, and cross-job replay rejection.
- `Dreggference.ColDispute`: Shipped `i64` `PTJ1` (`198 B`) / 40-tile `PTC1` (`1,205 B`) dispute
  court (`K = 5120, Q5`), full-block `dark-pouw/kron-projection/v1` admissibility with Gaussian
  elimination rank bounds and sparse-edit disjoint-halves rejection, separated future `i128`
  extension bounds, honest non-slashing, forged-cell slash completeness, and framing falsifiers.
- `Dreggference.DarkFbaFarkas`: Shipped `FBA1` (`77 B`) `first_cross` Walrasian equilibrium,
  `opcode 2` FIFO reconstruction, Farkas Strong Duality global surplus optimality, and MEV underfill falsifier.
- `Dreggference.VaultInvariants`: Shipped `OperatorBond` (`180 B` with persisted
  `last_custody_commit`) / `PromptJob` (`1,742 B` with `slashed_mask`) conservation (`70/15/15`,
  `85/15/0`, `50/50`), advancing-slot unbonding non-evasion, `slashed_mask` cross-instruction
  no-double-slash proof, re-bond `0 -> 1` `last_clean_epoch` reset, `epochs_clean` 4× Sybil cap,
  program/job-bound `dreggference/erasure-attest/v4` rolling custody-head chaining, and 1-of-3
  honest refresh bijection.
- `Dreggference.BatchSumcheckSound`: Exact `Fp61` mod-`Q5` lift soundness and completeness for
  `dreggference-batch-sumcheck` (`q_mod = Q5`, `v_k ≤ 14`, `Y_c ∈ [0, Q5)`, `|Z_wrap| ≤ Z_MAX`),
  probability-1 unbounded-`Z_wrap` forgery falsifier, write-once signer account init security,
  and chained `SC_OFF_VERIFIED` + `SC_OFF_IO_VERIFIED` + `SC_OFF_RANGE_VERSION` gating.
-/
