-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.VaultInvariants
import Dreggference.Channel
import Dreggference.ColDispute

/-!
# Formal invariants for `dreggference`

Kernel-checked models (zero `sorry`, zero external axioms, deployed constants passed as
theorem inputs) covering the two deployed zero-alloc SBF programs:
- `Dreggference.VaultInvariants`: `$DREGG` bond vaults (`148 B`), universal `u64` channel
  fee and `50/50` slash conservation, advancing-slot unbond non-evasion, and Sybil-capped
  reputation weight monotonicity.
- `Dreggference.Channel`: `DRGCHN01` monotonic `seq`, `cum_fee ≤ deposit_cap`, refund
  conservation, non-reopenable channel nonces, single-slash-per-statement enforcement, and
  multi-width accumulator bounds.
- `Dreggference.ColDispute`: multi-width (`K ∈ {5120, 6144, 10240, 17408}`) `PTJ1`/`PTC1`
  exact `i64` inner-product soundness, honest-worker non-slashing, forged-cell conviction,
  and `dark-pouw/kron-projection/v1` rank admissibility soundness.
-/
