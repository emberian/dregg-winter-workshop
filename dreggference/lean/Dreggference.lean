-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.VaultInvariants
import Dreggference.Channel
import Dreggference.ColDispute
import Dreggference.AuditIncentives
import Dreggference.EnclaveQuorum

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
  exact `i64` inner-product soundness, collision-extracting honest-worker framing immunity
  (`ExplicitHashCollisionExtracted`), 2-round `(Coarse, Fine)` `Dispute58` over `Q_STREAM`
  (`reduce_q58_u128` overflow freedom), `Ed448` equivocation / computational-fault slashing
  soundness vs single-sig self-slashing floor, and `dark-pouw/kron-projection/v1` rank soundness.
- `Dreggference.AuditIncentives`: post-commit probabilistic audit (`audit_bps` of steps opened
  after a `BatchAttest`): exact sampling rate, detection `>= audit_bps / 10000` for any `k >= 1`
  falsified steps, and strict deterrence when `audit_bps * slash > 10000 * step_fee * k`
  (instantiated on the deployed `50%` `$DREGG` slash).
- `Dreggference.EnclaveQuorum`: multi-vendor attested `(t, N, e)` Shamir shard quorum:
  measurement pinning, `(silicon, operator)` failure-domain diversity caps, `retarget`
  `t`-collusion privacy, in-band Berlekamp–Welch unique decoding & liar localization, and
  sharp `reply_mask` pad budget privacy / reuse attack floor.
-/
