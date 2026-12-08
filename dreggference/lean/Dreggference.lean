-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.VaultInvariants
import Dreggference.Manifest
import Dreggference.BondSlash
import Dreggference.TabEscrow
import Dreggference.ColDispute
import Dreggference.EnclaveQuorum

/-!
# Formal invariants for `dreggference`

Kernel-checked models (zero `sorry`, zero external axioms, deployed constants passed as
theorem inputs) covering the two deployed zero-alloc SBF programs:
- `Dreggference.VaultInvariants`: `$DREGG` bond vaults (`148 B`), universal `u64` payment
  split and `50/50` slash conservation, advancing-slot unbond non-evasion, and Sybil-capped
  reputation weight monotonicity, and the no-wash law: credit on settled tab volume capped by
  the captured fee makes every self-dealt (`payer == operator`) tab lose its transaction fee,
  while uncapped credit on a `0%`-fee `$DREGG` tab admits a zero-compute wash trade.
- `Dreggference.TabEscrow`: the `DRGTAB01` PayWord escrow state machine over an arbitrary step
  function: every accepted preimage lies on the committed chain, claims never exceed the
  deposit, claims plus refund equal the deposit in every interleaving with the two-phase
  expiry, no refund before the claim window closes, a voucher split into `<= 4096`-step
  checkpoints pays exactly `tick * unit_price`, a forged preimage yields an explicit collision
  of the step function, and a pool-funded escrow's deposit equals the pool denomination.
- `Dreggference.Manifest`: single-PDA `ModelManifest` binding with a constructive collision
  extractor, security profiles, and the `i64` accumulator bound for every admitted court width.
- `Dreggference.BondSlash`: bond-direct slashing happens at most once per
  `(worker, receipt_digest)` marker; in the repeated audit game, proportional slashing of a
  shrinking bond stops deterring after finitely many detections, while the `min_operator_bond`
  freeze-until-top-up floor keeps honest play a best response in every subgame.
- `Dreggference.ColDispute`: multi-width (`K ∈ {5120, 6144, 10240, 17408}`) `PTJ1`/`PTC1`
  exact `i64` inner-product soundness, collision-extracting honest-worker framing immunity
  (`ExplicitHashCollisionExtracted`), 2-round `(Coarse, Fine)` `Dispute58` over `Q_STREAM`
  (`reduce_q58_u128` overflow freedom), `Ed448` equivocation / computational-fault slashing
  soundness vs single-sig self-slashing floor, and `dark-pouw/kron-projection/v1` rank soundness.
- `Dreggference.EnclaveQuorum`: multi-vendor attested `(t, N, e)` Shamir shard quorum:
  measurement pinning, `(silicon, operator)` failure-domain diversity caps, `retarget`
  `t`-collusion privacy, in-band Berlekamp–Welch unique decoding & liar localization, and
  sharp `reply_mask` pad budget privacy / reuse attack floor.
-/
