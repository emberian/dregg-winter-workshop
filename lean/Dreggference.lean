-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.OuterLabState
import Dreggference.ColDispute
import Dreggference.DarkFbaFarkas
import Dreggference.VaultInvariants

/-!
# `Dreggference` — Formal Verification of On-Chain Verifiers & Economic Custody (Lean 4)

Root entry point importing all four mechanized security pillars of `dreggference`:

1. `Dreggference.OuterLabState`: Stateful chunked `Ring71 + OuterLab` verifier equivalence,
   domain-separated anti-TOCTOU buffer immutability (with collision extraction and explicit
   unfrozen `t_off` re-read forgery counterexample), and cross-job/cross-slot replay rejection.
2. `Dreggference.ColDispute`: Single-column `PTQ1_0` inner-product dispute court completeness,
   forgery detection (`1,160 B` column opening at `K = 5120`), exact `i64`/`i128`/`u128` overflow
   freedom across `K ∈ {5120, 17408, 34816}` and `Q ∈ {Q4, Q5, Q6}` (`Everyday80` & `Standard128`),
   and scale-sign / unbound-Merkle-index framing falsifiers.
3. `Dreggference.DarkFbaFarkas`: Real-scale `N`-order sealed `Dark FBA` base/quote conservation,
   individual rationality, strict in-the-money full fill, Farkas LP strong duality / global welfare
   optimality, and the missing-dual-nonnegativity MEV underfill falsifier.
4. `Dreggference.VaultInvariants`: `$DREGG` (`XkeTX`) universal `u64` payout/slash conservation
   (`70/15/15`, `85/15/0` `0%` `$DREGG` surcharge, `50/50` slash), unbonding lock safety,
   single-slash isolation, Sybil-cap 3-custodian committee identity bounds, and `1,072 B`
   3-custodian attested + `prev_commits`-chained `ErasureReceipt` unforgeability & 1-of-3 honest
   refresh information-theoretic unrecoverability.
-/
