-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dreggference.VaultInvariants
import Dreggference.Manifest
import Dreggference.BondSlash
import Dreggference.TabEscrow
import Dreggference.RowService
import Dreggference.ColDispute
import Dreggference.ZkPoolSpend
import Dreggference.AvailabilityAndIcGames
import Dreggference.CourtNoFramingReduction
import Dreggference.ZivCanonicalMatmul
import Dreggference.InterchainConservation
import Dreggference.InterchainRefund
import Dreggference.MerkleOpening
import Dreggference.ObliviousNaming
import Dreggference.ObliviousNamingCheck
import Dreggference.ObliviousNamingCircuits
import Dreggference.ObliviousNamingLookup
import Dreggference.FlappyRunSlabEmit
import Dreggference.Moe.Mxfp4
import Dreggference.Moe.Mxfp4Dot
import Dreggference.Moe.Window
import Dreggference.Moe.Receipt
import Dreggference.Moe.PublicRows
import Dreggference.Moe.Memory
import Dreggference.Moe.Private
import Dreggference.Evm.VaultRefine
import Dreggference.Evm.ProofCall
import Dreggference.Evm.PikkuFoldMulKat
import Dreggference.Evm.GuardKat
import Dreggference.Evm.Jsp2Statement
import Dreggference.Evm.Jsp2Expand
import Dreggference.Evm.RowSlots
import Dreggference.Evm.RowShort
import Dreggference.Evm.KeccakSlabConstraints
import Dreggference.Evm.Erc8551Envelope
import Dreggference.Evm.KeccakSlabSound
import Dreggference.Evm.ShieldedIntentOnboarding
import Dreggference.NamedCrosschainInvoice

/-!
# Formal invariants for `dreggference`

Kernel-checked models (deployed constants passed as
theorem inputs) covering the deployed zero-alloc SBF programs:
- `Dreggference.VaultInvariants`: `$DREGG` bond vaults (`168 B`), `ModelRecord` (`206 B`),
  `Pool5State` (`10,096 B ≤ 10,240 B`), universal `u64` payment split and `10/90` slash
  conservation (`SLASH_FINDER_BPS = 1000`), no withdrawal of stake before every verdict that
  could reach it, and Sybil-capped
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
- `Dreggference.ColDispute`: the column court. Its inner product fits `i64` at the four deployed
  widths; in the two-round court over `Q_STREAM` a false claim is slashed whatever the worker posts
  and a true one is exonerated whatever the challenger picks; the bisection court over a committed
  trace; what an accepted `Ed448` submission shows; `dark-pouw/kron-projection/v1` rank bounds.
- `Dreggference.ZkPoolSpend`: zero-oracle `DRGPVLT4` pool spend gate (`PQVERF02` receipt from
  pinned `dsig-solana-sbf`), cross-program/claim replay rejection, single-use nullifiers, and
  lamport liability conservation.
- `Dreggference.AvailabilityAndIcGames`: bounded-griefer availability (probationary shadow
  slots add zero critical-path latency, preemptive WFQ bounds the barrier delay, a ghosting
  worker locks one `PayChannel` reservation) and extensive-form incentive compatibility (the
  two-sided court's subgame-perfect honesty with the payer-locked finder share, truthful asks at
  the lowest rejected ask, per-stripe `PayWord` forwarding), each with its tooth.
- `Dreggference.CourtNoFramingReduction`: stateful multi-connection signing operator
  (`opStep` over `.droplet`, `.connect`, `.round`) reducing any adaptive framing witness
  accepted by `courtVerify` to an EUF-CMA signature forgery, a hash collision, or a shard-nonce
  repeat, paired with zero-forgery/zero-collision framing separations for unpatched operators.
- `Dreggference.ZivCanonicalMatmul`: exact IEEE-754 `bf16` (`Fl(-133, 254)`) single-RN semantics
  and Ziv safety-margin determinacy (`ziv_fast_matches_exact_rn`, cross-hardware bit-determinism,
  `arXiv:2611.29188` Lemma 1 binade-boundary half-width asymmetry `u/4` vs `u/2`, and negative
  knife-edge LSB-flipping teeth justifying exact fallback on `dist ≤ err_bound`).
- `Dreggference.InterchainRefund`: when a refund on one chain cannot meet a fill on the other, over every
  schedule, with the relay's delay and the clocks' distance as parameters, and the schedule that loses past them.
- `Dreggference.InterchainConservation`: `C`-chain shielded pool + cross-chain `CoReceipt` +
  Layerless `Spine` state machine proving global multichain value conservation
  (`multichain_value_conserved`), universal mutual exclusion of pre-expiry target fill vs
  post-expiry origin refund (`tooth_cannot_both_fill_target_and_refund_origin`), and negative teeth
  rejecting post-expiry / wrong-scope solver fills and premature maker refunds.
- `Dreggference.Evm.VaultRefine`: single-source EVM bytecode compiler refinement directly against
  `emberian/jaune` (`(Jaune.Frame.run r >>= Jaune.settle f) = (prog.eval r.context r.state >>= Jaune.settle f)`),
  structured `Elab` metaprogramming with disjoint scratch allocation, and `evm_frame`/`evm_vcgen`
  contract security proofs for `KeccakReceiptVerifier`, `DreggFiVault` (EIP-1153 `TSTORE`),
  `DreggFiSpineBridge` (chained 4-fault court), and `PikkuFoldVerifier`.
- `Dreggference.Evm.ProofCall`: the `verifyReceipt` call that the vault, the portal and the bridge make is the ABI encoding of
  the key, the root and the proof, for every proof of at most 131,072 bytes, and meets no register or return word.
- `Dreggference.Evm.KeccakSlabConstraints`: the constraint functions of the EVM `KeccakSlabVerifier`, called from its own
  function table, evaluate the word system that the key's bytes describe (`WordRowsSpec`), or revert.
- `Dreggference.Evm.Erc8551Envelope`: a payment by the compiled ERC-8551 gate rests on an envelope that carries the pinned
  key and the claim's public words, a class stored on such an envelope, or a bond whose window is over.
- `Dreggference.Evm.KeccakSlabSound`: what a proof that `KeccakSlabVerifierJ128` and its commitment's contract took says of an order that
  `WhirOrderGate` let settle: its record is under a root pinned in the key, or one of the calls has a hash broken in it or a proof with no trace.
- `Dreggference.Evm.ShieldedIntentOnboarding`: from ether to a private note, by an order that a solver fills with a deposit, or in one step with the
  note itself where the ledger keeps the records.
- `Dreggference.MerkleOpening`: a path to the root of a binary tree starts from the tree's own leaf, or two of the pairs
  hashed along the two paths collide.
- `Dreggference.ObliviousNaming`: the name directory. The registration circuit (`obliviousNameCircuit_sound`), one entry a
  key and forced inclusion (`zero_reveal_name_syntax_and_gap_uniqueness_sound`), batches (`applyBatch_preserves_inv`),
  privacy in ideal models (`directory_zone_non_enumerable_pRHL` for salted names, `one_time_pad_query_pRHL` for a
  one-time pad) and the petname book.
- `Dreggference.ObliviousNamingCheck`: the compiled witness check decides the naming circuit's `Sat` on its emitted bytes.
- `Dreggference.ObliviousNamingCircuits` proves the pre-onboarding policy opening and eight-slot
  guardian recovery relations, including the gate and request-scoped nullifiers.
- `Dreggference.ObliviousNamingLookup`: what the holder of the directory's digest learns from an opened answer
  (`settled_name_lookup`), and that the directory has one for every key.
- `Dreggference.FlappyRunSlabEmit`: single-source `SlabDsl` `SLBC` circuit (`flappy_run_v1.slbc`)
  for Flappy DREGGon post-quantum `MicroVoleith` run attestation & `DRGPOOL5` bounty claim policy
  (full-width 35-word public I/O, `proverPkCommit` key anchor, 2-stage chained `TurboSHAKE256`
  attestation binding `causalVoleRoot` + `inputTapeCommit`, nonzero bounty/ticks guards, and
  negative `#tooth` refuters).
-/
