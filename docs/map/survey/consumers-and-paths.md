# Survey: consumers and end-to-end paths

Area: `consumers-and-paths`. Who uses the proof constructions, end to end: `dreggference/`
(programs, wire, SDK, node), `hfhss/` (wire, `dark-pouw`, 3PC), `keygate/`, `identity/`, `onion/`,
`dragons-breath/`, `aikwua/`, `tee-verify/`, `qsag/` (core, credentials, treasury).

- Commit read: `9a122570` (`main`), 2026-12-11. Working tree had uncommitted edits in
  `dsig-sheetpan` and one `total_system.rs` test; nothing in this area was mid-edit except that
  test file. Commits since 12-08 that touch this area: only `63b926be` (12-10, on-chain prover
  entropy, consumed by `dreggference-sdk` tests) and `f1e57d81` (12-10, `aikwua` path deps). The
  rest of this area last changed 12-08 (`cd65fc6b`, `ed9479c0`, `f686f121`, `82c748c9`).
- **Read whole:** all eighteen `docs/atlas/p*.typ` pages; the `//!` headers of every module of
  `dreggference-wire`, `dreggference-program`, `dreggference-sdk`, `dreggference-col-dispute`,
  `dreggference-node` (all 37 files), `hfhss-wire`, `keygate*` (all four crates), `dregg-id`,
  `dregg-tab`, `dregg-onion`, `dragons-breath-core`, `dragons-breath-condenser`, `tee-verify-core`;
  the Lean headers of `dreggference/lean/Dreggference/*.lean` (8 files) and of
  `hfhss/lean/Hfhss/{StreamReinsPire,SettlementSoundness,IndCpaDAndVerifyBeforeDecrypt,TwoPlane3pcSound}.lean`.
- **Read by signature or in part:** `anon_pool.rs` (header, constants, `check_spend_receipt`,
  `check_zk_receipt` bodies), `pool_spend.rs`, `spine_vault.rs` (header, `FaultKind`), `spine_outbox.rs`,
  `scan_slash.rs`, `receipt.rs`, `protocol.rs` (`slash_penalty_floor`), `pq_tab.rs` (worker admission),
  node `channel.rs` (`AnonPoolLedger::precheck_open_bundle` body), `verified_receipt.rs`, `dsketch.rs`,
  `sketch_pir.rs`, `stream_failover.rs` (header), `settlement.rs` (header), `preflight.rs` (body),
  `stream_reinspire.rs` lines 1-140, `pouw_receipt.rs`, `zero_custodian_pouw.rs` and
  `single_server_fhe.rs` headers, `keygate-solana-policy/src/passkey.rs`, `keygate-broker/src/{guardrail,solana_vault}.rs`,
  `dregg-onion/src/stamps.rs`, `qsag-cred` (`lib.rs`, `blind_vc/mod.rs`, `cap_fold.rs`),
  `qsag-solana-sbf/src/wire.rs`, `aikwua` README and crate header; outside the area only where a
  consumer edge needed it: `panzk-passkey` (`zk_passkey.rs`, `delegation.rs` headers),
  `panzk-zktls/src/lib.rs`, `panzk-zkvm/src/spined.rs`, `dsig-solana-wire` constants,
  `dsig-sheetpan/src/circuit_layout.rs:45`, `dsig-certs/src/nfa_absence.rs` header.
- **Not reached:** `qsag` beyond `core`/`cred`/`solana-sbf` headers (agg, quorum, fts, migrate,
  policy, hd, addr, cli); `qsag/aeneas`; `share-fountain`, `dark-ram`, `dark-pcg-custody`,
  `bonsai-lora`, `bonsai-model` bodies; `dark-3pc-core` and `dark-nonlin` internals; the
  `dragons-breath` and `aikwua` Lean; `veil/CommonsMind/SpineRespondOrSlash.lean`; the C++ worker.

Local names used below: a **tab** is a `DRGTAB01` escrow paid by PayWord ticks; a **tick** is one
revealed hash-chain preimage (`DTIK0001`, 108 B); a **receipt** is a worker's signed statement about
one projection (`StreamReceipt` / `WorkerStreamReceipt`); a **sketch** is a client-private
Freivalds probe set; the **court** is `Dispute58`; a **tip** is a `SpineTip` asserted into a
`ZkSpineVault`; `PQVERF02` is the 80 B verified-proof receipt the on-chain verifier
`dsig-solana-sbf` returns by CPI; **E80** / **S128** are the `Everyday80` / `Standard128` tiers.

---

## 1. Constructions

### C1. Client pre-decrypt sketch (`DirectStreamSketch` / `SketchVerifiedOutput`)
- **What**: the client checks a worker's StreamReinsPIRe response `b*` against `b* = B_in·W + H'·ksk_b`
  with τ = 2 private field probes before the secret key touches it. [R] `hfhss/crates/dark-pouw/src/stream_reinspire.rs:49-59,133-137`.
- **Where**: `dark-pouw` `stream_reinspire.rs` (`DirectStreamSketch`, `STREAM_SKETCH_TAU = 2`), node
  `verified_receipt.rs` (`sketch_verify_direct`, `sketch_verify_packed`, `SketchVerifiedOutput`),
  node `dsketch.rs` (`DRGSKT04` file, `SketchBank`, `retire_entry`, `SketchProvenance::check_model_record`).
- **Layer**: host protocol (probabilistic check).
- **Proof system**: none; Freivalds over `Z_q`, `q = 2^58 − 9·2^28 + 1`.
- **Interface**: consumes `(B_in, ksk_b, b*)` plus a private probe record; produces a non-`Clone`
  `SketchVerifiedOutput`. Meaningful only if the probe record was built from the registered `W`:
  `SketchProvenance::check_model_record` compares to on-chain `ModelRecord.w_mat_root`. [R] `dsketch.rs:14-20`.
- **Security**: miss ≤ 2^-116 per response (1/q per probe). [R] `stream_reinspire.rs:133-135`; atlas p05, p07.
  One failure retires the entry (`dsketch.rs:22-24`), so the private probe is reused only across accepted responses.
- **Lean**: `Hfhss/StreamReinsPire.lean` items 4-5 (`verdict_secret_independent`, `direct_sound`,
  `probe_unique`): a model of the relation, not the Rust artifact. [R] header.
- **Used by**: node `channel.rs::PqTabPayer::verify_stream` (`:717-766`), `stream_failover.rs`,
  `dpw_packed_gpu.rs`, `mtp_conveyor` packed path. Production.
- **Overlaps**: C127's ring-Freivalds pre-check (C14), `zero_custodian_pouw`'s Q5-lift settle,
  dragons-breath "spark check" (C18). Same idea (pre-decrypt linear check), four codebases.
- **State**: unchanged since 12-08.

### C2. Sketch provisioning by single-server PIR (`RaaSketchAttestation`)
- **What**: a client without the weights fetches probe images from one untrusted server by
  Merkle-authenticated RAA PIR. [R] `dreggference-node/src/sketch_pir.rs:1-15`.
- **Interface**: the PIR proof binds the probes only to a 32 B `raa_sketch_root`; the root is bound
  to the weights by an **`ML-DSA-44` statement of the model's registrar** (`ModelRecord.registrar`,
  context `dreggference/raa-sketch-pir/mldsa44/v1`), under the key the registrar's
  `OperatorNodeIdentity` pins by `mldsa44_pk_hash`. [R] `sketch_pir.rs:4-14`.
- **Security**: the registrar is trusted for the RAA database. [R] same lines.
- **Lean**: `Hfhss/RaaMvmdSound.lean` exists (not read).
- **Used by**: `fetch_pir_sketch_bank` → `SketchBank`; CLI `fetch-dsketch`, `attest-raa-sketch` (`main.rs`).
- **State**: Ed25519 replaced by `ML-DSA-44` (`DRGRAA02`).

### C3. `VerifiedReceipt` / `VerifiedPayment` (client receipt acceptance)
- **What**: typed capability: a tick leaves only by consuming a `VerifiedPayment`, which consumes a
  `VerifiedReceipt` and the `SketchVerifiedOutput` of the same response roots. [R] `verified_receipt.rs:1-11`.
- **Where**: `dreggference-node/src/verified_receipt.rs` (557 lines); `VerifiedReceipt::verify` `:241`.
- **Layer**: host protocol (signature check + capability typing).
- **Proof system**: signatures: worker Ed448 or Ed25519 plus ML-DSA-44 attestation over one 47 B
  `"DRGCHN/SATTS/v1" || digest` message. [R] `dreggference-wire/src/pq_receipt.rs:1-8`.
- **Interface**: binds worker, model, matrix, rows, ML-DSA-44 pin (nonzero), QAUTH, `y_root`, slot.
- **Lean**: none.
- **Used by**: `stream_failover.rs`, `dpw_packed_gpu.rs` only. [R] grep. Atlas p07/p08 already say routing
  all seven backends through it is in flight.
- **State**: 12-08 (`cd65fc6b`).

### C4. `Dispute58` court (bisection)
- **What**: two-round (coarse ≤ 64 sums, fine 32×16) bisection of one 58-bit cell, Case B
  (`Y = B_in·W`) or Case A (packing `b* − Y`). [R] `dreggference-col-dispute/src/lib.rs:1-5`; atlas p13.
- **Where**: `hfhss-wire/src/col_dispute.rs::dispute58` (state machine, `:534`); SBF program
  `dreggference-col-dispute` (692 lines); node `stream_dispute.rs` (challenger, `StreamWorkerDefense`),
  `court_watcher.rs` (worker side), `defense_journal.rs`.
- **Layer**: on-chain (optimistic court).
- **Proof system**: none (interactive refereed game with SHA-256 Merkle commitments).
- **Interface**: opened by `OPEN_BOND_DISPUTE` (op 14) CPI `OPEN_FROM_PROGRAM` or standalone op 0;
  verdict read by op 15/16 from the case's status byte. [R] atlas p12-p14.
- **Security**: turn timeouts 4,320 slots each, window 30,390. Atlas p13. Forces data availability by
  timeout (a worker that does not open is slashed).
- **Lean**: `Dreggference/ColDispute.lean` (2,468 lines, 51 theorems): `dispute58_two_round_cheater_always_slashed`,
  `honest_worker_framing_immunity`, `merkleFold_same_index_eq_or_collision`; a hand model of the
  SBF code, hash collisions extracted constructively. [R] header.
- **Used by**: client CLI `bonsai-infer --drive-dispute-court` (`cli_total.rs:898-923`); worker
  `serve`/`defend` run `CourtWatcher`. The failover pool's `PendingSlashOutbox` is packaged
  (`SlashEvidence::package`) only in tests [R] (`bonsai_engine.rs:11645`, `stream_failover.rs:2053`).
- **Overlaps**: C5 instant scan slash judges the same equation in one transaction.

### C5. Instant column-scan slash (`INSTANT_SCAN_COLUMN_SLASH`, op 47)
- **What**: one transaction recomputes a whole output cell from challenger-staged evidence (query row,
  PTQ1 column, y-cell path) and slashes. [R] `dreggference-wire/src/scan_slash.rs:1-30`.
- **Layer**: on-chain (non-interactive fraud proof by recomputation).
- **Interface**: needs the cell's opening under `y_root`, "which only someone holding the worker's
  output tree can produce"; otherwise use the court. [R] `scan_slash.rs:25-27`.
- **Lean**: none specific (court lemmas cover the dot product).
- **Used by**: SDK `scan_slash.rs`; `SpinedSettlementBackend` (`SUBMIT_SCAN_SLASH`, `panzk-zkvm/src/spined.rs` opcode 15).

### C6. ML-DSA-44 verification job (ops 30-34)
- **What**: a multi-transaction crank that verifies one ML-DSA-44 signature on chain; every
  operator-bond slash path consumes an `ACCEPTED` job. [R] `dreggference-program/src/pq_receipt.rs:1-8`.
- **Layer**: on-chain (multi-transaction crank). `mldsa44.rs` (1,090 lines, zero-alloc FIPS 204).
- **Security**: ML-DSA-44 (category 2); no bit constant in code (atlas p16).
- **Lean**: none.

### C7. Ed448 fraud slash (ops 21-25) and Ed448 identity
- **What**: chunked Ed448 verification of operator `FraudStatement`s (equivocation, off-codeword
  share, forged king root, corrupt droplet strip), conjoined with one ML-DSA-44 job per statement.
  [R] `dreggference-program/src/ed448_slash.rs:1-8`, `dreggference-wire/src/ed448_slash.rs:1-8`.
- **Where**: verifier `dregg-id/src/{ed448,slash}.rs` (`Ed448VerifyCursor`), wire, program, SDK.
- **Layer**: on-chain (multi-transaction crank).
- **Security**: Ed448 224 classical bits, 0 quantum (atlas p16); the ML-DSA conjunct is the PQ leg.
- **Lean**: `ColDispute.lean` section 5 covers Ed448 equivocation soundness. [R] header.

### C8. Bond slash routine and bond admission
- **What**: `slash_operator_bond` takes `DEFAULT_SLASH_BPS = 5000` of bonded + unbonding stake, 10%
  finder. [R] `dreggference-wire/src/protocol.rs:60,64`. A tab opens to a worker only if
  `bonded_amount ≥ slash_penalty_floor()` = max(min bond, min bond × slash bps). [R]
  `dreggference-program/src/pq_tab.rs:178-185`, `protocol.rs:592-603`.
- **Client side**: `dreggference-sdk/src/preflight.rs::verify_operator_active_bond` exists, takes a
  `min_required`, and has **no caller** in `dreggference/crates`. [R] grep.
- **Lean**: `BondSlash.lean` (once per `(worker, receipt_digest)`; repeated-game floor),
  `VaultInvariants.lean` (split conservation, unbonding non-evasion), hand models.

### C9. PayWord tab escrow (`DRGTAB01`) and ticks
- **What**: the payer escrows `max_ticks × unit_price` and commits `pay_root = H^max(seed)`; a claim
  shows `H^Δ(preimage) = last`, Δ ≤ 4,096. [R] atlas p08; `dreggference-wire/src/tab_escrow.rs:1-45`.
- **Where**: `dregg-tab/src/lib.rs` (tick format, verifier), wire `tab_escrow.rs`, program `pq_tab.rs`,
  node `channel.rs` (`PqTabPayer`, `PqTabWorker`), `tab_journal.rs`.
- **Layer**: on-chain + host protocol (hash-chain payment).
- **Security**: Keccak-256 preimage, 128 q / 256 c, "derived" (atlas p16).
- **Lean**: `TabEscrow.lean` (51 theorems: `chain_invariant`, `never_overpays`,
  `forged_preimage_yields_collision`), model of the wire state machine. [R] header.

### C10. `UserVault` + `PayChannel` (Merkle PayWord vouchers)
- **What**: one deposit, many payees; a channel settles any cumulative amount with ≤ S + c hashes.
  [R] `dregg-tab/src/merkle.rs:1-3`, `vault.rs:1-3`.
- **Where**: `dregg-tab::vault` is the state machine reused by wire `pay_channel.rs`, program
  `pay_channel.rs` (ops 64-71), node `paychannel.rs`, `settlement.rs` (`SolanaSettlementBackend`,
  `SpinedSettlementBackend`), `onion` `relay_pay.rs`, node `blind_relay_pay.rs`.
- **Lean**: `AvailabilityAndIcGames.lean` (`userVault_ghost_worker_isolates_free_capital`).

### C11. Anonymous pool spend, on chain (`DRGPOOL4`, op 19)
- **What**: a note leaf in a 4-ary depth-10 TurboSHAKE256 tree; a spend shows membership and reveals
  a nullifier by a ZK proof staged in `dsig-solana-sbf`; op 19 consumes the `PQVERF02` receipt.
  [R] `dreggference-wire/src/pool_spend.rs:1-17`, `anon_pool.rs:15-23`.
- **Where**: wire `pool_spend.rs` (`pool_note`, `quad_node_hash`, `pool_spend_witness`,
  `POOL_SPEND_VK_DIGEST`), `anon_pool.rs` (`PoolSpendGate`, `check_spend_receipt` `:580`,
  `check_zk_receipt` `:599`, `PoolOpenClaim::spend_statements_root` `:515`), program
  `processor.rs:1346` (`init_quad`), SDK `pool_tab.rs`.
- **Layer**: program/statement + on-chain consumer.
- **Proof system**: SolanaKeccakSlab over GF(2^64) ⊂ GF(2^192), `sol_keccak256`, 24 PoW bits; circuit
  `PanZk.Authmesh.PoolSpend.poolSpendCircuit` (3,795 words, 3,793 rows, 12 public words).
- **Interface**: receipt must come from the pinned verifier, name the pinned VK digest, batch count 1,
  tier byte 1, and statements root = `zk_statements_root(root, nullifier, binding)`. [R] `anon_pool.rs:599-622`.
- **Security**: tier 1 = `TIER_EVERYDAY80`, the verifier's only tier: ≥ 81.29 QROM / 109.99 classical.
  [R] `anon_pool.rs:119-120`, `dsig-solana-wire/src/pcs.rs:19-27`.
- **Lean**: `Dreggference/ZkPoolSpend.lean` (27 theorems: `zkPoolSpend_requires_pinned_verifier_and_vk`,
  `zkPoolSpend_nullifier_single_use`, `checkpoint_eviction_requires_4096_deposits`), a model of the
  wire; the circuit itself from `panzk/lean/PanZk/Authmesh/PoolSpendSlabEmit.lean` (emitted artifact).
- **Used by**: SDK builders; the prover (`dsig_solana_sbf::prover::prove_solana_slab`) is called only
  from SDK tests (`tests/svm_e2e.rs:3443`). [R] grep.
- **State**: prover entropy changed 12-10 (`63b926be`: 32-byte keyed entropy replaces a 64-bit seed).

### C12. Anonymous pool spend, off chain (`DRGPOOL2` + `DRGDEL02` passkey delegation)
- **What**: the node's `AnonPoolLedger` mirrors a **binary BLAKE3** pool and accepts a `panzk-passkey`
  `PoolDelegationBundle` (ZK WebAuthn) plus a `qsag` `Baggy` PQ signature over the same action.
  [R] `dreggference-node/src/channel.rs:1308-1345, 1700-1840`.
- **Proof system**: `panzk-passkey`: Circle-P256 half + binary GF(2^64) ZK-Ligero half; profile
  E80 or S128, both admitted (`channel.rs:1729-1731`); default S128. [R] `panzk-passkey/src/zk_passkey.rs:1-17,62-68`.
- **Interface**: on chain, the program creates only `DRGPOOL4` (`processor.rs:1346 init_quad`) and
  the wire says "`DRGPOOL2` ... no spend circuit exists for it, so the program does not create one".
  [R] `anon_pool.rs:25-29`.
- **Lean**: `PanZk.Passkey.Delegation` (not read).
- **Overlaps**: C11. Two pool trees (binary BLAKE3 vs 4-ary TurboSHAKE256) and two spend proofs.

### C13. `ZkSpineVault` respond-or-slash bridge (ops 80-90)
- **What**: keyless vault; an asserter posts a bonded tip folding 64 lanes; four fault kinds are
  answered on chain or the tip is slashed. [R] `dreggference-wire/src/spine_vault.rs:1-40, 977-990`.
- **Faults**: 1 `ReceiptHeaderFold` (recompute, `verify_header_fold` `:1350`); 2
  `NullifierGapInsertion` (keccak sorted-gap tree depth 32, `verify_nft_gap_step` `:1742`);
  3 `ObjectLaneProof` (VK must open under `admitted_lane_vk_root`, then a `PQVERF02` for exactly the lane
  statement, `dreggference-program/src/spine_vault.rs:163 check_zk_receipt`); 4 `OutboxAppend`.
- **Layer**: on-chain (optimistic + immediateZk per lane).
- **Security**: bond = max(base, payouts) ≥ 0.1 SOL; 10% finder (`SPINE_FINDER_BPS` `:92`); deadline
  ≤ asserted + 4 windows (atlas p11). Needs `dataAvailable` (atlas p11 "Stated limits").
- **Lean**: no `Dreggference/*.lean` module; atlas cites `veil/CommonsMind/SpineRespondOrSlash.lean`
  (not read) and the `RefinementContract` carrier `optimistic_extracts`.
- **Used by**: SDK `spine_vault.rs` (`SpineBlock::build`, `ix_assert_spine_tip`); tests
  `tests/svm_spine_vault.rs`. The agent circuit is not written; tests stand the pool-spend circuit in.

### C14. Spine outbox payouts (two rails)
- **What**: a payout proves its leaf under the outbox root. Pool rail: pool-spend WPRG over a 4-ary
  tree. Prefix-spine rail: `PanZk.Bushel.PrefixSpine.prefixSpineSlabCircuit 4` (`prefix_spine_d4.slbc`),
  binary depth 4, 50 B nodes. [R] `dreggference-wire/src/spine_outbox.rs:1-30`.
- **Security**: same on-chain verifier tier (E80). Rail depth 4 = 16 payouts per vault lifetime (atlas p11).
- **Lean**: `prefixSpineSlabCircuit_sound` (cited in `spine_outbox.rs:11-17`).

### C15. Worker discovery (`DRGWADV1`, `WorkerClusterDirectory`)
- **What**: adverts signed by Ed448 identity **and** ML-DSA-44, checked against on-chain
  `OperatorNodeIdentity`, `OperatorBond`, `ModelRecord`. [R] `worker_discovery.rs:1-8`, `:425`, `:610 select_primary_live`.
- **Proof system**: signatures. **Lean**: none. **Used by**: not yet the client's worker lists (atlas p09).

### C16. Keygate custody: passkey root authorization, guardrail receipts, Solana signing
- **Root authorization**: a root action needs a P-256 WebAuthn assertion (direct, or ZK via
  `DRGDEL02`) **and** a `Baggy` (`qsag-core`, `SHA3_128F`) PQ signature over the same challenge,
  with `root_id` committing to both keys. [R] `keygate-solana-policy/src/passkey.rs:1-20, 88, 809`.
- **Guardrail**: `Caveat::GuardrailPolicy` admits a request only with an XMSS-signed receipt plus a
  hiding WHIR PIOP proof that the body is not in the AKIA NFA language (`dsig_certs::nfa_absence`,
  Fp61 Poseidon2 commitment). [R] `keygate-broker/src/guardrail.rs:1-30`, `dsig-certs/src/nfa_absence.rs:1-16`.
  The broker recomputes the commitment from the body it holds (step 6), so the proof's hiding buys nothing here [I].
- **Signing**: dCBOR action → `PolicyEngine::prepare` → audit-before-effect → an isolated **Ed25519**
  key in `SecretBytes` signs. [R] `keygate-broker/src/solana_vault.rs:1-17`.
- **Lean**: none in `keygate/`; the ideal `Keygate` vat holds its key in
  `sealed (mpcThreshold 2 [a,b,c])` (atlas p03). No threshold or MPC code in `keygate/crates` [R] grep.

### C17. Onion bandwidth stamps (`DRGSTMP2`)
- **What**: Merkle-anonymous credential: a client's leaf is admitted into a depth-16 batch tree signed
  by an ML-DSA-44 mint key; a spend reveals a nullifier with a `SlabCircuitProof`. [R] `dregg-onion/src/stamps.rs:1-35`.
- **Proof system**: `dsig-slab` `slab_circuit`, `BinZkProfile::Standard128`, `ZkPcsMode::CosetBaseFold`
  (`stamps.rs:107`); circuit `PanZk.Authmesh.OnionStampSlabEmit` (`ONION_STAMP_D16_SLBC`).
- **Verified**: by the relay, off chain. **Lean**: `onionStamp_batch_sound`, `onionStamp_distinct_nullifiers_collision`.
- **State**: depends on `dsig-slab` / BinPcs which other lanes are moving to an affine fold.

### C18. Dragon's Breath sprayed linear algebra (`DRGBRTH1`) and condenser triad
- **What**: `Y = X·W` over M31 by droplets (Cauchy ramp + Dual-LPN RAA mask), RS-coded column strips,
  a secret-free "spark" Freivalds check before peeling, `SlashCert` for a bad column.
  [R] `dragons-breath/README.md`, `dragons-breath-core/src/{spray,grid,raa}.rs` headers.
- **Condenser**: three attested shards (SEV-SNP, TDX, Nitro via `tee-verify-core`) run barriers in
  `dark_3pc_core` (`ZmExt2`, `Ext2` MACs, `< 2^-121.97`). [R] `condenser_net.rs:1-30`, `tee_triad.rs:1-20`.
- **Security**: Prange ISD E80 80.9 q / 141.6 c; "LPN hardness is an assumption ... RAA minimum
  distance is a measured upper bound". [R] README "Security presets".
- **Lean**: `dragons-breath/lean/DragonsBreath/*.lean` (not read).

### C19. TEE attestation verifier (`tee-verify-core`)
- **What**: offline verification of Nitro (COSE_Sign1 ES384), SEV-SNP (VCEK chain, KDS roots, CRL), TDX DCAP v4.
  [R] `tee-verify/crates/tee-verify-core/src/*.rs` headers. Classical PKI only.
- **Used by**: `dragons-breath-condenser::tee_triad`; `panzk-zktls::key_schedule` uses only its X.509
  chain functions (`key_schedule.rs:539,709,730,755`). No `dreggference` consumer.

### C20. `qsag` PQ treasury (`PQVAULT2`) and atomic pool funding
- **What**: on-chain hash-based threshold signatures (`Jorts` over Keccak, E80-1TX default, S128
  staged dual-auth, Cat1-1TX). `SPEND_ATOMIC_1TX_POOL` (op 6) requires the next top-level instruction
  to be the exact pool deposit, and the deposit requires the previous to be that spend.
  [R] `qsag-solana-sbf/src/lib.rs:1-4`, `wire.rs:23-30`, `treasury.rs:217`.
- **Assumes**: a 2-of-3 committee producing the signature (`qsag-core` lib header) and the durable
  `belt_latch` against one-time-key reuse.

### C21. `qsag-cred` credentials and folded capabilities
- **blind_vc**: TOPRF-enrolled accumulator credentials; ZKBoo issuance, seed-tree MPC-in-the-head
  presentations over GF(p^5); "No quantum Fiat-Shamir theorem is claimed". [R] `blind_vc/mod.rs:1-27`.
- **cap_fold**: one slab proof (`PanZk.Authmesh.CapFold.capFoldSlabCircuit`, S128, CosetBaseFold) that a
  leaf capability descends through ≤ `CAP_FOLD_DEPTH` registered unrevoked attenuating grants.
  [R] `cap_fold.rs:1-30, 75-76`. Lean `capFoldSlabCircuit_sat_implies_validUnrevokedAttenuation`, `capFold_registry_sound`.
- **Used by**: `panzk-zkvm` feature `cap-fold` (`bushel_cap_fold`), default on. [R] `panzk-zkvm/Cargo.toml:27-39`.

### C22. `aikwua` telemetry state chain
- **What**: hiding `dsig-piop` (Libra + hiding WHIR, Fp61) proof of one epoch transition of a meter.
  [R] `aikwua-telemetry/src/lib.rs` header; README. Tier E80 default (80 q / 104 c).
- **State**: excluded from the workspace (root `Cargo.toml:107-109`); README pins its descriptor to
  "`dsig-v2 @ 0150c03`" while `Cargo.toml` now takes `dsig-*` by path (`f1e57d81`, 12-10). No consumer.

### C23. Single-server C127 FHE result check (`verify_before_indcpad_decrypt`)
- **What**: exact shape, canonical residues, 4-probe ring-Freivalds on GEMM stages (< 2^-112) before
  decrypt; key switching unchecked (atlas p05). Lean `IndCpaDAndVerifyBeforeDecrypt.lean`.
- **Used by**: nothing outside `dark-pouw` (`grep single_server_fhe` finds only `dark-pouw/src/single_server_fhe.rs`).

### C24. 3PC inference (`dark-3pc-core` + `dark-nonlin`)
- **What**: replicated sharing over P61 with Ext2 MACs, abort before opening a corrupted wire; ≤ 1 of 3.
  Lean `TwoPlane3pcSound.lean` (`ext2_product_mac_sound`, `< 2^-121`).
- **Used by**: node `bonsai_engine.rs::Node3pcStreamReinsPireExecutor` (`:7822`), constructed only in
  tests (`:9873`, `:10067`); dragons-breath condenser (C18).

### C25. Zero-custodian PoUW and the audit receipt bridge
- **What**: `zero_custodian_pouw` (one client, one miner, settled by the Q5-lift check,
  `SettlementSoundness.lean`: error < 2^-182 with the Fiat-Shamir stream modelled as uniform, not
  mechanized). `pouw_receipt.rs::BonsaiAuditReceipt::verify` recomputes eight commitments.
- **Doc/code disagreement**: `pouw_receipt.rs:7-9` says `dreggference` verifies `DPWT` tile disputes,
  `PTJ1`/`PTC1` verdicts and `ErasureReceipt`s "natively on Solana SBF". No instruction in
  `dreggference-program` or `dreggference-col-dispute` references `DPWT`, `PTJ1`, `PTC1` or
  `Erasure`; `resolve_ptj1_with` has no caller outside `hfhss-wire` and `pouw_receipt.rs`. [R] grep.

### C26. Off-chain settlement host (`SpinedSettlementBackend` → `panzk-spined`)
- **What**: the node's second settlement layer sends vault, bond and scan-slash ops to a
  `panzk-spined` TCP daemon "and makes no Solana call". [R] `dreggference-node/src/settlement.rs:1-16`.
  The daemon accepts `SUBMIT_SHEETPAN_CHECKPOINT` proofs of the last block's nullifier insertion and
  "Proofs are not journaled". [R] `panzk-zkvm/src/spined.rs` header.
- **Assumes** [I]: the daemon's state transitions are trusted except for what the sheetpan tip proves.

### C27. Transport carriers (no proof; listed because paths ride on them)
`DRGNET01` (X448 + ML-KEM-768 + Ed448, `dregg-id/src/transport.rs`), `DRGBLND1` blind stream,
`DRGHOR03` HORNET, `DRGCODE1`/`DRGSTRM1`, `TcpMesh` (3PC), `DRGRPAY1` relay pay; dead drop
(`dragons-breath-condenser/src/dead_drop*.rs`): two-replica immutable boards, PIR pickup. [R] headers.

---

## 2. Composition: end-to-end paths

Columns: **claim** (what one party must believe), **construction**, **verified where**,
**assumes**, **stated level and where stated**, **weakest link**.

| # | Path | Claim | Construction | Verified | Assumes | Stated level (where) | Weakest link |
|---|---|---|---|---|---|---|---|
| P1 | Anonymous pool spend (on chain, op 19) | the spender owns an unspent note in this pool, bound to these tab terms | ZK proof: SolanaKeccakSlab, circuit `poolSpendCircuit` (Lean-emitted WPRG), pinned `POOL_SPEND_VK_DIGEST`; consumed as `PQVERF02` via CPI (C11) | on chain: `dsig-solana-sbf` `VERIFY_CRANK` over many tx, then `check_spend_receipt` in op 19 | Keccak/TurboSHAKE collision resistance; root still in the 4,096-deposit checkpoint ring; HVZK of the host prover for unlinkability | ≥ 81.29 q / 109.99 c, E80 only (`dsig-solana-wire/src/pcs.rs:19-27`; `anon_pool.rs:119-120`) | the verifier's single E80 tier; unlinkability rests on the prover's HVZK (S-1 closed 12-10; `ShoutRead` keys not HVZK, atlas p15) and on the stage writer/fee payer being a relayer, since the stage PDA is `["pq-zk-stage", writer, salt]` [I] |
| P1b | Atomic qsag-funded deposit (op 18 mode 1 + qsag op 6) | this deposit was paid by a PQ-treasury spend covering `(pool_id, id_leaf)` | Jorts threshold hash signature (C20) + `Instructions` sysvar reciprocity | on chain, both programs | 2-of-3 signing committee; belt latch durability | E80-1TX default (`qsag-solana-sbf/src/lib.rs:2`); no bit figure read | committee threshold (1 corrupt tolerated) |
| P2 | Anonymous pool open (node, `DRGPOOL2`) | a passkey holder delegates `pk_chan` for one tab scope, unlinkably, from a pool leaf | ZK WebAuthn `panzk-passkey` (Circle-P256 + GF(2^64) ZK-Ligero) + `Baggy` PQ signature (C12) | worker (node `AnonPoolLedger::precheck_open_bundle` then `verify_zk_proof`) | P-256 for the passkey leg (classical); SHA3 for Baggy; the node's mirror of a binary pool the program does not create | E80: ≥ 80 q (t = 2^40) / ≥ 128 c; S128: 128 q (`zk_passkey.rs:12-17`) | both E80 and S128 admitted (`channel.rs:1729-1731`), so the client picks E80; the tree kind no longer exists on chain (C12) |
| P3 | Spine-vault tip | 64 lanes fold correctly: agent state chains, nullifiers insert into gaps, outbox appends exactly the payouts, each lane's object proof verifies | bonded claim with respond-or-slash (C13); fault 3 answered by a ZK proof (`PQVERF02`) | on chain: one tx per answered fault; finalize after window | `honestWatcherWithin` (a challenger in the window), `dataAvailable` (lane bytes obtainable), bond ≥ payouts | object lanes E80 (same verifier); no stated level for the optimistic part (atlas p11 "Stated limits") | the watcher and data availability; the finder share is front-runnable (atlas p11) |
| P3b | Spine outbox payout claim | this payout's leaf is under the finalized outbox root | ZK proof: pool-spend WPRG (pool rail) or `prefixSpineSlabCircuit 4` SLBC (spine rail) (C14) | on chain (op 88 → verifier CPI) | the tip that set the root was finalized honestly (P3) | E80 | inherits P3: the root is only as good as the optimistic tip |
| P4 | Tab tick claim (op 27) | the payer released Δ more ticks | hash-chain preimage (C9) | on chain, `sol_keccak256` × Δ ≤ 4,096 | Keccak-256 preimage resistance | 128 q / 256 c, derived (atlas p16) | the client's release discipline: the direct path prepays the answer's tick before staging (atlas p07); a tick is not tied to a verified response until every backend goes through `VerifiedPayment` (C3) |
| P4b | PayChannel settle (op 69) | the payee holds a voucher for this cumulative amount | Merkle PayWord (C10) | on chain | Keccak; worker watcher lands settle within the 4,320-slot grace (atlas p08) | derived as P4 | the worker's close watcher (10 s scan) |
| P5 | Inference response (StreamReinsPIRe linear block) | `b*` is the correct encrypted product for my query under the registered `W` | probabilistic check: client sketch (C1) before decrypt; signature receipt (C3) | client | sketch built from the registered `W` (own GGUF build, or PIR path trusting the registrar's Ed25519 attestation, C2); RLWE for privacy | sketch miss ≤ 2^-116 (`stream_reinspire.rs:133-135`); privacy E80 84.2 q / 96.3 c, S128 212.7 q (`stream_reinspire.rs:103-115`, atlas p05/p16) | privacy at E80 (84.2 q, the code default); on the PIR provisioning path, a registrar colluding with a worker controls what the sketch accepts [I] |
| P6 | Inference receipt dispute | the worker's signed `y_root` cell is wrong | bonded claim + court (C4) or one-tx recomputation (C5); gate: ML-DSA-44 job crank (C6) | on chain | a challenger (the client) within 14,400 slots of issue; the worker opens Y or is slashed by timeout; bond ≥ floor | court 2-round bisection, exact (no error term); Lean `dispute58_two_round_cheater_always_slashed` | bond sizing: a tab opens if `bonded ≥ slash_penalty_floor()` (a config constant, `pq_tab.rs:185`), never against the tab's value; the SDK's per-query `verify_operator_active_bond` has no caller (C8). The ideal world's `bond ≥ valueAtRisk` (atlas p02) is not enforced on this path |
| P7 | Ed448 fraud slash | the operator signed two conflicting statements, or a faulty computation | signatures: Ed448 cursor crank + ML-DSA-44 job (C6, C7) | on chain, many tx | the ML-DSA pin in `OperatorNodeIdentity` | Ed448 224 c / 0 q (atlas p16) | none beyond the signature schemes; cost is the crank |
| P8 | Discovery advert | this endpoint is a live bonded operator serving this model and these layers | conjunctive Ed448 + ML-DSA-44 signatures checked against chain accounts (C15) | client | an honest RPC read of the chain | none stated | the directory is not yet wired into the client's worker lists (atlas p09) |
| P9 | Keygate signing request | this Solana action is authorized by the owner's policy and the budget | macaroon (chained BLAKE3 MAC) + owner-signed `VaultPolicy` + optional guardrail ZK receipt; passkey root actions need P-256 and Baggy (C16) | broker process (Unix socket, peer uid) | the broker host; the single Ed25519 key in `SecretBytes`; XMSS guardrail key holder | passkey ZK E80 or S128; Baggy `SHA3_128F` (`passkey.rs:88`) | the custody key itself: one process, one Ed25519 key, versus the spec's `mpcThreshold 2 [a,b,c]` (atlas p03); Solana mandates Ed25519 for the transaction, so the on-chain leg is classical regardless |
| P10 | Passkey assertion (as a credential) | a WebAuthn ES256 assertion over this challenge exists for a committed credential | ZK WebAuthn (panzk-passkey) | client of the bundle: keygate broker (P9), node (P2) | ES256 classical; "A verified bundle proves a classical ES256 (P-256) assertion and nothing post-quantum" (`panzk-passkey/src/delegation.rs` header) | E80 / S128 for the proof (`zk_passkey.rs:12-17`) | P-256; mitigated only where a PQ leg is conjoined (keygate root actions, node pool open) |
| P11 | zkTLS statement | a server sent this record (and this JSON value) | ZK proof over Lean-emitted ChaCha/Poly word gadgets (slab, S128 default) + notary committee threshold + proxy ML-DSA-44 co-sign (`panzk-zktls/src/lib.rs`) | the oracle's verifier; inside `panzk-spined` turns as discharges (`spined.rs` header) | `t` honest notaries; P-256 handshake group (classical, recordable, atlas p15) | S128 or E80 for the record proof | the classical handshake; **no consumer in this area** (no crate under the nine directories depends on `panzk-zktls`) [R] grep |
| P12 | Onion stamp spend | this relay is paid for this tier and epoch, once | ML-DSA-44 batch-root signature + slab ZK proof (C17) | relay | mint honesty for admission; TurboSHAKE | S128 (`stamps.rs:20-24`, atlas p16: 128 q) | depends on `dsig-slab`'s ZK opening, which is being changed under it |
| P13 | 3PC inference | the output is f(weights, prompt) and no single custodian learned the inputs | MPC with Ext2 MACs (C24) | custodians abort; client receives shares | ≤ 1 of 3 corrupt, distinct operators (`TcpMesh` roster) | MAC < 2^-121.97; truncation 70-bit, nonlinear masks 40-bit statistical (atlas p06, p16) | the 40-bit statistical masks; no node caller outside tests |
| P14 | Single-server FHE result | the ciphertext is well formed and the GEMM stages are correct before the key touches it | probabilistic: ring-Freivalds, shape/residue checks (C23) | client | RLWE; key switching unchecked | 130.8 / 139.8 / 128.2 q (atlas p05); Freivalds < 2^-112 | key switching is unchecked; no caller outside `dark-pouw` |
| P15 | Dragon's Breath product | the unmasked product is `X·W` | spark Freivalds + RS decoding; `SlashCert` (C18) | client | LPN (Prange-only cost model), TEE triad for the condenser | 80.9 q E80 (README) | the LPN cost model (Prange only, measured RAA distance); `SlashCert` has no on-chain consumer (C25) |
| P16 | Telemetry epoch (aikwua) | a meter's samples stayed in envelope | hiding `dsig-piop` WHIR proof (C22) | any verifier | Poseidon2; enclave holds `sk` | E80 80 q / 104 c (atlas p16) | archived; descriptor pin stated against an older `dsig-v2` |
| P17 | Capability presentation (cap-fold) | this holder's capability descends from the root through registered unrevoked attenuations | slab ZK proof (C21) | `panzk-zkvm` `BushelHost` | registry root authentic; TurboSHAKE | S128 (`cap_fold.rs:75`) | registry root authenticity is external |
| P18 | Off-chain settlement via `panzk-spined` | vault, channel and bond operations were applied as the rules say | the daemon's own execution; sheetpan tip proofs of nullifier insertions only (C26) | node / light client | the daemon host | none stated | the daemon is trusted for everything the sheetpan proof does not cover; proofs are not journaled across restart |

### Seams (named)

- `dsig-solana-sbf` → `dreggference-program`: 80 B `PQVERF02` return data, layout
  `magic ‖ vk_digest ‖ statements_root ‖ batch_count ‖ tier ‖ reserved ‖ proof_len`, re-declared by hand
  in `anon_pool.rs:115-149` (offsets `ZK_STAGE_PHASE_OFF = 137`, `ZK_STAGE_PAYLOAD_OFF = 31_272`). The
  wire crate does not depend on `dsig-solana-sbf`; agreement is by constant. [R]
- Pool circuit ↔ wire: `POOL_SPEND_VK_DIGEST` (32 hard-coded bytes, `pool_spend.rs:45`),
  `POOL_SPEND_WORDS = 3_795`, `POOL_SPEND_STAGE_TAIL_BYTES` (`:41`): constants tied to the Lean artifact
  and the verifier's scratch layout by tests only. [R]
- Spine vault ↔ `dsig-sheetpan`: `SPINE_LANES = 64` "mirroring `dsig_sheetpan::block::SEAL_LANE`" and
  the sorted-gap discipline "of `dsig_sheetpan::sorted_gap_nft` with ... `sol_keccak256` hashing"
  (`spine_vault.rs:18-20, 43-48`). `dreggference-wire` has no dependency on `dsig-sheetpan` (Cargo.toml). [R]
- Spine outbox ↔ Lean: `SPINE_OUTBOX_PUB_WORD_INDEX`, `spine_outbox_witness` "checked against the
  Lean descriptor by tests next to it" (`spine_outbox.rs:27-29`). [R]
- Receipt ↔ court: `StreamReceipt` binds `(query_root, ksk_root, y_root, b_star_root, issued_slot, fee)`
  (`receipt.rs:4-6`); the court's leaf/node hashes are shared from `hfhss-wire::col_dispute::sha256_matrix`.
- Sketch ↔ chain: `ModelRecord.w_mat_root` (`dsketch.rs:18-20`, `sketch_pir.rs:6-10`).
- Passkey ↔ keygate ↔ node: the `DRGDEL02` challenge string `"DRGCHN/PASSKEY-DELEGATE/v2"` appears in
  `panzk-passkey/src/delegation.rs` and `keygate-solana-policy/src/passkey.rs`; `DEFAULT_STATEMENT_BASE`
  is pinned by the node (`channel.rs:1734`).
- qsag ↔ pool: `QSAG_VAULT_MAGIC = PQVAULT2`, `QSAG_VAULT_BYTES = 360`, profile ids and signature sizes
  re-declared in `anon_pool.rs:77-168`; `dreggference-wire` does not depend on `qsag-solana-sbf`. [R]
- Ideal ↔ real: atlas p04 says the ZK link is `slab_circuit_knowledge_soundness_bridge` ∘
  `prefixSpineSlabCircuit_sound`, but the on-chain consumers verify with SolanaKeccakSlab, which atlas p15
  calls "a separate proof system from `dsig-slab` (different field and hash)". The `RefinementContract`
  extractor composes with the slab, not with the verifier the chain runs [I].

### Where a semantic-zkVM or slab proof could replace a court, a sketch or a crank

1. **Spine tip faults 1, 2, 4** (header fold, nullifier gap, outbox append) are what a `dsig-sheetpan`
   step proof shows. They are optimistic today because `SheetpanStepProof` has 22 word variables
   (`dsig-sheetpan/src/circuit_layout.rs:45`) against the on-chain `MAX_WORD_VARS = 13`
   (`dsig-solana-wire/src/wprg.rs:12`). A wrap that fits the verifier would move P3 from
   `optimisticWindow` to `immediateZk` and drop `honestWatcherWithin` and `dataAvailable` for those
   faults. Prerequisite: one nullifier-tree hash. Today the on-chain mirror uses keccak and sheetpan
   its own hash (C13), so a sheetpan proof cannot vouch for the on-chain `nft_root` as is. [I]
2. **`panzk-spined` settlement (P18)**: a semantic-zkVM proof per checkpoint block would make the
   daemon's vault and bond transitions checkable, not just its nullifier chain. [I]
3. **ML-DSA-44 job and Ed448 cursor cranks (C6, C7)**: one slab proof of several signature
   verifications would replace several cranks with one `VERIFY_CRANK` sequence. That sequence is
   itself a multi-transaction crank (≤ 713 writes for a 655 KB proof, atlas p10), so it pays only when
   batched. [I]
4. **Dispute58 court (C4)**: the court's job is to force the worker to open `Y`. A proof would not
   remove that; C5 already replaces the bisection when the opening is available. Low value. [I]
5. **Client sketch (C1, C2)**: a sketch is cheaper than any proof. A proof of `b* = B_in·W + H'·ksk_b`
   would remove the trusted registrar of the PIR provisioning path, at GEMM scale. Low value. [I]
6. **Pool-spend crank (P1)**: already ZK; a smaller wrap (`dsig-compress`) would shorten the crank
   (outside this area).

---

## 3. Observations

1. **The ideal world's bond rule is not enforced on the inference path.** `IdealVatWorld.postStep`
   refuses `bond < valueAtRisk` (atlas p02). On chain, a tab opens if `bonded_amount ≥
   slash_penalty_floor()`, which depends only on config (`pq_tab.rs:185`, `protocol.rs:592-603`), and
   a slash takes 50% of the bond. The SDK's per-query `verify_operator_active_bond(min_required)` has
   no caller (`dreggference-sdk/src/preflight.rs`). Only the spine vault ties bond to value
   (`max(base, payouts)`). [R]
2. **Two anonymous pools that do not meet.** The program creates only 4-ary TurboSHAKE256 `DRGPOOL4`
   pools proved by the WPRG pool-spend circuit at E80 (`processor.rs:1346`). The node's `AnonPoolLedger`
   mirrors a binary BLAKE3 `DRGPOOL2` pool and verifies `panzk-passkey` delegation bundles
   (`channel.rs:1308-1372`), which the wire says has no spend circuit (`anon_pool.rs:25-29`). Two trees,
   two proof systems, two security tiers for one product. [R]
3. **Every on-chain ZK consumer is at E80.** `PQVERF02` carries tier byte 1 only (`anon_pool.rs:119-120`)
   and `dsig-solana-wire` has one tier (`pcs.rs:27`). Pool spends, spine object lanes and outbox payouts
   are therefore ≥ 81.29 q, while off-chain consumers of the same Lean circuits (stamps, cap-fold) run
   at S128. The weakest proof on the money path is the on-chain one. [R]
4. **The RefinementContract ZK carrier composes with a different proof system than the one the chain
   runs** (seam list above). [I]
5. **`pouw_receipt.rs` and the dragons-breath README describe on-chain consumers that do not exist**:
   `DPWT`, `PTJ1`/`PTC1` and `ErasureReceipt` verification "natively on Solana SBF" and a `PTJ1` court
   consuming `SlashCert`s. No program instruction references them. [R] grep over
   `dreggference/crates/dreggference-{program,col-dispute}`.
6. **Keygate's custody is a single Ed25519 key in one process** (`solana_vault.rs:15-17`); the spec vat
   holds it under `mpcThreshold 2 [a,b,c]` (atlas p03) and `ShamirIndependence` is its hiding carrier
   (atlas p04). The `qsag` threshold machinery is not used by `keygate` except for `Baggy` verification. [R]
7. **Constants agreed across crates with no dependency edge**: `PQVERF02` layout and stage offsets,
   qsag vault layout, `SPINE_LANES` / sorted-gap discipline versus `dsig-sheetpan`, pool VK digest. Each
   is held by tests or by nothing. [R] for the missing dependency; [I] for the risk.
8. **Profile downgrade by choice**: the node and keygate admit E80 passkey bundles while S128 is the
   library default (`channel.rs:1729-1731`, `passkey.rs:576,675`); `bonsai-infer` and the worker default
   to E80 StreamReinsPIRe (84.2 q). The weak tier is a client option on paths whose counterpart is
   already PQ-128 (Baggy `SHA3_128F`). [R]
9. **Off-chain consumers of `dsig-slab` sit under a moving opening**: onion stamps and cap-fold pin
   `ZkPcsMode::CosetBaseFold` at S128 (`stamps.rs:107`, `cap_fold.rs:76`) while `dsig-slab`'s opening is
   moving to an affine fold. On disk, `CosetBaseFold` still exists (`dsig-slab/src/zk.rs:66`). [R] present; [I] risk.
10. **Lean in this area models the Rust by hand.** `Dreggference/*.lean` (ColDispute, TabEscrow,
    ZkPoolSpend, BondSlash, Manifest, VaultInvariants, AvailabilityAndIcGames) restate the wire state
    machines; none is about the emitted artifact. The only artifact-level Lean on these paths is the
    circuits (`PoolSpendSlabEmit`, `OnionStampSlabEmit`, `CapFoldSlabEmit`, `PrefixSpineSlabEmit`).
    `ZkSpineVault` has no `Dreggference` module; the atlas points to a Veil model. [R]
11. **No consumer of zkTLS, C127 single-server FHE or 3PC on any production path in this area**:
    `panzk-zktls` has no dependent among the nine directories; `single_server_fhe` has no caller outside
    `dark-pouw`; `Node3pcStreamReinsPireExecutor` is built only in tests (`bonsai_engine.rs:9873,10067`). [R]
12. **Unlinkability of a pool spend depends on who writes the stage.** The verifier stage PDA is seeded
    by its writer, and the SDK says the open is "signed by the account that will pay for the open"
    (`pool_tab.rs:8-12`). Without a relayer, the payer's Solana account links to the nullifier. [I]
