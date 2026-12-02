# `dreggference` Security & Threat Model

This document states—without magical thinking or marketing inflation—what the three `dreggference` Solana SBF programs (`dreggference-program`, `dreggference-darkfba`, `dreggference-col-dispute`) and their companion cryptographic substrates (`hfhss`, `dsig-v2`, `qsag`, `keygate`) **actually guarantee**, which attacks they defeat, and which physical, collusion, or metadata boundaries remain outside cryptography.

For the full off-chain inference and matrix-FHE threat model, see [`hfhss/docs/SECURITY_MODEL.md`](https://github.com/emberian/hfhss/blob/main/docs/SECURITY_MODEL.md). For mechanized Lean 4 (`v4.36.0`) proofs (`0 sorry`, standard kernel axioms) and live SBF audit remediations, see [docs/FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md).

---

## 1. System-Wide Adversarial & Trust Matrix

| Component / Role | Adversarial Assumption | Cryptographic / On-Chain Guarantee | Honest Boundary / Failure Mode |
| --- | --- | --- | --- |
| **Untrusted GPU Worker** | **Actively malicious** (arbitrary weights, crafted LWE noise, forged matmuls, shortcut `H_128` blocks) | Rejected **before decryption** (`Settled` / `MAC2` / `M31` `LPN-PoUW`) and objectively slashable on-chain (`DPWT` `~295k CU` inadmissible-block slashing + `PTJ1` `~133k CU` single-column `PTQ1_0` court on real `4×34,816` Bonsai weights) | Sees prompt/output token counts & timing unless client enables fixed-bucket padding (§3) |
| **3 `$DREGG`-Bonded Custodians** | **Honest-majority (`<= 1` corrupt)** for confidentiality & active MPC soundness; **`>= 1` honest of 3** for post-erasure unrecoverability | `3-of-3` X25519 prompt AEAD; `B61Ext5` `304`-bit SPDZ MACs; Sybil-capped `$DREGG` bonds with `50/50` slashing across `bonded + unbonding`; unbond lock `>= challenge + erasure` slots | `2-of-3` collusion before clearing breaks Dark FBA confidentiality; `3-of-3` collusion with pre-erasure RAM snapshots cannot be prevented by any cryptography (§4) |
| **Confidential AI On-Chain Verification (Real Today on Bonsai-27B)** | **0-of-3 trust** on fraud proofs; honest-majority on liveness | Optimistic settlement backed by `$DREGG` custodian bonds + **`PTJ1` single-column `PTQ1_0` slashing** (`~133k CU` against real `4×34,816` Bonsai weight Merkle roots) + **`DPWT` inadmissible-block slashing** (`~295k CU`) + **`1,072 B` 3-custodian attested `ErasureReceipt`** (Solana native `Ed25519SigVerify` precompile + strict point/torsion checks) | Standalone `PTJ1` fraud verdict account awaits unified CPI hook into `dreggference-program` bond slashing (§5); optimistic settlement requires waiting `challenge_window_slots` |
| **On-Chain PQ `Ring71 + OuterLab` Verifier Primitive** | **0-of-3 trust** (public Solana consensus verification; zero BN254, zero trusted setup, `100%` rent reclaimed) | Stateful Agave SBF verifier (`22` txs, `<= 1.0M CU/tx`, `256 KiB` heap, `delta_0 <= 1.0045`, `>= 128`-bit Module-SIS) for compact `dsig-v2` PIOP / custody / receipt proofs whose witness compiles into `OuterLab` | Verified on `r1` (`n0 = 16`) in SBF (`n0 = 900` `r2` exceeds Solana's `256 KiB` heap). **Does NOT prove 64 layers of a 27B transformer in one shot** — full 64-layer folding into `OuterLab` is explicit future work |
| **Sealed-Bid `Dark FBA` (`dreggference-darkfba`)** | **Honest-majority (`<= 1` corrupt)** before clearing; **0-of-3** on post-freeze optimality | Orders stay sealed across 3 `$DREGG`-bonded custodians in `Ext5` (`304`-bit SPDZ MAC) MPC before clearing (eliminating pre-trade front-running & sandwiching); 1 single Solana tx (`~31k CU`) checks Farkas primal-dual optimality across 256 orders (up to 2,000 staged) | At settlement, the anonymized `3 B` order tape (zero trader pubkeys) is published on-chain so SBF verifies `book_root` & Farkas optimality without ZK overhead; permanent hiding of unfilled orders after settlement requires wrapping Farkas in a ZK proof |
| **Network / Chain Observer** | Passive or active eavesdropper reading Solana accounts & P2P traffic | Prompt/response payloads are encrypted (`X25519` + `TurboSHAKE256` AEAD); Dark FBA orders are hidden until batch freeze | Observes wallet pubkeys, escrow amounts, timing, payload lengths, and anonymized post-settlement `FBA1` book ticks |

---

## 2. `IND-CPA^D` (Li–Micciancio) & Verify-Before-Decrypt Immunity

Lattice homomorphic encryption schemes are **not** `IND-CCA` secure out of the box:
1. **Unverified approximate CKKS leaks keys (`IND-CPA^D`)**: Returning `m + e` directly exposes linear relations on the secret key `s` (Li–Micciancio, CRYPTO 2022; Choe–Kang–Stehlé, ePrint 2026/2546), enabling key recovery unless outputs are drowned in super-polynomial / DP flooding noise.
2. **Unverified exact BFV/BGV/Compact-MLWE fails under active CCA reaction oracles**: A malicious GPU worker injecting crafted error `e*` pushes phases onto the rounding boundary `+-Delta / 2` (or `+-Delta / 4` in 3PC rounding); observing accept/abort or shifted integer outputs leaks 1 bit of a half-space inequality on `s` per query.

`hfhss` + `dreggference` eliminates both channels across every inference substrate (detailed in `hfhss/docs/SECURITY_MODEL.md` §2):
- **Verify-Before-Decrypt (`Settled` / `MAC2`)**: Custodians **never** run distributed decryption or touch secret hints `U_p = S_p W` until the worker's output satisfies exact integer quotient-lift checks (`B_c W = Y_c + Q Z_wrap`) via hard range bounds and Fiat-Shamir Freivalds probes (`<= 2^-182` under default `Standard128`; `<= 2^-121.9` under explicit opt-in `Everyday80`). Malicious workers cannot feed crafted noise into decryption.
- **Zero-Noise `M31` `LPN-PoUW`**: Operates in exact `GF(2^31 - 1)` with zero lattice noise, zero rounding boundary, pre-unmask pair-coheld settlement (`>= 1 - 2^-123`), and permanent fail-closed key retirement on first rejection.
- **Deterministic Cauchy–Schwarz / Hölder Input Bounds**: Sub-Gaussian Bernstein bounds apply *only* to i.i.d. zero-mean LWE noise `E W`; structured activations `X` are bounded deterministically (`min(||X_t||_2 ||W_j||_2, ||X_t||_inf ||W_j||_1)`) before encryption so correlated activations cannot wrap `joint_round`.
- **Explicit Security Profiles**: `Standard128` (`>= 149.5b` classical / `>= 134.8b` quantum Core-SVP across 4–6 planes; `249.1b` cl / `225.8b` qu for 30-bit Private LoRA) is the **default** everywhere; `Everyday80` (`>= 88.8b` cl / `>= 80.2b` qu) is strictly opt-in for ephemeral low-latency sessions.

---

## 3. Metadata Leakage Boundary

Encryption and 3PC hide prompt and response **contents**, **not** message lengths or decode step counts:
- Inline Solana payloads (`<= 600 B`) and off-chain prefill/decode tiles leak approximate prompt length `T_prompt`, generated length `T_gen` (stop-token position), and speculative decode cadence.
- Privacy-sensitive deployments MUST pad prompts and outputs to fixed public buckets (e.g., `T_prompt in {64, 256, 1024, 4096}`, `T_out in {64, 256, 512, 1024}`) and pad inline envelopes inside `PromptJob.prompt_data` / `response_data` to a fixed length.

---

## 4. Honest `1,072 B` Attested `ErasureReceipt` Threat Model

**Physical ground truth:** *No cryptographic receipt can physically stop a single dishonest server from copying its RAM to disk, taking a VM snapshot, or exfiltrating its own memory before wiping buffers.* Any protocol claiming cryptographic proof of single-machine deletion is theater.

### What `dreggference` Actually Proves
Episodic fast-weight memory is split across **3 independent `$DREGG`-bonded custodians** via 3-of-3 additive secret sharing with `B61Ext5` SPDZ MACs. On revocation of episode `e*`, custodians delete their shares of `e*`, subtract them from live aggregates, refresh surviving shares with fresh OS-entropy pairwise zero-shares `rho` (immediately zeroizing refresh seeds), run a live-state SPDZ MAC check, and sign a `1,072 B` attested `ErasureReceipt`:

1. **Live-State Unlearning Consistency (Anti-Lazy-Custodian)**:
   - No lazy or stale custodian can leave episode `e*` in live shared weights without breaking the `B61Ext5` SPDZ MAC relation (`sum(pi[*][3]) == 0`), causing honest custodians to abort and refuse to sign.
2. **Information-Theoretic Unrecoverability under `>= 1` Honest Custodian of 3**:
   - Mechanized in `lean/Dreggference/VaultInvariants.lean` (`one_honest_custodian_refresh_bijection`): even if **2 of 3** custodians are completely malicious and secretly snapshotted their entire RAM before erasure, if **at least 1 custodian** honestly deletes its share and refreshes `rho`, the 2 dishonest snapshots are statistically independent of episode `e*` — unrecoverable forever even against an unbounded post-quantum adversary.
   - If **all 3** custodians collude and snapshot RAM prior to erasure, offline reconstruction cannot be stopped cryptographically; defense relies on operational, geographic, and economic separation across the 3 bonded operators.

### Wire Authentication (`688 B` Core vs. `1,072 B` Attested Receipt)
Checking only the `688 B` algebraic core (`sum(pi) == 0` + unkeyed `TurboSHAKE256` transcript tags) is **offline-forgeable** without custodian keys by choosing arbitrary `pi[0], pi[1]` and setting `pi[2][k] = -(pi[0][k] + pi[1][k])` for `k in {0, 1, 3}` (`unsigned_erasure_core_admits_zero_sum_forgery`).

`dreggference-program::handle_submit_erasure_receipt` therefore enforces the full **`1,072 B`** custodian-attested receipt (`688 B` core + `96 B` `prev_commits` + `96 B` `custodian_pks` + `192 B` strict Ed25519 `signatures`):
1. `settled_commits_root(&receipt.prev_commits) == job.settled_root` (anchors receipt to the exact live state commitment on-chain).
2. `receipt.realm == job.erasure_realm` and `receipt.target == job.erasure_target_episode`.
3. Every `commits[i] != prev_commits[i]`, all commits pairwise distinct and non-zero.
4. `receipt.custodian_pks == job.committee` (exact 3 assigned bonded custodians).
5. All 3 signatures pass `ed25519_dalek::VerifyingKey::verify_strict` (rejecting small-order/malleable signatures) over:
   `TurboSHAKE256(0x23; "hfhss/plastic-memory/erasure-attest/v3" || realm || target || prev_commits || commits || H(core_688))`.
6. Upon valid submission, `job.settled_root` advances atomically to `settled_commits_root(&receipt.commits)`, preventing replay.

---

## 5. Formal Verification (`lean/`) & Live SBF Audit Remediations (`AUDIT-1..6`)

All four core security pillars are mechanized in Lean 4 (`v4.36.0`, `0 sorry`, `0 admit`, `0 native_decide`, pinned standard axioms) in `lean/Dreggference/`:

| Module | Mechanized Invariants | Concrete Falsifiers Proved |
| --- | --- | --- |
| `OuterLabState.lean` | Chunked multi-tx `Ring71 + OuterLab` equivalence iff monolithic; post-freeze anti-TOCTOU collision extractor; cross-job replay rejection | `unfrozen_t_reread_admits_toctou_forgery` |
| `ColDispute.lean` | Exact `PTQ1_0` trit bounds `{-1,0,+1}`; zero `i128`/`i64` overflow across `K in {5120, 17408, 34816}`; honest miner never slashed; forged cell deterministically slashed | `unsigned_scale_reinterpretation_frames_honest_miner`, `unbound_merkle_index_frames_honest_miner` |
| `DarkFbaFarkas.lean` | Exact market clearing, individual rationality, strict ITM 100% fill, Weak & Strong LP duality (`Surplus(alt) <= Surplus(fills)`) | `omitting_dual_nonnegativity_allows_mev_underfill` |
| `VaultInvariants.lean` | Exact `u64` conservation across `70/15/15`, `85/15/0`, and `50/50` slash; unbond slash non-evasion; single-slash isolation; Sybil capture lower bounds; `1-of-3` erasure bijection | `unhardened_unbond_allows_slash_evasion`, `unsigned_erasure_core_admits_zero_sum_forgery` |

### Remediated SBF Audit Findings (`AUDIT-1..6`)
1. **`AUDIT-1` (Innocent-Operator Framing & Double-Slash Loop)**: `PromptJob` now records `responder`; `dispute_winning_tile` requires `job.status in {Responded, Challenged}`, `offender_pk == job.responder`, valid tile coordinates, and transitions `job.status = Slashed` to halt repeat slashing.
2. **`AUDIT-2` (Unbond-During-Challenge Slash Evasion)**: `init_config` enforces `unbond_slots >= challenge_window_slots + erasure_window_slots` and `slash_bps > 0`; `post_response` advances `OperatorBond.locked_until_slot`; slashing draws from `bonded_amount + unbonding_amount`.
3. **`AUDIT-3` (Multi-Tx `ProofBuffer` TOCTOU & Unbound Statement)**: `ProofBufferHeader` sets `frozen = 1` on step 0; `VerifyStateHeader` binds `buffer_digest` (re-checked every step); `verify_ring71_step` binds `outer_lab_statement_digest(payload) == job.settled_root`; `close_proof_buffer` closes both PDAs atomically.
4. **`AUDIT-4` (Grindable `slot_entropy` Committee Capture)**: Committee selection mixes rolling `ProtocolConfig.entropy_pool`, `Clock` (`slot`, `epoch`, `unix_timestamp`), `model.ptq1_merkle_root`, `user_pk`, `job_id`, and `user_entropy`.
5. **`AUDIT-5` (Unauthenticated `ErasureReceipt` & Challenge DoS)**: Upgraded to `1,072 B` 3-custodian Ed25519-attested chained `ErasureReceipt`; restricted `challenge_erasure` to `job.user` inside `response_slot + challenge_window_slots`.
6. **`AUDIT-6` (Self-Aliasing Lamport Transfer & Checked Offsets)**: `transfer_pda_lamports_indexed` checks `Address` inequality; `dreggference-col-dispute` and `dreggference-darkfba` use checked arithmetic on all witness offsets.

### Residual & Research-Preview Architectural Boundaries (Tracked Open Work)

We list every open integration boundary explicitly so integrators never mistake a standalone verifier or research-preview boundary for finished mainnet custody:

1. **Cross-Job Statement Binding & Scope of `Ring71 + OuterLab` (`EagerPqVfhe`)**:
   - **Verifier Primitive Scope**: `Ring71 + OuterLab` on Solana SBF (`22` txs, zero BN254, zero trusted setup, `100%` rent reclaimed) is a stateful post-quantum verifier primitive for compact `dsig-v2` PIOP / custody / receipt proofs whose witness compiles into `OuterLab` (currently verified on `r1`, `n0 = 16` in SBF). Full 64-layer 27B transformer folding into `OuterLab` is explicit future work; today real 27B confidential inference relies on optimistic `$DREGG` bonds + `PTJ1` single-column slashing (`~133k CU`) + `DPWT` inadmissible-block slashing (`~295k CU`) + `1,072 B` 3-custodian `ErasureReceipt`.
   - **Cross-Job Anti-Replay**: Today `handle_verify_ring71_step` verifies `outer_lab_statement_digest(payload) == job.settled_root`. Because `settled_root` is supplied by the responder in `post_response` rather than derived on-chain from `(job_id, model_id, prompt_data, response_data)`, a dishonest responder could post a fixed `settled_root` and replay an already-valid `Ring71 + OuterLab` proof across jobs. Full anti-replay binding requires deriving/binding `(job_id, model_id, prompt_hash, response_hash)` directly inside the `OuterLabStatement` checked on-chain.
2. **Standalone Verifier Composition (`dreggference-darkfba` & `dreggference-col-dispute`)**:
   - `dreggference-darkfba` (`18 KiB`) and `dreggference-col-dispute` (`32 KiB`) are deployed as standalone SBF verifier programs that seal durable on-chain verdicts (`FBA1` `fill_root`, `PTJ1` `status = 2, verdict = 3`).
   - Wiring authenticated `PTJ1` fraud verdicts (with locally pinned job/claimant attribution) into `dreggference-program`'s `$DREGG` bond slashing (`slash_operator_bond_indexed`) alongside `dreggference-program`'s existing `DPWT` `InadmissiblePtq1Block` slash, and wiring `FBA1` `fill_root` into an SPL/Token-2022 collateral settlement escrow remain open integration work.
3. **Completed SBF Hardening (`4302aa5` & `0cbb81f`)**:
   - Token-2022 mint extension rejection (`TransferFeeConfig`, `PermanentDelegate`, `TransferHook`) and `src != dst` transfer-aliasing guards are enforced on-chain in `crates/dreggference-program/src/cpi.rs`.
   - `REFUND_SLASHED_JOB` (`opcode 17`) enables deterministic escrow recovery for slashed jobs.
   - Native `Ed25519SigVerify` precompile introspection in `handle_submit_erasure_receipt` enforces the same strict compressed-point and torsion checks as the standalone in-SBF verifier.
   - `select_committee` includes a distinct-key preflight check across the operator registry.
4. **Off-Chain Pool Transport & Inference Backends (`dreggference-node`)**:
   - Supports both single-host local POSIX directory IPC (`DirShareBus`, `--peer-dir`) and multi-host HTTP/TCP peer relay (`PeerHttpServer` + `HttpPeerBus`, `--listen` / `--peer-urls`) for Ed25519-signed custody and worker packets.
   - **Primary worker backend**: `--backend llama-dark-pouw` (`SubprocessBridgeBackend` invoking real `llama-dark-pouw` / `llama-completion` over GGUF weights).
   - **Matrix witness backend**: `--backend ptq1-matrix` (`Ptq1MatrixWorker`) executing real `K = 5120` `PTQ1_0` tiled matmul mod `Q5` and emitting byte-exact `PTJ1`/`PTC1` witnesses.
   - **CI/localnet test harness**: `--backend mock-echo --allow-mock-echo` (`MockEchoWorker`) — explicitly opt-in and never presented as an LLM.
5. **Mainnet Safety**: Research-preview CLI, web explorer, and scripts refuse `mainnet-beta` RPC endpoints and verify `getGenesisHash != 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d`.
