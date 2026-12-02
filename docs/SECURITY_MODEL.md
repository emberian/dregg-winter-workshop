# `dreggference` Security & Threat Model

This document states—without magical thinking or marketing inflation—what the `dreggference` Solana SBF programs (`dreggference-program`, `dreggference-darkfba`, `dreggference-col-dispute`, `dreggference-agent-vault`) and their cryptographic substrates (`hfhss`, `dsig-v2`, `keygate`, `qsag`) **actually guarantee**, which attacks they defeat, and which physical, collusion, or metadata boundaries remain outside cryptography.

For the full off-chain inference and matrix-FHE threat model, see [`hfhss/docs/SECURITY_MODEL.md`](https://github.com/emberian/hfhss/blob/main/docs/SECURITY_MODEL.md). For mechanized Lean 4 (`v4.36.0`) proofs (`0 sorry`, standard kernel axioms) and live SBF audit remediations, see [docs/FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md).

---

## 1. System-Wide Adversarial & Trust Matrix

| Component / Role | Adversarial Assumption | Cryptographic / On-Chain Guarantee | Honest Boundary / Failure Mode |
| --- | --- | --- | --- |
| **Untrusted GPU Worker** | **Actively malicious** (arbitrary weights, crafted LWE noise, forged matmuls, shortcut `H_128` blocks) | Rejected **before decryption** (`Settled` / `MAC2` / `M31` `LPN-PoUW`) and objectively slashed on-chain (`dispute_winning_tile`, `dreggference-col-dispute`) | Sees prompt/output token counts & timing unless client enables fixed-bucket padding (§3) |
| **3 `$DREGG`-Bonded Custodians** | **Honest-majority (`<= 1` corrupt)** for confidentiality & active MPC soundness; **`>= 1` honest of 3** for post-erasure unrecoverability | `3-of-3` X25519 prompt AEAD; `B61Ext5` `304`-bit SPDZ MACs; Sybil-capped `$DREGG` bonds with `50/50` slashing across `bonded + unbonding`; unbond lock `>= challenge + erasure` slots | `2-of-3` collusion before clearing breaks Dark FBA confidentiality; `3-of-3` collusion with pre-erasure RAM snapshots cannot be prevented by any cryptography (§4) |
| **On-Chain SBF Verifiers** | **0-of-3 trust** (public Solana consensus verification; zero TEEs, zero trusted setup) | Stateful `Ring71 + OuterLab` (`delta_0 <= 1.0045`, `>= 128`-bit Module-SIS), Farkas Dark FBA optimality, single-column `PTQ1_0` `mod Q5`, `1,072 B` 3-custodian `ErasureReceipt`, `A x' <= b` agent risk polytope | Temporary rent & CU budgets bounded by Solana SBF (`1.4M CU/tx`, `256 KiB` heap, `1,232 B` tx MTU); `n0 = 900` `Ring71` exceeds `256 KiB` heap so on-chain SBF verifies `n0 = 16` (`r1`) |
| **Sandboxed AI Trading Agent** | **100% compromised** via prompt injection or arbitrary tool-output hijack | Non-possession of Ed25519 keys; closed `DcborTreeAut` dCBOR action grammar (zero memos/arbitrary CPIs); owner-only `UpdatePolicy`; policy-guard PDA enforcing pinned pools, exact `u128` ceil slippage, ratcheted HWM cumulative drawdown, `i128` convex polytope + Farkas dual witness | **Policy-guard PDA only** until live on-chain SPL/DEX swap CPIs and Pyth/Switchboard oracle account verification are wired (currently verifies broker-supplied `oracle_prices` / `executed_amount_out` over `tracked_balances`, with zero token transfers) |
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

1. **Cross-Job Statement Binding in `EagerPqVfhe`**: Today `handle_verify_ring71_step` verifies `outer_lab_statement_digest(payload) == job.settled_root`. Because `settled_root` is currently supplied by the responder in `post_response` rather than derived on-chain from `(job_id, model_id, prompt_data, response_data)`, a dishonest responder could post a fixed `settled_root` and replay an already-valid `Ring71 + OuterLab` proof across jobs. Full anti-replay binding requires deriving/binding `(job_id, model_id, prompt_hash, response_hash)` directly inside the `OuterLabStatement` checked on-chain.
2. **Standalone Verifier Composition (`dreggference-darkfba` & `dreggference-col-dispute`)**:
   - `dreggference-darkfba` (`18 KiB`) and `dreggference-col-dispute` (`32 KiB`) are deployed as standalone SBF verifier programs that seal durable on-chain verdicts (`FBA1` `fill_root`, `PTJ1` `status = 2, verdict = 3`).
   - Wiring `PTJ1` fraud verdicts into `dreggference-program`'s `$DREGG` bond slashing (`slash_operator_bond_indexed`) — so per-job wrong-inference disputes slash automatically alongside `dreggference-program`'s existing static `InadmissiblePtq1Block` slash — and wiring `FBA1` `fill_root` into an SPL/Token-2022 collateral settlement escrow remain open integration work.
3. **`dreggference-agent-vault` (Policy-Guard PDA Scope)**:
   - `dreggference-agent-vault` (`62 KiB` SBF) is currently a **policy-guard PDA** enforcing deterministic state transitions (`tracked_balances`, canonical PDA identity, monotonic high-water mark, pinned pools, `u128` ceil slippage floor, cumulative drawdown, `i128` convex polytope `A x' <= b` + Farkas dual witness) against caller-supplied `oracle_prices` and `executed_amount_out`. It performs **zero** SPL Token / DEX swap CPIs and does **not** yet read on-chain Pyth/Switchboard oracle accounts.
   - Until live SPL vault accounts, DEX CPIs, on-chain oracle account verification, and unified `keygate-broker` Solana tx signing are wired, treat `dreggference-agent-vault` strictly as an on-chain policy-guard PDA rather than a token-custody vault.
4. **Token-2022 Mint Extension & Transfer-Aliasing Hardening (`cpi.rs`)**:
   - **Hard requirement (NOT a "deployment suggestion"):** Accepting Token-2022 mints with `TransferFeeConfig`, `PermanentDelegate`, or `TransferHook` extensions breaks exact `u64` conservation (`sum(payouts) == escrow`) and allows external hook re-entrancy or unauthorized vault drainage; omitting `src != dst` aliasing checks in shared transfer helpers allows no-op self-transfers. These checks MUST be enforced in on-chain SBF code (`cpi.rs`) before any non-preview deployment.
5. **Off-Chain Pool Transport & Inference Backend (`dreggference-node`)**:
   - Supports both single-host local POSIX directory IPC (`DirShareBus`, `--peer-dir`) and multi-host HTTP/TCP peer relay (`PeerHttpServer` + `HttpPeerBus`, `--listen` / `--peer-urls`) for Ed25519-signed custody and worker packets.
   - Built-in `--backend ptq1` is a deterministic lightweight reference engine for localnet/devnet testing (not a real LLM); real 27B encrypted GPU inference bridges via `--backend subprocess` to `llama-dark-pouw` / `hfhss`.
6. **Mainnet Safety**: Research-preview CLI, web explorer, and scripts refuse `mainnet-beta` RPC endpoints and verify `getGenesisHash != 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d`.
