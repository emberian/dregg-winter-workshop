# Formal Verification of `dreggference` (`lean/`)

This document catalogs the Lean 4 (`v4.36.0`) formal verification suite in `lean/` covering the
shipped `#![no_std]` Solana SBF verifiers and protocol state machines in
`crates/dreggference-{wire,program,col-dispute,darkfba}`.

## 1. Verification Architecture & Trust Base

- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external Lean packages; deterministic offline build via `cd lean && lake build`).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0 by bv_decide` (zero `Lean.ofReduceBool` / `Lean.trustCompiler`), `0` custom `axiom`, `0 unsafe`, `0` compiler warnings.
- **Compile-Time Axiom Pinning**: **47** apex theorems and adversarial falsifiers across all four protocol pillars are compile-time pinned with `#guard_msgs in #print axioms` to Lean's standard logical foundation (a subset of `[propext, Classical.choice, Quot.sound]`, or `[]` / `[propext]` for constructive kernel witnesses).
- **Shared Support (`lean/Dreggference/Tactics.lean`)**: Fixed-width little-endian `UInt8` codec injectivity (`leBytes_u32_injective`, `leBytes_u64_injective`), pure-`omega` `UInt32`/`UInt64` modular arithmetic (`uint32_add_one_ne_zero`, `uint32_sub_one_add_one`, `uint64_toNat_le_max`), collision-free binary Merkle fold uniqueness (`merkleFold_same_index_unique_leaf`), BPS division bounds (`mul_div_le_of_le`), and guard-destructuring tactics (`split_opt_guard`).

---

## 2. Proved Security Pillars & Pinned Apex Theorems

### 2.1 Stateful Chunked `Ring71 + OuterLab` Verifier (`lean/Dreggference/OuterLabState.lean`)

Matches the shipped PDA headers (`ProofBufferHeader`, `HEADER_LEN = 59`; `VerifyStateHeader`,
`HEADER_LEN = 86` with trailing 32-byte `buffer_digest` at bytes `54..86`), `compute_proof_buffer_digest`,
`frozen_payload_tag`, `outer_lab_statement_digest`, and the chunked upload (`≤ 960 B/tx`, `128 KiB` cap) +
multi-tx `VERIFY_RING71_STEP` state machine (`crates/dreggference-wire/src/{protocol,outer_lab}.rs`,
`crates/dreggference-program/src/processor.rs`):

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `proofBufferHeader_encoded_length` | `ProofBufferHeader` encodes to exactly `59` bytes. | `[propext]` |
| `verifyStateHeader_encoded_length` | `VerifyStateHeader` encodes to exactly `86` bytes. | `[propext]` |
| `verifyStateHeader_trailing_digest` | Bytes `54..86` of encoded `VerifyStateHeader` are `bufferDigest`. | `[propext]` |
| `verifyStateHeader_injective` | Exact wire encoding of `VerifyStateHeader` is strictly injective over all 6 header fields. | `[propext, Classical.choice, Quot.sound]` |
| `resumed_state_slice_length` | Checkpoint resume validates `(jobId, uploader, verified = 0, bufferDigest)` and yields a slice of exact length `stateLen`. | `[propext, Classical.choice, Quot.sound]` |
| `encodeProofBufPreimage_injective` | `"dreggference/proof-buf/v1" \|\| u64_le(job_id) \|\| [kind] \|\| u64_le(len) \|\| payload` is strictly injective. | `[propext, Classical.choice, Quot.sound]` |
| `encodeFrozenTagPreimage_injective` | `"dreggference/frozen-proof/v1" \|\| settled_root[32] \|\| buffer_digest[32] \|\| payload` is strictly injective. | `[propext, Classical.choice, Quot.sound]` |
| `chunked_verify_iff_monolithic` | Under collision-free `(Hbuf, Htag)`, a multi-tx execution (`INIT_PROOF_BUFFER` -> `APPEND_PROOF_CHUNK`* -> `VERIFY_RING71_STEP`* with atomic first-step freeze & trailer) reaches `.verified` **if and only if** `monolithicVerify` succeeds. | `[propext, Classical.choice, Quot.sound]` |
| `verifyStep_anti_toctou_extract` / `rejects_post_freeze_buffer_mutation` | Constructive `Type`-valued extractor: any post-freeze buffer byte mutation OR `settledRoot` swap either transitions immediately to `.rejected` or outputs a `ConcreteHashCollision Htag`. | `[propext, Classical.choice, Quot.sound]` |
| `unfrozen_t_reread_admits_toctou_forgery` | **Falsifier**: Models Ajtai `t_off` re-read across steps when freeze/`buffer_digest` is omitted (`∀ b, monolithicToyVerify b = false`, yet 2-tx buffer mutation accepts). | `[propext]` |
| `rejects_cross_job_replay` | Distinct `jobId`s yield distinct `bufferDigest`s, distinct `(jobId, settledRoot)` contexts yield distinct `frozenTag`s, and no proof verified for `settledRoot₁` can verify for `settledRoot₂ ≠ settledRoot₁`. | `[propext, Classical.choice, Quot.sound]` |

---

### 2.2 Single-Column `PTQ1_0` Inner-Product Dispute Court (`lean/Dreggference/ColDispute.lean`)

Matches the shipped `dreggference-col-dispute/src/lib.rs` (`PTJ1` `198 B` with trailing 32-byte
`sourceJob` at `166..198`, 40-tile `PTC1` `1,205 B` cache, TurboSHAKE256 `PTQ1_0` tile Merkle tree,
dual SHA-256 row/output Merkle trees, `signed_i40`, `strip_dot`, `group_dot`, `dot` mod `Q5`) plus
universal overflow freedom across all deployed Bonsai 2.5 27B configurations
(`K ∈ {5120, 17408, 34816}`, `Q4 = 3,368,562,317`, `Q5 = 771,400,770,593`, `Q6 = 175,107,974,924,611`):

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `ptj1_encoded_length` | Shipped `PTJ1` job account encodes to exactly `198` bytes (with `sourceJob` at bytes `166..198` via `ptj1_trailing_source_job`). | `[propext]` |
| `signedI40Int_bounds` | Every 5-byte `signed_i40` word decodes strictly inside `[-2^39, 2^39 - 1]` (`natAbs ≤ 2^39`). | `[propext, Classical.choice, Quot.sound]` |
| `ptq1Trit_in_ternary` | Every unpacked `PTQ1_0` trit lies in `{-1, 0, +1}` for all `(b, power : UInt8)`. | `[propext, Quot.sound]` |
| `dotQ5_i64_exact_no_overflow` | Directly bounds shipped 40-group `strip_dot`/`group_dot`/`dot`: `\|total\| ≤ 40 * 2^53 = 5120 * 2^46 < 2^59 < i64::MAX`, lossless `Int64` representation, and residue `< Q5`. | `[propext, Classical.choice, Quot.sound]` |
| `col_inner_prod_zero_i128_u128_overflow` | Across all 7 deployed `(K ∈ {5120, 17408, 34816}, Q ∈ {Q4, Q5, Q6})` configs, `∑ \|bc_k * W_{k,j}\| < 2^69 << i128::MAX ≤ u128::MAX`. | `[propext, Classical.choice, Quot.sound]` |
| `importGroupSeq_unique_slices` | Under collision-free TurboSHAKE256 `TileTreeHasher`, any valid 40-tile `PTC1` cache import uniquely binds every 29-byte column slice to `modelRoot`. | `[propext, Classical.choice, Quot.sound]` |
| `honest_miner_never_slashed` | Under collision-free `TileTreeHasher` and `ShaMatrixHasher`, if committed cell `(t, j)` equals `dotQ5` on the committed row and 40 tiles, no challenger witness ever produces fraud verdict `(2, 3)`. | `[propext, Classical.choice, Quot.sound]` |
| `forged_cell_admits_slash` | If committed cell `(t, j)` disagrees with `dotQ5`, submitting the authentic 40-tile cache + dual SHA-256 openings deterministically produces verdict `(2, 3)`. | `[propext, Quot.sound]` |
| `unsigned_scale_reinterpretation_frames_honest_miner` | **Falsifier**: Decoding `scaleByte = 0xFF` (`-1` in `i8`) as unsigned `255` shifts `(-1) mod Q5 = 771,400,770,592` to `255`, framing an honest miner. | `[propext]` |
| `unbound_merkle_index_frames_honest_miner` | **Falsifier**: Omitting `openedCol = targetCol` allows opening column `1` against an honest claim on column `0` at `K = 5120` to frame an honest miner. | `[propext, Quot.sound]` |

---

### 2.3 Sealed `Dark FBA` Walrasian Clearing, FIFO & Farkas Optimality (`lean/Dreggference/DarkFbaFarkas.lean`)

Matches the shipped `dreggference-darkfba/src/lib.rs` (`FBA1` `77 B` state, `MAX_ORDERS = 2000`,
`64`-tick book, `first_cross`, `best_volume`, `price = dual` for nonempty batches, FIFO marginal fills
for `opcode 1` and `opcode 2`) and bridges it directly to general `N`-order Farkas LP Strong Duality:

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `fbaState_encoded_length` | Shipped `FBA1` batch state encodes to exactly `77` bytes. | `[propext]` |
| `first_cross_walrasian_equilibrium` | For every 64-tick book, `firstCross < 64` always exists, is the minimal crossing `supply(d) ≥ demand(d + 1)`, and attains `bestVolume = min(supply(d), demand(d))`. | `[propext, Classical.choice, Quot.sound]` |
| `opcode2_fifo_satisfies_shipped_loop` | Opcode 2's compact 2-counter FIFO fill reconstructor always satisfies `verify`'s box bounds, individual rationality, strict slackness, and `marginal_closed` FIFO priority. | `[propext, Quot.sound]` |
| `market_clears_exact` | Exact buy/sell base volume conservation (`buyFilled = sellFilled`), zero net base flow, and zero net uniform-price quote transfer. | `[propext, Quot.sound]` |
| `individual_rationality_of_farkas` | No positively filled buyer pays above limit, no positively filled seller receives below limit, and strictly out-of-the-money orders receive `0`. | `[propext, Quot.sound]` |
| `strict_in_the_money_fully_filled` | Every strictly in-the-money buy (`p_i > p*`) and sell (`p_i < p*`) order is `100%` filled. | `[propext, Quot.sound]` |
| `farkas_certified_global_surplus_optimal` | Weak & Strong LP Duality over arbitrary `N`-order books: `totalSurplus(fills) = dualObjective`, and every primal-feasible balanced `altFills` satisfies `totalSurplus(altFills) ≤ totalSurplus(fills)`. | `[propext, Classical.choice, Quot.sound]` |
| `shipped_darkfba_farkas_optimal` | **End-to-End SBF Bridge**: Any clearing accepted by `verifyShippedClearing` (`opcode 1` or `opcode 2`) constructs a canonical `ValidFarkasClearing` at `p* = dual`, proving exact conservation, Walrasian max volume, and global surplus optimality. | `[propext, Classical.choice, Quot.sound]` |
| `omitting_dual_nonnegativity_allows_mev_underfill` | **Falsifier**: Dropping `floorDual ≥ 0` on a 64-tick book lets a matcher starve strictly-ITM Buyer 0 (`tick 50 > dual 40`, `fill = 0`) and degrade surplus from `2,000` to `1,000`, whereas both `ValidFarkasClearing` and `verifyShippedClearing` reject any underfill. | `[propext, Classical.choice, Quot.sound]` |

---

### 2.4 `$DREGG` (`XkeTX`) Bond Vaults, Committee Non-Evasion, Sybil Caps & Attested Erasure (`lean/Dreggference/VaultInvariants.lean`)

Matches the shipped `OperatorBond` (`148 B`, including `active_challenges`, `locked_until_slot`, and
`last_clean_epoch`), `PromptJob` (`1,741 B`, including `liveness_commitments`, `column_case`,
`column_opener`, `column_deadline`), `compute_reputation_weight` (`epochs_clean` capped at `15`, `≤ 4×`),
`POST_LIVENESS` (`848 B` chained-receipt transition), and `1,072 B` attested `ErasureReceipt`
(`crates/dreggference-wire/src/{protocol,erasure}.rs`, `crates/dreggference-program/src/processor.rs`):

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `operatorBond_encoded_length` | Shipped `OperatorBond` encodes to exactly `148` bytes (and `promptJob_wire_len_exact` verifies `PromptJob = 1,741` bytes). | `[propext]` |
| `payout_split_conserves_lamports` & `default_70_15_15_conserves_every_uint64` | Universal `u64` conservation (`70/15/15` and `$DREGG` `85/15/0` `0%` surcharge) with zero `u64`/`u128` overflow, zero dust, and `c0 - c1 < 3`. | `[propext, Classical.choice, Quot.sound]` |
| `slash_split_conserves_bond` | Universal `u64` `50/50` slash conservation (`challenger + treasury = slashed ≤ totalAtRisk ≤ u64::MAX`, odd remainder to treasury). | `[propext, Quot.sound]` |
| `committee_challenge_blocks_all_three_withdrawals` | Pure-`omega` proof that locking a 3-member committee (`CHALLENGE_ERASURE` or `OPEN_COLUMN_CASE`) increments `activeChallenges` and extends `lockedUntilSlot ≥ deadline`, blocking `WITHDRAW_UNBOND` for **all 3** committee bonds at every slot. | `[propext, Classical.choice, Quot.sound]` |
| `open_column_case_pauses_settle_and_locks_committee` | Opening a column dispute sets `columnCase ≠ 0`, blocking `SETTLE_JOB` at every slot while locking all 3 committee bonds against withdrawal. | `[propext, Classical.choice, Quot.sound]` |
| `cannot_escape_slash_by_unbonding` & `unhardened_unbond_allows_slash_evasion` | While `slot ≤ challengeDeadline` or `activeChallenges > 0`, no sequence of `requestUnbond`/`withdrawUnbond` reduces `staked + unbonding`, and slashing extracts `100%` of liability; falsifier proves slashing `staked` alone allows `100%` evasion. | `[propext, Quot.sound]` / `[]` |
| `single_slash_isolation` | Slashing `offender` never mutates any `other ≠ offender` vault, and re-slashing `(jobId, fault)` returns `.error .alreadySlashed`. | `[propext, Classical.choice, Quot.sound]` |
| `reputation_weight_capped_4x` & `advanceOperatorEpoch_bounded_by_clock_and_cap` | Capping `epochs_clean` at `15` forces `1 ≤ isqrt(clean + 1) ≤ 4` and `weight ≤ 4 * max_bond_cap` for all `u64` inputs; `ADVANCE_OPERATOR_EPOCH` strictly advances `last_clean_epoch ≤ Clock.epoch` and caps `epochs_clean ≤ 15`. | `[propext, Classical.choice, Quot.sound]` |
| `sybil_cap_committee_capture_bounds` | Capturing all 3 distinct committee seats plus `sTarget` capped stake and `wTarget` reputation weight strictly requires `≥ max 3 ⌈sTarget / sMax⌉` and `≥ max 3 ⌈wTarget / (4 * sMax)⌉` distinct bonded identities. | `[propext, Classical.choice, Quot.sound]` |
| `postLiveness_preserves_bond_and_advances_state` | Hardened `848 B` `POST_LIVENESS` preserves `bondedAmount`, decrements `activeChallenges` by `1` (pure `omega`), records a strictly fresh post-erasure head `commits[i] ≠ prevCommits[i]`, excludes `member` from `timeoutSlashSet`, and resolves erasure to `Responded` on the 3rd valid submission. | `[propext, Classical.choice, Quot.sound]` |
| `unanswered_member_remains_in_timeout_slash_set` | Every committee member whose liveness slot stays `zeroDigest32` remains in `timeoutSlashSet`. | `[propext, Classical.choice, Quot.sound]` |
| `unsigned_erasure_core_admits_zero_sum_forgery` | **Falsifier**: Standalone linear `∑ pi = 0 mod p61` checks are offline-forgeable via `pi_2 = -(pi_0 + pi_1) mod p61`. | `[propext, Quot.sound]` |
| `attested_chained_erasure_unforgeable` | 3-of-3 Ed25519 signatures + `prev_commits` state-transition chaining reject stale replay and any 2-custodian collusion when ≥ 1 custodian is honest. | `[propext]` |
| `one_honest_custodian_refresh_bijection` | Under 3-of-3 additive sharing mod `P`, ≥ 1 honest custodian deletion + zero-sum refresh induces an exact 1-to-1 bijection across all `P` candidate episodes for any fixed 2-custodian pre/post RAM snapshot. | `[propext, Quot.sound]` |

---

## 3. Scope & Correspondence with Live SBF Tests

- **Cryptographic primitives**: Lean models `TurboSHAKE256`, `SHA-256`, and strict `Ed25519` as explicit collision-free / EUF-CMA parameters at the hash and signature boundaries.
- **SBF & Rust integration parity**: Byte-level serialization, PDA derivation, Token-2022 transfers, Ed25519 precompile introspection, 40-tile Bonsai `PTQ1_0` column disputes, and `FBA1` settlement are exercised end-to-end against compiled `.so` binaries in `crates/dreggference-sdk/tests/svm_e2e.rs`, `crates/dreggference-col-dispute/tests/test_sbf.py`, and `crates/dreggference-darkfba/tests/test_sbf.py`.
- **Out of scope**: Machine-code refinement of compiled Solana SBF bytecode and neural-network inference quality.

## 4. Reproducing the Build

```bash
cd lean
lake clean
lake build
```
