# Formal Verification of `dreggference` (`lean/`)

This document catalogs the Lean 4 (`v4.36.0`) formal verification suite in `lean/` covering the
shipped `#![no_std]` Solana SBF verifiers and protocol state machines in
`crates/dreggference-{wire,program,col-dispute,darkfba,batch-sumcheck}`.

## 1. Verification Architecture & Trust Base

- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external Lean packages; deterministic offline build via `cd lean && lake build`).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0 by bv_decide` (zero `Lean.ofReduceBool` / `Lean.trustCompiler`), `0` custom `axiom`, `0 unsafe`, `0` compiler warnings, `0` unused dead definitions.
- **Compile-Time Axiom Pinning**: **79** apex theorems and adversarial falsifiers across all five protocol pillars are compile-time pinned with `#guard_msgs in #print axioms` to Lean's standard logical foundation (a subset of `[propext, Classical.choice, Quot.sound]`, or `[]` / `[propext]` for constructive kernel witnesses).
- **Shared Support (`lean/Dreggference/Tactics.lean`)**: Fixed-width little-endian `UInt8` codec injectivity (`leBytes_u32_injective`, `leBytes_u64_injective`), pure-`omega` `UInt32`/`UInt64` modular arithmetic (`uint32_add_one_ne_zero`, `uint32_sub_one_add_one`, `uint64_toNat_le_max`), collision-free binary Merkle fold uniqueness (`merkleFold_same_index_unique_leaf`), BPS division bounds (`mul_div_le_of_le`), and guard-destructuring tactics (`split_opt_guard`).

---

## 2. Proved Security Pillars & Pinned Apex Theorems

### 2.1 Stateful Chunked `Ring71 + OuterLab` Verifier (`lean/Dreggference/OuterLabState.lean`)

Matches the shipped PDA headers (`ProofBufferHeader`, `HEADER_LEN = 59`; `VerifyStateHeader`,
`HEADER_LEN = 86` with trailing 32-byte `buffer_digest` at bytes `54..86`), `OuterLabVerifyState`
(`OLVS`) checkpoint serialization (`outer_lab.rs:1491-1629`), standalone
`Transcript::outer_lab(protocol, crs_seed, lane_seed, rhs)` Fiat-Shamir initialization
(`keccak.rs:344-350`, `outer_lab.rs:857`, `zero_copy_olab.rs:1352`),
`compute_proof_buffer_digest`, `frozen_payload_tag`, `outer_lab_statement_digest`, and the
chunked upload (`≤ 960 B/tx`, `128 KiB` cap) + multi-tx `VERIFY_RING71_STEP` state machine:

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `ring71WireBytes_exact` | Certifies `p61 = 2^61 - 2^54 + 1 < 2^61`, `deg71 = 70`, bitpacked `534 B` wire size (`2` pad bits), unpacked `560 B` lane element, `Transcript::SERIALIZED_LEN = 338 B`, `jlRows = 256`, `jlCopies = 3`. | `[]` |
| `proofBufferHeader_encoded_length` | `ProofBufferHeader` encodes to exactly `59` bytes. | `[propext]` |
| `verifyStateHeader_encoded_length` | `VerifyStateHeader` encodes to exactly `86` bytes. | `[propext]` |
| `verifyStateHeader_trailing_digest` | Bytes `54..86` of encoded `VerifyStateHeader` are `bufferDigest`. | `[propext]` |
| `verifyStateHeader_injective` | Exact wire encoding of `VerifyStateHeader` is strictly injective over all 6 header fields. | `[propext, Classical.choice, Quot.sound]` |
| `resumed_state_slice_length` | Checkpoint resume validates `(jobId, uploader, verified = 0, bufferDigest)` and yields a slice of exact length `stateLen`. | `[propext, Classical.choice, Quot.sound]` |
| `verifyPhaseTag_roundtrip` | All 10 `VerifyPhaseTag` wire tags (`0..9`) round-trip losslessly and any tag `≥ 10` is rejected. | `[propext, Quot.sound]` |
| `outerLabCheckpoint_encode_decode_roundtrip` | `OuterLabVerifyState` (`OLVS`) checkpoint codec has exact length `881 + lane.length * 560 + 1 + payload.length`, lossless encode/decode round-trip, strict injectivity, and rejects invalid magic bytes. | `[propext, Classical.choice, Quot.sound]` |
| `outerLab_phase_trace_must_check_jl_and_final` | Every legal 10-phase execution trace from `InitLane` to `Verified` MUST visit `InitAndJl`, `JlBeta`, `JlCombine`, `FinalInit`, `FinalUnpack`, and `FinalCols`. | `[propext, Quot.sound]` |
| `standalone_transcript_binds_crs_lane_rhs` | Length-prefixed absorption of `("dsig-v2/transcript", protocol)`, `("olab/crs", crs_seed)`, `("olab/lane", lane_seed)`, and `("olab/rhs", rhs[534])` is strictly injective over all four inputs. | `[propext, Classical.choice, Quot.sound]` |
| `unabsorbed_standalone_rhs_admits_weak_fs_forgery` | **Falsifier**: Omitting `crs_seed`, `lane_seed`, and `rhs` from `Transcript::new` produces identical initial transcripts across distinct statements, whereas `Transcript::outer_lab` strictly separates them. | `[propext, Classical.choice, Quot.sound]` |
| `encodeProofBufPreimage_injective` | `"dreggference/proof-buf/v1" \|\| u64_le(job_id) \|\| [kind] \|\| u64_le(len) \|\| payload` is strictly injective. | `[propext, Classical.choice, Quot.sound]` |
| `encodeFrozenTagPreimage_injective` | `"dreggference/frozen-proof/v1" \|\| settled_root[32] \|\| buffer_digest[32] \|\| payload` is strictly injective. | `[propext, Classical.choice, Quot.sound]` |
| `chunked_verify_iff_monolithic` | Under collision-free `(Hbuf, Htag)`, a multi-tx execution (`INIT_PROOF_BUFFER` -> `APPEND_PROOF_CHUNK`* -> `VERIFY_RING71_STEP`* with atomic first-step freeze & trailer) reaches `.verified` **if and only if** `monolithicVerify` succeeds. | `[propext, Classical.choice, Quot.sound]` |
| `verifyStep_anti_toctou_extract` / `rejects_post_freeze_buffer_mutation` | Constructive `Type`-valued extractor: any post-freeze buffer byte mutation OR `settledRoot` swap either transitions immediately to `.rejected` or outputs a `ConcreteHashCollision Htag`. | `[propext, Classical.choice, Quot.sound]` |
| `unfrozen_t_reread_admits_toctou_forgery` | **Falsifier**: Models Ajtai `t_off` re-read across steps when freeze/`buffer_digest` is omitted (`∀ b, monolithicToyVerify b = false`, yet 2-tx buffer mutation accepts). | `[propext]` |
| `rejects_cross_job_replay` | Distinct `jobId`s yield distinct `bufferDigest`s, distinct `(jobId, settledRoot)` contexts yield distinct `frozenTag`s, and no proof verified for `settledRoot₁` can verify for `settledRoot₂ ≠ settledRoot₁`. | `[propext, Classical.choice, Quot.sound]` |

---

### 2.2 Single-Column `PTQ1_0` Inner-Product Dispute Court (`i64`, `K = 5120, Q5`) & `dark-pouw/kron-projection/v1` Admissibility (`lean/Dreggference/ColDispute.lean`)

Matches the shipped `i64` `dreggference-col-dispute/src/lib.rs` (`PTJ1` `198 B` with trailing
32-byte `sourceJob` at `166..198`, `PromptJob` `1,742 B` case offset `[1669..1701]`, 40-tile
`PTC1` `1,205 B` cache, TurboSHAKE256 `PTQ1_0` tile tree, dual SHA-256 row/output trees,
`signed_i40`, `strip_dot`, `group_dot`, `dot` mod `Q5`) AND the full-block
`dark-pouw/kron-projection/v1` admissibility check in `crates/dreggference-wire/src/pouw.rs:555-665`.
Non-shipped future `i128` configs (`K ∈ {17408, 34816}`, `Q6`) are explicitly isolated in
`namespace FutureI128Extension`:

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `shipped_sbf_court_constants_exact` | Certifies shipped `i64` court constants (`Q5 = 771,400,770,593`, `K = 5120`, `tileBytes = 3,712`, `cacheBytes = 1,205`, `PromptJob = 1,742 B` with case at `1669`). | `[]` |
| `ptj1_encoded_length` | Shipped `PTJ1` job account encodes to exactly `198` bytes (with `sourceJob` at `166..198` via `ptj1_trailing_source_job`). | `[propext]` |
| `signedI40Int_bounds` | Every 5-byte `signed_i40` word decodes strictly inside `[-2^39, 2^39 - 1]` (`natAbs ≤ 2^39`). | `[propext, Classical.choice, Quot.sound]` |
| `ptq1Trit_in_ternary` | Every unpacked `PTQ1_0` trit lies in `{-1, 0, +1}` for all `(b, power : UInt8)`. | `[propext, Quot.sound]` |
| `dotQ5_i64_exact_no_overflow` | Directly bounds shipped 40-group `strip_dot`/`group_dot`/`dot`: `\|total\| ≤ 40 * 2^53 = 5120 * 2^46 < 2^59 < i64::MAX`, lossless `Int64` representation, and residue `< Q5`. | `[propext, Classical.choice, Quot.sound]` |
| `importGroupSeq_unique_slices` | Under collision-free TurboSHAKE256 `TileTreeHasher`, any valid 40-tile `PTC1` cache import uniquely binds every 29-byte column slice to `modelRoot`. | `[propext, Classical.choice, Quot.sound]` |
| `honest_miner_never_slashed` | Under collision-free `TileTreeHasher` and `ShaMatrixHasher`, if committed cell `(t, j)` equals `dotQ5` on the committed row and 40 tiles, no challenger witness ever produces fraud verdict `(2, 3)`. | `[propext, Classical.choice, Quot.sound]` |
| `forged_cell_admits_slash` | If committed cell `(t, j)` disagrees with `dotQ5`, submitting the authentic 40-tile cache + dual SHA-256 openings deterministically produces verdict `(2, 3)`. | `[propext, Quot.sound]` |
| `kronProjPreimage_injective` | `"dark-pouw/kron-projection/v1" \|\| u32_le(r) \|\| u32_le(p) \|\| block` is strictly injective over `(r, p, block)`. | `[propext, Classical.choice, Quot.sound]` |
| `echelon_pivots_le_factor_rank` | Exact finite-field counting proof (`p^r ≤ p^k`) over any prime `p`: factorization rank `HasRankLe p k M` strictly upper-bounds any `r` linearly independent (echelon pivot) rows (`r ≤ k`). | `[propext, Classical.choice, Quot.sound]` |
| `kron_projection_rejects_pure_kronecker` | Any pure Kronecker block `A_4 ⊗ B_sub` (including `H_128`) yields full and disjoint-half projected rank `≤ 1 < 12` for every Fiat-Shamir challenge matrix `G`. | `[propext, Classical.choice, Quot.sound]` |
| `kron_projection_rejects_kron_2x64` | Any `A_2 ⊗ B_64` block yields projected rank `≤ 4 < 12` for every challenge matrix `G`. | `[propext, Classical.choice, Quot.sound]` |
| `kron_projection_rejects_rank1_plus_sparse_edits` | Any rank-1 Kronecker block plus `s` sparse unfolding-column edits yields a disjoint half of rank `≤ 1 + s / 2` (`≤ 7 < 12` for `s ≤ 13`; `≤ 11 < 12` for all `s ≤ 21`). | `[propext, Classical.choice, Quot.sound]` |
| `corner_4x4_bypass_closed_by_kron_projection` | **Falsifier**: Concrete `128 × 128` block with `12` corner edits attains `12` linearly independent rows in the legacy `4×4`-corner unfolding (bypass!), while `dark-pouw/kron-projection/v1` forces a disjoint half of rank `≤ 7 < 12` (rejected!) and binds all `16,128` non-corner entries. | `[propext, Classical.choice, Quot.sound]` |
| `FutureI128Extension.k34816_q6_exceeds_i64_requires_i128` | Separated future-scope theorem proving `(K = 17408/34816, Q6)` exceeds `i64::MAX` (justifying isolation from the shipped `i64` binary) while fitting below `2^69 << i128::MAX`. | `[]` |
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

### 2.4 `$DREGG` (`XkeTX`) Bond Vaults, `slashed_mask` Isolation, Advancing-Slot Non-Evasion, Re-Bond Reset & Chained Erasure (`lean/Dreggference/VaultInvariants.lean`)

Matches the shipped `OperatorBond` (`180 B`, with persisted `last_custody_commit: [u8; 32]` at
bytes `148..180`), `PromptJob` (`1,742 B`, with `slashed_mask: u8` at byte `1741`),
`compute_reputation_weight` (`epochs_clean` capped at `15`, `≤ 4×`), re-bond `0 -> 1`
`last_clean_epoch` reset, `POST_LIVENESS` (`752 B` reading 3 persisted bond heads), and
`(program_id, job_id)`-bound `dreggference/erasure-attest/v4` `1,072 B` `ErasureReceipt`
(`crates/dreggference-wire/src/{protocol,erasure}.rs`, `crates/dreggference-program/src/processor.rs`):

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `operatorBond_encoded_length` / `operatorBond_trailing_custody_commit` | Shipped `OperatorBond` encodes to exactly `180` bytes with persisted `lastCustodyCommit` at bytes `148..180`. | `[propext]` |
| `promptJob_wire_len_exact` | Shipped `PromptJob` serializes to exactly `1,742` bytes with `slashed_mask: u8` at offset `1741`. | `[]` |
| `payout_split_conserves_lamports` & `default_70_15_15_conserves_every_uint64` | Universal `u64` conservation (`70/15/15` and `$DREGG` `85/15/0` `0%` surcharge) with zero `u64`/`u128` overflow, zero dust, and `c0 - c1 < 3`. | `[propext, Classical.choice, Quot.sound]` |
| `slash_split_conserves_bond` | Universal `u64` `50/50` slash conservation (`challenger + treasury = slashed ≤ totalAtRisk ≤ u64::MAX`, odd remainder to treasury). | `[propext, Quot.sound]` |
| `committee_challenge_blocks_all_three_withdrawals` | Locking a 3-member committee (`CHALLENGE_ERASURE` or `OPEN_COLUMN_CASE`) increments `activeChallenges` and extends `lockedUntilSlot ≥ deadline`, blocking `WITHDRAW_UNBOND` for all 3 bonds at every slot. | `[propext, Classical.choice, Quot.sound]` |
| `open_column_case_pauses_settle_and_locks_committee` | Opening a column dispute sets `columnCase ≠ 0`, blocking `SETTLE_JOB` at every slot while locking all 3 committee bonds against withdrawal. | `[propext, Classical.choice, Quot.sound]` |
| `cannot_escape_slash_by_unbonding` & `unhardened_unbond_allows_slash_evasion` | Across traces with monotonically advancing slots (`advanceSlot delta`, no frozen-slot assumption!), whenever `0 < activeChallenges` (unbounded future slots!) or `slot0 + elapsed ≤ challengeDeadline`, no sequence of `requestUnbond`/`withdrawUnbond` reduces `staked + unbonding`, and slashing extracts `100%` of liability; falsifier shows staked-only slashing permits `100%` evasion. | `[propext, Quot.sound]` / `[]` |
| `slashed_mask_prevents_double_slash_across_all_paths` | Across ANY arbitrary interleaved sequence of `OPEN_COLUMN_CASE`, `DISPUTE_WINNING_TILE`, `SLASH_ERASURE_TIMEOUT`, and `SLASH_FROM_COL_DISPUTE`, `PromptJob.slashed_mask` guarantees every committee member `i : Fin 3` has `slashedCount` incremented at most once (`≤ init + 1`), unslashed balances remain untouched, and single-member tile slash isolates `j ≠ k`. | `[propext, Classical.choice, Quot.sound]` |
| `unmasked_cross_instruction_double_slash` | **Falsifier**: Without `slashed_mask`, `DISPUTE_WINNING_TILE` followed by `SLASH_FROM_COL_DISPUTE` slashes `committee[0]` twice (`slashedCount = 2`, draining `75%` instead of `50%`). | `[propext, Quot.sound]` |
| `reputation_weight_capped_4x` & `advanceOperatorEpoch_bounded_by_clock_and_cap` | Capping `epochs_clean` at `15` forces `1 ≤ isqrt(clean + 1) ≤ 4` and `weight ≤ 4 * max_bond_cap`; `ADVANCE_OPERATOR_EPOCH` strictly advances `last_clean_epoch ≤ Clock.epoch` and caps `epochs_clean ≤ 15`. | `[propext, Classical.choice, Quot.sound]` |
| `rebond_resets_last_clean_epoch_no_free_reputation` | Re-bonding `0 -> 1` at `eRebond` resets `last_clean_epoch := eRebond`, preserves `last_custody_commit`, blocks claiming any unbonded downtime at `eRebond`, and bounds future epoch claims to `eNow - eRebond`. | `[propext, Classical.choice, Quot.sound]` |
| `unreset_rebond_grants_free_4x_reputation` | **Falsifier**: Omitting the `0 -> 1` reset lets an inactive operator wait 15 unbonded epochs, re-bond, and immediately jump from `1×` to `4×` weight with zero active epochs. | `[propext, Classical.choice, Quot.sound]` |
| `sybil_cap_committee_capture_bounds` | Capturing all 3 distinct committee seats plus `sTarget` capped stake and `wTarget` reputation weight requires `≥ max 3 ⌈sTarget / sMax⌉` and `≥ max 3 ⌈wTarget / (4 * sMax)⌉` distinct bonded identities. | `[propext, Classical.choice, Quot.sound]` |
| `encodeErasureAttestPreimage_injective` | `"dreggference/erasure-attest/v4" \|\| program_id[32] \|\| u64_le(job_id) \|\| u64_le(realm) \|\| u64_le(target) \|\| prev_commits[96] \|\| commits[96] \|\| core_digest[32]` is strictly injective. | `[propext, Classical.choice, Quot.sound]` |
| `postLiveness_preserves_bond_and_advances_state` | Hardened `752 B` `POST_LIVENESS` reads persisted `last_custody_commit` heads from all 3 committee bonds, preserves `bondedAmount`, decrements `activeChallenges` by `1`, records a strictly fresh post-erasure head, excludes `member` from `timeoutSlashSet`, and atomically advances all 3 `OperatorBond.last_custody_commit` heads on the 3rd valid submission. | `[propext, Classical.choice, Quot.sound]` |
| `unanswered_member_remains_in_timeout_slash_set` | Every committee member whose liveness slot stays `zeroDigest32` remains in `timeoutSlashSet`. | `[propext, Classical.choice, Quot.sound]` |
| `erasure_state_chain_blocks_cross_job_and_stale_replay` | Under collision-free `H`: once an erasure receipt advances all 3 persisted `OperatorBond.last_custody_commit` heads, replaying it on any subsequent job fails (`= none`); distinct `(program_id, job_id)` yield distinct attestation digests; any non-signing honest custodian blocks acceptance; and re-bonding preserves `last_custody_commit`. | `[propext, Classical.choice, Quot.sound]` |
| `unanchored_self_referential_erasure_allows_indefinite_replay` | **Falsifier**: Self-referential `verify_chained(&r.prev_commits)` without persisted `last_custody_commit` or `(program_id, job_id)` binding accepts Job #0's receipt on every future `job_id` forever, whereas the hardened on-chain transition rejects it. | `[propext, Classical.choice, Quot.sound]` |
| `one_honest_custodian_refresh_bijection` | Under 3-of-3 additive sharing mod `P`, ≥ 1 honest custodian deletion + zero-sum refresh induces an exact 1-to-1 bijection across all `P` candidate episodes for any fixed 2-custodian pre/post RAM snapshot. | `[propext, Quot.sound]` |

---

### 2.5 Batched `PTQ1_0` Sumcheck: Exact Mod-`Q5` Lift Soundness & Account Security (`lean/Dreggference/BatchSumcheckSound.lean`)

Matches `crates/dreggference-batch-sumcheck/src/{sumcheck,processor}.rs` (`BPSC_STATE_LEN = 3,064`,
`BatchSumcheckStatement::WIRE_LEN = 144`, `SC_OFF_VERIFIED = 4`, `SC_OFF_IO_VERIFIED = 5`,
`SC_OFF_RANGE_VERSION = 10`, pinned `q_mod = Q5`, `v_k ≤ 14`, `Z_MAX = (HALF_P - 1) / Q5 - 1 = 1,482,904`):

| Theorem | Guarantee | Pinned Axioms |
|---|---|---|
| `batch_sumcheck_constants_exact` | Certifies `p61`, `HALF_P`, `Q5`, `H5`, `Z_MAX = 1,482,904`, exact inverse `Q5 * 873,031,392,836,913,235 ≡ 1 (mod p61)`, `Q5 * Z_MAX + Q5 < HALF_P`, exact tightness of `v_k = 14` (`2^14 * 128 * H5 < HALF_P < 2^15 * 128 * H5`), and `BPSC` header offsets. | `[]` |
| `batchSumcheckStatement_encoded_length` | `BatchSumcheckStatement` encodes to exactly `144` bytes. | `[propext]` |
| `batchSumcheckStatement_injective` | Exact 144-byte `BatchSumcheckStatement` wire prefix absorbed into the Fiat-Shamir transcript is strictly injective over all 10 fields. | `[propext, Classical.choice, Quot.sound]` |
| `centeredFp61_range_exact` | Bijective correspondence between signed integer bounds `[-bound, bound]` (`bound ≤ HALF_P`) and `verify_staged_io_matrices`'s unsigned `u64` wire-word check `x ≤ bound ∨ (x < p61 ∧ p61 - bound ≤ x)`. | `[propext, Classical.choice, Quot.sound]` |
| `unbounded_zwrap_admits_prob1_forgery` | **Falsifier**: Without range bounds on `Z_wrap`, because `Q5` is invertible mod `p61`, EVERY arbitrary forged output `Y_c* < p61` passes `Y_c* + Q5 * Z_wrap* ≡ B_c · W (mod p61)` with probability `1` via `Z_wrap* = (B_c · W - Y_c*) * Q5⁻¹ mod p61` (plus concrete witness showing `Z_wrap*` violates `\|Z_wrap\| ≤ Z_MAX`). | `[propext, Quot.sound]` |
| `unpinned_qmod_allows_trivial_forgery` | **Falsifier**: Leaving `stmt.q_mod` unpinned (`0` or `p61`) decouples `Y_c` from mod-`Q5` reduction completely. | `[propext]` |
| `bounded_zwrap_uniquely_pins_mod_q5` | Core integer lift theorem: under `Q5 * zBound + Q5 ≤ HALF_P`, `\|S\| ≤ HALF_P`, `Y_c ∈ [0, Q5)`, and `\|Z_wrap\| ≤ zBound`, `Y_c + Q5 * Z_wrap ≡ S (mod p61)` forces exact integer equality `Y_c + Q5 * Z_wrap = S` and uniquely pins `Y_c = S mod Q5` and `Z_wrap = S / Q5`. | `[propext, Quot.sound]` |
| `wire_words_lift_to_exact_dot_mod_q5` | End-to-end wire-word lift soundness connecting `verify_staged_io_matrices`'s exact `u64` checks (`K ≤ 2^14`, `\|B_c\| ≤ H5`, `\|W\| ≤ 128`, `Y_c < Q5`, `\|Z_wrap\| ≤ Z_MAX`) to exact mod-`Q5` inner-product soundness. | `[propext, Classical.choice, Quot.sound]` |
| `honest_dot_admits_valid_wire_lift` | Completeness: for every valid `B_c` (`K ≤ 2^14`, `\|B_c\| ≤ H5`) and `PTQ1_0` weight column (`\|W\| ≤ 128`), the honest Euclidean pair `(S mod Q5, S / Q5)` ALWAYS passes every on-chain range bound and mod-`p61` equation. | `[propext, Classical.choice, Quot.sound]` |
| `batch_matrix_lift_sound` | Full batched multi-projection lift theorem across all `(p, m, n)` cells of `P` projections (`K ≤ 2^14`). | `[propext, Classical.choice, Quot.sound]` |
| `write_once_init_prevents_account_hijack` | Once any `PBUF`/`ZCLB`/`BPSC` account is initialized with `authority = victim`, no attacker-only instruction trace can overwrite its magic/authority or drain any lamports. | `[propext, Quot.sound]` |
| `chain_requires_verified_sumcheck_and_range_checked_io` | `IX_CHAIN_SUMCHECK_TO_OLAB` fails after `IX_VERIFY_SUMCHECK` alone and succeeds ONLY when `SC_OFF_VERIFIED = 1`, `SC_OFF_IO_VERIFIED = 1`, `SC_OFF_RANGE_VERSION = 1`, `q_mod = Q5`, and `1 ≤ v_k ≤ 14`. | `[propext, Classical.choice, Quot.sound]` |
| `unprotected_verify_sumcheck_hijacks_victim_rent` | **Falsifier**: Omitting write-once `state[..4] == [0; 4]` on `IX_VERIFY_SUMCHECK` allows hijacking a victim's `4.216 SOL` `ZCLB` account and draining 100% of its rent via `IX_CLOSE_ACCOUNT` in 2 steps. | `[propext, Quot.sound]` |

---

## 3. Scope & Correspondence with Live SBF Tests

- **Cryptographic primitives**: Lean models `TurboSHAKE256`, `SHA-256`, and strict `Ed25519` as explicit collision-free / EUF-CMA parameters at the hash and signature boundaries.
- **SBF & Rust integration parity**: Byte-level serialization, PDA derivation, Token-2022 transfers, Ed25519 precompile introspection, 40-tile Bonsai `PTQ1_0` column disputes, `FBA1` settlement, and range-checked batched `PTQ1_0` Sumcheck + chained `OuterLab` verification are exercised end-to-end against compiled `.so` binaries in `crates/dreggference-sdk/tests/svm_e2e.rs`, `crates/dreggference-col-dispute/tests/test_sbf.py`, `crates/dreggference-darkfba/tests/test_sbf.py`, and `crates/dreggference-batch-sumcheck/tests/svm_batch_sumcheck.rs`.
- **Out of scope**: Machine-code refinement of compiled Solana SBF bytecode, Fiat-Shamir random-oracle soundness for interactive Sumcheck rounds (algebraic lift soundness is proved for the committed matrices `B_c, W, Y_c, Z_wrap`), and neural-network inference quality.

## 4. Reproducing the Build

```bash
cd lean
lake clean
lake build
```
