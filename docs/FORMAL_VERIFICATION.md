# Formal Verification & Cryptanalytic Audit of `dreggference`

This document summarizes the Lean 4 (`v4.36.0`) formal verification suite in `lean/` and the
cryptanalytic / Solana SBF security audit of the on-chain verifiers and custody programs in
`crates/dreggference-{wire,program,col-dispute,darkfba}`.

## 1. Mechanization Summary (`lean/`)

- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies; deterministic offline build via `lake build`).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` compiler warnings.
- **Axiom Footprint**: Every apex theorem is compile-time pinned with `#guard_msgs in #print axioms` to a subset of Lean's standard logical foundation (`[propext, Classical.choice, Quot.sound]`), with constructive collision extractors in `Type` and pure kernel `decide`/`omega` witnesses for concrete falsifiers (`[propext]` or `[propext, Quot.sound]`).

---

## 2. Proved Security Pillars & Apex Theorems

### 2.1 Stateful Chunked `Ring71 + OuterLab` Verifier (`lean/Dreggference/OuterLabState.lean`)

Models the chunked PDA upload (`ProofBuffer`, `≤ 960 B` per chunk, `128 KiB` hard cap) and
multi-transaction step verifier (`VerifyState` / `OuterLabVerifyState` over `p61 = 2^61 - 2^54 + 1 = 2,287,828,610,704,211,969` and `Ring71 = Z_{p61}[X] / Phi_71(X)`):

| Theorem / Definition | Guarantee | Pinned Axioms |
|---|---|---|
| `encodeDomainTagged_injective` | Canonical length-prefixed domain encoding `"DRGFBUF1" \|\| u64_le(job_id) \|\| u64_le(epoch) \|\| proof_kind \|\| u64_le(len) \|\| buf` is strictly injective over all 64-bit `(job_id, epoch, len)` tuples. | `[propext, Quot.sound]` |
| `chunked_verify_iff_monolithic` | Under collision-free `H`, a multi-tx execution (`Init -> Uploading -> Frozen -> Stepping -> Verified`) over arbitrary chunk boundaries and step budgets reaches `Verified` **if and only if** the reassembled monolithic buffer passes `monolithicVerify` across all verification units. | `[propext, Classical.choice, Quot.sound]` |
| `verifyStep_anti_toctou_extract` / `rejects_post_freeze_buffer_mutation` | Computable `Type`-valued extractor: once `Frozen` commits to `buffer_digest`, any post-freeze byte mutation (`liveBuf ≠ frozenBuf`) either transitions immediately to `Rejected` or produces an explicit `ConcreteHashCollision H` pair (`fst ≠ snd`, `H fst = H snd`). | `[propext, Classical.choice, Quot.sound]` |
| `unfrozen_t_reread_admits_toctou_forgery` | **Falsifier**: Models the `outer_lab.rs` Ajtai `t_off` re-read across `step_init_and_jl` and `step_final_init` when `VerifyState` omits `buffer_digest`, proving that an equation with **zero** valid monolithic proofs (`∀ b, monolithicToyVerify b = false`) admits a 2-tx adaptive Fiat-Shamir forgery when the buffer is mutated mid-verification. | `[propext]` |
| `rejects_cross_job_replay` | Domain-separated context matching binds every `Verified` outcome uniquely to `(job_id, epoch, prompt_hash, response_hash)`; no proof valid for `ctx₁` can reach `Verified` under any distinct `ctx₂ ≠ ctx₁`. | `[propext, Classical.choice, Quot.sound]` |

---

### 2.2 Single-Column `PTQ1_0` Inner-Product Dispute Court (`lean/Dreggference/ColDispute.lean`)

Models exact `PTQ1_0` ternary bit-plane unpacking (`((b * PW[digit]) & 255) * 3 >> 8 - 1`), signed
two's-complement `i8` scale decoding (`[-128, 127]`), Merkle tile/column binding, and inner-product
slashing `∑_{k=0}^{K-1} B_c[t, k] * W[k, j] mod Q` across deployed Bonsai 2.5 27B dimensions
`K ∈ {5120, 17408, 34816}` and `Everyday80` / `Standard128` moduli
`Q4 = 3,368,562,317`, `Q5 = 771,400,770,593`, `Q6 = 175,107,974,924,611`:

| Theorem / Definition | Guarantee | Pinned Axioms |
|---|---|---|
| `ptq1Trit_in_ternary` & `decodePtq1Column_entry_bound` | Every unpacked `PTQ1_0` trit lies in `{-1, 0, +1}` for all `(b : UInt8, digit : Fin 5)`, and every scaled weight entry satisfies `\|W[k, j]\| ≤ 128`. | `[propext, Quot.sound]` |
| `honest_miner_never_slashed` | Under a collision-free `MerkleHasher`, if `claimedY = (∑_k B_c[t, k] * W[k, j]) mod Q` for the registered column `j`, **no** challenger witness `w` can ever produce `.slash`. | `[propext, Classical.choice, Quot.sound]` |
| `forged_entry_admits_slash` | If `claimedY ≠ (∑_k B_c[t, k] * W[k, j]) mod Q`, the authentic column `j` opening (`40 * 29 = 1,160 B` column payload at `K = 5120`, `1,205 B` `PTC1` cache) deterministically yields `.slash`. | `[propext, Classical.choice, Quot.sound]` |
| `col_inner_prod_zero_i128_u128_overflow` & `k5120_i40_fits_in_i64` | Across **all** deployed `(K, Q)` configurations, `∑_k \|B_c[t, k] * W[k, j]\| ≤ K * 128 * ((Q - 1)/2) < 2^69` (leaving **58+ bits of headroom** below `i128::MAX` and `u128::MAX`), and `< 2^59 < i64::MAX` for `(K = 5120, signed_i40, Q5)`. | `[propext, Classical.choice, Quot.sound]` |
| `unsigned_scale_reinterpretation_frames_honest_miner` | **Falsifier**: Decoding `scaleByte = 0xFF` (`-1` in `i8`) as unsigned `255` shifts the residue from `771,400,770,592` (`-1 mod Q5`) to `255`, framing an honest miner. | `[propext]` |
| `unbound_merkle_index_frames_honest_miner` | **Falsifier**: Omitting column-index binding (`w.colIdx = targetCol`) allows a challenger to open valid column `1` (`scale = +2`) against a claim on column `0` (`scale = +1`) at `K = 5120` and frame an honest miner. | `[propext]` |

---

### 2.3 Sealed `Dark FBA` Uniform-Price Farkas Optimality (`lean/Dreggference/DarkFbaFarkas.lean`)

Models `N` sealed limit orders `(side, limit_price, max_qty)` cleared at uniform price `p*` with
fills `f_i ∈ [0, max_qty_i]` and Farkas LP dual multipliers `(u_i ≥ 0, v_i ≥ 0)` (`FBA1` wire
settlement up to `MAX_ORDERS = 2000`):

| Theorem / Definition | Guarantee | Pinned Axioms |
|---|---|---|
| `market_clears_exact` | Filled buy base volume equals filled sell base volume (`buyFilled = sellFilled`), net base flow is `0`, and uniform-price quote transfers `∑_{buy} p* f_i - ∑_{sell} p* f_i` balance identically to `0`. | `[propext, Quot.sound]` |
| `individual_rationality_of_farkas` | No positively filled buyer pays above their limit (`p* ≤ p_i`), no positively filled seller receives below their limit (`p_i ≤ p*`), and strictly out-of-the-money orders receive `f_i = 0`. | `[propext, Quot.sound]` |
| `strict_in_the_money_fully_filled` | Every strictly in-the-money buyer (`p_i > p*`) and strictly in-the-money seller (`p_i < p*`) is **100% filled** (`f_i = max_qty_i`). | `[propext, Quot.sound]` |
| `farkas_certified_global_surplus_optimal` | Proves Weak & Strong LP Duality (`Surplus(f) = ∑_i u_i * max_qty_i`) over arbitrary `N`-order books: for **every** primal-feasible balanced allocation `altFills`, `Surplus(altFills) ≤ Surplus(fills)`. | `[propext, Classical.choice, Quot.sound]` |
| `omitting_dual_nonnegativity_allows_mev_underfill` | **Falsifier**: Omitting `v_i ≥ 0` allows a malicious matcher to set `v_0 = -20 < 0`, underfill a strictly in-the-money buyer (`p_0 = 120 > p* = 100`, `f_0 = 0`), fill its own `p_1 = 100` order (`f_1 = 100`), and extract `2,000` units of resale MEV while degrading welfare from `3,000` to `1,000`. | `[propext, Quot.sound]` |

---

### 2.4 `$DREGG` (`XkeTX`) Bond Vaults, Sybil Caps & Attested Erasure (`lean/Dreggference/VaultInvariants.lean`)

Models `$DREGG` (`XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`) Token-2022 operator bond vaults,
`PromptJob` fee splits (`70%` GPU / `15%` custodian / `15%` treasury; `85% / 15% / 0%` `0%`
treasury surcharge in `$DREGG`; `50% / 50%` challenger/treasury slash), Sybil-capped committee
selection, and the `1,072 B` 3-custodian attested `ErasureReceipt`:

| Theorem / Definition | Guarantee | Pinned Axioms |
|---|---|---|
| `payout_split_conserves_lamports` & `default_70_15_15_conserves_every_uint64` | For **every** `u64` amount (`0 ≤ total ≤ 2^64 - 1`, including odd and 64-bit prime amounts such as `2^64 - 59`), `royalty + gpu + (c0 + c1 + c2) + treasury = total` with zero `u64`/`u128` overflow, explicit `[each + rem, each, each]` remainder (`c0 - c1 < 3`), and `treasury = 0` when paying in `$DREGG`. | `[propext, Classical.choice, Quot.sound]` |
| `slash_split_conserves_bond` | For **every** `u64` bond and `slash_bps ≤ 10,000`, `challenger + treasury = slashed ≤ totalAtRisk ≤ u64::MAX` with explicit odd-lamport remainder (`treasury - challenger = slashed % 2 ≤ 1`). | `[propext, Quot.sound]` |
| `cannot_escape_slash_by_unbonding` & `unhardened_unbond_allows_slash_evasion` | While `slot ≤ challengeDeadline` or `activeChallenges > 0`, no sequence of `requestUnbond` / `withdrawUnbond` transitions reduces `staked + unbonding` below `maxSlashableLiability`, and slashing across `staked + unbonding` extracts 100% of `slashAmt`; also proves how slashing `staked` alone allows 100% slash evasion. | `[propext, Quot.sound]` |
| `single_slash_isolation` | Slashing `offender` leaves every `other ≠ offender` vault unchanged, and any repeat slash on the same `(job_id, fault_kind)` deterministically returns `.error .alreadySlashed`. | `[propext, Classical.choice, Quot.sound]` |
| `sybil_cap_committee_capture_bounds` | `< 3` identities can never fill a 3-seat committee regardless of whale stake, and controlling `S_target` active capped stake under cap `S_max` strictly requires `≥ max 3 ⌈S_target / S_max⌉` distinct bonded identities (`≥ 10` identities at `S_tot = 1M $DREGG`, `S_max = 100k $DREGG`). | `[propext, Quot.sound]` |
| `unsigned_erasure_core_admits_zero_sum_forgery` & `attested_chained_erasure_unforgeable` | Proves standalone `∑ pi = 0` checks are offline-forgeable via `pi_2 = -(pi_0 + pi_1) mod p61`, whereas requiring `prev_commits` state-transition chaining + all 3 committee signatures over `"hfhss/plastic-memory/erasure-attest/v3"` rejects stale replay and any 2-custodian forgery whenever ≥ 1 custodian is honest. | `[propext, Quot.sound]` / `[propext]` |
| `one_honest_custodian_refresh_bijection` | Under 3-of-3 additive sharing modulo `P`, if ≥ 1 custodian honestly deletes its pre-erasure share and refreshes with zero-sum randomness, every candidate episode `ep < P` maps bijectively (`1-to-1`) to a unique honest pre-erasure share for any fixed 2-custodian pre/post RAM snapshot — yielding exact information-theoretic unrecoverability. *(Threat-model boundary: no cryptographic receipt can physically stop a malicious custodian from copying its own pre-erasure RAM share before deletion; security rests on 3-of-3 secret sharing where ≥ 1 of 3 custodians deletes honestly, plus live-state SPDZ MAC consistency).* | `[propext, Quot.sound]` |

---

## 3. Live Solana SBF Cryptanalytic Audit & Remediations

Audited `dreggference-wire`, `dreggference-program`, `dreggference-sdk`, `dreggference-col-dispute`,
and `dreggference-darkfba`. Six concrete protocol/SBF vulnerabilities
plus the standalone `ErasureReceipt` authentication gap were identified and remediated:

1. **`[AUDIT-1]` Innocent-Operator Framing & Double-Slash Loop in `handle_dispute_winning_tile` (`dreggference-program/src/processor.rs`)**:
   - *Finding*: `handle_dispute_winning_tile` previously checked `job_id` and `model_id` without checking `job.status`, allowing (a) repeated re-slashing of an already-`Slashed` job in a loop and (b) permissionless registration of an inadmissible `H_128` model followed by a `JobStatus::Open` prompt to frame passively drafted committee members before any `post_response`.
   - *Remediation*: Record `responder: [u8; 32]` on `PromptJob` at `post_response`, require `job.status ∈ {Responded, Challenged}` and `offender_pk == job.responder`, validate tile coordinates `bl < k / 128` and `bj < n / 128`, and transition `job.status = Slashed` to block replay.
2. **`[AUDIT-2]` Unbond-During-Challenge Slash Evasion (`dreggference-program/src/processor.rs`)**:
   - *Finding*: `request_unbond` immediately moved tokens from `bonded_amount` to `unbonding_amount`, while `slash_operator_bond_indexed` computed `slash_total` solely over `bonded_amount` — allowing a dishonest responder to bundle `[post_response, request_unbond(all)]` and reduce `slash_total` to `0`.
   - *Remediation*: Enforce `unbond_slots >= challenge_window_slots + erasure_window_slots` and `slash_bps > 0` at `init_config`, track `locked_until_slot` on `OperatorBond` at `post_response` (blocking `withdraw_unbond` until `slot >= locked_until_slot`), and compute/deduct `slash_total` across `bonded_amount + unbonding_amount`.
3. **`[AUDIT-3]` Multi-Tx `ProofBuffer` TOCTOU & Unbound `OuterLabStatement` (`dreggference-program/src/processor.rs`)**:
   - *Finding*: `close_proof_buffer` allowed closing `ProofBuffer` while leaving `VerifyState` open without a committed `buffer_digest`, enabling adaptive mid-verification buffer replacement (`unfrozen_t_reread_admits_toctou_forgery`), and `verify_ring71_step` did not bind the uploaded `OuterLabStatement` prefix to `PromptJob`.
   - *Remediation*: Freeze `ProofBufferHeader` (`frozen = 1`) and record domain-separated `buffer_digest` inside `VerifyStateHeader` on step initialization, re-verify `buffer_digest` on every `verify_ring71_step`, require `job.status == Responded`, bind `OuterLabStatement` digest to the job's `settled_root`, and require `close_proof_buffer` to close `ProofBuffer` and `VerifyState` atomically.
4. **`[AUDIT-4]` User-Grindable `slot_entropy` in `select_committee` (`dreggference-wire/src/protocol.rs`, `processor.rs`)**:
   - *Finding*: Passing raw user-chosen `slot_entropy` into `select_committee` allowed an attacker controlling 3 of 64 operators to grind `slot_entropy` offline (~`9,700` hashes) to capture all 3 committee seats.
   - *Remediation*: Mix on-chain `Clock` state (`slot`, `epoch`, `unix_timestamp`), `model.ptq1_merkle_root`, `user_pk`, `job_id`, and rolling protocol state into committee seed derivation.
5. **`[AUDIT-5]` Unauthenticated / Unchained `ErasureReceipt` & Third-Party Challenge DoS (`dreggference-wire/src/erasure.rs`, `processor.rs`)**:
   - *Finding*: Standalone `ErasureReceipt` checked linear zero-sum relations (`∑ pi = 0`) and unkeyed hashes without 3-custodian Ed25519 signatures or `prev_commits` chaining (`unsigned_erasure_core_admits_zero_sum_forgery`), while `challenge_erasure` omitted `challenger == job.user` and `challenge_window_slots` bounds.
   - *Remediation*: Upgraded to the byte-exact `1,072 B` custodian-attested `ErasureReceipt` (`688 B` algebraic core + `96 B` `prev_commits` anchored to `job.settled_root` + `96 B` committee Ed25519 pubkeys + `192 B` strict Ed25519 signatures over `"hfhss/plastic-memory/erasure-attest/v3"`), and restricted `challenge_erasure` to `job.user` within `response_slot + challenge_window_slots`.
6. **`[AUDIT-6]` Native-SOL Self-Aliasing & Checked Offset Arithmetic (`cpi.rs`, `dreggference-col-dispute`, `dreggference-darkfba`)**:
   - *Finding*: `transfer_pda_lamports_indexed` checked slice index inequality rather than `Address` inequality (`gpu_worker == job_pda` could trigger `UnbalancedInstruction`), and raw `offset + ...` additions risked `overflow-checks` panics on malformed `u32::MAX` offsets.
   - *Remediation*: Reject aliased `Address` pairs in `transfer_pda_lamports` / `transfer_pda_lamports_indexed` and use `.checked_add(...)` / `.checked_next_power_of_two()` across `dreggference-col-dispute` and `dreggference-darkfba`.

### 3.1 Live Agave SBF (`LiteSVM`) Exploit-Rejection & Compute-Unit Alignment

Every mechanized security invariant and falsifier in `lean/` is paired with an executable Agave SBF
integration or exploit-rejection test across `crates/dreggference-sdk/tests/svm_e2e.rs`,
`crates/dreggference-col-dispute`, and `crates/dreggference-darkfba`:

| On-Chain Verifier / Invariant | SBF Verification / Rejection Test | Measured SBF Cost |
|---|---|---|
| `Ring71 + OuterLab` stateful verifier primitive (`OuterLabState.lean`, `r1` `n0 = 16`) | `e2e_eager_pq_vfhe_real_ring71_outer_lab_proof_in_sbf`, `rejects_toctou_buffer_mutation_and_cross_job_replay`, `rejects_flipped_ring71_proof_byte` | `22` steps (`960,064` max CU/step, `15.05M` total CU on `0cbb81f`; `34` steps pre-batching) |
| `PTQ1_0` single-column inner-product court (`ColDispute.lean`) | Real Bonsai `K = 5120`, `Q5` 40-tile authentication & fraud slash (`dreggference-col-dispute`) | `133,564–133,567` CU (`277 B` resolve tx, `1,205 B` `PTC1` cache) |
| Sealed `Dark FBA` Farkas clearing (`DarkFbaFarkas.lean`) | `256`-order & `2,000`-order `FBA1` settlement (`dreggference-darkfba`) | `31,178` CU (`256` single-tx) / `24,999` (`256` buffered) / `171,993` CU (`2,000` staged) |
| `$DREGG` (`XkeTX`) bond lock & single-slash isolation (`VaultInvariants.lean`) | `rejects_unbond_slash_evasion`, `rejects_dispute_on_open_or_already_slashed_job`, `rejects_native_sol_self_aliasing_in_settle_job` | `< 45,000` CU per vault/slash instruction |
| `1,072 B` 3-custodian signed & chained `ErasureReceipt` (`VaultInvariants.lean`) | `e2e_erasure_receipt_verification_and_timeout_slashing`, `rejects_unauthenticated_or_unchained_erasure_receipt` | `206,338` CU (precompile + strict point/torsion checks) / `300,358` CU standalone SBF |

---

## 4. Reproducing the Formal Verification Build

```bash
cd lean
lake build
```
