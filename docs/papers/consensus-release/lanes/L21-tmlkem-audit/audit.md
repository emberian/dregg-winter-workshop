# L21 cold audit: `pqtr-mpc` (claimed actively secure, dealer-free threshold ML-KEM-768)

Target: `~/dev/pqtr/crates/pqtr-mpc` at commit `42142b5`. The repo was not modified. All attacks ran in a scratch copy:
`L21-tmlkem-audit/pqtr/` (tests in `crates/pqtr-mpc/src/audit_tests.rs`, fault-injection mutations in `mutations.diff`), with `CARGO_TARGET_DIR=L21-tmlkem-audit/target`. Logs: `run1.log` … `run6.log`.

Tags: [READ] file:line, [RAN] command and output, [INFERRED] reasoning only.

## 0. Verdict

The crate is not actively secure as implemented. It is a centralised simulation in which one process holds every share. The adversary is a fixed menu of `ByzantineFault` variants, and the identification logic reads the culprit from that menu.

Five findings break the headline claims, and I demonstrated each with a passing adversarial test:
1. Every check challenge is a public constant, so a corrupt king can publish an `ek` with no valid `dk` and pass all checks.
2. Transpose pairs are never checked, so the stored `dk` shares can diverge from `ek`.
3. Dealt sharings are never degree-checked, so a corrupt dealer can get an honest validator blamed at release.
4. Padding slots are bound by nothing. f validators can frame honest validators with `InvalidShareEvidence` that verifies. At the headline n = 2000, w = 223, they can also hijack unique decoding, with `ZTag` present and `dk` unchanged, and have 555 honest validators attributed.
5. Identifiable abort is simulated rather than computed.

The arithmetic core is sound: the field, the extension field, square-root bits, the CBD, `t̂`, release `KeyValid`, and the certificate-gated (h+1) release.

Counts: **P0: 5, P1: 6, P2: 8.**

## 1. P0 findings

### P0-1. Every active-check challenge is a public constant, so a corrupt king publishes an `ek` with no `dk` and passes all checks

**Where.** Every challenge is `Ext::sample_shake(tag, public_counts_or_rho)`. No coin flip exists in the code. Only the traffic counter charges for one (`net.all_to_all_bytes(32); // coin flip`).
- unpacked `ek` check: `SHAKE(tag, rhos[0])` [READ active.rs:481];
- packed `Psi_t̂`: `SHAKE(tag, rhos[0], rows)` [READ active.rs:773];
- deal sacrifice: `SHAKE(tag, count, zero_slots)` [READ active.rs:1249];
- king-polynomial check [READ active.rs:1509];
- GS20 χ, τ1 and τ2, seeded only by row counts [READ active.rs:1636, 1741, 1820];
- reduction pair check and reduction check [READ active.rs:1936, 1995];
- transpose bilinear check [READ active.rs:2147];
- single-key pair and transform checks [READ active.rs:1035, 1081];
- proactive refresh [READ pool.rs:312];
- reshare checks [READ pool.rs:511, 531, 640].

The values being checked are known to the adversary before they are fixed, because ρ is derived from the beacon ahead of generation. The challenge is never chosen after them.

**Evidence.**
- [RAN] `cargo test --release -p pqtr-mpc --lib audit_` → `audit_predictable_challenge_unpacked_ek_forgery_passes_all_checks ... ok` and `audit_predictable_challenge_packed_ek_forgery_passes_all_checks ... ok`.
  - The test computes the challenges, solves 11 equations in 12 unknowns over F_3329 for a nonzero δ with Σ δ_c·chal_c = 0 in GF(3329^11), and has king 3 add δ to 12 coefficients of t̂.
  - With `CheckConfig::ALL` the batch is accepted. Release from all n honest shares returns `Some(InvalidKey)`.
  - Every ciphertext to that slot is lost, and nobody is identified.
- [RAN] Mutation: `sample_shake` returns the constant `X` for every `pqtr/mpc/v1/*` tag. The builder's suite still passes: `test result: ok. 20 passed; 0 failed` (`run5-constX.log`). No test depends on the challenges being random.
- [INFERRED] The same 12-row kernel trick defeats the GS20 check, because χ is public. A corrupt king for ≥ 12 rows (any king has n·k rows) picks C_m with C_m² = y_m + ε_m and Σ χ^m ε_m = 0. Then sign = x/C_m is not ±1, so the "bits" are not bits and the key fails `KeyValid` at release. The same trick defeats the deal-degree, transpose and reshare checks.

**Fix.**
- Derive every challenge from a commit-reveal coin, or a beacon, that is fixed only after all values it checks are committed or dealt.
- Add a test that runs the 12-row kernel attack against fresh coins and expects rejection.

### P0-2. Transpose pairs `(R_in, R_out = T(R_in))` are never checked, so honest validators accept an `ek` whose stored `dk` shares do not match it

**Where.**
- [READ active.rs:2044–2215] `transpose_tiles_inter_to_intra` charges traffic for the pairs (`net.deal(dealers, 2*w)`, line 2062) but runs no sacrifice or degree check on them.
- The bilinear (θ, ψ) check verifies only the king's opened `W` against its returned evaluations.
- `Psi_t̂` checks `ek` against the **inter-key** `s_hat_low` [READ active.rs:785–829]. The **intra-key** shares that are stored as `dk` are linked to `ek` only through the unchecked pairs.
- The module header claims an "11-way masked linear sacrifice check on … reduction/transpose pairs" [READ active.rs:17–18]. For transpose pairs it does not exist.

**Evidence.** [RAN] `audit_unchecked_transpose_pair_gives_ek_without_dk ... ok`. A dealer adds δ = 19 to `R_out` of tile 0 (mutation `AuditBadTransposePair`). Generation with all checks succeeds, and release returns `Some(InvalidKey)`.

**Fix.**
- Verify each transpose pair with a sacrifice: open Σ_r γ_r·(T(R_in,r) − R_out,r) blinded by a fresh pair, with random coins drawn after dealing. This works because T is a fixed linear map on slots of the same tile.
- Or check consistency of the stored intra shares with `ek` directly: a `Psi` over the intra-key shares and per-key `Â`.

### P0-3. Dealt sharings are never degree-checked, so a corrupt dealer makes an honest validator's stored share off-polynomial and release blames that validator

**Where.**
- [READ active.rs:2066–2100] Transpose `R_out` and [READ active.rs:1001–1020] single-key `(mask, image)` pairs are dealt with no degree check.
- In the single-key path the pair check reconstructs both sides from the first d+1 shares only (`high.reveal`/`low.reveal`, active.rs:1031–1032). An error at a later party is invisible to it.
- The `t̂` rows are degree-checked at the king, but the `ŝ` and `z` rows are not.

**Evidence.** [RAN] `audit_unchecked_deal_degree_frames_honest_at_release ... ok`. Party 15 is honest and gets an off-polynomial share, through `R_out` in the inter-key path or through the image in the single-key path.
- Generation passes all checks.
- `release_attributed` returns `bad_validators = [15]` in both modes.
- [INFERRED] `InvalidShareEvidence` against 15 verifies. The 15 other honest shares are consistent and pass `KeyValid`, and 15's share differs on `ŝ` rows, which the evidence checks.

**Fix.**
- Check the degree of every dealt sharing before use. The batched Ext combination already exists for random deals; apply it to `R_out`, images and `m_s1`, with fresh coins.
- On failure, open the per-dealer combination to identify the dealer.

### P0-4. Padding slots are bound by nothing: f validators frame honest validators with verifying `InvalidShareEvidence`, and at headline parameters they hijack unique decoding even with `ZTag`

**Where.**
- [READ release.rs:234–247, 349] `KeyValid` reads `decoded[..768]`, and the z bytes come from the first 32 z slots.
- The last ⌈768/w⌉·w − 768 `ŝ` slots and ⌈32/w⌉·w − 32 `z` slots are never checked.
- [READ bft.rs:626–633, 649, 707–720] The witness bound max(D+1, 2f) rests on "two degree-D polynomials sharing all w secret slots agree at at most D − w honest points". That holds only if all w slots are bound. With p free padding slots in a checked row, the bound becomes D − w + p.

**Evidence, evidence framing.** [RAN] `audit_invalid_share_evidence_frames_honest_validator_via_padding_slot ... ok`, at n = 31, w = 5 (f = 10, D = 14, no `ZTag`, the stock single-key path).
- Q has degree ≤ D, is zero on the 3 bound slots of the last ŝ block and on 10 honest witnesses, and is 1 on a padding slot.
- The 10 corrupt validators sign shares + Q.
- With witnesses = 10 corrupt + 10 honest, `InvalidShareEvidence::verify` returns `Some(20)`. Validator 20 is honest.
- The construction needs no secret, only the corrupt validators' own shares and public points.

**Evidence, decoding hijack.** [RAN] `audit_padding_hijack_frames_many_honest_with_ztag ... ok`, at n = 139, w = 24, `with_z_tag: true`.
- Δ is supported only on the padding slots of the last z block and vanishes on 59 honest validators.
- `release_attributed(ek, Some(z_tag), votes)` returns the **unchanged** dk (`dk unchanged: true`) and attributes **34 honest validators** as bad.
- Evidence against honest validator 105 verifies (`Some(105)`).
- `ZTag` cannot help, because z itself is unchanged.

**At the headline parameters.** [RAN python, formula] At n = 2000, w = 223: f = 666, D = 888, unique radius 555, 779 honest roots needed, 32 bound z slots, and 32 + 779 = 811 ≤ 888.
- The hijack is feasible deterministically. It frames 555 honest validators per release, each with verifying evidence.
- The evidence attack also works at n = 100, w = 12 with `ZTag` (4 padding z slots).

**Fix.**
- Generation sets padding slots to 0; it already does for honest runs.
- Release and evidence must reject any decoding whose padding slots are nonzero, both in `assemble_and_check` and in the GS path.
- Restate the evidence bound in terms of bound slots.
- Alternatively, stop packing across the 768/32 boundary: choose w | 32, or pack z with ŝ so that no slot is free.

### P0-5. Identifiable abort is not computed from protocol messages: culprits come from the fault list, ground truth, or a hard-coded validator 0

**Where.**
- `find_ek_king_culprit` and `find_transform_culprit` scan `opts.faults` [READ active.rs:2287–2310].
- Deal failures blame `bad_deg_dealer.unwrap_or(0)` and similar [READ active.rs:1047, 1093, 1269, 1275, 1959; pool.rs reshare and refresh].
- Packed `ek` failure blames `0` [READ active.rs:787, 829].
- Square-opening culprits come from `recv_sq_row[i] != true_sq_row[i]`, a comparison against ground truth no party holds [READ active.rs:1364, 1411].
- The single-key `ek` "check" compares against `low.reveal(&t_part…)`, the true value [READ active.rs:1145]. That is an oracle, not a protocol.
- The single-key pair check applies `map_fn` (NTT and Â, which mix slots) to revealed slots [READ active.rs:1031–1047]. It cannot be computed share-wise.
- The `ek` echo check differs only if a `KingEquivocateEk` fault is listed, and blames exactly the listed kings [READ active.rs:2221–2259].
- `CoinCommitMismatch` and `InsufficientHonestLiveness` are decided from the fault list before any message [READ active.rs:232–258].

**Evidence.**
- [RAN] `audit_identification_is_read_from_fault_list ... ok`. `MalformedRandomDeal{dealer: 4}` and `{dealer: 11}` inject the identical corruption (`extracted[n-1] += 1`, active.rs:1228), and the culprits come back `[4]` and `[11]`.
- Any deviation that is not in the menu and fails a check blames validator 0. Validator 0 can be honest.

**Also.**
- [READ active.rs:286–335] `generate_with_elimination` strips the slashed validators' faults and re-runs with the same `n`.
- "Eliminated" validators keep receiving shares; `active_validators` is a label only.
- Framed honest validators count against the f budget.

**Fix.**
- After a failed aggregate check, open per-dealer and per-king combinations with the same coins, so blame follows from signed messages.
- Make the parties distinct objects that hold only their own shares.
- Actually remove eliminated validators: re-derive `Params` on the remaining roster.

## 2. P1 findings

### P1-1. Aborts after t̂/ek is visible, followed by re-runs with the same ρ, let the adversary choose the key among up to f+1 (coordinator's check, L4 §7 item 4)

**Where t̂ is already visible to some party when an abort is still possible** [READ]:
- **Unpacked.**
  - The king for each key gathers all n shares of t̂ (active.rs:412–447), so the king sees t̂ in clear.
  - The RS decode then **aborts** with `PublicKeyMismatch` when it finds bad senders, although it has just corrected them (active.rs:434–441).
  - Then come the `ek` check (active.rs:477–513) and the batch echo `PublicKeyEquivocation` (active.rs:272, 2252–2258).
- **Packed inter-key.**
  - The masked t̂ is opened to the king (active.rs:717–747), with a degree abort at 735.
  - Then `Psi_t̂` aborts (787, 810–829).
  - With `ZTag`, a second `reduce_degree_interkey` (840) and `extract_verified_sharings` (896) run after t̂ is open. Each can abort with `TransformPairMismatch`, `TransformCheckFailed`, `MalformedDealDegree` or `NonZeroMaskSlot`.
  - Then the echo.
- **Single-key packed.** t̂ is gathered (1124–1136), followed by the degree and `ek` aborts (1128, 1141–1149) and the echo.
- **In a real protocol**, the `Psi` check's coin flip happens after t̂ is opened. So a coin non-opener (`BadCoinReveal`) aborts after t̂. The code models that abort only at the start (active.rs:246–257).

**Re-run behaviour** [READ active.rs:286–335].
- `generate_with_elimination` calls `generate_batch_active(rhos, …)` again with the **same `rhos`** and fresh OS randomness.
- The aborted key is discarded, never returned.
- Up to f eliminations are allowed (`slashed.len() > self.f` stops it), so there are up to f+1 runs.
- The builder's own test runs exactly this: `KingCorruptEk` aborts after t̂ and a re-run follows [READ tests.rs:1029–1052].
- A whole pool is generated in one batch (`KeyPool::generate`, pool.rs:124). One abort therefore lets the adversary see K t̂ values and choose to redraw all of them.

**Packed→unpacked fallback.**
- In code it triggers only on `InsufficientHonestLiveness`, which is decided from the fault list before any message (active.rs:232–242). So in code it comes before t̂.
- It also discards the packed key and re-runs at `w = 1` with the same `rhos` (active.rs:310–321).
- In a deployment, silence is observed in-protocol, including at the t̂ round. [INFERRED] The fallback then becomes another post-t̂ re-run.

**Consequence.** [INFERRED, L4 §7.4]
- The slot key is the adversary's choice among ≤ f+1 independent keys under a fixed ρ. The IND-CCA bound gains a factor f+1.
- The identification menu also lets honest validators be blamed (P0-5). Each such abort costs the adversary nothing.

**Fix.**
- Make everything after the t̂ opening guaranteed-output. Unpacked: broadcast t̂ shares to all and RS-decode at degree f; correct, slash, and do not abort. Use the chain as broadcast for `ek`, which removes the echo abort.
- Move every abortable check, including its coin flip, before the first t̂ share leaves a party.
- If a post-t̂ abort remains, state the (f+1) loss, or commit before the opening to which run's key will be used.

### P1-2. Without `ZTag` (the default), f voters at w ≥ 3, n = 3f+1 hijack unique decoding: z changes and honest validators are attributed

**Evidence.** [RAN] `audit_release_unique_rs_hijack_changes_z_and_frames_honest ... ok`, at n = 13, w = 3.
- `bad_validators = [10, 11, 12]`, all honest.
- `dk[..2368]` is unchanged and z differs.
- The best blind single-shot success, with z unknown, is **0.9883** (choice of root set and scale).

**Status.**
- The builder found this attack (IDEAS §1). The fix is opt-in: `GenOptions::with_z_tag` defaults to false, and `BftHarness`/`KeyPool` use the caller's options.
- In the harness this path ends in `assert_eq!(evidence.verify(..), Some(bad_idx))` [READ bft.rs:1001–1015]. Evidence without `ZTag` checks only `ŝ` rows, so it returns `None` and the harness **panics**. That is a crash the corrupt voters can trigger.
- With `ZTag`, P0-4 still applies.

**Fix.**
- Make the z commitment mandatory, or attribute only within the provable radius.
- Never `assert` on evidence in the release path.

### P1-3. Cross-committee reshare never checks `m_s1`'s degree, so a corrupt new-committee dealer gets an honest old validator slashed; the equality check is unblinded

**Where.**
- [READ pool.rs:503–595] The doc comment claims "`m_s1` has degree ≤ d_1". The code checks only `comb2` (pool.rs:523).
- The cross-equality check reconstructs `m_s1` from its first d₁+1 shares.
- Errors at later old validators propagate into `W = X + M`, and RS decoding then slashes them (pool.rs:640–655).

**Evidence.** [RAN] `audit_reshare_frames_honest_old_validator ... ok`. Mutation `AuditBadS1MaskShare{old_party: 15}`: the reshare succeeds with `slashed_old_validators: [15]`, and 15 is honest.

**Privacy.** [INFERRED]
- `acc1`/`acc2` are opened without a blind. The comment says "masked in practice by 1 extra blinding key" (pool.rs:530), but no blind is in the code.
- Opening Σ wt·M (11 F-combinations) while S₂ reconstructs W = X + M in clear (pool.rs:676–735) reveals 11 F-linear combinations of the live secret keys.
- The coins are also public constants (P0-1).

**Fix.**
- Degree-check `m_s1` with fresh coins.
- Blind the cross check with an extra verified mask.
- Blame the dealer by opening per-dealer combinations.

### P1-4. Overclaims in the report and docs

- **"Complete active security with identifiable abort"** [READ carbon-tmlkem.md:7]. Contradicted by P0-1 through P0-5.
- **"< 2^-128.7 soundness"** [READ carbon-tmlkem.md:7, active.rs:17]. Even with random coins:
  - GS20 de-linearises with powers χ^m [READ active.rs:1646], so its error is ≈ M/|K| plus (2k₁−2 + 2m₂−2)/|K|, union-bounded over w slots. With M ≈ 6,400·K rows that is about 2^-115 for a single key [INFERRED].
  - The GS list-decoding coins are 7 trials over F_3329 [READ release.rs:284], ≈ 2^-82, not the "< 2^-128" in the comment. They are also derived from the votes, so the adversary can grind them. The impact is liveness only.
- **"Every bit, degree-reduction, and transpose check runs before any share of t̂ is opened"** [READ carbon-tmlkem.md:23]. True for those three checks. False for `Psi_t̂`, the `ZTag` reductions and masks, the coin flips and the echo (P1-1).
- **"Grief-repellent `InvalidShareEvidence` … mathematically impossible to frame an honest validator"** [READ bft.rs:626–633; IDEAS §4]. False (P0-4).
- **"Unbiasable" beacon bootstrap** [READ beacon.rs:1–12, 58–110].
  - In commit–reveal, f committers can withhold any subset of reveals and still reach quorum n − f. That gives 2^f selectable outputs; slashing deters but does not prevent it.
  - The "VDF" is iterated SHA3 whose verify recomputes all steps. It is a delay but not a verifiable delay function.
- **Resharing "zero secret leakage"** [READ pool.rs:418]. Contradicted by the unblinded equality check (P1-3).

### P1-5. The tests do not test what they say for identification and soundness

- The cold-question tests assert `culprits == vec![faulted_party]` [READ tests.rs:675–1023]. Culprits are read from the same fault list (P0-5), so these assertions are tautological.
- The "non-vacuity" pairs (check on → abort, check off → `InvalidKey`) show each check catches its own menu fault. They cannot show soundness against an adaptive adversary.
- [RAN] The constant-challenge mutation passes 20/20 (P0-1).
- None of my attacks — the 12-row kernel, the off-polynomial deal, padding, the transpose pair — fails any existing test.
- The adversary cannot deviate outside the enumerated variants, and all variants are injected at fixed rows (row 0, tile 0, `global_row == fk`).

**Fix.** Write tests where corrupt parties are objects with arbitrary outgoing messages, and assert that blame never names a party outside the corrupt set. Include my seven audit tests as regressions.

### P1-6. `ZTag` hiding is weak, and binding works only at release

- [INFERRED] `ZTag` is a single rank-1 Ring-LWE sample: n = 256, q = 3329, binary secret (the 256 bits of z), CBD₂ noise [READ ring.rs:183–241, active.rs:395–408].
  - That is roughly half the dimension of Kyber-512, whose core-SVP is about 118 bits, and the binary secret makes it weaker still.
  - I estimate well under 128 bits, plausibly about 60. I did not run the lattice estimator.
- Binding is statistical by counting (fine).
- The tag is published in the pool leaf at generation [READ pool.rs:28–45], so z is only computationally hidden at a low level until release.
- The impact is small: nothing decapsulates before release (IDEAS §6 makes this argument). But the docs present `ZTag` as costless.

## 3. P2 findings

1. **WOTS+ chain hashing omits the OTS index and address** [READ bft.rs:43–53]: the step hash is `(pub_seed, chain_idx, step, cur)`. Multi-target attacks gain log₂(leaves·67·15) bits. Add the leaf index to the tweak, as in SPHINCS+ ADRS.
2. **Signer state is in memory only** [READ bft.rs:144–199]. `next_leaf` resets on restart, and the harness derives roster seeds deterministically from (chain, epoch) [READ bft.rs:270–286]. Two harness instances reuse one-time keys.
3. **`sign_after_decision` keeps no per-height "already released" state** [READ bft.rs:450–486]. With ≤ f corrupt, two valid certificates cannot exist, so this is fine. Beyond f, an honest validator shown both certificates signs both and becomes slashable under `ForkEquivocationEvidence`. Accountable safety would want only the equivocators blamed.
4. **The deal-sacrifice blind is drawn by the simulator** (`Ext::random(w)`) [READ active.rs:1254–1258, 1941, 2000, 2157]. [INFERRED] In a protocol it must itself be a verified extracted sharing. If one possibly corrupt party deals it, opening the combination leaks 11 combinations of the bit candidates x.
5. **The traffic numbers charge for coin flips that do not exist and omit checks that must be added**: transpose-pair sacrifice, per-dealer identification, `m_s1` check, real echo or broadcast. The n = 2000 figures (7,899.7 B/val/key measured from counters) and the 1,460 B and 520 B projections [READ carbon-tmlkem.md:11, 92] are lower bounds of unknown tightness. The builder labels the projections [INFERRED].
6. **`InsufficientHonestLiveness` treats silence as attributable** (slashes silent validators) [READ active.rs:303–310]. That holds only under synchrony (L12 §4.2 says so); the code does not state the assumption.
7. **`dot_ext` has dead code** (`local`, a one-element `iter::once` loop) [READ ext.rs:283–310]. Harmless.
8. **The GS list decoder's coins are grindable** (P1-4). A rushing coalition can force `Uncorrectable` with probability about 2^-11.7 per trial for each hash evaluation. That is liveness only.

## 4. What is solid

- **Base field.** Exact branchless Barrett, exhaustively tested [RAN baseline suite `20 passed`; READ field.rs:120–145].
- **Extension field.**
  - X^11 + X + 10 is irreducible over F_3329. I verified this independently [RAN `python3 rabin.py`: `x^(p^11)==x: True`, `gcd(x^p-x,f) degree: 0`, `log2(p^11)= 128.7096`].
  - The in-crate Rabin test is also valid: it checks invertibility of X^q − X by exhibiting an inverse.
  - Multiplication and reduction (X^11 = −X − 10) and Itoh–Tsujii are correct [READ ext.rs].
  - `sample_shake` is unbiased (rejection below 19q).
- **Square-root bits.** The canonical-root table, sign = x·U with U = 1/√y, bit = (sign+1)/2, and spare-slot refill by a unit-vector product are exact [READ active.rs:44–63, 1440–1478]. [INFERRED] A king who flips the root's sign learns nothing and biases nothing, because it knows only x².
- **Privacy threshold.**
  - D = f + w − 1 with 2D < n gives f-privacy for packed shares.
  - The 2-evaluation dissemination reveals only polynomials of y = x², which the standard protocol opens anyway [INFERRED].
  - The unpacked `ek` Δ-opening is unblinded but simulatable from public t̂ and the corrupt shares [INFERRED].
- **Inter-key t̂ = Â∘[Ŝ] + [Ê] across distinct ρ_k** via degree-(w−1) public interpolants is correct. The libcrux interop tests pass [RAN baseline].
- **Release.**
  - `KeyValid` (s, e ∈ [−2, 2]) binds ŝ to ek. The second-witness bound is right.
  - The beacon hashes `dkPKE`, not z.
  - Joint RS weights are hashed from ek and the votes [READ release.rs:131–135].
- **BFT binding.**
  - The release vote signs (validator, h+1, slot, block hash, certificate digest, payload) [READ bft.rs:425–446].
  - Shares are emitted only after a verified ≥ n − f certificate [READ bft.rs:450–486].
  - `parse_verified_share` checks the slot, the carrier height and the block hash.
  - `CommitEquivocationEvidence` slashes only same-round double precommits.
  - `ForkEquivocationEvidence` needs the same carrier height and different statements.
  - Losing outcomes' shares are erased at finalisation [READ pool.rs:226–251].
- **Merkle path verification** pins the path depth to the count [READ pqtr-core/src/merkle.rs:61–64].
- **Transpose (θ, ψ) bilinear check.** Given random coins and correct pairs, it soundly verifies the king's transpose of `W` (rank-1 test, error ≤ 2/|K| plus tile weights) [INFERRED].

## 5. The cold question

**"As an adversary controlling f validators, what is the first thing you would try against key generation and against release, and does the code stop it?"**

**Against key generation.**
- Be the king for one key and announce a t̂ shifted by a 12-coefficient δ in the kernel of the public `ek`-check challenge (P0-1).
- **The code does not stop it**: [RAN] all checks pass, and the slot's `ek` has no valid `dk`, so every ciphertext to it is lost.
- Two other routes work as well:
  - As a dealer, hand out a transpose pair with R_out ≠ T(R_in) (P0-2, [RAN] accepted).
  - Abort after seeing t̂, to redraw the key up to f times under the same ρ (P1-1).

**Against release.**
- Use padding slots: sign shares on P + Δ, with Δ zero on the bound slots and on chosen honest points.
- **The code does not stop it**:
  - [RAN] At n = 31, w = 5, `InvalidShareEvidence` against an honest validator verifies.
  - [RAN] At n = 139, w = 24 with `ZTag`, unique decoding returns the correct dk and attributes 34 honest validators, each with verifying evidence.
  - [INFERRED, formula] At the headline n = 2000, w = 223, it would attribute 555 honest validators per release.
- Without `ZTag` (the default), the z-forgery also succeeds blind with probability 0.988 at n = 13, w = 3 [RAN]. It makes the harness panic.

## 6. What I did not check

- I did not open the eprint papers (Chida et al. 2018/570, GLS 2019/646, GS20 2020/134, GPS22 2022/831, TurboPack 2022/1316, Rotaru 2019/1300, Bootland 2025/699) or the FIPS 203 PDF.
  - I judged the GS20 dimension reduction and the sacrifice checks against their algebra as implemented, not against the papers' statements.
  - FIPS 203 conformance rests on the libcrux interop tests.
- I did not test the Guruswami–Sudan decoder beyond reading it and the builder's own test.
- I did not check constant-time behaviour, zeroisation, or the traffic and accounting arithmetic in `traffic.rs`.
- I did not run the lattice estimator for `ZTag`.
- I made no n = 2000 runs. The n = 2000 framing count is a formula ([RAN] python), not an execution.
- I did not audit `pqtr-c1`, `pqtr-sched`, or `pqtr-core` beyond `merkle::Path::verify` and `Slot`.
- I did not build per-dealer identification to confirm the P0-5 fix is cheap.
- I demonstrated the GS20 kernel attack by algebra only, not by a test.

## 7. Files

- `L21-tmlkem-audit/pqtr/crates/pqtr-mpc/src/audit_tests.rs`: 8 adversarial tests, all pass in the scratch copy.
- `L21-tmlkem-audit/mutations.diff`: fault-injection mutations (transpose pair, off-polynomial deals, `m_s1`). Everything else is unmodified.
- `L21-tmlkem-audit/run1.log`, `run2.log`, `run6.log`: audit test runs.
- `L21-tmlkem-audit/run3-baseline.log`: builder suite, 20/20.
- `L21-tmlkem-audit/run4-constcoins.log`: constant-1 challenges, 2 failures (τ = 1 hits an interpolation node).
- `L21-tmlkem-audit/run5-constX.log`: constant-X challenges, 20/20 pass.
- `L21-tmlkem-audit/rabin.py`: independent irreducibility check.
