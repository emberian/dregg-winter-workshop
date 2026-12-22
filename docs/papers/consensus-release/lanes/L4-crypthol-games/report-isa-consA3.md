# Construction A family, third pass: route M as a game, branch and ticket secrecy, the round key

21–22 December 2026. Lane `isa-consA3` (one parent, two forks). Isabelle2026.

## The answer first

| Item | Status | In one line |
|---|---|---|
| 1. Route M, IND-CCA hop | **proved, for a field-additive pad** | The batch release reveals only the sum, under single-key IND-CCA of the KEM, a two-query PRF and a collision-resistant order digest. |
| 1a. Route M as coded | **broken, shown by a test** | The XOR pad lets a batch builder extract one honest order's vector. A separate lane is changing the Rust to the additive pad. |
| 2. Branch secrecy | **proved** | A losing branch stays sealed against an adversary holding every honest member's released node of the realized outcome and its punctured lane state. |
| 3. Ticketed lanes | **proved for a challenge ticket fixed in advance; the sum over tickets is not written** | Included set chosen after the ciphertext, every member corrupted after resolution. The per-ticket reduction of the adaptive game is proved; the finite sum over the 2^bits tickets is missing. |
| 4. Two-layer round key | **rule (b) instance and the lemma proved; pad sharing proved information-theoretically; random-oracle step and composition not done** | Once w is decided, at most 2f seats' shares of any honest layer for another value are computable. |

All five new theories are in `ROOT` and build clean (§Build). No `sorry`, no `oops`.

## 1. Route M as a game (`Route_M.thy`, `Route_M_CCA.thy`)

### 1.1 The leak in the code as built

- The pad in `src/linear.rs` XORs a SHAKE256 stream into the bytes of the share. The padded shares are outside the order digest, and the batch rule refuses only a repeated KEM ciphertext.
- A copy of an honest order with one member's padded share flipped is therefore accepted in place of the original. That member unpads a known non-affine function of its share (all 32 bits flipped: 4 − s mod p) and adds it to its sum.
- The other members' correct sums fix the sum polynomial, so that member's released sum gives s. With t − 1 corrupted members this opens the order's mask, hence its vector, alone. `combine` still returns the right total, because decoding drops the one wrong sum.
- Ran it: `xor_malleation_reveals_one_order` (n = 4, t = 2, member 3 corrupted, two honest orders) recovers x1 = 123456789 from the four released sums and member 3's own share, while `combine` returns x1 + x2. Passed against pqtr `49ca2a2` on persvati (`cargo test -p pqtr-sched --lib xor_malleation`: 1 passed). Source: `lanes/L4-crypthol-games/route_m_xor_malleation_test.rs`; it appends to `crates/pqtr-sched/src/linear.rs` and was not added to the repo.
- The module comment calls such a copy noise that error correction absorbs. It is not noise: the honest member's own sum carries s ⊕ δ.
- The theorem below is for the pad as field addition of G(ss, (order digest, j)), unpadding by subtraction. A flip then shifts that member's sum by a known amount, which an order of the adversary's own does anyway.

### 1.2 The game

Locale `route_m`: `linear_release` (points, n, threshold t), the KEM of theory `Primitives` (seeded key generation, explicit coins, total decapsulation), an order digest, a pad generator G, a corrupted set C ⊆ {..<n} with |C| < t, and N honest orders. The batch layer is the predecessor's `linear_batch`, instantiated with the additive pad.

`rm_game b A1 A2 A3`:
1. Honest members' keys from fresh seeds. Stage 1 sees their public keys. It outputs, for each i < N, a header part and two vectors x0_i, x1_i, and public keys of its choice for the members in C.
2. The challenger seals order i for x_b,i as `LinearPolicy::seal` does: fresh mask and coefficients, y = x + r in the head, one encapsulation per member with fresh coins, shares padded under the digest of the head and all n ciphertexts.
3. Stage 2 sees the honest orders and outputs any batch: honest orders verbatim, altered, dropped or repeated, and orders of its own.
4. If the batch rule accepts, every honest member releases its sum, decapsulating every ciphertext in the batch with its real key.
5. Stage 3 sees the releases and guesses b. The game outputs False unless Σ_{i∈H} x0_i = Σ_{i∈H} x1_i, with H the honest orders whose head and ciphertexts occur in the batch.

### 1.3 The theorems

```isabelle
theorem route_m_secure:   (* Route_M *)
  "rm_adv A1 A2 A3 ≤ 2 * fail_prob + 2 * coll_prob
     + mcca_adv A1 (rB2 True A2) (rB3 A3) + mcca_adv A1 (rB2 False A2) (rB3 A3)
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"

theorem mcca_le_cca1:     (* Route_M_CCA *)
  "mcca_adv B1 B2 B3 ≤ (∑h<length hp. K.cca1_adv (E1 h B1) (E2 h B2) (E3 h B3))"

theorem route_m_ind_cca:  (* Route_M_CCA *)
  "rm_adv A1 A2 A3 ≤ 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (∑h<length hp. K.cca1_adv (E1 h A1) (E2 h (rB2 True A2)) (E3 h (rB3 A3)))
     + (∑h<length hp. K.cca1_adv (E1 h A1) (E2 h (rB2 False A2)) (E3 h (rB3 A3)))
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"

lemma length_hp: "length hp = N * (n - card C)"
```

In words: whoever chooses the batch learns nothing about the honest vectors beyond their sum over the honest orders the batch contains. The advantage is at most, for each challenge bit:
- **one single-key IND-CCA advantage per honest encapsulation** (N · (n − |C|) of them). `cca1_game`: a key pair from a fresh seed, one real-or-random challenge, then one list of decapsulation queries, refused on the challenge ciphertext. Every IND-CCA bound covers it;
- **one PRF advantage** (`prf_game`): G under a uniform KEM key, two queries per key, the second chosen after the first answer. The first is the honest pad; the second is the unpad of the one batch order carrying that ciphertext (the batch rule allows one);
- **one collision** of the order digest (`cr_adv`, reduction `rR3`);

plus twice N · (n − |C|) · `fail_delta` (a fresh key pair fails to decapsulate an encapsulation with fresh coins) and twice N(N−1) · (n − |C|) · `coll_delta` (two encapsulations with fresh coins to one fresh key coincide).

Every reduction is a definition. Nothing is assumed about the adversary: no losslessness, no query bound.

### 1.4 The proof

| step | lemma | cost |
|---|---|---|
| members use the encapsulated secret on honest ciphertexts | `hop_fail` | `fail_prob` |
| honest secrets replaced by independent keys | `mcca_real`, `mcca_ideal`; then `hyb_step`, `hyb_chain` in `Route_M_CCA` | Σ `cca1_adv` |
| G under those keys replaced by a random function at its two points | `prf_real`, `prf_ideal`; `x2f_at` uses `ciphertext_once` | `prf_adv` |
| the honest padded share is uniform; the pad is that minus the share | `cov` | 0 |
| cut on equal honest ciphertexts and on a digest collision | `hop_coll`, `hop_cr` | `coll_prob`, `cr_adv` |
| the last game does not depend on b | `cf4_split`, `it_step` | 0 |

- `cf4_split`: in an accepted batch without the two bad events, an honest member's sum is Σ_{i∈H} (its share of order i) plus terms in which no share occurs. `ciphertext_once` makes the map from batch positions to H injective; the absence of collisions makes it onto.
- `it_step` is `view_depends_only_on_sum` made adaptive. The predecessor's shift (mask by −δ_i, coefficients by the polynomial that is 1 at zero and 0 at the corrupted points) fixes every masked vector, every corrupted share and every honest padded share, hence the batch, H and the validity check, and it moves Σ_{i∈H} shares by (Σ_{i∈H} δ_i) · q(pt j) = 0.
- `hyb_step`: hybrid h replaces the encapsulated secret at the first h positions. The reduction for position h holds every honest seed but one, takes that member's public key and the challenge from the single-key game, and sends that member's decapsulations to the oracle.

### 1.5 What it does not cover

- The XOR pad (§1.1).
- More than one batch per tag. `release_sum` punctures the tag; the game has one release.
- Late corruption: C is fixed before the keys.
- The out-of-range refusal in `member_sum` and error correction in `decode`. The theorem gives the adversary every honest member's raw sum, which is more than `combine` publishes.
- The single-key game has seeded key generation and explicit coins (theory `Primitives`). It is not tied by a lemma to `kem.cca_game` of the threshold session, which has a different KEM interface.

## 2. Branch secrecy (`Tickets.thy`, fork A)

```isabelle
theorem branch_secrecy:
  assumes "⋀st ct. lossless_gpv ℐ_full (𝒜2 st ct)" and <at most q oracle points per run>
  shows "¦spmf (leak_game blk True 𝒜1 𝒜2) True - spmf (leak_game blk False 𝒜1 𝒜2) True¦
     ≤ rom_bound q (with_aux (λaux. 𝒜1 (reveal brc aux))) 𝒜2
       + T.gbF forest (ggm_dist True (λaux. 𝒜1 (reveal brc aux)) 𝒜2)
       + T.gbF forest (ggm_dist False (λaux. 𝒜1 (reveal brc aux)) 𝒜2)"
```

- Locale `branch_secrecy`: a lane path `pl`, the losing outcome `ol`, a realized outcome `orl` of the same length and different. Each honest member's shape is the spine to `pl @ ol` with its atom at the tip.
- Before it chooses anything, stage 1 gets per honest member the node of the realized tag, `node s (pl @ orl)`, and the punctured lane `punct s pl`. Lemma `brc_blk` computes both from the cuts of the shape, by `off_path`.
- The bound is that of `ggm_secrecy`: the random-oracle bound for fresh seeds plus one advantage against the tree generator per inner node of each spine and one against the seed expansion per tip.
- `branch_frames_valid`: two payloads of at most Lb cells frame to a valid challenge pair, so the theorem applies to every pair of branch plaintexts.
- Generic step `leak_secrecy` (locale `spine_leak`): any leakage that is a function of `punct s (path i)` costs nothing beyond `ggm_secrecy`. Items 2 and 3 are both instances.

## 3. Ticketed lanes (`Tickets.thy`, fork A)

Follows `pqtr/docs/reports/pqtr-tickets-proof.md`.

**Proved.**
- `off_path` (the sketch's Fact 2): a node off the punctured path is `descend_off` of the punctured state.
- `cover_exact` (Fact 1): `j < 2^d ⟹ (∃c∈set (cover d S). ∃r. bitsof d j = c @ r) ⟷ S j`. With `cuts_tshape` and `tips_tshape`: the cuts of the resolution shape are the cover nodes, its tips are the excluded tickets in ascending order.
- `resolved_forward_secure` (sketch §5): `puncture_forward_secure` at `spine (p @ ob) (tshape d nm S)`. Kept state, the lane's other outcomes and the release for S are jointly independent of every excluded ticket's seed, up to one generator advantage per inner node and one expansion advantage per excluded ticket.
- `labelled_cpa` (sketch §4.3): with the public key (ek, seed-leaf hash), `L.cpa_adv 𝒜 ≤ cpa_adv (unlab 𝒜) + lh_adv (lh_red True 𝒜) + lh_adv (lh_red False 𝒜)`.
- `ticket_static_secrecy` (locale `ticket_static`, challenge ticket `jt` fixed): same form and bound as `branch_secrecy`, with the leak `tlk`: the leaf node of every other ticket, the release for S as a function of S for every S that omits jt, the kept state, and the nodes of the lane's other outcomes. `trc_tlk` computes all of it from the cuts. So S may be chosen after the ciphertext and every member corrupted after resolution, at no extra cost.
- `adj_leak`: the adaptive three-stage game restricted to runs whose challenge ticket is jt equals `leak_game tlk` for a derived adversary: `spmf (adj_game b 𝒜1 𝒜2 𝒜3) True = spmf (leak_game tlk b (A1of 𝒜1) (A2of 𝒜2 𝒜3)) True`, given distinct atoms.

**Not proved.**
- The sum Adv_adaptive ≤ Σ_{j<2^bits} (static bound at j). It needs one adaptive game across the family of `ticket_static` instances, that their oracles agree, and the finite-sum identity over the challenge ticket. The per-ticket half (`adj_leak`) is done.
- Leaf hiding in the random-oracle model (`lh_adv ≤ q/|Z|`). It stays a named term.
- Several challenge ciphertexts.

The sketch went through as written. One correction it already names: the static theorem needed the labelled KEM, because the code publishes seed hashes.

## 4. The two-layer round key (`coupling/Round_Key.thy`, `Round_Pad.thy`, fork B)

**Proved.**

```isabelle
theorem honest_precommits_agree:
  assumes "execution.reach tinit (tstep f False) st"
    and "i < 3*f+1" "i ∉ corr st" "(i, r, Some v) ∈ precommits st"
    and "j < 3*f+1" "j ∉ corr st" "(j, r, Some w) ∈ precommits st"
  shows "v = w"

theorem losing_layers_sealed:
  assumes "execution.reach hinit (hstep f) x" "dec (ps (fst x) q) = Some (r', w)"
    and "(i, r, v) ∈ snd x" "v ≠ w"
  shows "card {j. j < 3*f+1 ∧ j ∉ corr (fst x) ∧ seed_out x j r} ≤ f"
    and "card {j. j < 3*f+1 ∧ (j ∈ corr (fst x) ∨ seed_out x j r)} ≤ 2*f"
```

- `honest_precommits_agree`: honest non-nil precommits of one round are for one value (from `inv_pcpolka` and `no_two_polkas`). `history_agrees` extends it to precommits sent while honest by a seat corrupted later.
- The instance runs on the Tendermint system extended with the history of precommits sent while honest, because "sent while honest" cannot be read off the state after a corruption.
- A slot is a layer (dealer, round, value) of an honest dealer. `rk_shared` pairs seat j with every layer of round r once j's round-r seed is out, whatever j voted for. `rk_lvoted` pairs j with a layer only if j precommitted the layer's value.
- `seed_exposure_is_locked_vote`: the two sets are equal in every reachable state. This is the step the round-key report argued in words.
- `round_key_rule_b`: the construction satisfies every assumption of `release_on_locked_vote`; the interpretation `rk` is made.
- `losing_layers_sealed`: once an honest party has decided w, for an honest layer of round r and another value, at most f honest seats have their round-r seed out and at most 2f seats' shares are computable: below the threshold 2f + 1.
- `height_seed_exposes_losing_layer`: with one seed per height the six-round run exposes all four shares.
- `pad_sharing_hides_secret` (locale `round_pad`, any finite field, any n and t): for fewer than t known seats with arbitrary pads there, and the other pads uniform, the corrections together with P(0) are distributed as the corrections with an independent uniform value.

**Not proved.**
- The random-oracle step: pads of unpublished seeds are uniform until the adversary queries the seed.
- An adaptively growing set of known seats.
- The composition: sealing key from P(0), the AEAD, and a hybrid over honest dealers and rounds ending in `sealed_once_decided_otherwise`.

**Found in the code.** Each layer carries a tag H(salt, …, share_k) over every seat's share, and the salt is the dealer's own seed, public once the layer is sent. So every share has a public hash, including those of seats whose seeds are unpublished. Only a random-oracle argument covers that; the information-theoretic theorem does not model the tags and the round-key report does not mention them.

## Build

persvati, Isabelle2026, lane-private session names with the theory lists of `ROOT` (the heap store is shared, so the workshop's own session names were not rebuilt by this lane):

```
A3F_A: theory A3F_A.Round_Pad 100% (32.420s cumulated time)
A3F_A: theory A3F_A.Route_M 100% (131.927s cumulated time)
A3F_A: theory A3F_A.Route_M_CCA 100% (12.305s cumulated time)
A3F_A: theory A3F_A.Tickets 100% (57.919s cumulated time)
A3F_A: theory A3F_A.Instances 100% (27.133s cumulated time)
Finished A3F_A (0:04:04 elapsed time, 0:01:22 cpu time, factor 0.34)
A3F_Coupling: theory A3F_Coupling.Round_Key 100% (46.689s cumulated time)
Finished A3F_Coupling (0:02:25 elapsed time, 0:01:26 cpu time, factor 0.59)
Finished at Tue Dec 22 01:23:23 GMT-5 2026
```

- `A3F_A` is every theory of `Consensus_Release_A` as now listed in `ROOT`. `A3F_Coupling` is every theory of `Consensus_Coupling` plus `Round_Key`, on the parent `A3_Base` instead of `Threshold_MLKEM_Release`.
- The built files are byte-identical to the workshop tree (md5 of all 17 top-level theories and `coupling/Round_Key.thy`).
- Log: `persvati:/home/ember/mdpool/isabelle/work/isa-consA3/main/build-f1.log`. Fork logs: `…/tickets/build-t11.log`, `…/roundkey/build-r3.log`.
- Not done: a build of `Consensus_Release_A`, `Consensus_Coupling` and `Function_Release` (whose parent is `Consensus_Release_A`) under their own names.

## Files

In `docs/papers/consensus-release/isabelle/`. Nothing is committed.

| File | Lines | Content |
|---|---:|---|
| `Route_M.thy` | 1505 | new: the game, the hybrids, `route_m_secure`, KEM probability bounds |
| `Route_M_CCA.thy` | 317 | new: single-key game, hybrid over encapsulations, `route_m_ind_cca` |
| `Tickets.thy` | 1057 | new: covers, labelled KEM, `leak_secrecy`, branch and ticket secrecy, `adj_leak` |
| `Round_Pad.thy` | 287 | new: `pad_sharing_hides_secret` |
| `coupling/Round_Key.thy` | 322 | new: the rule (b) instance |
| `Instances.thy` | 104 | one interpretation added (`ex_route_m`); it now imports `Route_M` |
| `ROOT` | | `Consensus_Release_A`: + `Route_M`, `Route_M_CCA`, `Tickets`, `Round_Pad`. `Consensus_Coupling`: + `Round_Key`. No other line touched. |

- `Round_Pad` sits in `Consensus_Release_A`, not in `coupling/`: it needs `Polynomial_Interpolation`, which `Consensus_Coupling` does not import.
- Every new locale has an interpretation: `ex_route_m` (three members over GF(3329), threshold two, member 2 corrupted), `ex_leak`, `ex_branch`, `ex_ticket`, `ex_round_pad`, `rk`. The primitives in them are trivial functions; they show consistency.

## Machines

- hbox: lane directory `/home/hbox/lanes/isa-consA3` (2.1 MB) and one heap `A3_Base` (31 MB). hbox's slots were held by Lean builds for over thirty minutes at a time, so the work moved to persvati.
- persvati: `/home/ember/mdpool/isabelle/work/isa-consA3` (1.9 MB) and one heap `A3_Base` (31 MB). Builds ran one at a time behind a lane lock.
- Stopped, each by its PID-file process group after reading its command line: on hbox the parent's m0 (1799448) and m3 (2205215), both only waiting for a slot, and the forks' r3 (2104412), r6 (2207254) and t3 (2207367); on persvati the parent's p5 (1617801) and p6 (1726998), each with a looping proof step, and fork A's t10 (1977319).
- Removed on persvati, created by this lane's attack test: `/home/ember/mdpool/pqtr-lanes/isa-consA3-xor` (8.8 MB), `target-isa-consA3-xor` (498 MB) and a 4 KB source file.
- Early on, two fork builds each rebuilt the shared `A3_Base` heap on hbox from their own copies of the base directory. Fixed by building against one directory.
