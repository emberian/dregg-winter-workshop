# Cold audit: `crates/pqtr-tske` at commit 0788746 (branch dev)

21 December 2026. Target extracted with `git archive 0788746` into `scratchpad/tske-audit/src`, built there with `CARGO_TARGET_DIR=scratchpad/tske-audit/target`. `~/dev/pqtr` was not touched. My own probes are in `src/crates/pqtr-tske/src/tests_audit.rs` (added to my copy only, with one `mod` line in my copy's `lib.rs`), and the scripts are in `scratchpad/tske-audit/scripts/` (`mut.py`, `num.py`, `s1.py`). Outputs: `mut.out` (mutations against the crate's own tests) and `mut-audit.out` (the same mutations against my probes).

Tags: **[READ] file:line**, **[RAN] command → output**, **[INFERRED]** my own reasoning. I formed the view in §1–§3 from the code, ENP24 and the lane documents before I read `docs/reports/pqtr-tske.md`. §5 checks the report's claims.

**Counts: P0 0, P1 1, P2 8.**

---

## 0. The answer

> Can 2f colluding validators learn an unreleased slot key, and can f Byzantine validators bias a key, block a release, or frame an honest validator?

- **2f colluders, all validators dealing.** No, for n ≤ 105. Their pooled view fixes nothing beyond each dealer's (t_i, v_i). [READ dkg.rs, validator.rs; INFERRED, §3.1] The key then rests on one honest dealer's Module-LWE instance with 256 projection hints. The estimator puts that at 129.9 Core-SVP bits using the isotropic hint bound, which is a heuristic and not a reduction for CBD secrets.
- **2f colluders, n ≥ 106. Yes, with a probability that the code does not bound.** At this q, `Setup::new` rejects every roster with n ≥ 106 in which all validators deal. The only configurations it admits use a dealer committee of at most 50 at n = 106, and at most 36 for n ≥ 200. That is always ≤ 2f. A 2f coalition that contains the committee knows every slot key of the pool before release.
  - Fixed coalition, random committee: 2^-20.1 per pool at n = 2000 with D = 34 (≈ 800,000 pools for even odds); 2^-21.6 at n = 1000.
  - A coalition formed or bribed after the committee is public: certain.
  - Same mechanism, f Byzantine only: 2^-54.8 per pool at n = 2000 if corruption is static. Certain under adaptive corruption, because 36 ≤ f for every n ≥ 109.
  - Details in P1-1.
- **f Byzantine bias a key.** Only by choosing which of their own phase-1-fixed contributions stay in: at most 2^{f_D} candidate keys, where f_D is the number of corrupt dealers. Every candidate is the honest sum plus a shift the adversary already knows, inside the inflation bound. This costs no secrecy and no correctness. [INFERRED, §3.2] No trapdoor: t is a sum of the t_i, each tied to shares committed before any t is visible. [READ dkg.rs:792–800, 703–711]
- **f Byzantine block a release.** No path found. Every honest share verifies against Psi. Psi is pinned at ≥ 2f+1 honest points, and the rebuild path cannot stall with ≤ f corrupt seats. [INFERRED, §3.3] At n = 3f+1 there is no slack: one crashed honest validator plus f silent ones blocks the release. That is inherent to degree 2f, and the report states it.
- **f Byzantine frame an honest validator.** No path found:
  - the generation verdict (complaints, answers, fingerprint complaints, rebuild);
  - `BadRelease`, `LosingRelease`, `EarlyRelease`, `DoubleVote`.

  Relabelling an honest release (block, slot) or vote (round) breaks its signature. [RAN `tests_audit::audit_relabelled_honest_release_is_not_evidence`, `audit_votes_bind_the_round_and_early_needs_a_certificate` → ok] The crate's own tests would not notice if those bindings were removed (P2-1).

---

## 1. Findings

### P1-1. Above n = 105 the parameter set admits only committees smaller than 2f+1, and `Setup` admits any committee, down to one dealer

**What the code does**
- [READ params.rs:126] `Setup::new` rejects a roster when `inflation_bound(dealers.len(), f) > NOISE_CAP`.
- [READ params.rs:88–89] `inflation_bound` assumes `bad = f.min(dealers - 1)`, so at least one dealer is honest.
- [READ params.rs:109–112] The only other dealer checks: the list is non-empty, sorted and in range. Nothing requires `dealers.len() > f` (one honest dealer guaranteed) or `> 2f` (the 2f-privacy the module comment advertises in lib.rs:1–4).

**What I ran** [RAN `cargo test --release -p pqtr-tske --offline -- tests_audit --nocapture`]
```
n=7, dealers=[0]: admitted = true
n=7, dealers=[0,1] (= f): admitted = true
largest n with all validators dealing: 105
n=106 all dealing: Some(Inflation)
n=106 f=35 2f=70: largest admitted committee Some(50)
n=200 f=66 2f=132: largest admitted committee Some(36)
n=1000 f=333 2f=666: largest admitted committee Some(36)
n=2000 f=666 2f=1332: largest admitted committee Some(36)
```

**Consequence**
- The crate's own n = 2000 measurement uses `dealers = 34` [READ tests_measure.rs:142; research/measure-n2000.out]. 34 is the spec's "f+1 committee" size at n = 100 (L6 spec l.262). At n = 2000 it no longer guarantees an honest member.
- Probability that the whole committee falls inside a fixed coalition [RAN `python3 -I scripts/num.py`]:
  - 2f coalition: 2^-20.1 (n = 2000, D = 34), 2^-21.6 (n = 1000, D = 36), 2^-24.3 (n = 200, D = 36).
  - f coalition: 2^-54.8 (n = 2000, D = 34).
- The committee is public from `sample_dealers` before generation, so an adaptive or bribing adversary needs only ≤ 36 seats, which is fewer than f.
- `Setup::new(…, dealers = vec![0], …)` succeeds. One dealer then knows every key of the pool, and nothing in the type or the setup id records that the effective threshold is 1.

**What the report says and does not say**
- It states the trade-off [READ report §0 "With a dealer committee smaller than 2f+1", §2.3 "Committee dealing"].
- Its headline answer leads with the all-dealing case. It does not say that all-dealing is unavailable for n ≥ 106, and so does not say that 2f-privacy is unavailable at every size it measures above 100.

**Fix**
- Have `Setup::new` require `dealers.len() >= 2f+1` by default.
- Admit smaller committees only through an explicit mode that stores the effective privacy threshold (|D| colluders) and the static-corruption assumption in `Setup` and in `Setup::id`.
- Reject `dealers.len() <= f` outright.
- To get 2f-privacy at n ≫ 100, one of these is needed:
  - a larger q with k = 5;
  - a tighter shortness bound (see P2-4: the achievable norm under grinding is about 110, against the proven 352);
  - the beacon-sign combination (spec O3), which the report correctly shows helps only for more than about 179 corrupt dealers.

### P2-1. The crate's tests do not pin the signature bindings that make evidence unframeable

I applied each mutation in my copy, ran the crate's own relevant tests (`tests_bft::`, `tests_release::corrupt_release`, `tests::honest_generation`, plus targeted ones), and restored the file (byte-compared). [RAN `python3 -I scripts/mut.py <src>` → `mut.out`]

| mutation | crate tests | consequence if it shipped |
|---|---|---|
| M1 `Release::digest` omits `block` (release.rs:64) | SURVIVED (6 pass) | anyone relabels an honest release's block → `LosingRelease` against an honest seat |
| M2 `Release::digest` omits `slot` (release.rs:62) | SURVIVED | relabel slot → `BadRelease` against an honest seat |
| M5 `Cert::verify` counts one seat's repeated vote (bft.rs:206–216) | SURVIVED | one Byzantine seat forges a "quorum" cert → false decision, `LosingRelease` framing |
| M6 `Vote::digest` omits `round` (bft.rs:91–106) | SURVIVED | honest votes replayed into other rounds → `DoubleVote` framing, forged certs |
| M11 `LosingRelease` drops `cert.decides` (bft.rs:297) | SURVIVED | any fabricated block convicts an honest release |
| M12 `EarlyRelease` drops `cert.decides` (bft.rs:309) | SURVIVED | same, for early releases |
| M13 `combine` skips `key_valid` (release.rs:181) | SURVIVED | (reachable only if verification is broken) |
| M14 `Setup::new` skips the inflation check (params.rs:126) | SURVIVED | rosters whose aligned worst case breaks decryption are admitted |
| M18 rebuild skips the degree test (dkg.rs:921) | KILLED by `wrong_or_missing_release_fingerprints_are_rebuilt` | |

The code is correct on all of these. The tests would pass on a broken implementation, though. `losing_and_early_releases_are_evidence_and_honest_releases_are_not` tries honest releases only against genuinely decided blocks with their real labels, and `a_certificate_below_quorum_releases_nothing` uses distinct votes.

My five probes kill M1, M2, M5, M6, M11, M12 and M14. [RAN `python3 -I scripts/mut.py <src> M1 M2 M5 M6 M11 M12 M14` with the filter set to `tests_audit::` → `mut-audit.out`, plus `mut-audit-m11.out` after a probe fix; §4 has the lines] Suggested fix: move those probes into the crate.

### P2-2. Honest shares become public whenever a private opening is late or forged, and the code keeps the first opening it receives

- [READ validator.rs:334–337] `receive` keeps the first opening per dealer (`or_insert`) and trusts its `dealer` field.
- [READ validator.rs:343–353] `complain` lists that dealer as `missing` if the stored opening is not committed.
- [READ validator.rs:358–368] The honest dealer then posts the receiver's shares on the board.

**Effect.** [RAN `tests_audit::audit_forged_first_opening_publishes_an_honest_share` → `seat 1 complaint: Some(([0], 0))`, `honest seat 1's shares from honest dealer 0 are on the board: true`]
- One garbage opening delivered first in an honest dealer's name puts an honest receiver's share from an honest dealer on the public board.
- So does an honest opening that arrives after the Complain phase opens.
- One such share per honest dealer gives a 2f coalition its (2f+1)-th point on every honest contribution, so it gets the key.

**Model.** The simulator blocks this (sim.rs:167–172, "Private channels are authenticated"). The report's §7.6 lists synchrony only as a liveness and exclusion risk. The privacy consequence is not stated anywhere.

**Fix**
- Keep every opening received per dealer and pick the first *committed* one at complaint time. A forged opening can never be committed: the leaf binds dealer, receiver and slot (dkg.rs:308–327).
- State that 2f-privacy needs timely private delivery.
- The robust fix is the report's own §7.4 remedy: encrypted shares on the board in phase 1. It also closes the bias.

### P2-3. `decide` releases or erases by height only, across every held book; `add_pool` keeps shares of past heights

- [READ bft.rs:739–756] Every book's `slots_of_round(block.height)` is released or erased, with no check that `book.setup.chain_id == self.chain.chain_id` or of the epoch.
- A node holding pools of two epochs or chains that reuse round numbers would release (h, X) of the other pool on this chain's decision. It would then be convicted by `LosingRelease` on the other chain, and that pool's slot would be exposed.
- [READ bft.rs:394–397] `add_pool` never erases slots at heights already decided, so a late-added pool keeps losing-outcome shares indefinitely.

**Fix.** Filter books by chain and epoch in `decide`, and erase decided heights in `add_pool`.

### P2-4. The ENP24 Lemma 2 range gap is a proof gap. I did not find an exploit, and the proven bound is very loose

- [READ ENP24 §6 Lemma 2] The lemma needs b ≤ q/(82n). That means q ≥ 2^24.8 here, and q = 2^19.49 (the report concedes this in §7.1).
- My view, formed independently; it matches the report's sketch and closes its third case [INFERRED]:
  1. Any coordinate with |x_c| > 2T (T = 897, since every |v_r|² ≤ BV2) makes each row small with probability ≤ 1/2. Condition on the rest of the row: u, u+x_c and u−x_c cannot both be within T of 0. That gives 2^-256 overall.
  2. So ‖x‖_∞ ≤ 2T and ‖x‖² ≤ 2048·(2T)² ≈ 6.6e9.
  3. A row wraps mod q only if its integer sum reaches q − T. By Hoeffding that has probability ≤ 2^-58.3 per row. [RAN `num.py` → `log2 Pr[row wraps] <= -58.3`] So wrap-around cannot supply the 230+ small rows the adversary needs, and the integer lemma governs.
- One caveat on the integer lemma's constant. For spread-out x, a row exceeds ‖x‖/2 with probability about 0.4795, not 1/2. The Binomial tail is then 2^-129.4 instead of the 2^-141.3 that `params.py` prints. [RAN `num.py`] It is still past 128, but the margin is smaller than printed. I did not read Ngu22's proof.
- **What a grinding dealer actually gets.** R comes from the dealer's own root, so it can be resampled for free. A chi-square estimate puts the pass probability at 2^-17 for ‖x‖ = 100, 2^-32 at 110, 2^-49 at 120 and 2^-102 at 150. [RAN `num.py`] The achievable contribution is about 110 against BETA_D = 352.2. This is not a security problem: correctness uses the larger bound. It does mean most of the capacity cost in P1-1 comes from proof looseness.
- **Fix.** Write the three-case argument into the report. Consider a sharper detection lemma (chi-square or Hanson–Wright for this R), which could lift the all-dealing ceiling well above n = 105.

### P2-5. The `beacon` doc comment is wrong, and the bias deserves its exact statement

- [READ release.rs:188–190] The comment says "the dealers fixed their contributions before any of them saw another's".
- Contributions are fixed in phase 1, but a corrupt dealer decides whether its contribution counts after every honest t_i and v_i is public:
  - post nothing in phase 2 (dkg.rs:683–685);
  - or decline to answer a complaint from a corrupt receiver in phase 4 (dkg.rs:778–781).
- **Quantified** [INFERRED]: one choice among ≤ 2^{f_D} public keys per *pool*, the same subset for every slot. f_D ≤ min(f, |D|−1): 2^33 at n = 100 with all dealing, typically about 2^11 for a 34-committee at n = 2000.
- Every candidate equals the honest sum plus an adversary-known LWE sample, so:
  - secrecy reduces to the honest t_H;
  - IND-CPA reduces to pseudorandomness of t_H;
  - the beacon stays unpredictable, because predicting it needs s_H;
  - the norm stays within `inflation_bound`, which already assumes worst-case alignment.
- **Fix.** Correct the comment ("contributions are fixed in phase 1; inclusion is chosen after phase 2").

### P2-6. The hint-leakage figure rests on a typical-case s1 and a Gaussian reduction applied to CBD

- [READ params.py:98–100] s1(RᵀR) ≈ (√256 + √2048)²/2 = 1876 is the Bai–Yin typical value.
- [RAN `python3 -I scripts/s1.py`] Over 300 sampled R, the mean is 1857, the s.d. 16.6 and the maximum 1918. Even mean + 20 s.d. (2190) gives an isotropic width of 0.650 against 0.678. The estimate is sound to within about one bit.
- ENP24's Theorem 7 has a factor 2 that `params.py` omits. ENP24 omits it too ("could be removed … using Theorem 2", ENP24 p. 32).
- The Hint-MLWE reduction assumes Gaussian secrets above smoothing, and the code uses CBD_2. The report says so (§7.2).
- **Fix (optional).** An honest dealer can compute s1 of its own R and resample above a threshold, which makes the bound hold by construction.

### P2-7. Board posts are unbounded

- [READ dkg.rs:739–790, 870–890, 913–926] `Complain.bad`, `FpComplain.bad` and `Reveal.openings` are iterated without limit, and each item costs a Merkle verification and FP·coords multiply-adds.
- [READ bft.rs:484–489] `Block.carried` takes every logged release of the previous height, including any number of validly signed junk releases from Byzantine seats.
- The report already lists griefing (§7.8) and unbounded vote storage (§7.7).
- **Fix.** Cap each list at its honest maximum: one opening per dealer, and a release only if it verifies and is the seat's first for that slot.

### P2-8. `inflation_bound` silently assumes an honest dealer

- [READ params.rs:89] `bad = f.min(dealers − 1)`. For |D| ≤ f the all-corrupt case is possible, and it exceeds the capacity: 36 × 352.2 = 12679 > 12538.
- This is moot once secrecy is gone, but it is a second place where the code depends on an assumption that P1-1 shows the configuration does not enforce.

---

## 2. Parameters and estimator instances

- **q = 737281**: 45·2^14 + 1 is prime and below 2^20, with 512 | q−1. [READ params.rs:20; the crate test `field_and_roots` checks this]
- **NOISE_CAP** [INFERRED, checked against params.py:107–133 and kem.rs:37–60, 97–123]:
  - The formula (1/4 − 2^-(dv+1))·q/τ uses τ = 13.78, a union bound over 256 coefficients at 2^-128.
  - The sub-Gaussian parameter of the noise is √(‖s‖² + ‖e‖² + 1). CBD_2's variance proxy equals its variance, 1, so this is correct.
  - The compression error ≤ q/64 is handled deterministically.
- **BV2, BETA_D, ETA_Y.** `cbd(3200)` is the difference of two sums of 3200 bits, standard deviation 40. [READ field.rs:189–201]
- **Estimator instances match the code** [READ `docs/c1/scripts/rerun/specs/tske_crate.json`, RAN listing]:
  - ciphertext: n = 1024, m = 1280, CBD2 secret and error (kem.rs:46–51, ETA = 2);
  - key, one honest dealer: n = m = 1024, CBD2 (validator.rs:89, ETA = 2);
  - the two hint instances use D(σ) for both s and e, because the hint is on the joint (s, e);
  - SIS uniqueness at norm 24131.
  - The out file has rows for all nine tags at q = 737281, and the lowest Core-SVP figure is 129.9 (isotropic, dual-hybrid). [READ `rerun/out/tske_crate.jsonl` tag list; ESTIMATES.md §5 l.142–147]
- **Not modelled, all conservative omissions:** compression of v in the ciphertext; that only one honest dealer's instance matters when the committee is all-but-one corrupt (the "one honest dealer" row is exactly that case).

---

## 3. What is solid (and why)

### 3.1 Generation privacy, given at least one honest dealer outside the coalition

- Each coordinate is shared at degree 2f.
- The three published polynomials:
  - g is masked by Σ_b z_b per functional row;
  - h_i is masked by mu per slot;
  - w reveals only ⟨ww, x⟩, which is public as w0.

  Restricted to the mask coordinates, their joint functionals have full row rank, so jointly they reveal nothing beyond (t_i, v_i). [READ dkg.rs:466–517, validator.rs:234–257; INFERRED]
- Leaves are salted per receiver and slot. [READ dkg.rs:308–327]

### 3.2 No trapdoor and no adaptive contribution

- A dealer's shares are bound by the phase-1 root, which hashes the dealer seat into every leaf, so a commitment cannot be copied.
- t_i and v_i are checked against those shares by a challenge derived from seed1 (every commit plus beacon1) and from the dealer's own (t, v).
- t and v are fully determined by the committed x and y, so the dealer has nothing to grind on except through its phase-1 root, which comes before seed1.
- The challenge is sound to about 2^-155 per attempt even without the beacon: plain Fiat–Shamir on the dealer's own commitment.
- The public key is Σ t_i and is never interpolated (the L20 P0-1 hole).
- [READ dkg.rs:329–336, 441–457, 677–721, 792–800]

### 3.3 Robust release verification

- The leaf (share, mask) is committed before rho2.
- A corrupt dealer cannot move Psi at one point, because at least 2f+1 honest receivers pin each h_i (a degree-2f polynomial) through `fp_complain`.
- A corrupt dealer that withholds or garbles h_i gets rebuilt. The rebuild uses only openings that are committed and pass the degree test. Off-polynomial committed shares pass that test with probability q^-8, because wg is drawn after the commitment.
- Every honest validator holds an opening from every qualified dealer, via its inbox or a board override, so `share_commit`'s `?` (validator.rs:393) never fails for an honest seat.
- [READ dkg.rs:824–945, release.rs:117–145; INFERRED]

### 3.4 No blame of honest seats in generation

- Each fault needs a committed opening that fails the dealer's own public checks, or a missing answer. An honest dealer's committed shares pass every check, and honest complainers only post openings that fail. [READ dkg.rs:737–801, 857–891]
- My only route to an honest share on the board is P2-2. That one publishes a share; it does not blame anyone.

### 3.5 Release timing

- Shares leave only in `Node::decide` (bft.rs:733–756), never at lock or precommit (bft.rs:681–686). That is L19 §2.1's rule for (h, X) keys.
- Losing outcomes are erased at the same moment.
- `Decided` needs a quorum certificate and the right parent (bft.rs:557–563).

### 3.6 Evidence

- Every evidence type checks a signature over a domain-separated digest that binds pool, slot, seat, block, cert and share; votes bind chain, kind, height, round and block.
- A conviction for a losing release needs a quorum certificate for a different block at the same height, which ≤ f equivocators cannot produce.
- [READ bft.rs:91–141, 193–225, 278–320; RAN my relabel probes → None]

---

## 4. Mutation lines (raw)

Crate tests (`mut.out`):
```
M1 release digest omits the block: SURVIVED | test result: ok. 6 passed
M2 release digest omits the slot: SURVIVED | test result: ok. 6 passed
M5 cert counts repeated votes of one seat: SURVIVED | test result: ok. 6 passed
M6 vote digest omits the round: SURVIVED | test result: ok. 6 passed
M11 LosingRelease accepts a block without a certificate: SURVIVED | test result: ok. 6 passed
M12 EarlyRelease accepts a block without a certificate: SURVIVED | test result: ok. 6 passed
M13 combine skips the key norm check: SURVIVED | test result: ok. 6 passed
M14 Setup skips the inflation check: SURVIVED | test result: ok. 3 passed
M18 rebuild interpolates openings without the degree test: KILLED by tests_release::wrong_or_missing_release_fingerprints_are_rebuilt
```
Audit probes (`mut-audit.out`, `mut-audit-m11.out`):
```
M1  KILLED by tests_audit::audit_relabelled_honest_release_is_not_evidence
M2  KILLED by tests_audit::audit_relabelled_honest_release_is_not_evidence
M5  KILLED by tests_audit::audit_cert_of_repeated_votes_is_rejected
M6  KILLED by tests_audit::audit_votes_bind_the_round_and_early_needs_a_certificate
M11 KILLED by tests_audit::audit_relabelled_honest_release_is_not_evidence
M12 KILLED by tests_audit::audit_votes_bind_the_round_and_early_needs_a_certificate
M14 KILLED by tests_audit::audit_setup_admits_committees_below_any_privacy_floor
```
The first M11 run survived: my fork block had the realised outcome. I changed it to outcome 1 and re-ran, and M11 is killed. All five probes pass on the unmutated commit [RAN → `test result: ok. 5 passed`].

---

## 5. The builder's report checked against the code

| claim (report) | verdict |
|---|---|
| §0 "up to 2f colluders learn nothing" with all dealing | Holds under §3.1, for n ≤ 105 only. The report does not say that the parameter set forbids all-dealing above 105 (P1-1). |
| §0 committee trade-off, 2^-54.8 at n = 2000 | Correct [RAN num.py]. The 2f-coalition figure (2^-20.1) and the adaptive case are not given. |
| §0 "one bit per dealer" | Correct and harmless (P2-5). It is per pool, not per slot. |
| §2.2 "no checked value can be chosen after its challenge" | Holds (§3.2). The beacons are not even load-bearing for soundness. |
| §2.2 Psi rebuilt from 2f+1 committed, degree-tested openings | Holds (§3.3). |
| §7.1 lemma gap, three-case sketch | Correct. The third case closes (P2-4). The printed 2^-141.3 tail is about 2^-129 for spread x. |
| §7.2 hint leakage heuristic | Matches the numbers; s1 checked (P2-6). |
| Parameter note: 129.9 / 140.2 / 391.9 Core-SVP | Matches `rerun/out/tske_crate.jsonl` and ESTIMATES.md §5 (§2). |
| §5 "25 of 25 mutations killed" | True for their 25. My M1, M2, M5, M6, M11, M12, M13 and M14 survive (P2-1). |
| §7.6 synchrony: only exclusion or rebuild at stake | Incomplete. A late opening also publishes an honest share (P2-2). |
| §8 "measure_n2000 with 34 dealers" | That configuration has neither 2f-privacy nor a guaranteed honest dealer (P1-1). |

---

## 6. What I did not check

- Ngu22's proof of Lemma 2, and the integer form of the lemma, which my P2-4 argument reduces to.
- Any QROM or Fiat–Shamir reduction; adaptive corruption beyond the committee observation.
- Exact decryption-failure probability (only the sub-Gaussian derivation).
- Constant-time behaviour; zeroisation beyond reading the `Drop` impls.
- `pqtr-core` internals (Merkle `Path::verify`, the ML-DSA wrapper, `body::seal`/`open`), apart from how they are called.
- The Tendermint harness's liveness, and the L19 six-round execution replayed against `bft.rs`. I relied on release-at-decide plus agreement, plus the crate's four-round replay.
- The full crate test suite. I ran only the tests named above: 6 bft/release tests as a baseline [RAN → `6 passed … 28.68s`], my 5 probes, and the mutation targets.
- The lattice estimator: I read its outputs and did not re-run it.
