# Cold audit: the packed mode (PK) of `pqtr-mpc`

2026-12-22. Lane `pk-audit`. Target: `/Users/ember/dev/pqtr`, branch `dev`, `crates/pqtr-mpc` (`src/packed.rs`, `gs.rs`, `release.rs`, `guard.rs`, `protocol.rs`, `lib.rs`, `pool.rs`).

- **Tree audited:** an extracted copy of commit `2713488`. `crates/pqtr-mpc` is byte-identical from `e213b6d` through `caf32e2` (HEAD when this was written) [RAN `git diff --stat`].
- **Order of work:** I read the code and formed a view before I opened the builder's report (`docs/reports/pqtr-mpc-pk.md`).
- **Tags:** [RAN] a command whose output I read; [READ] code I read; [COMPUTED] a script of mine (a port of the crate's arithmetic), not the crate; [INFERRED] my reasoning.
- **Nothing in `/Users/ember/dev/pqtr` was modified.** Tests and mutations ran on a copy, on the build box, lane `pk-audit`.

## 0. Verdict

**Counts: P0 1, P1 4, P2 6.**

**"Can f Byzantine validators learn, bias or block a PK-generated key, or frame an honest validator?"**

| | Answer | Basis |
|---|---|---|
| Learn | **No attack found.** | Every value that leaves an honest party before the opening is masked with as many free coefficients as the adversary is missing; the opened t̂ is uniform given the public keys and the corrupt shares. I counted the degrees of freedom for each (§5). Nothing is proved, and the suite would not notice if two of the masks lost their degree (P1-4). |
| Bias or plant | **No.** | Five checks, each under a coin revealed after what it tests is fixed; ten targeted attacks of mine were all caught [RAN]. No check's outcome depends on a secret. Nothing aborts after t̂ is visible while corrupt plus late parties stay within f. |
| Block | **Yes, the release, as built (P0-1).** Generation cannot be blocked, but it can be delayed by f² aborted sessions that cost the adversary nothing (P1-1). | [RAN] at n = 100. |
| Frame | **Not by deviating alone.** An honest validator that finality reaches later than Δ is listed as slashed, by design (P1-2). | 100 fuzz sessions (the suite's 10, 90 of mine) never excluded or blamed an honest party [RAN]. |

**The one P0 is a decoder choice with a three-line fix, which I ran** (§1). The protocol's checks, its privacy arguments and its blame rules held against everything I tried.

## 1. P0

### P0-1. With every honest vote present, f corrupt validators block the release: some stay silent, the rest vote wrong

**Where.** `release.rs:127`:

```rust
_ => list_decode_columns(&xs, k - 1, &slots, &cols, votes.len().saturating_sub(self.f).max(k), &key_valid)
```

The list decoder is always asked for agreement `m − f`, as if f of the m votes present were wrong. When some corrupt validators are silent, fewer are wrong and more votes agree, but the decoder does not ask for that.

**The attack** [RAN `audit_release_blocked_by_silent_plus_wrong_within_f`]. Default widths at n = 100: f = 33, ℓ_s = 8, stored degree 40.
- All 67 honest validators vote. 6 corrupt validators are silent; 27 vote a wrong share.
- Unique decoding: 94 votes, radius ⌊(94 − 41)/2⌋ = 26 < 27. It fails.
- List decoding is asked for agreement 94 − 33 = 61. 61² = 3,721 < 94 · 40 = 3,760: no multiplicity exists, the list is empty, `ReleaseError::Uncorrectable`.
- 67 votes agree, and 67² = 4,489 > 3,760. The same votes decode at once when `list_decode_columns` is asked for 67 (the test does this and gets ŝ).
- The same happens with 5 silent and 28 wrong.
- **The silent ones need not even be silent at release.** A validator excluded during generation or during a refresh holds no share (`lib.rs` `GeneratedKey::shares`; `pool.rs` `install`). Six corrupt validators that get themselves excluded leave 94 holders for every key of the pool.

**Extent** [COMPUTED `gap.py`, a port of `gs_params` and `Params::packed`]. a silent, e wrong, a + e ≤ f, all honest votes present, not decoded by `release_attributed`:

| n | default (ℓ, ℓ_s) | blocked a | all decodable at the true agreement |
|---:|---|---|---|
| 10, 16, 31, 64, 200 | | none | |
| 100 | 12, 8 | 5, 6 | yes |
| 500 | 48, 32 | 27 to 29 | yes |
| 1000 | 96, 64 | 49 to 62 | yes |
| 2000 | 192, 128 | 97 to 125 | yes |

Only n = 100 was run in Rust.

**Consequence.** The key of that slot is never released, and no voter is named. It costs the adversary nothing at release time.

**Fix, run** [RAN, switch `fix_release` in `mutations.diff`]. Ask for the smallest agreement the decoder can handle among the votes present:

```rust
let floor = m.saturating_sub(self.f).max(k);
let min_agree = (floor..=m).find(|&a| gs::gs_params(m, k - 1, a, 24).is_some()).unwrap_or(floor);
```

- With it, nothing is blocked for 0 to 12 silent at n = 100, and the suite's release tests pass.
- It decodes whenever (votes that agree)² > m · D_s at multiplicity ≤ 24. With all honest votes present that always holds, by the rule `with_widths` already enforces.

**The paper** (`papers/threshold-mlkem/main.tex`, "Packed") says "Fewer wrong votes need fewer votes". As built that is false in the window above.

## 2. P1

### P1-1. f² aborted sessions for free: nobody is excluded, nobody is slashed, and each abort puts the whole session on the chain

**Where.** `protocol.rs:1395` (a message only its sender presents makes a disputed pair, no blame); `lib.rs:372-385` (a party is excluded only when it is in more pairs than there could be corrupt parties).

**The attack** [RAN `audit_free_aborts_by_disputed_pairs`, n = 10, f = 3]. In each attempt one corrupt party withholds its deal from one honest party it has no dispute with yet.
- Result: 9 aborted sessions, then one that completes. Excluded: none. Slashed: none. Pairs: 9.
- In general each corrupt party can be in f pairs without exceeding the bound: f² free aborts. That is 1,089 at n = 100 and 443,556 at n = 2000 [INFERRED from the rule; only f = 3 was run].

**Cost of one abort** [RAN `mpc_bench --n 100 --packed --keys 96 --cheat`]. Every party posts its seed, inbox and outbox. Chain bytes per validator per key rise from about 0.25 kB to 8.9 kB over the two attempts: about 80 MB on the chain for one aborted session of 96 keys.

**What the builder and the paper say.** The attempt bound (f + 1)(f + 2) + 8 and "re-runs quadratic in f" are stated. That the quadratic part is free of any penalty, and its chain cost, are not.

**Fixes** (ember's decision; each changes who can be blamed for what).
1. Answer a complaint inside the session: the recipient complains on the chain in the next round, the sender must post the message there, and the session goes on. A withheld message then costs one chain post and no re-run.
2. Player elimination of both members of a pair bounds the aborts by f. The paper rejects it because the honest member loses its shares; with P0-1 fixed, release tolerates that for small numbers only.

### P1-2. An honest validator that finality reaches later than Δ is listed as slashed, and one such validator forces the chain fallback for everyone

**Where.** `packed.rs:1534-1544` (`chain_open`: no authentic opening, or no coin reveal, puts a member in `slashed`); `packed.rs:1228-1232` (the claim coin is revealed only by a party that has erased); `protocol.rs:1909-1920`.

**Evidence.**
- The builder's own test asserts it: `tests_packed.rs:949`, `late.is_subset(&out.report.slashed)`.
- My fuzz [RAN `audit_fuzz_with_late_parties`]: 45 sessions with one late honest party; it was listed in all 45.
- `RunReport::slashed` is documented as "parties with slashable evidence" (`lib.rs`).

**Reading.**
- Under the stated assumption (Δ exceeds the time finality takes to reach every honest party) this never happens, and Byzantine validators alone cannot cause it.
- Whoever can delay one honest validator's view of the chain by Δ gets that validator listed, at no cost. The claim coin needs every member's reveal, so the same single delay also sends every member's opening to the chain (n · 768/ℓ field elements per key).

**Fix.** Do not treat a missing opening or a missing claim-coin reveal as slashable; list it separately as "absent". Only a wrong claim value and a king's wrong post are evidence of deviation. The fallback on a missing reveal has to stay: a coin taken from a subset of the reveals could be ground by choosing who reveals.

### P1-3. PK cannot meet `pre_open_static` as the proof lane states it: the opening is hash-committed before the simulator switches keys

**Where.** `packed.rs:1223`: in `Round::Commit`, before any coin, every party posts `SHA3(tag, session, who, salt, blind share, t̂ shares)`.

**The gap** [INFERRED].
- The adaptive proof's simulator runs the session honestly and switches to the ideal key at the opening (`L4-crypthol-games/report-isa-adaptive.md` line 11: "seeds, signatures, commitments ... need no programming"). That is true of the unpacked protocol, which commits to nothing that depends on t̂.
- In PK the honest run's view already holds commitments to the honest parties' shares of the *run's* t̂. The simulated opening must be shares of the *ideal* key's t̂ that open those same commitments. For a fixed hash function that is impossible.
- The other t̂-dependent value posted before the opening, the fingerprint, is fine: the simulator sets the blind share to (posted fingerprint) − (combination of the new shares). The hash is the one binding item.

**Consequence.** No attack. The obligation is false as an equality of distributions and needs one of:
- the hash as a programmable random oracle (the 22-element salt gives the entropy; for a quantum adversary this is an adaptive-reprogramming step and must be stated as such);
- an equivocable commitment in its place.

The builder's §2.3 names two things the interface lacks for PK (an error term, an active adversary). This is a third. The paper says correctly that nothing about PK is proved.

### P1-4. The suite does not notice ten broken checks; the tests that do are in this lane

All 68 tests of the builder's suite pass under each of these mutations [RAN, full suite per mutation]. Each is one switch in `mutations.diff`, selected by an environment variable, so all ran from one build. The code is right today in all ten places. The point is that with no proof the tests are the evidence, and they are blind here.

| Mutation | What breaks | Test of mine that fails under it, and passes on the real code |
|---|---|---|
| square weights γ all 1 | two wrong roots with errors +d and −d give bits outside {0, 1} | `audit_cancelling_square_errors_are_caught` |
| spare rows left out of the square check | a collector posts any square for a spare row | `audit_wrong_spare_square_is_caught` |
| public-data weights g all 1 | U·C = 1 + e and 1 − e on two rows | `audit_cancelling_root_product_errors_are_caught` |
| storage weights θ (rows of a tile) all 1 | a king shifts two reduced rows by +5 and −5 | `audit_cross_row_cancellation_in_a_tile_is_caught` |
| storage weights ψ (keys) all 1 | a king shifts two stored columns by +5 and −5: a public key without its secret key | `audit_cross_column_cancellation_is_caught` |
| fingerprint weights η all 1 | a party opens t̂ shares shifted by +1 and −1 and they pass as authentic | `audit_cancelling_shift_of_committed_t_hat_is_dropped` |
| stored columns read at the honest-fixed degree, not D_s | stored blocks of degree D_s + 2: release breaks | `audit_stored_column_above_its_degree_is_caught` |
| the fallback accepts an opening that is not the committed one | one party changes t̂ on the fallback path | `audit_fallback_ignores_an_opening_that_is_not_the_committed_one` |
| square masks of degree 0 instead of 2D − ℓ | one unknown per row: a collector can solve for it and read x² as a polynomial, which gives every sign of a row up to one common sign [INFERRED] | `audit_square_masks_are_of_full_degree` |
| t̂ re-randomisers of degree 0 instead of D_c − ℓ | one unknown per row of the opened t̂; part 1 of the builder's own test shows that one further share of such a product fixes every sign of a row [INFERRED] | `audit_re_randomisers_are_of_full_degree` |

- **Why the suite misses the first six.** Its "coin in advance" tests show that the weights are secret until the values are fixed. No test shows that the weights differ per row, per tile or per key, which is what makes one combination test many relations.
- **Why it misses the last two.** `square_shares_to_a_corrupt_collector_are_masked` tests that single values are uniform (half are non-residues, `tests_packed.rs:815`). `products_with_public_interpolants_leak…` asserts degree *at most* D_c − ℓ (`tests_packed.rs:547`), though its comment says "exactly". Neither sees a mask with one free coefficient.
- Killed by the suite: tile weights τ all 1 (by the kernel-shift test), claim weights all 1 (by the lying-king test).
- Two more mutations pass every test and are harmless in my reading: the complaint flag ignored in the packed check (a missing message is read as zeros and fails a check anyway), and the claim coin revealed without having erased (the coin says nothing about t̂).
- **Fix.** Add the ten tests (`audit_tests.rs`; they use the suite's own helpers, made `pub(crate)`).

## 3. P2

**P2-1. The list decoder throws away the true candidate when one wrong vote hides in its combination** (`release.rs:215-239`) [READ, INFERRED].
- One base-field combination of the rows is list decoded. A wrong column agrees with the true combined codeword with probability 1/3329; then it is in the agreeing set, a row check fails, and the candidate is dropped (`continue 'candidate`). Eight draws.
- With e wrong columns in independent directions a draw fails with probability about e/3329: 1 % at n = 100, 18 % at n = 2000. All eight fail with probability about 10⁻¹⁶ and 1.2 · 10⁻⁶.
- The weights are local, so the adversary cannot aim; a second call succeeds. Not run.
- Fix: on a row mismatch remove that column from the agreeing set and go on while enough remain.

**P2-2. Stated release limits and admitted widths do not match the decoder's multiplicity cap of 24** [COMPUTED `cap.py`].
- With f wrong votes the decoder needs 96 of 100 and 1,904 of 2,000 votes, not 95 and 1,891 (report §5.4, tagged INFERRED there; paper "Packed"). At 95 and at 1,903 the inequality holds but needs multiplicity 30 and 26.
- `with_widths` admits (200, 24, 24) and (200, 32, 24): the inequality holds, no multiplicity up to 24 exists, and f wrong votes among all 200 are not decoded. Of 492 admitted pairs at ten sizes, those two.
- `Params::packed(n)` is `None` for 3074 ≤ n ≤ 3328 (n + 256 > 3329) instead of falling to a narrower width.
- Fix: let `with_widths` call `gs_params(n, D_s, n − f, cap)`; state limits from the same function.

**P2-3. Release with honest votes missing** stays limited after the fix of P0-1: it needs (agreeing votes)² > m · D_s. This is the builder's open item 6; anchors remove it.

**P2-4. Release guard** (`guard.rs:84`) [READ].
- A last record of full length with a bad checksum is taken for a torn write and truncated away. A record that was synced, signed under, and later damaged on disk is forgotten the same way, and the validator may then sign another outcome at that height. Safer: only a short tail is torn; a full-length bad record stops signing.
- The guard is not wired into anything (the builder says so).

**P2-5. Erasure in a deployment** [READ].
- A party's stored messages are erased by the harness (`Net::forget_erased`, `protocol.rs:1806`), not by `Party::erase`. They include the dealers' stream seeds. A node built on `Party` has to do the same.
- Refresh sessions do not erase (the builder says so). A refresh also drops the shares of every excluded holder, which feeds P0-1.
- The session identifier, and with it who is collector and king, comes from the driver's local randomness. Corrupt collectors and kings break nothing in my reading, so this is a liveness matter only; a deployment must take it from the chain.

**P2-6. Measurements: what the numbers leave out** (§4).

## 4. Measurements

**Reproduced** [RAN `mpc_bench --n 100 --packed --keys {12, 96} --detail`]:

| | report | this run |
|---|---:|---:|
| 12 keys: sent per validator per key | 9,371 B | 9,370.8 B |
| 12 keys: chain per key | 193 kB | 193,451 B |
| 96 keys: sent per validator per key | 4,514 B | 4,513.7 B |
| 96 keys: chain per key | 25.3 kB | 25,260.5 B |
| release, 33 wrong of 100 | all 33 listed | all 33 listed |

**Checked by arithmetic** [INFERRED from the layout]:
- Roots: 6,144 rows · 2 elements · 99 recipients · 1.5 B / 1,200 = 1,520.6 B. Matches.
- Signed roots: 673 · 3,345 B / 1,200 = 1,876 B. Matches.
- The split of a round's bytes sums to the total; the deal breakdown sums to the measured deal bodies within 1.3 B.
- Field elements are charged 12 bits, rounded per message; Merkle paths, signed roots and every chain post are counted; a message to oneself is not.

**The accounting is honest for an honest run. What it leaves out:**
1. **Chain posts other than roots carry no authentication bytes.** 817 of the 1,490 posts of a session at n = 100 are charged their body only. If the chain authenticates a post with a signature of its own, that is another cost per post; the report's proposal to drop root signatures rests on the same assumption.
2. **Aborts.** The headline is one clean session. P1-1 gives the adversary f² sessions at about 80 MB of chain each (96 keys, n = 100) for nothing.
3. **The fallback.** One corrupt party per session can force it, at the price of being listed: about 10 kB per key on the chain at n = 100.
4. **The mean hides the largest sender**: 18.2 kB per key against 9.4 at 12 keys, 12.4 against 4.5 at 96 keys, and 10 times the mean at n = 2000 (the report gives the last).
5. **Latency.** 23 rounds, each needing chain order, plus Δ. Not a byte count, and not measured.

**Not re-run:** n = 16, n = 2000, the unpacked figures, the model comparison.

## 5. What is solid

**Parameters and degrees** [READ, COMPUTED].
- Every posted degree is at most members − t − 1 after any number of exclusions (I checked 2D + 1 ≤ m, D_c ≤ 2f, D_s ≤ 2f with τ = max(t, ℓ − 1)). `opened` refuses anything higher.
- Default widths need multiplicity at most 4 at every n up to 3073.
- No padding slots: both widths divide 768.

**Coins** [READ]. All commitments are posted in `Commit`, with the opening commitment. Coin 0 is revealed after the roots, the storage returns and the commitments; each fold coin after that level's products are returned; the claim coin after the king's post. A withheld reveal aborts with blame before the check, and sends the opening to the chain after it. No coin can be ground.

**The five checks** [READ, RAN].
- Public data: U, C of degree < ℓ; U·C = 1 on live slots; C = 0 on dead slots. A collector has no freedom in which slots are dead or in the spare squares; the only freedom is the sign of a root, which it cannot correlate with the bit.
- Squares: every row, spare rows included, on every slot; the fold derives one product from the claim and takes the random pair as an extra group outside the sum.
- Storage: rows as sent equal rows as reduced on every slot; stored columns are the transpose; all three at their degree. Weights are a product of per-tile, per-row and per-key coins.
- Fingerprint and claim: committed shares lie on the honest polynomial; an opening is authentic only with both hash and fingerprint.
- Ten attacks of mine are caught on the real code with the right party blamed: the eight in the table of P1-4, the same cancellation across two tiles, and a level king that withholds its return.

**No selective failure** [INFERRED]. Every deviation I could construct adds a known offset to a linear relation; whether a check fails never depends on a sign of x. The one branch on secret-adjacent data (a perturbed square that becomes a non-residue or zero) depends on x², which is public by design.

**Privacy, by counting free coefficients** [INFERRED].
- Square share x² + Z·r to a corrupt collector: r has 2D − ℓ + 1 − t coefficients the adversary lacks, exactly the dimension of degree-2D polynomials with given slots and given corrupt values. All 2^ℓ sign patterns of a row stay consistent with its view.
- Masked rows at a storage king, masked products at a level king: masks of full degree D_c and 2D.
- Storage openings: the blind tile hides the three polynomials; the slot values revealed are ℓ + ℓ_s − 1 independent combinations of a uniform ℓ_s × ℓ blind.
- Final openings of the square check: blinded by the random pair; the product's non-slot part by the double sharings.
- t̂: the re-randomiser has τ + ℓ − 1 − t unknown coefficients, exactly what t̂ has beyond its slots and the corrupt shares.
- Stored blocks: f free coefficients, privacy f whatever the session's t.
- Seeded dealing: the polynomial is defined by stream values at D + 1 − (fixed slots) recipients; a recipient's seed is independent of the others' (computational).

**Nothing aborts after t̂** [READ, RAN]. Openings, the claim coin, the claim value and a king's post leave only a party that has erased. A silent or lying king, withheld or wrong openings, wrong claim values, a withheld coin: one attempt, the same key, the deviators listed. `InsufficientRows` is decided before the erasure and cannot be forced. `OutputUndecodable` needs more than f corrupt plus late.

**Blame and exclusion** [RAN].
- 100 fuzz sessions (n = 10, 13, 16; both dealing modes; f faulty, in 45 of them one is a late honest party): 217 aborted attempts in my 90; excluded ⊆ corrupt, every pair has a corrupt member, every key valid with libcrux.
- Exclusion only of corrupt parties is what keeps the session's privacy bound t = f − (excluded) right. It rests on reliable delivery between honest parties.

**Release attribution and evidence** [READ]. Wrong voters are named only on 2f agreeing votes; evidence needs 2f witnesses on one polynomial that passes the key check. A wrong polynomial with the right slots agrees with at most f − 1 honest votes. I found no way to name an honest voter.

**Refresh** [READ]. The mask vanishes on all ℓ_s slots, has f free coefficients, and its check reads every slot.

**Robustness to malformed input** [READ]. Every body length, post type, announce encoding and canonical-form condition an honest party reads is checked before indexing; I found no panic reachable from a corrupt party's traffic.

## 6. What I did not check

- **n = 2000**, in tests or in measurements. P0-1 beyond n = 100 is computed, not run.
- **The builder's 33 mutations** were not re-run. Mine are different ones.
- **`gs.rs` as an algorithm**: I read it and ran its tests; I did not verify that the list is complete for adversarial inputs.
- **The unpacked protocol, resharing, the beacon, `bft.rs`** beyond `release_attributed` and `InvalidShareEvidence`.
- **`ring.rs`** (NTT, matrix layout) beyond the libcrux interop that the tests perform on every generated key.
- **Side channels and timing.**
- **Privacy** is argued above, not proved or tested statistically; in particular the Goyal–Song openings in packed form.
- **The Isabelle theories**; I read two of the lane's reports for the interface only.
- **`docs/carbon-mining.md`** and the prototype in `packing-study/proto/`: not read, not run. I read the study's report §1, §3, §6.
- **A real transport**: the chain, Δ, delivery and finality are the simulation's.
- **P2-1** is analysis only.

## 7. Files

In `/Users/ember/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/pk-audit/`:
- `audit.md`: this file.
- `audit_tests.rs`: 15 tests, to be placed as `crates/pqtr-mpc/src/tests_audit.rs` (`mod tests_audit;` in `lib.rs`; the helpers of `tests_packed.rs` it uses must be `pub(crate)`). 14 pass on the real code; `audit_release_blocked_by_silent_plus_wrong_within_f` fails until P0-1 is fixed.
- `mutations.diff`: against `crates/pqtr-mpc/src/`. The switch `crate::mutant(name)` reads `PK_MUT`; 14 mutations and the fix `fix_release`.
- `audit-run.sh`: `bash audit-run.sh <test filter | ALL> [mutation ...]` (ALL: the builder's 68 tests).
- `gap.py`, `cap.py`: the two scans of §1 and P2-2.

**Runs** [RAN, on the build box through `~/tools/pqtr/pqtr-remote hbox pk-audit --repo <copy>`]:

| Run | Result |
|---|---|
| builder's suite, unmutated | 68 passed |
| builder's suite under each of 14 mutations | 68 passed under 12; under the other two (τ all 1, claim weights all 1) one of its 31 packed tests fails |
| audit tests, unmutated (15; the fuzz run on its own) | 14 passed, 1 failed (P0-1) |
| audit tests under each of the 10 mutations of P1-4 | exactly the named test fails (and P0-1) |
| audit release tests with `fix_release` | 5 passed, nothing blocked |
| fuzz with late parties | 90 sessions, passed in 55 s |

The copy and its build are in the session scratch directory and in `/home/hbox/lanes/src-lanes/{pk-audit,target-pk-audit}` on the build box (62 MB).
