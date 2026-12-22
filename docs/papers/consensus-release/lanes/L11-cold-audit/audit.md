# Cold audit of pqtr (pqtr-core, pqtr-sched, pqtr-mpc)

21 December 2026. Audited tree: `~/dev/pqtr` at commit b59803c, read-only. All runs were done in a copy at
`L11-cold-audit/repo/` with `CARGO_TARGET_DIR=L11-cold-audit/target`. Tags: [READ] file:line, [RAN] command and
output, [INFERRED] my own reasoning. Paths are relative to `~/dev/pqtr` unless they start with `L11-cold-audit/`
(this folder).

Summary: **0 P0, 5 P1, 10 P2.**

Nothing I found lets fewer than t members (construction A) or f parties (MPC, semi-honest) learn a key. The
serious problems are elsewhere:
- an accountability hole that lets a Byzantine member pass the vote check with a release that never opens and
  can never be slashed;
- decryption whose outcome depends on which releases arrive first, under a malicious sender;
- test suites in both crates that would still pass if the secrecy mechanism were removed entirely.

---

## P1 findings

### P1-1. A Byzantine member can make a release that passes the vote check but opens nothing, and no evidence type can slash it (pqtr-sched)

**Where.**
- [READ] `crates/pqtr-sched/src/schedule.rs:54-59`: the seed tree and the key tree are two independent trees.
  Nothing ties leaf i of one to leaf i of the other.
- [READ] `schedule.rs:257-266`: `Release::verify` accepts any index below `count`. It does not check the index
  against the registry's slot enumeration, and it does not check the key.
- [READ] `schedule.rs:335`: `FraudProof::verify` requires `self.0.path.index == self.1.path.index`.
- [READ] `envelope.rs:130`: `unwrap` also requires equal indices.

**Attack.** The member builds its seed tree in a different slot order from its key tree; for example, slot S goes
at seed index 1 and at key index 0. Every published key is genuine. When S finalizes, the member releases its
true seed for S with the seed-tree path at index 1.
- `Release::verify(c, S)` returns Ok, so the Keccak-only vote check (the chain's liveness coupling) accepts it.
- Decryption rejects it with `WrongIndex`.
- `FraudProof` returns `WrongIndex`, so no slashing is possible.
- A second variant puts a junk seed for S at the permuted index. The released seed then does not even generate
  the published key, and `FraudProof` still refuses.

The brief explicitly asked for this case to be provable: "A released seed whose regenerated encapsulation key does
not match the published one forms a fraud proof."

**Evidence.**
- [RAN] `cargo test -p pqtr-sched --test audit permuted` passes.
  - Test file: `L11-cold-audit/repo/crates/pqtr-sched/tests/audit.rs`, test
    `permuted_seed_tree_gives_valid_but_useless_release_with_no_evidence`.
  - It asserts that `release.verify == Ok`, that decrypt returns `Err(WrongIndex)`, and that
    `FraudProof(..).verify == Err(WrongIndex)` for both variants.

**Consequences.**
- Up to f Byzantine members can satisfy "a vote must carry the release share" while contributing nothing to
  decryption, without penalty.
- At n = 3f+1 with t = 2f+1, every honest member must then release.
- This is also where the code departs from the L4 modelling note (L4 report §5): "release must mean a seed with
  the committed public key". The code's vote check is a seed-hash check, not a key check.

**Fix.** Use either of these (I probed the first):
- Drop the index-equality requirement in both `FraudProof::verify` and `Access::unwrap`, and require only equal
  slots.
  - `unwrap` already compares the regenerated key with the cached key (`envelope.rs:133-136`).
  - An honest member has one leaf per slot in each tree, so it cannot be framed.
  - [RAN] With both index checks disabled in the scratch copy:
    - the permuted release decrypts (`left: Ok([98,105,100])`);
    - a new probe test `tests/probe.rs::fraud_without_index_equality` shows the junk-seed variant becomes
      provable fraud (`FraudProof::verify == Ok`);
    - `protocol.rs` still passes 7/7.
- Or use one combined leaf, `H("pqtr/v1/slot-leaf" ‖ S ‖ H(seed) ‖ H(pk))`. A release then carries `H(pk)` as
  32 extra bytes, and the Keccak-only check binds seed and key together.

Either way, add the hash of the slot enumeration to `Commitment` so that indices are canonical.

### P1-2. A malicious sender can make decryption succeed or fail depending on which t releases are used, and the result depends on release order (pqtr-sched)

**Where.**
- [READ] `envelope.rs:186-211`: `decrypt` reconstructs from the first t releases that unwrap, then opens the body.
  It never checks the remaining shares, so subset-consistency is never checked.
- The README admits the limitation (`crates/pqtr-sched/README.md:53-54`).
- The L4 agreement game (`Construction_A.thy`, `agreement_game`) excludes only "two different messages". It does
  not exclude "opens for one subset, fails for another".

**Evidence.**
- [RAN] `cargo test -p pqtr-sched --lib audit` runs the new test
  `envelope::audit::malicious_sender_makes_opening_depend_on_release_order`, added to the scratch copy of
  `envelope.rs`. It passes. With a 2-of-3 roster and one corrupted share:
  - releases {1,2} give "sealed bid";
  - releases {0,1} give `KeyCommitment`;
  - all three in order [0,1,2] give `KeyCommitment`;
  - all three in order [2,1,0] give "sealed bid".

**Why it matters.** The applications in the outline (sealed-bid batches, content-blind admission, an encrypted
mempool) need every node to reach the same accept-or-reject decision for a ciphertext.
- A bidder can craft a bid that opens or fails depending on which validators' votes arrive first.
- Because the bidder knows K, it can also reveal the bid later.

**Fix (FO-style, cheap).** Derive everything except K from K:
- the polynomial coefficients as `SHAKE256("pqtr/v1/coeffs" ‖ K ‖ D(header))`;
- the KEM coins per position as `SHAKE256("pqtr/v1/coins" ‖ K ‖ i ‖ D(header))`.

After reconstructing K, the opener recomputes all n shares and re-encapsulates every wrap, then compares the
result byte-for-byte with the ciphertext. Any inconsistency then rejects for every subset. Add the matching
"decrypt-or-reject agreement" game in Isabelle.

### P1-3. The "refusal with t−1 releases" tests only exercise a length check; removing all secret sharing still passes every pqtr-sched test

**Where.**
- [READ] `crates/pqtr-sched/tests/protocol.rs:44` asserts `decrypt(rs[..t-1]) == Err(InsufficientReleases)`. That
  error is returned by the guard `releases.len() < self.t` (`envelope.rs:179`) before any cryptography runs.
- [READ] `sharing.rs:175-177`: the proptest does the same through `points.get(..t)` (`sharing.rs:101`).

**Mutation.**
- [RAN] Mutation M1 sets every non-constant coefficient to zero in `sharing::split`, so every share equals K and any
  single release decrypts. `cargo test -p pqtr-sched --lib sharing::` passed 4/4, `--test protocol` passed 7/7 and
  `--doc` passed 1/1.
- The brief's cold question ("show that your code cannot reconstruct K from t−1") is therefore answered by the
  README's Vandermonde argument (`README.md:124-131`, which I checked and which is correct). It is not answered by
  any test.

**Fix.** Add tests that would fail under M1:
- For t ≥ 2, a share must differ from K.
- Interpolating any t−1 shares at threshold t−1 must not give K.
- A small exhaustive privacy check on one limb with t = 2 or 3, n = 3: for a fixed set of t−1 positions,
  enumerate the coefficients and check that the joint histogram of the exposed shares is identical for K = 0 and
  K = 1.
- An end-to-end test that strips the length guard (call `sharing::reconstruct` directly with t−1 points as the
  threshold) and checks that the result is not K.

### P1-4. No pqtr-mpc test checks privacy: opening s and e in the clear, or unmasked squares, passes every test; e = s passes every key-level test

**Mutations, each run against the full `pqtr-mpc --lib` suite in release mode** ([RAN] `cargo test --release -p
pqtr-mpc --lib`; this crate's suite is 10 small tests, about 1 s):
- **M2.** `masks = zeros(..)` in `Reduction::apply` (`lib.rs:168`). The opened "differences" are then exactly the
  CBD coefficients of s and e plus z, so the whole key is broadcast in the clear during generation. Result: **10/10
  pass.**
- **M3.** No zero mask on square openings (`bits.rs:62`). The opened polynomial is then x(X)², so it reveals x up
  to sign, and one share fixes the bit. Result: **10/10 pass.**
- **M4.** Copy the s noise rows onto the e rows (e = s), which makes t̂ = (Â + I)ŝ and lets anyone solve for ŝ.
  Result: unpacked, packed, robust_release and cbd_histograms all pass. Only `bits::exhausted_spares` fails, and
  only by accident: its fixture forces every bit except one to zero and so notices any row being moved.

**Why it matters.** MPC_BENCH.md presents "three independent checks" for the key's correctness. Its privacy and
independence statements (`docs/MPC_BENCH.md:17-23`) are paper arguments with no test behind them.
- I checked those arguments by reading the code and found them correct for the semi-honest protocol as
  implemented [INFERRED; see "What is solid"].
- A regression that breaks them would still go green.

**Fix.**
- Record a transcript in `Network` (every opened vector).
- Add a test with fixed (s, e, z) injected through a `sample_with` hook: the opened differences and squares must
  not equal the key coefficients in more than about 1/q of positions.
- Add a test that (s, e) recovered from the pair has s ≠ ±e.
- Add a distinguishing test: with two fixed keys and the same ρ, the empirical distribution of opened values
  should be statistically identical.

### P1-5. pqtr-mpc is semi-honest only; one active party can publish a corrupted ek that fails only at release, so every ciphertext to that key is lost (gap against the paper's "dealer-free" claim)

**Where.**
- [READ] `lib.rs:94-95` and `sharing.rs:112,143-148`: `reveal` interpolates from the first degree+1 shares, with
  no redundancy check at generation.
- [READ] `release.rs:107-125`: the only consistency check (s, e ∈ [−2, 2]) runs at release.
- [READ] `bits.rs:23`: `assert_ne!(d, F(0))` panics on a non-residue "square". In a real deployment one lying
  king crashes every party (DoS).
- MPC_BENCH.md states the limitation clearly (lines 5 and 93-95: "Do not deploy this as an active protocol").
  This is therefore not an overclaim in the docs.

**Why it is still P1.** A reviewer of the paper would block any statement that the MPC route gives "dealer-free"
keys against Byzantine validators. Today the claim holds only against passive corruption.
- In unpacked mode, one malicious party among the first d+1 can shift t̂ by sending a wrong share to the king.
  [INFERRED from the code paths above; I did not run this.]
- Senders then encapsulate to a key whose decapsulation key does not exist.
- This is detected only when the slot finalizes, which is too late.

**Fix (design, from L9 §2.3.4–5).**
- Verify the squares, the zero masks and the transform pairs before opening t̂. Robustly open t̂ by RS decoding
  over all n shares.
- Replace the `assert` with an error that identifies the culprit.
- Until then, the paper should say "semi-honest" wherever the MPC route is mentioned.

---

## P2 findings

1. **Roots are not member-bound (sched).** [READ] `schedule.rs:54-59`: neither leaf hashes the member ID.
   - [RAN] `tests/audit.rs::roots_are_not_member_bound`: a second registry record that copies an honest
     member's roots accepts the honest member's releases and keys relabelled to the copier.
   - `Access::new` rejects this only because the keys repeat (`envelope.rs:50`).
   - Consequences: free-riding (a "release" for the copier without any secret), and an evidence object that
     names the wrong member.
   - Fix: put the member ID and chain ID in the seed derivation and in both leaves, or require a registry check
     that roots are unique.

2. **No block binding (sched, gap against the outline).** `Slot` is (chain, epoch, round, outcome) (`pqtr-core
   lib.rs:39-45`). The outline's open question says a share must name the finalized block, so that a share given
   for a private fork is evidence. Neither evidence type dates a release or names a block. The README admits the
   dating part (`README.md:119-120`).

3. **Evidence soundness in the code differs from the Isabelle game.** L4's `evidence_game` defines a win as "a seed
   σ with `kem_pk σ = slot_pk`". The code's `Equivocation` is "two seeds whose Keccak hashes are in the seed root".
   The code's version needs a different (and easier) argument: Keccak preimage and second-preimage resistance on
   a 512-bit PRF output. That argument is written nowhere. P1-1 is the practical result of the gap between the
   two notions.

4. **Benchmark numbers are single draws (mpc).**
   - [RAN] `cargo run --release -p pqtr-mpc --example mpc_bench` (plus one `--large` run). The outputs are
     `L11-cold-audit/mpc_bench_small.txt` and `mpc_bench_large.txt`.
   - Byte counts reproduce exactly for 5 of 6 rows.
   - n = 2000, ℓ = 1 gave 8 rounds, 4 retries and a mean of 56,012 B. The document shows 5 rounds and 53,317 B.
   - With 3 spares and about Poisson(1.92) zeros per key, [INFERRED] about 13% of unpacked keys need a refill,
     which adds 3 rounds and about 5% more traffic.
   - The headline "53,317 → 37,253" and the "Rounds" column should report the expectation and the refill
     probability. The doc does mention the refill rule (line 91).

5. **The chi-square test is weak (mpc).** [READ] `tests.rs:107-116` uses a threshold of 50 at 4 df
   (p ≈ 4·10⁻¹⁰).
   - [RAN] With a Python power estimate at 128·1536 samples, the same bias on all four bits (p = 0.52) gives an
     expected χ² of 0.34, which is invisible to the test. A bias on the positive bits only, at p = 0.505, gives
     about 20, which also passes.
   - Exactness rests entirely on `exhaustive_bits` plus code reading. That is fine, but the doc should not
     present the histogram as evidence of exactness. Its line 36 already half-says this.

6. **f = 0 is accepted (mpc).** [READ] `Params::new` (`lib.rs:32-39`) allows n = 2 or 3. Then f = 0 and d = 0, so
   every party's share is the key itself. Reject n < 4, or document that the result is not threshold at all.

7. **The MPC secrecy threshold is f+1, not the release quorum (gap in the paper, documented in the table).**
   - Unpacked, f+1 parties (about n/3) reconstruct dk.
   - Packed, f+1 parties start to learn linear information. MPC_BENCH.md:46-53 and L9 §7 state this.
   - Construction A lets the sender pick t = 2f+1.
   - The paper should compare the two routes on this axis explicitly. The outline's model ("threshold equal to
     the consensus quorum") holds for A but not for the MPC route.

8. **The constant-time property of `F::mul` relies on the compiler (mpc).** [READ] `field.rs:53` computes
   `(a*b) % 3329` on u32. [INFERRED] LLVM lowers a constant divisor to multiply and shift in optimized builds. Debug
   builds may emit `udiv` (the KyberSlash class of leak). Use an explicit Barrett or Montgomery reduction.
   `sharing.rs:45` and `sharing.rs:64` have the same pattern.

9. **Redundant `validate_private_key` in `unwrap` (sched).** [READ] `envelope.rs:139-142` validates a private key
   that libcrux generated a moment earlier from the seed. The check only re-hashes ek, and it adds work to every
   unwrap (it is included in the BENCH.md decrypt times).

10. **The relation between `Commitment` and the slot enumeration is implicit (sched).** `README.md:41-43` says that
    "the registry fixes ... the allowed slot enumeration". No field carries it, and no check uses it (see P1-1).
    The proof of `encode_opening` depth ≤ 32 is fine.

---

## Claims I re-derived or re-ran

- **Wire size `169 + 1140n + len`.** Header 13+40+2+2+4n+32+32, plus a 1136-byte wrap per member, plus 48. All
  five BENCH.md byte counts match [INFERRED]. The bench prints the same values [RAN].
- **Release sizes.**
  - Release bytes are 113+32d: 561 at d = 14 and 657 at d = 17.
  - An equivocation is 354 bytes = 2 × 177.
  - The evidence check costs 2(d+2) Keccak calls.
  - [INFERRED] All match.
- **Timings.** [RAN] `cargo bench -p pqtr-sched --bench schedule -- 'messages/(en|de)crypt/100$|epoch/verify/10000$|messages/decrypt/2000$'`
  (output in `L11-cold-audit/sched_bench_subset.txt`).

  | Benchmark | Measured | BENCH.md |
  |---|---:|---:|
  | encrypt, 100 members | 1.71 ms | 2.00 ms |
  | decrypt, 100 members | 2.47 ms | 2.27 ms |
  | decrypt, 2000 members | 46.9 ms | 47.1 ms |
  | verify, 10⁴ slots | 3.91 µs | 3.76 µs |

  These agree within the noise of a shared machine.
- **MPC release bytes, erasure and error columns, per-stage traffic.** I recomputed the release-byte, erasure and
  error columns, and the per-stage traffic as field counts × 1.5/n, for the rows I checked: (16,1), (2000,223) and
  (100,12) [INFERRED]. All match.
- **Existing suites.** [RAN] pqtr-core 3/3, pqtr-sched sharing 4/4, protocol 7/7, pqtr-mpc lib 10/10 (chi² 4.46
  and 3.08 in my run).

## What is solid

- **Shamir over GF(2^16).**
  - x¹⁶+x¹²+x³+x+1 is irreducible. [RAN] `every_nonzero_element_is_invertible` exhausts all 65,535 elements.
  - Horner with precomputed x·2ᵏ and masks has no secret-indexed memory or branches (`sharing.rs:59-86`).
  - The Lagrange weights are correct, including the `max(1)` trick for i = j (`sharing.rs:103-122`).
  - The README's privacy argument is correct.
- **Ciphertext binding.**
  - The header binds the slot, t, n, the ordered member IDs, the roster (count and both roots) and D(context)
    (`envelope.rs:44-63`).
  - The wrap key binds the KEM secret, slot, position, member ID and D(header) (`envelope.rs:105-119`).
  - The body's associated data covers the header and all wraps. The key commitment is checked in constant time
    before decryption (`body.rs:35-46`).
  - The domain tags are pairwise prefix-free within each hash function.
  - Keys are fresh per seal and per wrap, so the zero nonce is sound.
- **Merkle.**
  - Leaf and node tags are distinct, and their input lengths differ.
  - The depth is fixed by the authenticated count, the index is checked below the count, and a duplicated last
    sibling must equal the running hash (`merkle.rs:60-81`).
  - I found no second-preimage or odd-node forgery as long as the count is authenticated.
- **Equivocation.**
  - The type cannot frame an honest member: two seeds in its seed root would require a Keccak preimage.
  - Every single-bit flip is rejected (`protocol.rs:193-203`).
  - The decoders are length-exact and bound depth at 32.
- **Zeroization.**
  - Masters, seeds, shares, K, KEM secrets and wrap keys are wrapped in `Zeroizing`.
  - [READ] libcrux 0.0.13 zeroizes `MlKemPrivateKey` on drop (`types.rs:144-147`) and the keygen randomness.
  - [READ] chacha20poly1305 0.10.1 zeroizes its key on drop (`lib.rs:292-301`).
- **MPC arithmetic matches FIPS 203.**
  - The tested items are ZETA = 17^BitRev7, the base-case γ, the inverse-NTT factor 3303, Â[i][j] = SampleNTT(ρ‖j‖i)
    (`ring.rs:86-89`) and ByteEncode12. `ring::seeded_libcrux` checks all of them byte-for-byte against libcrux
    for 32 seeds.
  - Unmodified libcrux validates the generated (ek, dk), and Encaps/Decaps agree on them [RAN].
- **Exact CBD₂ is really what is sampled** [READ `bits.rs`; INFERRED].
  - Each bit comes from an independent extracted r, uniform on F*. Every r = 0 is retried with a fresh candidate
    at the same slot, and the choice depends only on the public square. A row with a zero slot gets that slot from
    a spare, multiplied by the slot's Lagrange basis, so other slots are unaffected (`bits.rs:72-100`).
  - The coefficient is b₀+b₁−b₂−b₃ over 4 disjoint bits. z is 8 disjoint bits per byte.
  - The `exhaustive_bits` test proves the sign map is exactly balanced over all 3,328 nonzero r.
- **The MPC privacy argument holds for the protocol as implemented** (semi-honest, ≤ f) [INFERRED]. The checks:
  - The square openings carry a zero-slot degree-2d mask that is uniform given f evaluations.
  - The Reduction's opened high-degree difference is uniform, because the summed mask is uniform over the whole
    degree-(d+ℓ−1) space.
  - The opened t̂ polynomial (degree d, whether reached through the unpacked local map or the packed transform)
    is determined by its ℓ slots and the f corrupted evaluations.
  - `Code::share` randomizes all d+1−ℓ free coordinates (`sharing.rs:126`).
  - The Cauchy extraction needs 2k+f ≤ q, which `capacity` enforces.
- **No overflow** in `multiply` (256·3328² + 3328 < 2³²) or in `dot` (u64). `parse_share` rejects non-canonical
  12-bit and 16-bit fields.

## The adversary question

**Construction A, controlling t−1 members.**
- **First try: P1-1.** Commit a permuted seed tree, vote with valid-looking but useless releases, and escape
  slashing. The code does **not** stop it. It does not lower secrecy, but it breaks the liveness and
  accountability coupling.
- **The real goal, early decryption.** The t−1 members hold t−1 shares, which are perfectly independent of K. The
  attacker then tries the following, and the code stops each one:
  - Reuse releases from another outcome of the round: rejected with WrongSlot or WrongSeedRoot. The PRF inputs
    differ.
  - Reuse a release from another epoch: rejected [RAN `cross_epoch_release_rejected`].
  - Relabel an honest release onto a copied commitment: works only for the copier's own wrap, and Access refuses
    duplicate keys (P2-1).
  - Lower t by editing the header: does nothing, because the shares are already degree t−1, and any edit breaks
    the wrap keys and the body tag.
  - Obtain a decapsulation oracle: none exists.
- **What remains.** As the README and L4 say, early decryption by a full quorum is not detectable. Corruption
  after the ciphertext is published (the `late = True` game) has only an exponential-loss bound, which is unproved.
- **As a malicious sender instead:** P1-2. The code does not stop it.

**MPC, controlling f parties.**
- **Passive.** Nothing is gained. The opened values are masked or determined by public output (see "What is
  solid"), but no test guards this (P1-4).
- **Active (outside the implemented model).**
  - First try: one party sends a wrong share for a t̂ opening, or as king announces a wrong square, so that ek is
    published with no matching dk.
  - Or: announce a non-residue to trigger the `assert` panic.
  - The code does not stop either. Nothing is verified before ek is published, and the only check runs at
    release (P1-5).

## What I did not check

- I did not build or read the Isabelle proofs beyond `Construction_A.thy` and the L4 report. I took the L4
  summary of what is proved or `sorry` from that report.
- I did not read the FIPS 203 PDF in this session. I checked the MPC against FIPS through the code's own
  libcrux byte-equality test, plus my memory of Alg. 12–13 and 16–17. I did not read 2019/1300 or 2025/699.
- I did no timing measurement (dudect) and no assembly inspection for constant-time behaviour. In particular I did
  not check the `F::mul` lowering (P2-8).
- I did not run the full sched benchmark (the 10⁵-slot rows and the 16/32/128 encrypt and decrypt rows), only the
  subset above.
- I did not demonstrate the active MPC attacks in P1-5. They are inferred from the code paths, not run.
- I did not read the L2/L3 reports, lythiumseal, or the dependency internals beyond the zeroize and Drop
  implementations.
- I did not check Solana-side costs, the vote integration (not implemented), or any resharing or proactive
  refresh (not implemented).

## Files in this folder

- `repo/`: scratch copy of the tree.
  - `crates/pqtr-sched/tests/audit.rs`: tests for P1-1, P2-1 and cross-epoch releases.
  - `crates/pqtr-sched/tests/probe.rs`: probe for the P1-1 fix. It passes only with the index check removed in
    `schedule.rs`, which has now been restored.
  - `crates/pqtr-sched/src/envelope.rs`: `mod audit`, the test for P1-2.
  - The mutations M1–M4 were applied and reverted from the pristine copy in `orig/`.
- `mpc_bench_small.txt`, `mpc_bench_large.txt`, `sched_bench_subset.txt`: raw outputs of the reruns.
- Housekeeping: one stray file, `/tmp/null_unused`, was created by a typo in my own command. I deleted it at once.
