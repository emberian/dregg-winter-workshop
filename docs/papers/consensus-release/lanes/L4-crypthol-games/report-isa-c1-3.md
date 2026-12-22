# C1 v2 secrecy in Isabelle/CryptHOL, third pass: unique w, the decoder as coded, and the proof after the referee

2026-12-22. Lane `c1-proof2`. Nothing in this repository is committed by this lane.
Continues `report-isa-c1-2.md`. The paper proof is `pqtr/docs/c1/v2/theorem.md`, rewritten in this pass against the referee's report `pqtr/docs/c1/v2/REFEREE.md`; the code read is `crates/pqtr-c1` at pqtr `111f99f` (the echo rule and the decoder salt), `ccfca9b` (`on_wcert` and the count of decodings) and `19c0c89` (`dealproof::masked_combinations`).

## 1. Result in one paragraph

The referee found that the secrecy proof assumed a unique certified w per pool and that the protocol did not provide one. The code now has an echo rule (ζ only under a w whose digest n − f validators echoed). This pass proves in Isabelle that the rule gives one w per pool for all honest ζ, for every schedule, any n ≥ 3f + 1, any shares and any certificates, and that the two-release recovery of the trapdoor is therefore unreachable. It also establishes, on paper, that **one w per pool is not enough for the secrecy proof**: if the honest ω of a pool are not on one polynomial the scheduler selects which certified w is echoed after seeing the honest part of it, and Hyb4, Hyb5 and Lemma B need a c₀ nobody steers. So the theorem still uses the consistency half of dealing soundness. The referee of the small dealing proof reached the same conclusion independently, and the coordinator decided to implement that proof with masked combinations. `theorem.md` therefore states Theorem 1 for that protocol ("State D") for every schedule at both profiles, and separately what holds with the echo alone ("State E").

## 2. Build

One build host (Isabelle2026, AFP afp-2026-12-20), one build at a time through its build slots. No build ran on the Mac.

- **Session `C1_Release` under its own name**, all thirteen theories, in a copy of `isabelle/` taken from this tree after my files were in place; `c1/*.thy`, `lattice/*.thy` and `export/c1/Conf_C1.thy` of this tree are byte-identical to the built copy (md5 compared after the build; `ROOT` differs only by another lane's later `Game_Tools` lines):

```
Finished Consensus_Release_Base (0:01:58 elapsed time)
C1_Release: theory C1_Release.C1_Algebra 100%        C1_Release.C1_Quorum 100%
C1_Release: theory C1_Release.C1_Decoder 100%        C1_Release.C1_Decoder_Prob 100%
C1_Release: theory C1_Release.C1_Pool 100%           C1_Release.C1_Shamir_Sim 100%
C1_Release: theory C1_Release.C1_Hybrid 100%         C1_Release.C1_Instances 100%
C1_Release: theory C1_Release.C1_Guess 100%          C1_Release.C1_Hint_Hop 100%
C1_Release: theory C1_Release.C1_Challenge_Hop 100%  C1_Release.C1_NTRU_Hop 100%
C1_Release: theory C1_Release.C1_Secrecy 100%
Finished C1_Release (0:02:23 elapsed time, 0:02:21 cpu time, factor 0.98)
```

  Log: `isa-c1-3-logs/C1_Release-build-3.log`.
- **The conformance export** `Conformance_C1` (session of `export/c1`, with the new entry points), under the lane-private name `C1P2_Conformance_C1` on `C1P2_C1_Release`: Finished (0:04:42). Log: `isa-c1-3-logs/Conformance_C1-private-build.log`. The exported SML was not loaded into the conformance runner and no test was run against the Rust (the runner is built on the Mac, where Isabelle no longer runs).
- No `sorry`, `oops`, `axiomatization`, `quickcheck` or `nitpick` in the six files of §3 (grep count 0 per file).
- Not rebuilt: the TSKE sessions (no file of `lattice/` was changed by this lane; `Lattice_Assumptions.thy` gained a comment from another lane during the pass and `C1_Release` was built with it), `Lattice_Hints`, and every other session of `ROOT`.
- Left on the build host: the lane directory and the heaps `C1P2_Consensus_Release_Base`, `C1P2_C1_Release`, `C1P2_Conformance_C1` in the shared heap store; the real-name build wrote `Consensus_Release_Base` and `C1_Release` there.

## 3. Files

| File | Change |
|---|---|
| `c1/C1_Quorum.thy` | `quorum_intersection_gen` (any n); `certificate_unique` restated for q agreements with 2q ≥ n + f + 1, the old statement kept as `certificate_unique_tight`; `inconsistent_shares_two_certificates` |
| `c1/C1_Decoder.thy` | new: the certificate decoder as coded; what it returns for all coefficients |
| `c1/C1_Decoder_Prob.thy` | new: the count of coefficient lists orthogonal to a vector, and the decoder under uniform coefficients (separate so that the export theory does not import HOL-Probability, under which its Pratt certificate for q no longer replayed) |
| `c1/C1_Pool.thy` | rewritten: locale `consensus` with n a parameter; the echo step; the theorems of §4.1 |
| `c1/C1_Instances.thy` | instances of the new locales; a reachable release |
| `export/c1/Conf_C1.thy` | entry points `conf_decode_comb`, `conf_comb` for the conformance tests |
| `ROOT` | two lines: `C1_Decoder`, `C1_Decoder_Prob` added to `C1_Release` |

`lattice/` is untouched. `C1_Algebra`, `C1_Shamir_Sim`, `C1_Hybrid`, `C1_Guess`, `C1_Hint_Hop`, `C1_Challenge_Hop`, `C1_NTRU_Hop`, `C1_Secrecy` are unchanged.

## 4. What is checked, in words

### 4.1 Unique w (`C1_Pool`)

The machine. Validators 0 … n−1 over any consensus with at most f corrupt, n ≥ 3f + 1 and agreement (locale `consensus`; every model of `bft` is one with n = 3f + 1, `bft_consensus`). Events: a dealing closes, a validator installs a pool, an honest validator signs its syndrome share for a decided slot (`Pre`), an honest validator echoes (`Echo i s w S`: it has decided s, a W-certificate for s exists, and its record for the pool is empty; it writes the digest `dig pool s w` into the record and signs it), an honest validator releases (`Rel i s w S E`: decided, a certificate for s, signed echoes of `dig pool s w` from a set E of at least `eq` validators, pool unused or locked to s), and corrupt validators sign anything (`ByzPre`, `ByzEcho`, `ByzRel`). The value w of an echo is not tied to shares: any w may be named for a slot with a certificate, so the theorems hold whatever the shares and certificates are and whichever certificate a validator is shown first. The only condition on the echo quorum is 2·eq ≥ n + f + 1; n − f satisfies it (`echo_quorum_n_minus_f`).

Theorems, all for every reachable state:
- `one_echo_per_validator`: an honest validator's echoes on one pool are for one digest. `double_echo_is_corrupt`: two different signed echoes of one validator for one pool show it is corrupt.
- `quorum_digest_unique`: two echo quorums on one pool are for one digest. `one_digest_per_pool`: all release shares honest validators ever sent on one pool carry one digest.
- **`unique_w`**: if the digest determines the value for a given pool and slot (a hypothesis: collision resistance), all release shares honest validators ever sent on one pool are for one slot and one w.
- `honest_release_shares_one_high_part`: for any share assignment `sh`, `mask` (not assumed to be shares of anything) and any function c0 of w, there is one c with every honest release share of the pool equal to `mask i p + sh i * c`. `two_releases_unreachable`: for two honest release shares of one pool, (c0 w − c0 w′)·e ≠ 1 for every e: the hypothesis of `C1_Algebra.two_releases_give_trapdoor` is never met.
- `honest_echo_decided`: honest validators echo only for decided slots. `honest_quorum`: if every honest validator echoed one digest and eq ≤ n − f, they are a quorum.
- The earlier theorems of `C1_Pool` hold at every n. `certificate_slot_unique` is now proved from agreement; the counting half of `two_certificates_need_equivocators` needs n ≤ 3f + 1 and says so.

In English: *with at most f corrupt validators among n ≥ 3f + 1, if every honest validator signs at most one echo per pool and sends a release share only under a value whose digest n − f validators echoed, then all release shares honest validators ever send for a pool are computed under one value w, whatever shares they hold, whatever certificates exist and in whatever order messages arrive; so no two of them have different high parts c₀, and the recovery of the trapdoor from two releases of one pool cannot occur.*

What it assumes that the crate does not do: the echo record is never lost. `Validator::echoed` is a map in memory; the comment in `send_echo` says a deployment must write it to stable storage before signing.

### 4.2 The quorum facts at general n (`C1_Quorum`)

`certificate_unique` assumed n ≤ 3f + 1, and P-R4096-N2000 has n = 2000 > 1999. It now reads: among the values received from n validators, at most one polynomial of degree ≤ f has q agreements, when 2q ≥ n + f + 1. With the code's 2f + 1 agreements that condition is n ≤ 3f + 1, so at n = 2000 the value of a certificate is unique only through `certified_is_honest` (the honest values on one polynomial). `inconsistent_shares_two_certificates`: if f + 1 honest values lie on P1 and f + 1 on P2, f corrupt validators can complete each to 2f + 1 agreements with no honest value changed.

### 4.3 The decoder as coded (`C1_Decoder`, `C1_Decoder_Prob`; conformance row D4)

`C1_Quorum.agreeing` compares values exactly. `shamir::decode_interleaved` forms k linear combinations of the columns, decodes each by unique Reed–Solomon decoding, counts a row as agreeing when it lies on the decoded polynomial in each, refuses under `need` agreements, and interpolates the first f + 1 agreeing rows. `decode_comb α f need cs who y` is that function of the coefficient lists `cs` (executable as written; `rs_dec` is the per-combination decoder, by search, with `rs_dec_sound` and `rs_dec_complete`: it returns the polynomial within the unique-decoding radius iff there is one). In locale `decoding` (distinct validators and points, at most f rows from C, the other rows on a vector polynomial Ph of degree ≤ f):
- `decode_comb_exact` (all coefficients): the agreeing rows are those whose error is in the kernel of the combinations; the value differs from Ph(0) by a vector in the kernel.
- `decode_comb_honest`: if no wrong row is in the kernel, the answer is Ph(0), the rows on Ph, and the rows off it: the rule of `C1_Quorum`.
- `C1_Decoder_Prob.decode_comb_wrong_prob`: for fixed rows and k uniform coefficient lists over a finite field of q elements, the probability of any other answer is at most f/q^k. (`card_comb_fibre`: a nonzero vector is orthogonal to q^(len−1) coefficient lists.)
- `decode_comb_complete`: with 2|rows from C| + f + 1 ≤ rows and `need` honest rows, it does not refuse.
Not checked: that the code's coefficients (SHAKE256 of a seed hashed from a private salt and the signed digests) are uniform and independent of the rows, and that `gao_decode` with the fast path computes `rs_dec`. The second is what the conformance crate can bind: `export/c1/Conf_C1.conf_decode_comb f need alphas who cs rows` returns `decode_comb` at the field of P-R4096 with validators = positions, in the shape of the code's `Decoded` (value at 0, agreeing positions, other positions), for `cs` = `ShamirCtx::combination_coeffs(seed, cols)` cut into rows of `cols`.

### 4.4 Instances (`C1_Instances`)

`c1_pool_tendermint` (the Tendermint model, n = 3f + 1, echo quorum 2f + 1); `decide_oracle_consensus`, `c1_pool_decide_oracle` (the Decide oracle of the game as a consensus, any n ≥ 3f + 1 and any corrupt set of at most f, echo quorum n − f); `c1_pool_profiles` ((100, 33) and (2000, 666)); `release_reachable` (n = 4, f = 1: after twelve events an honest validator has sent a release share, so the premises of `unique_w` are met in a reachable state); `decoding_example`.

## 5. What `theorem.md` now says (the paper proof)

- The game no longer contains "w is the honest W-certificate value". The echo is part of honest behaviour (step 6). Slot-bound mode, the key setup and which b the challenger uses are stated.
- New lemmas: W (accepted shares on one polynomial; State D = Theorem A of the small dealing proof, State E = the fixed-set and n = 100 cases), A′ (the decoder, §4.3 here), N (the samplers: figures computed from a rebuild of the code's tables, `docs/c1/v2/scripts/gauss_tables.py`), Proposition U (§4.1 here) with the paragraph on what it does not give.
- Hyb1 (d) is replaced by "corrupt dealings: one polynomial, and so one certified value"; Hyb2 is closed with it; Hyb1 (e) uses m_h dealers; Hyb8 lists the coin expansion and the narrow sampler; §5 item 2 has the right reason (Hyb8, not Hyb5); Theorem 3 has p₁ = (n − 2f − 1)·2^-384 in State E and ε_dec.
- The bound, with every term, and the statistical total at the full budget: **2^-83.73 (P-R4096) and 2^-85.44 (P-R4096-N2000)** at Q_O = Q_H = N_dec = 2^64 (`scripts/bound_terms.py`), dominated by N_h·ε_L.
- **What the theorem needs from the dealing proof:** the consistency half, for every schedule; not the norm half. So of the small dealing proof it needs the masked combinations; the 51 kB form without them is sufficient only for accepting sets that contain f + 1 validators named in advance (synchronous sessions), and at n = 100 by a union bound; at n = 2000 it leaves the case the 384 rows leave.
- State E (§3.1): unique w for every schedule (an invariant, not a bound on Adv); the bound for P-R4096 for every schedule with the union term; for N2000 only when every honest validator holds every qualified dealing; otherwise nothing proved and no attack known.

## 6. Proposition 10 of the paper (theorem.md Theorem 2′) after the related-work revision `ec7de3d`

Asked: is the restricted closing sentence of §7.3 exactly what the proposition proves?

Verdict: **no, it is slightly wider than the proof, and the direction of the restriction is right.** The proposition is stated and proved for C1′. The proof uses (i) a relation Z0 + a·z1 + (b − β)·c0 = (public value) whose right side is fixed by the simulator's dealing output for every identity, up to the short public c1: this needs the challenge and the identity block of every identity to be public functions of the dealing and the identity (C1′: w^{01} published, x_id hashed); (ii) pairwise different challenges for the L identities (C1′: from the hashed x_id); (iii) bounded keys; (iv) no trapdoor for [1 | a | b − β]. "A mask dealt before the identity plus the secret times a public challenge" gives the relation for honest keys, and (i) if "public" is read as "a public function of dealing and identity"; it does not give (ii), and the reason clause "because every such scheme has a relation of the form above" omits that the right side must bind the simulator. The new paragraph on Bendlin–Krehbiel–Peikert is accurate: 2013/419 was read for it (functionality and protocol for the correction step: queues of pre-shared y_{j,v} = [R; I]·(e_j ⊗ z_{j,v}), z a secret Gaussian of a gadget coset, one queue per coordinate and residue, public syndromes of the perturbation); there is no "secret times public challenge" term and no kernel relation with public coefficients.

Done: a suggested sentence and the four conditions are in `pqtr/papers/lattice-tibe/OUTLINE-NOTES.md` §9.3; `theorem.md` §8 has a paragraph "What the proof uses of C1′, and so how far it extends"; and its MSIS norm, which was 2B_z, is corrected to the paper's 2B_z + β√d (the public low parts c1 had been forgotten). The proposition and its proof in `main.tex` need no change.

## 7. Not done

- **Item 3 of the brief: nothing.** `scheme_to_hyb6` is not composed with the id* guess or with the pool machine, and `hint_rlwe_hard` still has its parameter regime in a comment. For the second, a locale with D_s, D_1, chi0 as images of `dgauss_vec` at widths σ_s, σ_1, σ_0, with √2·η̄(d) ≤ σ_0 and 1/σ_0² = 2(1/σ_s² + B_hint/σ_1²) as assumptions and δ_hint as the probability that an abstract spectral function exceeds B_hint, was designed and not written; it has an instance only with the smoothing condition stated through the explicit bound η̄ (as theorem.md does), because `eta_Z` is an infimum that nothing in the session can bound, and with a trivial embedding. The first needs a multi-identity game with a programmed H_id, which does not exist in the session; an arithmetic corollary of `guess_advantage` with the equality of games as a hypothesis would not be a composition.
- The conformance crate's driver and test for `conf_decode_comb` (the entry point is exported; the request format is in §4.3).
- No cold reading of the new statements by a second reader.
- The TSKE sessions were not rebuilt (no file of `lattice/` changed).
- `theorem.md` describes State D from the refereed design and the module `dealproof.rs` at `19c0c89`; `dealing.rs` did not use the module yet when this was written, and the commit that switches it is to be entered in `theorem.md`'s header.
- The model's echo record is permanent; the crate's is in memory.
- N_dec, the number of certificate decodings, is not bounded by the code (`on_wcert`); the printed totals take 2^64.

## 8. One thing done wrong

When the session's scratch directory changed, I copied the old one into the new one with `rsync -a` to move my own five files. The old directory is shared with the other lanes of the session, so the copy took all of it: 717 MB of other lanes' scratch files were duplicated into the new scratch directory, and a file another lane had written there in the two minutes before could have been overwritten by its older copy. Nothing was deleted. My files are in a subdirectory `c1p2/` of it since.
