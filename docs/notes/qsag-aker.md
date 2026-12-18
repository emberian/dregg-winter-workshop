# qsag and Aker (eprint 2026/2899): verdict, standing, and a Solana vote-signature proposal

Written 2026-12-17 by the `qsag` seat. Sources are named inline. "Measured" means a number
someone ran and recorded at the cited place; "projected" means arithmetic from measured rates,
not a run. Nothing here changes code.

## 1. Verdict on the paper, on its own terms

Salman, Riva, Kogan, *Aker: Efficient Two-Party SLH-DSA* (Fordefi / Mysten Labs), 18 pages
including appendices A to D, read whole (`~/Desktop/2026-2899.pdf`).

**What it builds.** Two-party signing for SHAKE-based FIPS 205 (`SLH-DSA-SHAKE-{128,256}{f,s}`)
whose output an unmodified FIPS 205 verifier accepts. Generic MPC (Tinier/FKOS15 Boolean GMW with
authenticated Beaver triples from silent OT; base OTs from Kyber-based Masny-Rindal; libOTe's
generator) evaluates Keccak-f[1600] (24 AND layers, 38,400 AND gates per call). Four structural
changes (Section 3):

1. *Parallel tree evaluation.* Chain values depend only on `SK.seed` and addresses, so every active
   layer's chains are run to the end in one sweep, intermediates kept in shares, positions selected
   once the roots are public. Secret-dependent depth falls from `d(w-1)` to `w-1` hash calls.
2. *Public-key caching.* Leaf public keys of upper layers are precomputed in MPC and stored in the
   clear; a cached layer needs only the signing leaf's chains online.
3. *Fixed path prefixes.* `PRF_msg` is replaced by a local search for a randomiser `R` whose digest
   lands under a fixed top-`L`-layer prefix; the prefix's XMSS signatures are computed once and
   reused. Expected `2^(L h')` trials per signature.
4. *One-time subtrees.* Below a "signing boundary" the FORS values, WOTS chain values and siblings
   are sampled from a fresh seed `rho` (`H_gen(rho, PK.seed, M, R, ADRS)`) instead of derived from
   `SK.seed`; the boundary leaf (a WOTS key) signs the resulting root once and is never reused.

**What is proved, and in which model.**
- Theorem 1 (EUF-CMA of single-signer signing with all four changes, "under the standard SLH-DSA
  assumptions") has a proof *sketch*: the cases are "new root at or above the boundary" (WOTS/XMSS
  of the upper layers) and "old boundary root reached from different lower values" (a preimage or
  collision). Lemma 1 (one-time-subtree signatures indistinguishable from standard ones on the same
  path) has its proof "omitted for brevity".
- The two-party protocols' security is argued in prose: openings are of values already public in
  FIPS 205, so the protocols' security "reduces directly" to the single-signer EUF-CMA statement
  of Theorem 1. There is no simulation proof of the protocols of Figures 7 and 8.
  The MPC layer is Tinier's (proved in FKOS15): static corruption of up to `N-1` of `N`, security
  with abort, MAC key `Delta_i` in `F_{2^kappa}` with the implementation multiplying in `F_{2^40}`
  (Section 5.2), i.e. a 40-bit statistical MAC parameter.
- No mechanised statements.

**What the variants do to FIPS 205's security argument and budget.**
- Changes 1 and 2 compute exactly FIPS 205's signing function (byte-identical in principle; the
  paper does not report a KAT comparison).
- Change 3 replaces `PRF_msg` (and so FIPS 205's deterministic and hedged modes) with a search. All
  signatures of a prefix share the same top path, so the leaf distribution across signatures is not
  FIPS 205's: one signature is indistinguishable, a set of them is recognisably Aker's. FORS
  exposure is controlled by *state*: either every used FORS instance is recorded (Table 6: 2^24
  per prefix, 80 MiB, lifetime 2^51 for 128f) or a counter bounds attempts per prefix with
  candidate randomisers derived from an offline seed so the searching party cannot steer
  (Table 7: 2^34 to 2^38 per prefix, 2^62 lifetime).
- Change 4 removes FORS's few-time role below the boundary and replaces it with a one-time WOTS key
  at the boundary. The scheme becomes *stateful in the XMSS sense*: a boundary leaf used twice
  yields two WOTS signatures under one key. Budgets (Table 1, Table 8, at 50% boundary occupancy):
  2^38 (128f), 2^39 (256f), 2^35 (128s), 2^31 (256s), against FIPS 205's 2^64.
- State handling (Appendix A): a durable, never-decreasing *prefix-allocation record* beside the key
  shares; per-prefix usage state may be lost, after which the parties move to the next prefix. The
  record itself must not roll back: a restored snapshot of it re-enables used boundary leaves. The
  paper names SHRINCS (Kudinov-Nick) as the comparable stateful-with-fallback design.
- "Compatible with an unmodified verifier" therefore preserves: the wire format, the verifier, and
  per-signature indistinguishability. It does not preserve: statelessness, the 2^64 budget, the
  FIPS 205 signing algorithm (a FIPS 140-3 module could not claim it), deterministic signing, or the
  uniform spread of signatures over the hypertree.

**What is measured and what is estimated.**
- Measured: online signing with *synthetic* Beaver triples preloaded (Section 6.1): 128f prefix
  signing 2.09 s on one RTX PRO 6000 per party, 3.39 s on 128 cores; hybrid OTS 0.76 s (Table 2).
  Triple generation is measured separately (Table 3: 1.716 x 10^9 triples, 26.4 GB per party per
  128f prefix signature; 0.106 x 10^9 and 1.63 GB for hybrid OTS). Client-server OTS 482/525 ms on
  emulated Wi-Fi/5G for 128f (Table 5).
- The network is AWS `us-east-1` to Runpod `us-md1`: **2.3 ms RTT**, 2.5 Gbit/s. Co-located on AWS
  the GPU numbers drop to 0.63 s (128f). The protocol is round-bound: a chain sweep is a few hundred
  AND-layer rounds (w-1 = 15 steps x 24), so at an intercontinental 70 ms RTT the rounds alone would
  take roughly 20 to 27 s (our arithmetic, not their measurement).
- Estimated: every `N > 2` figure (Appendix C scales two-party work by `N-1`), all dollar costs
  (nominal rates at 50% utilisation), the garbling comparison (Appendix D, analytical: 55.3 GB per
  128f signature for KRRW), and the prior-art times they quote (Cozzo-Smart: at least 85 min per
  SPHINCS+ signature by garbled circuits; Kondi-Kumar-Vanegas: over 5 h).
- Self-consistency check we ran on their numbers: 1.716 x 10^9 / 38,400 = 44,690 Keccak calls per
  128f prefix signature, matching 9 uncached layers x 4,480 + 4 cached signing leaves x ~560 +
  FORS 4,224 = 46,800 (chains stop at signature positions). 0.106 x 10^9 / 38,400 = 2,753 calls for
  hybrid OTS (4 cached signing leaves plus derivations).

**Prior art it builds on.** Tinier/FKOS15; silent OT (Boyle et al. 2019/1159; Raghuraman-Rindal-
Tanguy 2023/882); Masny-Rindal; KRRW authenticated garbling; Kelsey-Lang-Lucks (CiC 2025) and
PRAWNS (Boneh et al. 2026/2142) for threshold *stateful* schemes with a dealer that materialises
masked tree values; Cheon et al. (2026/2360) one-round threshold XMSS/SPHINCS+ by threshold FHE
(semi-honest, ~4 min on 8 GPUs for 256f per Aker's summary); Doerner-Kondi-Rosenbloom and
Kondi-Kumar (black-box impossibility: the hash must be evaluated inside MPC); Conduition's
"hypertree pruning" (April 2026); Adomnicai (arithmetisation-friendly chains). We did not read the
cited works for this note; their entries in section 3.4 are as Aker reports them.

**What looks weak.**
1. Security of the protocols is prose; Lemma 1's proof is omitted.
2. Change 4 reintroduces the one hazard SLH-DSA exists to remove (one-time key reuse on state
   loss), guarded by a monotone record whose rollback the paper does not treat.
3. "Over the public Internet" is a 2.3 ms same-region link; the design is latency-bound.
4. N-of-N only, abort on any fault: no robustness and no `t < N` (left as future work).
5. 40-bit statistical MAC soundness per check.
6. Per-signature triple volume (26.4 GB for 128f prefix signing) puts storage, not compute, on the
   critical path; the paper notes it streams from host memory or NVMe.
7. The prefix makes a signer's signatures linkable to one another by their shared top path.

## 2. Where qsag stands, like for like

### 2.1 The four optimisations in qsag today

| Aker | qsag, FIPS 205 path | qsag, own formats |
| --- | --- | --- |
| Parallel tree evaluation | **Absent in the driver.** `slh_sign_internal_mpc` loops `for layer in 0..params.d` and each `eval_wots_layer_sign_and_siblings_mpc` call needs the previous layer's root (`qsag/crates/qsag-core/src/fips205.rs:3649-3704`). Secret depth is `d x w` = 22 x 16 Keccak calls for 128f, 8,448 AND-layer rounds, not the "at most 16" of Cut-the-Hash's height-independence theorem (`qsag/paper/cut-the-hash.typ:115-118`), which is a statement about one chain. | **Present.** Baggy's "all-layer sweep: one PRF level and three F levels in total, however many layers there are" (`qsag/crates/qsag-core/src/baggy.rs:23-25`). |
| Public-key caching | **Absent.** Every layer re-evaluates all `2^h' x ell` chains to step 15 in MPC (`fips205.rs:3272-3300`). | **Present and stronger.** Baggy's `Waistband` caches leaves *and* the deterministic WOTS+C signatures of upper leaves on their fixed child roots, so a cached signature removes a layer entirely (`baggy.rs:31-37`); Lean: `waistband_topL_cache_view_eq_stateless`, `waistband_topL_cache_preserves_euf_cma` (`qsag/lean/Qsag/Protocol/Signing/SignatureOutputAndCacheLaws.lean:718,806`): for any adaptive query sequence, the caching signer's outputs and transcript equal the stateless signer's, in the TSW model. |
| Fixed path prefixes | Absent. | Not needed: Jorts is a single stateful tree; Baggy keeps `PRF`-derived `R` (`baggy.rs:18-22`). |
| One-time subtrees / precomputed reserve | Absent. | **Equivalent in effect:** Jorts Mode 3B evaluates the next leaves' chains ahead of time and keeps them shared; online is a salt coin, a latch echo and one opening round (`qsag/crates/qsag-core/src/jorts.rs:31-35`). This is Aker's client-server reserve, with our own verifier. |

### 2.2 Threat models

| | Aker | qsag |
| --- | --- | --- |
| Parties | 2 (N-of-N in Appendix C) | 2-of-3 RSS (`Rss256Engine`, Araki et al. + Furukawa-Lindell), `(t,n)` CNF with `2(t-1) < n` as separated wire parties (`qsag/crates/qsag-quorum/src/cnf_party.rs`), and a `t`-of-`n` SPDZ-Shamir engine over GF(2^8) with two-lane `Tower128` MACs (`qsag/crates/qsag-core/src/keccak_mpc/spdz.rs:999`, `spdz_sweep.rs`), an in-process cluster object holding every party's vault |
| Corruption | static, up to N-1, abort | RSS/CNF: honest majority, abort with slashing receipts; SPDZ: dishonest majority, abort and poison |
| MAC soundness | 2^-40 per check (F_{2^40}) | SPDZ: 2^-256 per check (`keccak_mpc/mod.rs:9-13`) |
| Triple bytes per AND per party | ~15.4 B (26.4 GB / 1.716 x 10^9) | ~99 B: "about 243 MB per party" per 64-lane permutation of 38,400 ANDs (`spdz_sweep.rs:25-27`) |
| State | prefix record + usage state | `BeltLatch`, TPM/disjoint-mount anchors, first-signed ledger (`baggy.rs:52-66`) |

### 2.3 Numbers for FIPS 205 SLH-DSA signing

| Quantity, 128f | qsag (current driver) | Aker prefix + cache | Aker hybrid OTS |
| --- | ---: | ---: | ---: |
| Keccak calls inside MPC | 102,785 (22 x 4,480 + 4,224 + 1) | ~44,690 | ~2,753 |
| AND gates | 3.95 x 10^9 | 1.72 x 10^9 | 0.106 x 10^9 |
| Sequential Keccak depth | 354 (22 x 16 + 2) | ~16 | ~16 |
| Budget | 2^64, stateless | 2^51 / 2^62 (state) | 2^38 (state) |
| Byte-identical to `slh_sign` | yes, asserted by `test_rss_slh_dsa_mpc_128f_exact_kat_parity_and_distributed_tsw` (`keccak_mpc/tests.rs:1025`) | not reported | no (different `R`, sampled lower layers) |

128s for scale: qsag 2,121,729 calls (7 x 286,720 + 114,688 + 1); Aker prefix ~959,000; hybrid OTS ~549.

Wall time: no qsag FIPS 205 threshold-signing time is recorded anywhere in the tree. The 128f
parity test ran green through the integrator on hbox (batch 20261217-232218, HEAD eb293a9d4):
52.6 s for the whole test (128f threshold key generation, threshold signing, the reference signer
and a TSW sweep), box load not recorded. Its `MPC sign:` line is behind `cfg(feature = "std")`,
which that test build did not enable, so the signing share is not separated.
It is an in-process three-party run on one host, so it measures computation, not a network. Our
recorded custody numbers are for our own formats: Jorts 2-of-3 prepared signing 1.0 ms in memory
(81 ms with a modelled WAN), 3-of-4 Shamir Jorts 0.87 ms (`qsag/README.md:25,60`).

## 3. The redesign

### 3.1 Custody (two and three parties): what Aker's ideas buy qsag

| Change | Formats | Gain | Cost | Control |
| --- | --- | --- | --- | --- |
| A. Parallel tree evaluation in `slh_sign_internal_mpc`: one oracle call per signature that runs every active layer's chains to step 15 keeping intermediates shared, then selects by the public digits | FIPS 205 (all six sets) | rounds 354 -> ~17 Keccak depths (21x fewer for 128f, 7x for 128s); same gate count | holds `d x 2^h' x ell x w` shared values (128f: 22 x 8 x 35 x 16 x 16 B ~ 1.6 MB per party) | `slh_sign` KAT byte identity for all six SHAKE sets |
| B. Waistband for FIPS 205: public cache of top-`C` layers' leaves and deterministic WOTS signatures (upper leaves always sign the same child root, so these values are exactly what signatures would publish) | FIPS 205 | 128f, C = 6: online 102,785 -> 75,905 calls (-26%), one-time 1.7 x 10^8 calls, ~172 MB public cache; 128s, C = 2: 2.12 M -> 1.55 M (-27%) | public storage; first-signed ledger as in Baggy | KAT byte identity; stateless, 2^64 budget unchanged |
| C. FIPS-205-shaped stateful mode (prefix + one-time subtrees) | FIPS 205 only, two-party custody where an *unmodified* verifier is a requirement (PKI, X.509) | 37x fewer MPC calls (128f), Aker's 0.76 s class | budget 2^31 to 2^39, statefulness guarded by our anchors | KATs no longer apply; verify with `slh_verify` and a Lean budget statement |
| D. A lean Boolean MAC engine (F_2 shares, `kappa`-bit MACs) beside the GF(2^8)/Tower128 one | SPDZ `t`-of-`n` | ~6x fewer triple bytes per AND at `kappa` = 40; at `kappa` = 128 about 2x | weaker per-check soundness at 40 | proof-byte equality with the current engine on Baggy |

Jorts, JortsKeccak256, Baggy and Corduroy already have the structural gains; Aker's ideas do not
change their sizes or verifier costs. The Solana treasury is unaffected: its 868-byte
JortsKeccak256 signature verifies in 84,957 CU (`qsag/docs/SOLANA_PQ_CUSTODY.md:21`); a FIPS 205
128f signature on chain would be 17,088 B. **Proof-assisted signing does not beat MPC for custody:**
a proof by one party about shared values needs that party to know the witness, which is the secret;
proofs can replace MPC *correctness checks* (our MAC and DZK barriers), not the AND gates. Proofs win
only where many independent signers are combined, which is section 3.2.

### 3.2 The main target: a post-quantum vote signature and certificate for Alpenglow

#### (a) The requirement, from the sources

| Item | Value | Source |
| --- | --- | --- |
| Slot | 400 ms (`Delta_block`) | Alpenglow v1.1 Table 10 (`~/paperbin/2025-alpenglow-whitepaper-v1.1.txt:2137-2160`) |
| Finality | `min(delta_80%, 2 delta_60%)`; simulated median ~115 ms, last node < 270 ms (leader in Zurich) | v1.1 abstract; Figure 13 |
| Thresholds (stake-weighted) | fast-finalisation 80% of notarisation votes; notarisation, finalisation, skip 60% | v1.1 Section 2 tables |
| Fault model | < 20% Byzantine plus up to 20% crashed ("20+20") | v1.1 abstract |
| Validators | n ~ 1,500 assumed (~1,300 at writing), `n_max` = 2,000 | v1.1 Table 10 and line 2137 |
| Epoch | 18,000 slots in the paper's table (mainnet's L is 432,000) | v1.1 Table 10, line 384 |
| Votes per validator per slot | common case: notarise + finalise; Quantumglow reserves 9 one-time keys and 4 zero-bit commitments per slot | v1.1 Section 3.6; v1.2 Section 5.2 as read by sol.college |
| BLS certificate today | 96 B aggregate + bitmap; notarisation cert 384 B at n = 1,500; aggregate ~1 ms, verify 0.3 to 0.5 ms | v1.1 Table 11; v1.2 comparison table (sol.college) |
| Packet | QUIC datagram payload 1,160 B; signatures up to 1,120 B fit beside ~40 B of payload | v1.2 Section 5.1 (sol.college) |
| Who verifies a certificate | validators (Pool), light clients and bridges, programs | our model: `panzk/lean/Solana/Consensus.lean`, `Votor.lean` |
| Our captured data | 644 ranked voters (mainnet epoch 1117); a fast-finalisation certificate with 432 signers at 80.4% of stake; our light client proves today's BLS certificate in 0.8 to 1.3 s plus 69 s once per epoch | the root's captures; not re-derived here |

**How many voters does Quantumglow have?** By design, Solana's whole admitted validator set:
the Alpenglow paper assumes n ~ 1,500 and caps admission at `n_max` = 2,000 (v1.1 Table 10).
The only run reported is Anza's private prototype cluster: **ten machines, eight validators** (Sam
Kim, Anza, "Solana's Post-Quantum Path In the AI Era", 2026-12-03, anza.xyz/blog/solanas-post-quantum-path-in-the-ai-era).

**Ax as published** (Alpenglow white paper v1.2, Section 5.2, 2026-07-29, as summarised at
sol.college; the v1.2 PDF is not on the authors' GitHub, which holds v1.0 and v1.1): Winternitz
one-time signatures with target-sum encoding, 192-bit security, 24-byte public keys; at `w` = 32,
target 781: 952 B signatures, sign 202 us, verify 7.5 us (Apple M4 Max), 1,000 verifications
7.5 ms on one core; skip, skip-fallback and final votes and approvals sign a zero-bit message by
opening one committed secret: 24 B. Per validator and 18,000-slot epoch: 13 x 18,000 x 24 B =
5.36 MiB of one-time public keys, sent to every validator ahead of the epoch and checked against one
root per validator on chain (19-level tree). Merkle paths are omitted on the wire; one-time-key
reuse is mapped to equivocation. Certificates are local events (weak certs from votes or 20%
approvals; strong certs from 60% approvals). Consequences: each validator stores n x 5.36 MiB per
epoch (3.4 GiB at 644, 10.5 GiB at 2,000; 24x that at mainnet's epoch length), and nothing
portable certifies finality to anyone outside the validator set.

**SIMD-0772** (draft, Li and Sekar, created 2026-10-16, PR #772 opened 2026-12-16): opt-in
ML-DSA-44 *finalisation* votes after Alpenglow finality, 2,420 B each in three datagram chunks;
a "direct post-quantum proof" is the set of votes from signers holding 60% of admitted stake in
both `E` and `E+1`; no aggregation; validators keep their last post-quantum vote durably.

#### (b) Acceptability criteria (stated before the designs)

| # | Criterion |
| --- | --- |
| C1 | A vote fits one packet: signature at most 1,120 B with its ~40 B payload. |
| C2 | Consensus latency unchanged: a vote is verified on receipt in microseconds; the certificate *event* forms as soon as threshold stake has voted (fast path ~100 to 150 ms). |
| C3 | A portable certificate for light clients, bridges and programs, produced within a slot (400 ms) or a stated small lag, verifiable on chain inside Solana's per-transaction budget. |
| C4 | Robust at 20% Byzantine plus 20% crashed: no subset outside the voters can block it; it uses whichever stake voted. |
| C5 | No trusted dealer; per-validator keys; per-epoch rotation by an on-chain root. |
| C6 | Key bandwidth and storage no worse than Ax. |
| C7 | Proof-friendliness: the cost of verifying one vote and one certificate inside our proofs (ember's criterion: the vote is co-designed with the prover). |

#### (c) The three designs, priced at n = 644 and n = 2,000

**D1. Threshold signing: the quorum produces one standard hash-based signature.** Every
certificate type (80% fast, 60% others) needs its own shared one-time key per slot, shared with a
*stake-weighted* access structure among all validators and re-shared every epoch. Quantumglow's
own per-slot reserve is 9 one-time keys: 162,000 shared keys per 18,000-slot epoch. At ~1,300
chain calls per 40-chain `w = 32` key that is 2.1 x 10^8 Keccak calls inside MPC per two-hour epoch,
8.1 x 10^12 AND gates, 1.1 x 10^9 ANDs per second sustained. In Boolean GMW each AND needs
pairwise correlations with all `n-1` peers: at n = 644 about 7 x 10^11 per party per second; Aker's
whole 256-core-per-party pipeline makes 2.2 x 10^8 per second for one pair (Section 6.3). That is
over three thousand such clusters per validator. Honest-majority Shamir needs reconstruction and
privacy thresholds that do not match "80% voted, 20% Byzantine" (degree 80% decodes at most 10%
wrong shares, below the 20% Byzantine bound, so shares need per-share authentication that itself
must be distributed per slot). Opening is interactive and the result is not attributable to who
voted. **D1 cannot pass C2, C4 or C5 at any measured or plausible rate.** It stays a custody
technique (section 3.1).

**D2. Individual votes aggregated by a proof as the consensus certificate.** Any prover adds
hundreds of milliseconds to a path whose budget is ~115 ms. leanVM, the fastest published
aggregator, proves 1,300 Keccak leanXMSS signatures in 0.746 s on an M4 Max CPU
(github.com/leanEthereum/leanVM README, commit 029b584a0d, 2026-12-17): 644 would be ~0.37 s,
2,000 ~1.15 s. **D2 cannot meet Alpenglow's finality latency.** This is Quantumglow's own
conclusion and we agree with it.

**D3. Hybrid: Ax-shaped individual votes for consensus, plus a proof certificate within the slot
or a few slots after, for everyone outside the validator set.** Consensus is untouched (Ax's
votes, Ax's local certificate events, Ax's key caching). Any node holding threshold stake of votes
(the leader, a relay, a light-client service) proves "these votes verify under the epoch's key
table, and the signers' stake reaches the Votor threshold" and posts one receipt. This gives back
exactly what "certificates as local events" gives up, without slowing consensus. It passes C1, C2,
C4 (non-interactive: any threshold subset suffices, 20% missing or invalid votes are simply not
included), C5 and C6 by construction. C3 and C7 depend on the prover, below. **D3 is the design
that is honest to propose.**

#### (d) Co-designing the vote for the prover: one parameterised construction

`qAx(H, n, w, v, T, K)`: per validator per epoch, one Merkle tree of `K` = slots x (one-time keys
per slot) leaves; each leaf a target-sum WOTS+C key of `v` chains, radix `w`, digit sum `T`; plus
zero-bit commitments for skip and final; tweakable hash `Th_n(PK.seed, ADRS, x)` = `H` truncated to
`n` bytes with the 16-byte prefix-disjoint addresses of `JortsKeccak256` (`encodeKeccakAdrs_injective`).
A vote is `(slot, type, block hash, leaf index, counter, v x n bytes)`; a zero-bit vote is one `n`-byte
opening. The epoch root goes into a vote-account PDA (SIMD-0772's registration pattern). The
certificate statement for `(slot, target, bits, roster_root)`: the signers' summed stake meets
Votor's fifths threshold, and for each set bit the WOTS+C chains complete to a key whose path
reaches that validator's root in the roster committed by `roster_root`.

Verification cost is what a proof pays (signing is free to the prover), so the parameters minimise
`v(w-1) - T` chain steps plus `ceil(v n / rate)` key compressions plus the path, subject to C1 and
the signer's grinding budget:

| Shape | Sig bytes | Chain steps to verify | Key compression | Path (19 levels) | Calls per full vote |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ax (w = 32, v ~ 39, T = 781, n = 24) | 952 | 428 | 6 (TurboSHAKE128, rate 168) / 7 (Keccak-256) / 15 (BLAKE3, SHA-256) | 19 | ~455 to 465 |
| leanXMSS (as measured in leanVM) | ~1,500 (does not fit C1) | - | - | - | ~128 Keccak (2^17.37 / 1,300) |
| Zero-bit vote (skip, final) | 24 | 1 | 0 | 19 | 20 |
| qAx `q160` (w = 16, v = 40, T = 406, n = 24) | 968 | 194 | 8 (Keccak-256) | 18 | 221 |
| qAx at 128-bit digest (w = 8, v = 46, T = 200) | 1,112 | 122 | 9 | 18 | 150 |

The rows above the leanXMSS one are now Lean: `panzk/lean/Solana/QAx.lean` (`ax192`, `q160`,
`callsFull`; `steps_eq_verifySteps` proves every accepted vote runs the same number of chain
steps). A search over `(n, w, v, T)` with grinding at most 2^16 trials and a vote inside 1,120 B
gives the floor: at Ax's 192-bit digest (`v log w >= 192`) the fewest verifier calls are ~414;
at 160 bits, 203 (`q160`); only a 138-bit digest reaches ~132. leanXMSS's ~128 to 186 Keccak calls
buy that with a 2,404-byte signature (`dsig-v2/crates/dsig-agg/src/leanxmss.rs:8-9`: `w = 2`,
58 chains, 186 permutations per verification), which does not fit Solana's packet. A
packet-sized vote at Ax's security costs a prover about 2.5x leanXMSS's hash calls.

The hash, every column (ember asked for TurboSHAKE as a first-class candidate):

| Hash | Calls per chain step / node | Solana syscall | Native | Our provers, per call | Standardised | Note |
| --- | --- | --- | --- | --- | --- | --- |
| SHA-256 | 1 compression (64 B block) | `sol_sha256` | fast (SHA-NI) | most expensive of the four (not priced) | FIPS 180-4 | - |
| Keccak-256 (Keccak-f[1600], 24 rounds) | 1 permutation (136 B rate) | `sol_keccak256`, 85 + max(10, L/2) CU (`SOLANA_PQ_CUSTODY.md:3`) | fast | ~100 us/core CPU; ~3.5 us GPU kernel, 59,989 calls in 450 ms end to end (figures from the root's brief; asked `hashco`/`arxfloor` to confirm, bus msg#50305/50306) | FIPS 202 | leanVM's choice |
| BLAKE3 compression | 1 compression (32 B key + 64 B block holds tweak and value) | `sol_blake3` | fastest (SIMD) | 37.6 us/core at rate 1/2 (root's brief, `arxfloor`) | not NIST | cheapest of the syscall hashes to prove on CPU |
| TurboSHAKE128/256 (Keccak-p[1600, 12], RFC 9861) | 1 permutation (168 / 136 B rate) | **none** | ~2x Keccak-256's speed | half the rounds of Keccak-f: ~half the coprocessor rows; the transcript and Merkle hash our recursion already replays (dsig TurboShake12; Hem's `TurboShake400`) | RFC 9861, not FIPS | best for our proofs |
| Poseidon2 (Hem) | - | none | slow | cheap only in prime-field provers | - | wrong for this target |

On chain without a syscall, TurboSHAKE runs in-program: a 12-round Keccak-p on SBF is on the order
of a few thousand CU per call by instruction count (not measured), so ~130 calls is ~0.5 M CU and
~455 calls exceeds the 1.4 M CU transaction cap; with a syscall it would cost what `sol_keccak256`
costs. Proposing one is a SIMD adding a syscall that calls the existing Keccak implementation with
12 rounds and a domain byte, plus its CU price. **Recommendation:** best for our proofs:
TurboSHAKE128 (one permutation per step at half price, same permutation as our recursion,
32-byte outputs at the Everyday80 tier, TurboSHAKE256 at the strict tiers). Acceptable to Solana
today: Keccak-256 (FIPS 202, existing syscall, our treasury's hash, the same permutation at 24
rounds so the same coprocessor proves it) or BLAKE3 (cheapest syscall hash to prove on CPU). Make
`H` a parameter of `qAx`; propose Keccak-256 first and TurboSHAKE with its syscall SIMD as the
upgrade, with the measured proof-cost ratio as the argument. Measured 2026-12-18 (section 3.2(e)):
the 12-round permutation halves our GKR run but its opening currently costs 8x the 24-round one's,
so today TurboSHAKE gives no saving in our prover; the argument waits on that fix.

#### (e) The certificate as a proof: measured on one box, then projected

Measured 2026-12-17/18 on persvati (24 threads; load 1 to 9, recorded per run in
`persvati:~/mdpool/qsag/run-*.log`); leanVM at commit 029b584a0d, MIT/Apache-2.0, built with its
own `target-cpu=native` (the `base` tier is the native build), cloned under `~/mdpool/qsag/leanvm`.

| Workload | leanVM | ours | Ratio |
| --- | ---: | ---: | ---: |
| 2^18 Keccak-f[1600] permutations, GKR + commitment + opening, all threads | **474.9 ms** (1.81 us/perm; layers 353.6 ms), 287 KiB, verify 7.3 ms | **4.03 s** at rate 1/2 (15.4 us/perm; GKR run 13.3 us), 1.21 MB; 4.74 s at rate 1/8, 292 KB (`arx_floor_bench`, Everyday80) | **8.5x** |
| 2^16 permutations, all threads | 146 ms | 1.07 s (rate 1/8) | 7.3x |
| 2^16 permutations, one thread | - | 6.32 s (96.5 us/perm) | - |
| 2^16 Keccak-p[1600, 12] (TurboSHAKE), one thread | - | 6.72 s: the GKR run halves (82.3 to 43.0 us) but the opening grows (6.6 to 52.2 us) | - |
| 644 leanXMSS signatures aggregated (log-inv-rate 2) | **0.597 s**, 243 KiB, verify 14.1 ms; one thread 3.95 s; 24 threads 0.81 s | requested (`dsig-agg` example `bench_leanxmss`, the same scheme verified by our wired Keccak-GKR) | - |
| 2,000 leanXMSS signatures | **1.97 s**, 239 KiB, verify 19.8 ms, 7.3 GiB peak | - | - |
| qAx certificate, epoch 1117, all 644 sign, `ax192` Keccak-256 (293,020 permutations, padded 2^19), Qrom128 | - | 24 threads **8.65 s**, 1 core **43.6 s**; 722,488 B (hints 20,608, GKR 109,776, opening 588,664, wiring 3,440); verify 0.218 s (1 core 0.265 s); 10.6 GB peak | vs ~0.53 s projected for leanVM: ~16x |
| same, Classical128 | - | 24 threads 8.89 s; 558,992 B; verify 0.214 s | - |
| same, fast-finalisation bitmap (432 signers, 80.4%; 196,560 permutations, padded 2^18) | - | 24 threads **4.77 s**, 1 core **22.8 s**; 662,344 B; verify 0.157 s (1 core 0.169 s) | - |
| same, all 644, `q160` Keccak-256 (142,324 permutations, padded 2^18) | - | 24 threads **4.49 s**; 670,408 B; verify 0.108 s | - |
| same, all 644, `ax192` TurboSHAKE256 (12-round GKR) | - | 24 threads **6.09 s**; 665,800 B (GKR 55,536); verify 0.220 s | - |
| 1,300 leanXMSS (their README's size) | 1.40 s on persvati (0.746 s on their M4 Max) | - | - |

What this decides: at the Keccak permutation, the unit every hash-based vote certificate is made
of, leanVM's prover is about 8.5x faster than ours on the same cores, and the gap is in the GKR
layers, not the commitment. A 644-vote certificate of Ax-shaped votes (293,020 permutations,
`Solana.QAx`) would take ours about 4.5 s and leanVM's about 0.53 s by these rates; measured
end to end (qax-cert, 2026-12-18, `dsig-agg` test `qax_certificate_bench`, persvati, 24-thread runs
at load 3 to 16 with bench mode off, 1-core runs under `bench-mode exec --cpu 1` at 4.0 GHz) it
takes 8.65 s, because the table pads 293,020 permutations to 2^19 and the wiring and opening are
on top. The verifier (0.22 s) is mostly the serial layout of 288,512 calls and their wiring
statement, linear in the signers. **We do not
lead.** The 12-round permutation, which should halve our cost, does not yet: its opening path
costs 8x the 24-round one's (reported to `arxfloor`, bus 2026-12-18). Both points went to the
`arxfloor` seat with what leanVM's Keccak GKR does differently (a state committed every 12 rounds,
RMFE packing of 16 ANDs into one product over a degree-23 binary polynomial, GFNI/CLMUL kernels,
a 192-bit tower field).

Projected from those measured rates (the hash share only; the wiring and the stake tally are not in it):

Calls per certificate = signers x calls per vote (`Solana.QAx.callsCertificate`): all 644 sign
with `ax192`: 293,020; with `q160`: 142,324. At 2,000: 910,000 and 442,000.

| Prover, rate per permutation measured on persvati (24 threads) | 644, `ax192` | 644, `q160` | 2,000, `q160` |
| --- | ---: | ---: | ---: |
| leanVM Keccak GKR, 1.81 us | ~0.53 s | ~0.26 s | ~0.80 s |
| ours, Keccak-f KeccakCo, 15.4 us | ~4.5 s | ~2.2 s | ~6.8 s |
| ours, BLAKE3 ArxCo, 17.7 us (2^16, rate 1/8; a BLAKE3 qAx would make about twice the calls of `ax192`'s Keccak-256 count for the leaf compression only) | ~5.2 s | ~2.5 s | ~7.8 s |
| Hem / QSAGIVC2 (Poseidon2 Jorts, 9950X), from 18.0 s at 256 leaves | ~45 s | - | ~140 s |
| our BLS certificate today (root's figure) | 0.8 to 1.3 s + 69 s per epoch | | |

Reading: with our prover as it is, a qAx certificate does not fit in a slot at 644 votes; with
leanVM's Keccak rate it would (0.26 to 0.53 s), and at 2,000 it would need one to two slots. The
prover rate, not the signature, is what stands between us and Solana's 400 ms; Hem is two orders of
magnitude off and is not the engine for this. Where we
can still lead: proof size if a smaller opening tier holds for this statement, a vote that fits
Solana's packet (leanXMSS does not), the Solana-native verifier path and key reuse (treasury,
migration), and a Lean statement tying the certificate to Votor's quorum (`Solana.QAx`).

#### (f) The literature table

| Scheme | Vote / sig | Certificate at 644 / 2,000 | Sign | Aggregate at 644 / 2,000 | Verify | Assumptions, state | Source |
| --- | --- | --- | --- | --- | --- | --- | --- |
| BLS (Alpenglow today) | 96 B | 96 B + bitmap (384 B cert at 1,500) | fast | ~1 ms | 0.3 to 0.5 ms | pairings (not post-quantum), stateless | v1.1 Table 11; v1.2 table |
| Ax (Quantumglow) | 952 B; 24 B zero-bit | none on wire; external: ~0.93 / 2.9 MB of votes + paths | 202 us | none | 7.5 us per vote | hash; one-time keys, reuse = equivocation; 5.36 MiB keys/validator/epoch | v1.2 Sec. 5.2 (sol.college) |
| ML-DSA-44 (SIMD-0772) | 2,420 B (3 datagrams) | set of votes with 60% in E and E+1; up to 1.6 / 5.0 MB | fast | none | fast per vote | module lattices; durable last-vote record | SIMD-0772 draft |
| leanMultisig / leanVM (leanXMSS) | 2,404 B (our implementation of its vectors) | 243 KiB at 644 | - | **0.597 / 1.97 s measured on persvati** (0.746 s at 1,300 on M4 Max) | 14 / 20 ms | hash + proof system; stateful XMSS | leanVM README; section 3.2(e) |
| Lemur | ~78 KB | ~185 KB at ~1,000 | - | ~1 s | ~15 ms | lattice | v1.2 table |
| Falcon-512 + LaZer | 666 B | ~70 KB at ~1,000 | - | ~500 ms | ~250 ms | lattice | v1.2 table |
| Aker (threshold FIPS 205) | 17,088 B (128f) | one signature per quorum | 0.76 to 2.09 s for 2 parties at 2.3 ms RTT | N-of-N, interactive | FIPS 205 verify | Tinier, abort; stateful variants 2^31 to 2^39 | this paper |
| Threshold FHE (Cheon et al.) | standard | one signature | ~4 min, 8 GPUs (256f) | - | standard | semi-honest, lattice | as cited by Aker |
| Garbled circuits (Cozzo-Smart; KKV) | standard | one signature | >= 85 min; > 5 h | - | standard | estimates | as cited by Aker |
| Hem / QSAGIVC2 (ours) | 4,172 to 4,776 B Jorts | ~0.8 MB | ~1 ms (2-of-3 prepared) | ~45 / ~140 s | 35 ms | Poseidon2; stateful | `qsag/docs/PERFORMANCE.md` |
| qAx + our prover (`dsig_agg::qax`) | 944 to 1,112 B; 24 B zero-bit | 0.56 to 0.72 MB at 644 (measured) | Ax-like | 644: 8.65 s `ax192`, 4.49 s `q160`, 4.77 s for the 432-signer fast bitmap (24 threads, measured); 2,000 not measured | 0.11 to 0.22 s | hash + our proof system; Ax's state rule | measured on persvati, section 3.2(e) |

#### (g) What the Lean must say

Today's qsag Lean covers: FIPS 205 functional correctness of the oracle-model threshold signer
(`thresholdSlhSign_eq_slhSignInternal`, `qsag/lean/Qsag/Protocol/Signing/Fips205.lean:1912`, and the
2-of-3 RSS instance `rss_thresholdSlhSign_eq_slhSignInternal`,
`qsag/lean/Qsag/Protocol/Threshold/ThresholdMpc.lean:1384`); the Waistband equivalence above;
PORS+FP subset-cover bounds (`PorsFpSecurity.lean`); JortsKeccak256 address injectivity, target-sum
incomparability and tier bounds (`JortsKeccakProfiles.lean`); reductions of modelled signing games to
primitive bounds (`Top/Signing.lean`, `ExecEufCmaClosedGame.lean`). These are statements about Lean
models of the Rust, not about the compiled signer.

`panzk/lean/Solana/Consensus.lean` already has the slot: `Regime`, `signed scheme votesFor num den`
with `signed_safe` (safe when faulty stake is below `(2 num - den)/den` and honest keys verify at most
one hash per slot, `HonestSigners`), and the note "the Quantumglow form is `signed ax votesFor num
den` for the Ax scheme once it is specified". The statements to add:
1. `QAx.Scheme : Scheme` (the verifier as a Lean function over the parameters of 3.2(d)), with the
   target-sum incomparability lemma reused from `JortsKeccakProfiles` so that an honest validator
   that never equivocates satisfies `HonestSigners` (one-time key per `(slot, type)`).
2. `provedCert : Regime` whose evidence is a receipt; `provedCert_accepts : accepts receipt ->
   Finalized (signed QAx.Scheme ...)` from the proof system's soundness (the hypothesis named, and
   who discharges it: the prover's Lean statement for the circuit compiled from this definition).
3. `provedCert_safe` from (2) and `signed_safe`; the fifths rule as in `Votor.threshold`.
4. A parameter cost model (`Dsig/Cost`-style) that computes bytes, verify calls and grinding for
   each `(H, n, w, v, T)` and picks the minimum-verify-calls shape under 1,120 B.

## 4. Build list, ranked for the Solana goal

Nothing goes to Anza on a projection. The first item is the measurement.

| # | Build | Expected result | Control |
| --- | --- | --- | --- |
| 1 | (Lean done: `panzk/lean/Solana/QAx.lean`; leanVM measured on persvati.) qAx vote over Keccak-256 and TurboSHAKE (extend `wots_c.rs` / `jorts_keccak.rs`, checked against the Lean signer's vectors), 644 signers with epoch 1117's real stake weights and ranks, one certificate proof of Votor's fifths rule in our binary-field prover; same 644-vote workload run through leanVM on the same box | measured prove time (persvati bench cores, load recorded), bytes, verify time; the like-for-like ratio to leanVM | native verification of every vote; certificate rejected when stake is one unit short |
| 2 | Robustness run: 20% of signers send nothing, 20% send invalid votes | certificate from the remaining >= threshold stake, same cost per included vote | proof accepted only for the valid subset's bitmap |
| 3 | Lean: `QAx.Scheme`, `provedCert`, `provedCert_safe`; parameter cost model | statements of 3.2(g) checked | `signed_safe` instantiated without new axioms |
| 4 | On-chain verification of the receipt through the existing Solana verifier path | CU and transaction count | same receipt verified natively |
| 5 | Keep up at n = 2,000 (synthetic weights): two provers on alternate slots or GPU commit/opening | certificate lag in slots | as 1 |
| 6 | TurboSHAKE syscall SIMD draft, with the measured proof-cost ratio from 1 | a parameter change to the existing Keccak syscall | - |
| 7 | Custody A: parallel tree evaluation in `slh_sign_internal_mpc` | 21x fewer rounds (128f), same gates | KAT byte identity, six SHAKE sets |
| 8 | Custody B: Waistband for FIPS 205 | -26% MPC calls (128f), stateless | KAT byte identity |
| 9 | Custody D: F_2 MAC engine for `t`-of-`n` | ~2 to 6x fewer triple bytes | Baggy signature byte identity |
| 10 | Custody C: FIPS-205-shaped stateful mode, only on demand for unmodified verifiers | Aker-class latency for two parties | `slh_verify`; Lean budget statement |
