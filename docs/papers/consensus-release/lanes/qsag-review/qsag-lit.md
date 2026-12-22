# qsag literature watch: 2026-12-07 to 2026-12-21 (plus important recent misses)

Lane: external work only. Read-only on `~/dev/qsag` (HEAD `98878d53`, last commit 2026-12-12).
Written 2026-12-21.

Tags: **[READ]** = I read the primary text (at least the part cited). **[READ-abs]** = abstract or
index snippet only. **[SECONDARY]** = news or vendor summary, primary not opened. **[INFERRED]** = my
conclusion from READ facts. Verdicts: **adopt / replace / threatens / supports / irrelevant**.

qsag facts used for comparison, all [READ] in `README.md`, `docs/SOLANA_PQ_CUSTODY.md`,
`docs/QUORUM_AND_CONSENSUS_SCALING.md`, `docs/PROOF_ARCHITECTURE.md`, `paper/cut-the-hash.typ`:
Everyday80-1TX = JortsKeccak256(n=20, w=32, v=32, T=640, h=10), 868 B signature, 1,113 B transaction
"<= 1,232 B", about 85k CU; Standard128 = 4,564 B payload staged over 7 transactions; Cat1-1TX = n=16
(127-bit classical, 64-bit quantum); on-chain hash is `sol_keccak256` at `85 + max(10, L/2)` CU;
aggregation sizes 350 KB (2 shards) to 762 KB (256 shards) for QSAGIVC2 and 2.07 MB for 4x32 Jorts in
1.64 s; threshold ML-DSA needs 2t-1 online; Cut-the-Hash related work names only PRAWNS among
threshold hash-based schemes and cites QUASI in its November version. A grep of those files finds no
mention of transaction v1, the 4,096 B limit, or SIMD-0579/0742/0759/0772.

---

## 1. Solana: the ground moved under the treasury design

| Date | Item | What it is, key numbers | Meaning for qsag |
|---|---|---|---|
| 2026-09-15 (missed) | Transaction v1, SIMD-0385 | [READ, Solana Dec 3 post and Anza registry spec] v1 transactions are live on mainnet "since epoch 1035" with a 4,096 B limit; legacy and v0 stay at 1,232 B. | **replace.** The 1,232 B ceiling that shaped Everyday80 (w=32, 868 B) and forced Standard128 into 7 transactions is no longer the mainnet limit. qsag docs still argue from 1,232 B. |
| 2026-11-30 draft; Jan 2027 target | SIMD-0742 | [READ] v1 limit 4,096 -> 8,192 B. Roadmap adds 12 KB in Feb 2027 (draft SIMD-0784, community author, 2026-12-20). The edgenet test cluster already runs the 8,192 B limit [READ, Solana upgrade page]. | **adopt.** Standard128's 4,564 B payload fits one 8 KB transaction; the stage/chunk/close machinery (ops 2, 3, 5) becomes optional. |
| 2026-07-08 idea; "Q1 2027" in the Dec 3 milestone table | SIMD-0579 `sol_keccak_p1600` | [READ] Raw Keccak-p[1600] on a 200-byte state, 12 or 24 rounds, cost `10 + 5*rounds`: 70 CU (12 rounds), 130 CU (24). Motivated by SHAKE and TurboSHAKE (RFC 9861). | **adopt, with a caveat.** [INFERRED] For qsag's short `Th` inputs `sol_keccak256` costs about 113 CU, so the 24-round syscall is no cheaper; the 12-round form is about 38% cheaper per hash and matches the TurboSHAKE canopy qsag already uses off-chain. A TurboSHAKE12 on-chain profile is the one that benefits. |
| 2026-10-28 draft | SIMD-0714 vector intrinsics | [READ] 16 512-bit vector registers in sBPF; prototype Keccak-f[1600] 11,824 -> 988 CU per permutation in-VM, Falcon-512 verify 182,738 -> 21,394 CU. | **watch.** Would cut any in-program hashing qsag cannot do by syscall (Poseidon2, TurboSHAKE framing). Not scheduled. |
| 2026-12-08 created, merged 2026-12-17 | SIMD-0759 typed transaction signers | [READ, Solana upgrade page] v2 format (version byte 0x82); each signature names its scheme; first scheme ML-DSA-44 at 3,734 B per signer (1 scheme + 1 bump + 1,312 pk + 2,420 sig); address is a System-Program PDA over `SHA-256(pk)`; ML-DSA-44 key derived as `KeyGen_internal(sha256("solana-ml-dsa-44-key-derive-v1" || seed))`; ships in Solana 3.0 (Agave v5.0, Firedancer v27.01), target Feb 2027. Stated reason for excluding XMSS/LMS: "tracking which keys are still usable would make signature verification depend on onchain state". | **threatens the "native signer" path, supports the program path.** Stateful Jorts will not be a typed signer under that principle; qsag stays a program-level wallet. [INFERRED] After Feb 2027 a qsag spend can be relayed with an ML-DSA-44 fee payer and no Ed25519 at all; safety of the vault never depended on the relayer, so the spend path stays hash-only for safety and lattice-or-curve only for liveness. Say this explicitly. |
| 2026-12-16 PR (created 2026-10-16), draft | SIMD-0772 post-quantum consensus safety | [READ, full draft] Opt-in ML-DSA-44 finalization votes on top of Alpenglow: each validator registers a 1,312 B key in a Vote-Program PDA and broadcasts a 2,420 B signature per finalized block in three QUIC chunks; a "direct post-quantum proof" is a set of votes covering >= 60% of stake in epoch E and E+1; no aggregation; putting votes on chain was rejected for cost; safety only, no liveness. Target Feb 2027. | **threatens / opportunity.** Solana's first PQ consensus artifact is a bag of un-aggregated ML-DSA-44 signatures, about 2.4 KB per validator per proof. The natural compressor is a lattice SNARK (Dovetail, section 3), not Jorts aggregation. qsag has no ML-DSA aggregation [READ: none in the docs I read]. |
| 2026-07-30 (design), tested Dec 2026 | Quantumglow / Ax | [READ, Anza blog 2026-12-03] Ax is an XMSS-style hash-based vote signature; it ran in Anza's prototype cluster (8 validators) for all runs. Anza's own caveat: "Hash-based signatures do not combine that way, so consensus traffic grows with the number of validators, and eight validators cannot show that cost." Mainnet target end of 2027. | **supports / opportunity.** This is the gap qsag's aggregation and Compact1122-style votes address; the customer has named it in writing. |
| 2026-12-01 repo created, daily commits to 2026-12-21 | Anza `solana-program/pq-key-registry` | [READ, README and PROTOCOL.md] Demo status, unaudited, no fixed program ID. An Ed25519 wallet registers a 32-byte root over a height-5 Merkle tree of PQ keys. Scheme IDs: ML-DSA-44/65/87, FN-DSA-R3-512/1024, six SLH-DSA sets. Every key set must start with ML-DSA-44. Default set: ML-DSA-44 + FN-DSA-R3-512 + SLH-DSA-SHA2-128s. PDAs may not register (CPI rejected). "Imported keys" allowed, and: "A wallet that needs a threshold after Q-day ... holds its imported key under a custody scheme that enforces the threshold itself." Spend sizes: 1,818 B (Falcon), 3,901 B (ML-DSA-44), 8,057 B (SLH-DSA-128s). | **adopt.** qsag's threshold ML-DSA-44 and Cut-the-Hash threshold SLH-DSA (which the paper says emits exact FIPS 205 bytes) are exactly "a custody scheme that enforces the threshold itself". [INFERRED] The mandatory ML-DSA-44 leaf makes one lattice scheme a common point of failure for every registered wallet; the repo is still changing (PRs #67, #68), so this is the moment to raise it. qsag's own program upgrade authority and deployer keys are Ed25519 wallets and need registering or retiring. |
| 2026-12-14 | Blueshift Vector, `solana-winternitz`, `solana-xmss` | [READ, READMEs and constants] Vector: any-scheme account framework, a scheme is "one function" on `vector-interface`; Squads uses it [SECONDARY]. XMSS verifier: 256 leaves, 1,037 B signature, 41 B key, about 36.5k CU verify (38.3k with Vector's Advance). Current `solana-winternitz` 0.4: DKKW25 target-sum W-OTS over Keccak-256, 36 chains of 32-byte elements, 1,177 B, about 24k CU, signer grinds about 2^20 salts so "the verifier walks only 152 chain steps". Unaudited. | **threatens / adopt.** A hash-based Solana wallet with under half qsag's CU already exists (qsag 85k CU, 868 B, 1,024 leaves). [INFERRED] qsag's w=32 choice buys bytes with hash steps, which was right at 1,232 B and is wrong at 4,096 B. Shipping Jorts as a Vector verifier is the cheapest distribution path. |
| 2026-12-09 repo | Blueshift STARKraft; Anza Ed25519-PoKoS | [READ, README] STARK proof of knowledge of the 32-byte Ed25519 seed including `A = a*B` in-circuit; about 109 KB proof, about 30 v1 transactions under 820k CU each; "100 bits proven (list-decoding regime, no proximity-gap conjecture)"; registry keyed by that proof, never by an Ed25519 signature. Anza's PoKoS (April) still links seed to key with an Ed25519 signature [READ, PR text via search]. | **compare.** Sets the reference design for "ownership proof that survives a curve break": prove the hash preimage chain, never accept a curve signature. Check qsag's 19-chain migration proofs against that rule. |
| 2026-12-03 / 14 / 17 | Solana Foundation roadmap posts | [READ] Dec 3: recovery keys by 2027-03-31, Quantumglow end of 2027. Dec 14: working group, SIMD-0759/0742/0714. Dec 17: both asset security and consensus safety pulled to Feb 2027; 70+ teams in the working group. Prototype cluster: 18.4k TPS Falcon-512, 21k ML-DSA-44, 11k SLH-DSA-128s [SECONDARY for the last two]. | Timeline for everything above. qsag's devnet deployment predates all of it. |
| 2026-12-20/21 | Draft SIMDs 0781, 0782, 0788 (one community author) | [READ, heads] Byte-weighted fees for PQ witnesses; Q-day cutover and two-stage recovery verification; `sol_shake256` syscall (claims SLH-DSA-128s falls from 21.5M CU to inside 1.4M CU). Not accepted. (An open PR from an unfamiliar account proposes reverting 0759; I take it as noise.) | **watch.** If witness-byte pricing lands, qsag's small signatures become a fee advantage over ML-DSA-44. |

## 2. Advisories and the AI disclosures

| Date | Item | What it says | Meaning for qsag |
|---|---|---|---|
| 2026-12-01/02 | NSA CSA PP-26-4956 "Immediate Actions to Push Toward Post-Quantum"; joint ONCD/NSA/CISA statement | [READ] Replace anything outside CNSA: "elliptic curves other than P-384 or P-521 ..., EdDSA, ... pairing-based cryptography". CNSA 2.0 table: ML-DSA-87 for all levels; LMS/XMSS for firmware and software signing, "LMS SHA-256/192 is recommended". SLH-DSA is not in the table. "Recent SI advances do not present an immediate and widespread threat." | **supports** stateful hash-based signing; **gap:** [INFERRED] qsag has n=20 and n=32 tiers and nothing at the CNSA-recommended n=24; its ML-DSA paths and Solana's choice are ML-DSA-44, three parameter sets below CNSA. |
| 2026-12-03 | NIST statement | [READ-abs] Confident in FIPS 203-205 after assessing Anthropic's research; an accelerated deprecation timetable for legacy algorithms is coming. | Context. |
| 2026-12-05 | OpenAI and Anthropic joint statement | [READ] Unreleased models at both labs separately found weaknesses "in the underlying mathematics" of "some of the cryptography that protects the internet"; "do not affect NIST's post-quantum standards"; "unrelated to Anthropic's recent papers on lattice cryptography"; methods and timelines withheld; both labs move their own migration to H1 2027 and are "increasing safeguards ... to prevent [models] from helping to develop new attacks on widely used cryptography". | **supports** the migration product; **process risk:** [INFERRED] model-assisted cryptanalysis of qsag's own hash constructions may hit those safeguards (Keccak and SHA-2 are "widely used"). |
| 2026-12-07..18 | Which primitive | [SECONDARY, conflicting] One outlet names P-256; BleepingComputer says the curve is undisclosed. FIDO Alliance [READ-abs]: no documented attack on P-256, but Chrome stops trusting certain P-256 CA keys by 2027-03-15. | [INFERRED] Do not root hardware-wallet or passkey trust for qsag in P-256 attestation (Secure Enclave, App Attest, ES256 passkeys). |
| 2026-12-11 | Cryptographers' open letter (298-305 signers) | [READ] Asks both labs for researcher access "under narrow safeguards". | Context for the process risk above. |
| 2026-11-30 (missed, important) | Anthropic, "Galactic quasi-polynomial quantum algorithms for integral and module lattices" (in paperbin) | [READ, abstract and limits section] Quasi-polynomial quantum algorithms for module lattices of polylog rank over power-of-two cyclotomics, including random search Module-LWE and the densest submodule of NTRU lattices. "Not practical for the parameter sets of ML-KEM and ML-DSA"; sampler instances have Z-rank above n^(52k^2); "The keys of Falcon are not treated"; "The Module-SIS parameters of ML-DSA are not treated." Lean 4 formalization published. | **supports** hash-only custody as the conservative choice. Anza's reaction [READ]: "wherever a more conservative choice is possible, we will always take it." |
| 2026-12-01 | Riedinger, arXiv 2612.02416 (in paperbin) | [READ, abstract] The algorithm is thermodynamically unexecutable within 10^14 years for rank >= about 250. | Keeps the previous item in proportion: asymptotic, not operational. |
| 2026-12-03 | eprint 2026/3187, subexponential ECDLP | [READ-abs] Classical 2^O(b/(log b)^(1/4)), "asymptotic and conditional, and the algorithm is galactic". | Context; WANTED. |
| 2026-12-04, 12-15 | eprint 2026/3208 (in paperbin), 2026/3399 | [READ-abs] Quasi-polynomial quantum attack on RLWE over subfields of smooth cyclotomics; "Split-Sieve" multi-vector attacks on ML-DSA's Module-SIS benchmarks (abstract cut before the result). | **watch** for qsag's threshold ML-DSA and Solana's ML-DSA-44. 3399 is in WANTED. |

## 3. Aggregation and proof systems

| Date | Item | Key numbers | Meaning for qsag |
|---|---|---|---|
| PDF dated 2026-12-20 | Dovetail (Centelles, Dao, Thaler), lattice SNARK for ML-DSA aggregation (in paperbin) | [READ, abstract, section 1.1, security remark] About 27,000 ML-DSA-44 signatures per second on an M5 Max; 32,768 signatures (79 MB) -> 114 KB in about 1.2 s; 106 KB at 256, 116 KB at 65,536; verifier 0.285 s on one thread; knowledge sound in the classical ROM under Module-SIS. The authors note the Anthropic theorem's hypotheses apply to their commitment matrices and that "no concrete running time follows". | **threatens** qsag's aggregation story for Solana in 2027 (SIMD-0772 votes are ML-DSA-44). **Counter-position:** classical-ROM, lattice-bound; qsag's is hash-only with QROM claims. |
| 2026-12-07..20 | leanVM / leanXMSS / leanSPHINCS (Ethereum) | [READ, README and PRs #1043, #1076] 1,300 leanXMSS signatures -> 252 KiB in 0.746 s on an M4 Max, verify 7.8 ms; "128-bit ROM (64-bit QROM) soundness, no proximity gap conjecture", Keccak-256, 192-bit binary field, WHIR/Ligerito, Hashcaster 2, Binius ring switching; Lean statements with only the three standard axioms; implementation-to-spec bridge still in progress. | **threatens.** [INFERRED] QSAGIVC2/Hem is 3 to 8 times larger for 5 to 10 times fewer signatures (762 KB at 256 shards; 2.07 MB for 128 Jorts). Parameters differ, so this needs a same-workload benchmark before any size claim in the papers. |
| 2026-12-03 | Deterministic QUASI, arXiv 2612.06526 = eprint 2026/3199 (in paperbin) | [READ, abstract, intro, QOTS] Each party signs d bytes of a Reed-Solomon-encoded statement with a two-chain one-time signature; 32-byte statement: 2 bytes per party at n=70, 1 byte at n >= 94; no SNARK, no setup; security is "weak-f unforgeability" (honest parties sign only the one pre-validated statement per key). A Lean 4 proof artifact exists [READ-abs]. | **adopt for evaluation.** qsag cites the November QUASI only. For live votes this is a SNARK-free alternative to Compact1122 (1,122 B per vote): [INFERRED] a share is two hash values plus key management. The one-statement restriction must be matched to Alpenglow's vote types. |
| 2026-11-25 (in paperbin) | DEEP Revisited, eprint 2026/3053 | [READ, abstract] Out-of-domain samples give proximity gaps up to the list-decoding radius of any linear code; for general linear codes "adding 20-30 bits of security in typical hash-based SNARK constructions"; for RS beyond Johnson, 2^-lambda error with O(log L / lambda) samples even for huge lists. | **adopt.** Direct lever on the query counts behind qsag's [DKT26] schedules (266-267 stage-0 queries). |
| 2026-12-15 | eprint 2026/3398 (Hertner), "From Two Words to Many: Concrete RS Proximity Gaps Beyond the Johnson Bound" | Title only. | **adopt candidate**; WANTED (HIGH). |
| 2026-12-13 | Yuan, Zhu, arXiv 2612.20746 (saved to paperbin) | [READ, abstract] Explicit RS codes over prime fields of size linear in n with list size L and mutual correlated agreement error `l*L*(floor(delta*n)+1)/p` up to radius 1 - R - eps. | **watch.** Field-size and evaluation-domain conditions must be checked against Goldilocks and qsag's domains before use. |
| 2026-12-03, 12-11, 11-30 | ListFold 2026/3188 (in paperbin); Elliptic Codes Beyond Johnson 2026/3310; EAA codes 2026/3123 | [READ-abs] Field-agnostic PCS with improved MCA; capacity list decoding and batching for elliptic codes; list decoding and MCA for expand-accumulate codes. | **watch**; alternatives to RS for the Hem code. 3310 in WANTED. |
| 2026-11-24 (in paperbin) | Merkle Trees Minimize Verifier Complexity in the ROM, 2026/3015 | Title only. | Supports Merkle-based canopies; no action. |
| 2026-12-05, 12-08 | OneVec 2026/3220 (SHA3-256 preimage proofs); FastBool 2026/3264; Hotwire 2026/3226 | [READ-abs]. | Components; low priority. |
| 2026-12-04 | O'Grady, Policharla, arXiv 2612.07696 (saved) | [READ, abstract] Replace user signatures with per-validator MACs truncated to a few bits, integrated into Simplex for n >= 5f+1. | **irrelevant** to custody; relevant only if qsag targets transaction bandwidth. |
| 2026-12-03 | Hint-free aggregate signatures, 2026/3197 | Title only. | Low; WANTED optional. |
| Nov 2026 (missed) | Binius64 blueprint and hash-signature benchmark | [READ-abs] 16 XMSS signers (h=13, Keccak-256) -> 322 KiB. | Third comparator alongside leanVM. |

## 4. Hash-based signatures and threshold signing

| Date | Item | Key points | Meaning for qsag |
|---|---|---|---|
| 2026-12-07 | Bkakria, "One Round or Two? Stateful Threshold Hash-Based Signatures from Symmetric Primitives", arXiv 2612.11465 (saved) | [READ, abstract and section 1] Symmetric-only threshold LMS with native verification: SC-HBS (one round, public randomizer) and SC-HBS-R2 (two rounds, hidden randomizer); shared leaf pool; publicly verifiable contributions; adaptive security in the QROM under a trusted dealer and 2t > N + f; 30-of-40 with 1,024 leaves signs in under 100 ms; 32-byte seed per trustee; 752 MiB / 351 MiB public preprocessing; lower bound: one-round signing with a setup-fixed randomizer needs preprocessing covering almost all digests. Its comparison table lists Haystack, Dealing Haystack (2026/1804), TALH/ASPEN (NIST preview, 2026-10-06), PRAWNS (2026/2142), FHE-XMSS (2026/2360), Adomnicăi (CiC 2(4)), Fadavi-Jao-Jaques (2026/2238), Kondi-Kumar (2026/2194). | **threatens the novelty framing; adopt as related work.** Cut-the-Hash's related work has PRAWNS only. SC-HBS avoids MPC hash evaluation entirely by precomputing shared chain values; qsag needs a stated reason to pay for MPC Keccak (no dealer, no 752 MiB repository, exact FIPS 205 and Jorts bytes). |
| 2026-09-23 (missed) | Kondi, Kumar, 2026/2194, black-box impossibility for threshold standard HBS | [READ-abs via two citing papers] Rules out black-box threshold XMSS / SLH-DSA / two-party Winternitz; "DKG and W-OTS+ leakage barriers". | **must cite.** [INFERRED] Cut-the-Hash escapes by evaluating the hash inside MPC (non-black-box); say so. Not in the mirror; already in WANTED. |
| 2026-12-05 | Kumar, 2026/3224, "Limits on the Efficiency of Hash-Based Signatures" | [READ-abs] ROM lower bound Omega(lambda^2 / log lambda) on one-time signature length for a wide class; one-time n-party threshold signatures under all-but-one corruption need n(lambda - O(log lambda)) bits. | **supports and bounds.** [INFERRED] Jorts-class sizes are near the floor; further savings must come from aggregation or protocol structure (QUASI, cached one-time keys as in Ax), and dishonest-majority threshold HBS cannot keep standard signature size. WANTED (HIGH). |
| 2026-12-03 | Kudinov, 2026/3191, reprogramming in QROM proofs of HBS | [READ-abs] General theorem for the step where signing queries are answered by reprogramming the message hash at a point with fresh randomness. | **adopt.** The step behind qsag's QROM EUF-CMA claims for salted/ground digests. WANTED (HIGH). |
| 2026-10-24 (missed) | Kudinov, Wagner, Wambsgans, 2026/2626, "The Exact Bit Security of Hash-Based Signatures" (mirror) | [READ, abstract] Lean 4; XMSS with 128-bit digests gets 127 bits under most accountings and 122 bits when only direct oracle queries are counted; matching attacks; SLH-DSA-128s tight at 127 bits; ROM, no hardness assumptions. | **adopt the accounting.** qsag's "159-bit classical" and `RatBound` statements should name which accounting they use. |
| 2026-12-07..18 | Ethereum parameter drift | [READ, leanVM PRs and pq.ethereum.org updates] leanXMSS/leanSPHINCS went from 127-bit to 143-bit (n=18, 1,894 B) and then to 40-byte keys with "159-bit single-user security" (2,260 B and 6,772 B); the audit scope added multi-user security and the quantum model; next devnet "tests 160-bit signature schemes" and a 40-byte signing hash. | **supports Everyday80 (n=20), undercuts Cat1-1TX (n=16).** |
| 2026-12-10/15 | BIP 363 SHRINCS (Bitcoin PR #2407); QRMVL 2026/3380 | [SECONDARY; READ-abs] SHRINCS: hash-based, semi-stateful, 324 B stateful signatures with a stateless fallback. QRMVL: deriving the one-time index from the spent outpoint is insecure because fee replacement re-signs the same outpoint. | **check.** [INFERRED] Same hazard class as re-signing a qsag leaf after a dropped or replaced transaction; Vector's rule is "a signing attempt spends the leaf even on failure". WANTED (HIGH). |
| 2026-12-09, 12-15 | Olive 2026/3287; Lindell-Segev 2026/3387; "How much Bitcoin could a quantum computer steal" 2026/3401 | [READ-abs] Hash-only Bitcoin successor chain (SLH-DSA-SHA2-128s); MPC-in-the-head mixed-domain proofs "with applications to post-quantum Bitcoin custody" (Coinbase); detection bound for quantum theft. | 3387 is a **competitor** to qsag's migration proofs for BTC; WANTED. Others context. |
| 2026-11-25..27 | Threshold ML-DSA: Beskar 2026/3023, Quorus 2.0 2026/3044, Triptych 2026/3084 (mirror) | [READ, abstracts] Beskar: honest majority, malicious, 3 online rounds, 10x less online communication than Quorus. Quorus 2.0: any n with t < n/2 malicious, 4 online rounds. Triptych: 0.49 MB per party, 4 rounds, 64 parties, ML-DSA-44. NIST threshold call: complete packages were due 2026-10-19; analysis phase and report in 2027 [READ, IR 8214C table via search]. | **replace candidate** for qsag's 2t-1-online threshold ML-DSA; at minimum the comparison table. The NIST package deadline has passed. |
| 2026-12-03 | Peregrine 2026/3192; Enriching Standardized Lattice Signatures 2026/3195 (in paperbin) | [READ-abs] MPC-friendly signer with Falcon verification; proofs of possession and ring signatures for ML-DSA-44 and Falcon-512 with Lean proofs. | Low; relevant if Solana adds FN-DSA. |
| 2026-11-25 (in mirror) | Falcon in the QROM, 2026/3034 | [READ, abstract] First complete QROM proof for Falcon, from R-ISIS and NTRU, with parameter sets meeting NIST levels. FIPS 206 still unpublished as of 2026-12-18 [SECONDARY]. | Context for the registry's "FN-DSA-R3" IDs. |
| 2026-12-13 | Assumption Cut Sets, 2026/3352 | [READ-abs] Components of hybrids share causes: Keccak sits inside ML-DSA, SLH-DSA-SHAKE, ML-KEM; one library, one entropy source. | **adopt the method.** [INFERRED] qsag is Keccak everywhere (Jorts, Merkle, TurboSHAKE canopy, and ML-DSA internally); state that single cut set. WANTED. |

## 5. Attacks and cryptanalysis

| Date | Item | Result | Meaning for qsag |
|---|---|---|---|
| 2026-11-25 (mirror) | Internal differential collisions on round-reduced SHA-3, 2026/3041 | [READ, abstract] Best collision attacks reach 5 rounds of SHA3-384, 6 rounds of SHAKE128/256, 4 rounds of SHA3-512; all theoretical except one contest instance at 2^53. | **supports**, margin intact: 24-round Keccak-256 is far out of reach. [INFERRED] A 12-round TurboSHAKE profile would sit 6 rounds above the best theoretical collision attack, which is the number to quote if qsag moves on-chain hashing to 12 rounds. |
| 2026-12-12, 12-09, 12-02 | Tip5/Tip4/Monolith 2026/3327; Polocolo 2026/3278, 2026/3204; Dixon resultants on Poseidon 2026/3174 | [READ-abs] "104 practical cryptanalytic results" on split-and-lookup hashes; algebraic attacks on Polocolo; improved resultant attacks on Poseidon. | **watch.** Only touches qsag's Poseidon2Gl24 canopy and Poseidon2 TOPRF. I saw titles and partial abstracts only and did not check whether Poseidon2's round margins change. Prefer the TurboSHAKE canopy as default. |
| 2026-12-09 (mirror) | "Small Potatoes Before Doomsday", 2026/3284 | [READ, abstract and intro] AI agents audited 57 ePrint signature schemes and report 20 attacks (forgeries, key recovery), mostly through "accepted witnesses outside the intended language", verifier slack and transcript leakage; no human verification. None of the listed targets is a standardized hash-based scheme. | **adopt the test.** Audit qsag's complete acceptance relations (aggregate verifier, sparse wire formats, threshold share openings) rather than only the hardness reductions. |
| 2026-12-12, 11-28 | Rowhammer on Kyber/Dilithium 2026/3328; Falcon fault attack 2026/3095; PIOP-signature faults 2026/3019; kleptography 2026/3001 | Titles only. | Fault model reading for the hardware lane. |
| 2026-12-15 | ACVP mutation analysis, 2026/3388 | [READ-abs] Measures which mandatory FIPS 203/204 input checks the ACVP vectors cannot detect when removed. | **adopt** as a test list for qsag's ML-DSA verify paths. WANTED. |

## 6. Formal verification

| Date | Item | Key points | Meaning for qsag |
|---|---|---|---|
| 2026-12-16 | Google DeepMind, "Formally Verifying Signal's Security at the Machine-Code Level" (AlphaProof Code), arXiv 2612.26424 (saved) | [READ, abstract] Security proofs for the compiled Arm machine code of libsignal: about 4.0M lines of Lean resting on about 15,000 lines of human-vetted specifications and a reusable 15,000-line Arm semantics; artifacts at github.com/google-deepmind/code-verification. | **compare / adopt.** Direct comparator for qsag's decoded-instruction proofs (28 archive symbols, AVX2/NEON transposes unproved). A shared AArch64 semantics would replace a qsag-local one in the trusted base. |
| 2026-12-03 (mirror) | "Verified but Vacuous", 2026/3244 | [READ, abstract] An LLM-assisted EasyCrypt proof of a published theorem went through although no MAC satisfies the hypothesis; the flaw surfaced only when asked to instantiate. | **adopt the check.** Every qsag theorem with premises (`_of_primitive_bounds`, `PrimeOrderGroup`) needs an inhabited instance at production parameters or a plain statement that none exists. |
| 2026-10-10 (missed) | Kobeissi, "Nobody Will Read the Lean", 2026/2441 (mirror) | [READ-abs] The unchecked part is whether the theorem says what is claimed. | Same point; cite in ASSURANCE.md. |
| 2026-12-10 | "From Sail Bytes to ELF Bytes", 2026/3295 | [READ-abs] GCC 14.2 -O3 injects secret-dependent branches into OpenSSL and libsodium X25519 on RV64IM; verified constant-time assembly instead. | **supports** qsag's binary-level constant-time approach over source-level claims. |
| 2026-12-03, 12-12 | "Every Draw Counts" 2026/3186; FIDO2 in UC 2026/3337 | Titles only. | 3186: comparator for verified stake-weighted quorum certificates; WANTED. |
| state as of 2026-12-12 | libcrux ML-DSA; Apple corecrypto | [SECONDARY] libcrux-ml-dsa: field arithmetic, NTT and serialization verified with hax/F*, other modules admitted. Apple CryptoKit has Secure Enclave ML-DSA-65/87 since iOS 26 (not new this fortnight). | [INFERRED] No ML-DSA-44 in the Secure Enclave API per the pages found; Solana's native scheme is ML-DSA-44, so Apple hardware-backed Solana keys do not line up yet. |

## 7. Wallets, hardware, Ethereum, Bitcoin

| Date | Item | Key points | Meaning for qsag |
|---|---|---|---|
| 2026-12-11 | Blockstream, "Making hash-based signatures up to 361x faster on hardware wallets" | [READ-abs] Jade Plus with hardware SHA, two cores, midstate and persistent caching: SLH-DSA-SHA2-128 signing 11.6 s, SHRINCS-style stateful signing 0.67 s before caching. | **supports** stateful WOTS on today's devices; gives qsag hardware targets to beat. |
| 2026-12-03 and earlier | Ledger, Trezor | [SECONDARY, vendor pages] Ledger: ML-DSA and ML-KEM as experimental SDK APIs; PQ secure-element acceleration in 2027 hardware. Trezor Safe 7: SLH-DSA-128 plus Ed25519 for boot, ML-DSA-44 for device attestation. | No vendor ships hash-based transaction signing; qsag's hardware story is not pre-empted. |
| 2026-12-08 | SLH-DSA verification on ESP32-C3, 2026/3265 | [READ-abs] 45.7 ms -> 12.0 ms by bypassing the vendor hash driver (about 3,000 cycles per call against about 150 for the compression). | Applies to any MCU verifier of Jorts. |
| 2026-12-17 | Ethereum Hegotá | [READ-abs, pq.ethereum.org] ACDE #251 scheduled account migration EIP-7851 and EIP-8151; Frames (EIP-8141) prices native leanSPHINCS verification at 21,200 gas with a 40-byte SHAKE256 signing hash; leanXMSS key registration (EIP-8483) at 0.0005 ETH; spec freeze target 2026-12-29; EF favors Q1 2027. Draft precompiles: ML-DSA (EIP-8355), SLH-DSA (EIP-8538/8800), Falcon (EIP-8052). | For qsag's ETH migration tools: the target account type is a Frames account with leanSPHINCS, or a 4337/7702 account calling the precompiles; once an account migrates, `ecrecover`-based authorizations for it (permits) stop working under EIP-8151, so a migration tool must not depend on them afterwards. |
| 2026-12-17 | Bitcoin Core network cost of PQ signatures, arXiv 2612.28210 (saved) | [READ, abstract] HAWK-512 on a 1,000-node network: blocks hold 0.275x the transactions, capacity 11.9 -> 3.3 TPS. | Context for BTC migration sizing. |

## 8. Judged irrelevant after a look

FHE, PIR, DPF, isogeny, anamorphic, e-cash and neural-network-extraction papers in the same ID range;
2026/3316 (sandwich attacks on Solana); 2026/3250 (two-group-element SNARKs, pairing-based);
2026/3255 (pairing-based aggregate signatures); 2026/3378 AESpresso (VOLEitH signatures).

---

## The five things qsag should act on

1. **Rebase the Solana treasury on the December roadmap.** Transactions are 4,096 B on mainnet now
   and 8,192 B in January; `sol_keccak_p1600` (70 CU at 12 rounds) is on the Q1 list; typed signers
   exclude stateful schemes by stated principle. Collapse Standard128 to one transaction, re-tune
   Everyday80 for CU instead of bytes (Blueshift's XMSS verifies in about 36.5k CU against qsag's
   85k), add an n=24 tier, decide on a TurboSHAKE12 on-chain profile, and run all of it on edgenet.
   Rewrite the docs that still argue from 1,232 B.
2. **Plug qsag into the two integration points that now exist.** (a) Anza's PQ Key Registry accepts
   imported keys held "under a custody scheme that enforces the threshold itself": offer threshold
   ML-DSA-44 (the mandatory leaf) and Cut-the-Hash threshold SLH-DSA-SHA2-128s as recovery keys, and
   raise the mandatory-ML-DSA-44 single point of failure while the spec is still a demo. (b) Ship
   Jorts as a Blueshift Vector verifier to reach Squads. Register or retire qsag's own Ed25519
   upgrade and deployer keys.
3. **Decide where qsag's aggregation competes.** leanVM (1,300 leanXMSS -> 252 KiB in 0.75 s, no
   proximity-gap conjecture) and Dovetail (32,768 ML-DSA-44 -> 114 KB in 1.2 s) set the bar;
   QSAGIVC2/Hem is at 0.35 to 2 MB for at most 256 signers. Either benchmark head to head and close
   the gap with the new proximity results (DEEP Revisited, 2026/3398), or aim at what those two do
   not cover: Ax votes in Quantumglow, where Anza says traffic "grows with the number of
   validators", and a SNARK-free live path via deterministic QUASI (one byte per party from n=94).
4. **Bring Cut-the-Hash up to the threshold-HBS literature.** Add Kondi-Kumar (2026/2194), Kumar's
   lower bounds (2026/3224), SC-HBS (arXiv 2612.11465), Haystack, Dealing Haystack, TALH/ASPEN,
   FHE-XMSS, and say why MPC evaluation of Keccak is worth its cost against precomputed-share
   designs. Compare or replace the 2t-1-online threshold ML-DSA against Beskar, Quorus 2.0 and
   Triptych. The NIST threshold-call package deadline (2026-10-19) has passed.
5. **Tighten what the assurance claims say.** State the bit-security accounting (2026/2626: 127
   against 122 bits for the same scheme), use Kudinov's reprogramming theorem (2026/3191) for the
   QROM step, give an inhabited production instance for every conditional Lean theorem
   (2026/3244), audit the full acceptance relations (2026/3284), compare the binary proofs with
   AlphaProof Code's public Arm semantics, and retire or relabel Cat1-1TX now that Ethereum moved
   to 159-bit and CNSA 2.0 recommends 192-bit hashes for stateful signing.

---

## Files and limits

Saved to `~/paperbin` (PDF plus `.txt`):
- `2026-bkakria-one-round-or-two-stateful-threshold-hash-based-signatures-2612.11465`
- `2026-yuan-zhu-explicit-reed-solomon-linear-size-fields-list-decoding-optimal-mca-2612.20746`
- `2026-chaudhuri-et-al-formally-verifying-signal-machine-code-alphaproof-code-2612.26424`
- `2026-ogrady-policharla-short-signature-free-transactions-byzantine-consensus-2612.07696`
- `2026-cautaerts-bogner-mishra-vancutsem-preneel-network-cost-pq-signatures-bitcoin-core-2612.28210`

Already in paperbin from other lanes and used here: Dovetail, both QUASI papers, the Anthropic
lattice paper, Riedinger, DEEP Revisited, ListFold, 2026/3015, 2026/3195, 2026/3208, the lean specs.

Appended 17 lines tagged `(qsag-lit ...)` to
`<scratch>`.
Highest value to download by hand: 2026/3224, 2026/3191, 2026/3398, 2026/3380, 2026/2194.

Raw material in `<scratch>`: `web/` (Solana posts,
SIMD texts, registry spec, Blueshift READMEs, leanVM, advisories), `kagi/` (42 saved searches),
`arxiv/listing.txt`, `pdf/`, `txt/`.

Limits:
- The mirror catalog ends 2026-12-13 (2026/3348). IDs 3349-3406 were seen only through a search
  index that reached 2026-12-16; ePrint submissions of 2026-12-17 to 12-21 are not covered.
- solana.com sits behind a bot check; I read its pages through a third-party content API, whose
  credits ran out mid-session (the Blockstream post and several ePrint abstracts are therefore
  snippet-level). The semantic-scholar connector failed to connect.
- Blueshift's Vector README and the current `solana-winternitz` crate give different XMSS sizes
  (1,037 B / 41 B key against 1,437 B / 50 B key); I did not resolve which version Vector deploys,
  nor the exact security level of either.
- The leanVM and Dovetail comparisons with qsag are across different parameters, machines and
  security models; they show an order-of-magnitude gap to investigate, not a measured ratio.
- Which primitive the AI labs' classical findings affect is not public; the P-256 attribution is
  from one news outlet and is contradicted by another.
- I did not read qsag's Rust or Lean; qsag facts come from its README, docs and papers.
