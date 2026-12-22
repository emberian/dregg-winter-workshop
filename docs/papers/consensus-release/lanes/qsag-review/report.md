# qsag: the two trees, whether the idea was good, and whether it still holds up (2026-12-21)

Tags: **[READ]** = I read it at file:line or source §; **[RAN]** = a command I ran (git, python arithmetic; no cargo or lake builds were run); **[WEB]** = a Kagi result, URL given; **[INFERRED]** = my judgment or memory, not checked against a source today.

Paths: S = `~/dev/qsag` (standalone), W = `~/dev/dregg-winter-workshop/qsag` (workshop copy).

---

## Part 1: how the two trees relate

### Which is upstream
- **S is the origin.** The workshop imported it as a `git subtree` on 2026-12-05: merge `b8081ba52` "Import qsag subtree", `git-subtree-split: b7e3d66cc` [READ `git show b8081ba52`].
- `b7e3d66cc` in the workshop and `c80a6178` in S are the same commit: "feat(solana-sbf,docs): deploy 1-TX Everyday80 PQ treasury live on Solana Devnet", 2026-12-03 03:13. Their hashes differ because the **workshop history was rewritten** twice (2026-12-17 `c0c593afb` and 2026-12-20 `3b917a33d` "Commit hashes cited in the tree name the commits of the rewritten history"; `refs/backup/fi-before-split-*` exists) [RAN, READ].
- At the split point the two trees already differed in 57 files (+710 / −6,174) [RAN `git diff --stat c80a6178 b7e3d66cc`]. Every difference is a rewrite artifact:
  - relicensed MIT/Apache → AGPL-3.0;
  - a one-line license header changed in each source file;
  - generated artifacts dropped from history: `artifacts/qsag_solana_sbf.so`, `extraction-coverage.json`, `comparator.json`, KAT fixtures.
- History counts: S has 2,199 commits; the workshop's history of `qsag/` before the import has 2,198. **S has exactly one commit the workshop lacks.**
- **No working sync in either direction.**
  - `W/../scripts/release_over_wall.py` (added in `22780ba0f` "over-the-wall release tooling") is meant to push subtrees back to `github.com/emberian/qsag`. Nothing from the workshop has reached S, so it has not been run for qsag [READ, RAN].
  - `S/scripts/sync_dregg_sig.py` syncs a **third copy**, `~/dev/dregg-sig`, which is stale (last commit 2026-11-23, crates renamed) [READ].

### What changed on each side since 2026-12-03
- **S:** one commit, `98878d53` (2026-12-12). It makes the Everyday80 Lean bounds parametric in tree height (`JortsKeccakProfiles.lean` +518 lines, `AuditAxioms.lean` +5). The workshop file has 682 lines against S's 1,171, and 0 hits for `ev80AtHeight` [RAN].
- **W:** about 52 commits touch `qsag/` (12-05 → 12-20). Current `HEAD:qsag` against S `HEAD`: 152 files changed, +16,697 / −11,588 [RAN].

| Component | S (standalone) | W (workshop) | Current for… |
|---|---|---|---|
| License / build | MIT/Apache; `Cargo.toml` workspace; standalone build | AGPL; `Cargo.standalone.toml`, but `qsag-addr`, `qsag-quorum`, `qsag-cred` and `qsag-policy` take path deps on `../../../identity/crates/{dregg-id, dregg-authmesh, dregg-tab, dregg-mldsa44}`, so **it cannot build outside the monorepo despite the file name** [READ crates/*/Cargo.toml] | S if you need a standalone build |
| `qsag-solana-sbf` | Base treasury (opcodes 0–5); committed `.so` artifact | + `SPEND_ATOMIC_1TX_POOL`, coupled to a dreggference anon-pool deposit by a hard-coded opcode `18`; `MaybeUninit` and two-buffer chain hashing for CU; `.so` removed [READ `diff treasury.rs`] | W (S's README still links the deleted `.so`) |
| `qsag-core` (`jorts_keccak`, `belt_latch`) | base | +877/−287 in `jorts_keccak.rs` (perf, chain-step API), `belt_latch` +64 | W |
| `qsag-quorum` PQ handshake | Its own `mlkem.rs` and `x25519.rs` | Both deleted; uses `dregg-id` X448 + ML-KEM-768/1024 (de-twinned) | W |
| `qsag-policy` / `qsag-cred` | `macaroon.rs`, `biscuit.rs` (SpongeMacaroon, PqBiscuit) | Both deleted; capabilities are `dregg-authmesh` grants; + `cap_fold.rs` (1,036 lines), + `tab.rs` (5,448 lines of payment-channel escrow for "agent swarms", overlapping `identity/crates/dregg-tab`, 3,081 lines) | W, but `tab.rs` is scope creep |
| `qsag-agg` | base | `zk_hem/v2/hash.rs` +904; TurboShake / sponge changes; `pcs.rs` mode removal (`ZkPcsMode` deleted) | W |
| Lean, Everyday80 | **height-parametric bounds (12-12)** | missing | **S** |
| Lean, other | base | + `Cred/TabAllowance.lean` (1,767), + `Cred/BoundedCounterSplit.lean` (506); − `Custody/MacaroonAttenuation.lean`; 8–60× faster checking of about 10 heavy modules (`ElfInvCerts` 817 s → 10 s, etc.); `Tactics/` → `Tactic/` | W |
| Docs, honesty | README and PERFORMANCE say the Beam aggregate is "**0.15× ML-DSA-44**" [READ S/README.md:57-58, S/docs/PERFORMANCE.md:39-40] | **Corrected:** "6.69× the 309,760 B of 128 raw ML-DSA-44 signatures", "22.45×" for 18 signers [READ W/README.md:57-58]. ASSURANCE rewritten to say a method-name match "can overestimate reachability" and that the public budget "bounds an error formula" [READ W/ASSURANCE.md:24-33]. Plus a critical design review at `W/../docs/foundations/qsag.md` | **W** |
| Untracked in S | `hardware/` (56 MB), `history/` (5.9 MB), both gitignored | absent | n/a |

**Bottom line:** W is current for almost everything and carries real fixes S lacks: honest ratios, de-twinned KEM/X25519, Lean performance, Authmesh. S is current only for the 12-12 height-parametric Lean bounds and for being buildable on its own. Neither copy fixes any of the Part 2 problems.

---

## Part 2: claims checked against the code, the proofs and the state of the art

### What qsag says it is
Post-quantum threshold custody built on hash-based signatures:
- "Cut-the-Hash" MPC over the WOTS chains;
- stateful **Jorts** (WOTS+C with target sum, Merkle `h=10`);
- several stateless variants (Baggy, Corduroy, Compact1122);
- quintic-Goldilocks **Hem / zk-Hem v2 / QSAGIVC2** WHIR aggregation with "QROM < 2⁻¹²⁸" budgets;
- a native-`sol_keccak256` **Solana treasury** (Everyday80-1TX default, Standard128 "dual-auth Cat-5", Cat1);
- 19-chain classical→PQ ownership-migration proofs;
- Vulkan provers;
- a Lean library (367 modules) plus Aeneas MIR extractions [READ S/README.md:8-48].

The code base is enormous for one person-month: about 337 k tracked lines of Rust, 476 k lines of Lean, 65 distinct `QS*` wire-format magics [RAN].

### Claim by claim

**C1. "Solana PQ treasury": 1 atomic tx, under 200k CU, live on devnet. Verdict: holds as an engineering demo; overclaimed as PQ custody.**
- Holds: the program is small and clean. It checks leaf monotonicity, binds `recipient` and `amount` into the signed digest, and uses `checked_*` arithmetic [READ S/crates/qsag-solana-sbf/src/treasury.rs:219-318].
- **Not post-quantum while upgradeable.** It is deployed under `BPFLoaderUpgradeab1e` with an Ed25519 upgrade authority `zXUVSB9r…` [READ S/docs/SOLANA_PQ_CUSTODY.md:17]. Whoever forges that key replaces the program and drains every vault. Neither tree mentions immutability or `--final` anywhere [RAN grep].
- **Native SOL only.** It uses `set_lamports` and has no CPI to the token program [READ treasury.rs:316-317, grep `spl|token`: none]. No SPL tokens, no stake accounts.
- No close or rotate instruction: the rent reserve is locked forever, and the committee root is fixed at 1,024 leaves [READ treasury.rs:124-217].
- The Ed25519 fee payer was unavoidable before SIMD-0759 [WEB solana.com/upgrades/post-quantum-transaction-signing].

**C2. "verifies … WOTS+C *threshold* signatures", "2-of-3 RSS / 3-of-4 Shamir committees". Verdict: overclaimed.**
- On chain it is an ordinary single WOTS+C/Merkle signature. The threshold part exists only off chain.
- The off-chain object behind every Solana demo, `JortsKeccakShamirQuorum`, is a **trusted dealer in one process**:
  - `stage(profile, seed, t, n, …)` derives `sk_seed` from one seed;
  - it computes every chain value of every leaf;
  - it stores `shares: [party][leaf][chain][step]` for all parties in one struct;
  - `sign_quorum(signers: &[usize], …)` picks parties by index [READ S/crates/qsag-core/src/jorts_keccak.rs:1798-1870, 1970-2000].
- `JortsKeccakRssSigner` likewise holds `latches: [BeltLatch<W>; 3]` for all three parties [READ :1572-1600].
- `JortsKeccak` is used only by the SBF program, its tests and two examples [RAN grep]. No networked party runs the Keccak profiles.
- (The separated `IsolatedCnfParty` path in ASSURANCE:46 is a different scheme family.)

**C3. "Standard128 Dual-Auth Cat-5": a Jorts signature plus an independent one-use WOTS+C Guard. Verdict: wrong; the guard adds zero authentication.**
- The guard public key is read from the **attacker-supplied staged payload** (`guard_seed = field(payload, STD128_GUARD_SEED)`), not from the vault [READ treasury.rs:352-355; wire.rs:53]. It is bound only by the Jorts-signed digest.
- The example generates a fresh guard per spend with `WotsGuardStd128Key::keygen(random(), random())` [READ S/crates/qsag-cli/examples/solana_pq_treasury.rs:585, 708].
- So anyone who can forge or obtain the Jorts signature picks their own guard key. The guard costs 2,084 B, roughly 80k CU and 6 extra transactions, and buys nothing.
- The Lean theorem advertised for it, `std128_guard_same_wots_bounds`, is `⟨rfl, rfl⟩` on two identical formulas. Its docstring says "compromising either key still leaves full … security on the other", which the code contradicts [READ S/lean/Qsag/Protocol/Signing/JortsKeccakProfiles.lean:1135-1142].

**C4. "Everyday80: ≥ 159-bit classical / ≥ 80-bit quantum", "Lean 4 security bounds". Verdict: overclaimed (the parameters are reasonable; the proof is not a proof of security).**
- The bounds are **arithmetic on a hand-written formula**. `wotsCClassicalAdv` and `wotsCQromAdv` are definitions whose justification is a docstring citing BBBV97/AHU19 [READ JortsKeccakProfiles.lean:522-547]. The theorems evaluate them with `decide +kernel` [READ :880-940, 1047-1131].
- There is no game, no adversary and no reduction. The module imports only `Qsag.Spec.Bounds` and `AssuranceKit` [READ :34-35], and nothing consumes it except a re-export in `Top/Signing.lean:50` [RAN grep].
- The real multi-hop Hülsing reduction elsewhere in the library **does not cover this profile**. `SigningPrimitiveBounds` requires `word : p.w = 4 ∨ p.w = 16` and 32-byte PRF outputs [READ S/lean/Qsag/Protocol/Signing/HulsingClosedMultiHop.lean:3326-3350]. Ev80 is `w = 32, n = 20`.
- "80-bit quantum" is proven only for **q ≤ 2³⁷ queries** (`strictlyMoreThanBits 80 … qMsg ≤ 2^37`) [READ :880-900]. Under qsag's own formula, advantage is 2⁻⁷⁶ at q = 2⁴⁰ and 2⁻²⁸ at q = 2⁶⁴ [RAN python]. Breaking it with constant success takes about 2^78.5 quantum queries; that is the honest figure.
- Parameter sanity [INFERRED]: n = 20 bytes is *larger* than SLH-DSA-128's n = 16, so for preimage-type attacks Ev80 is at or above NIST Category 1. The "80" label is not hiding a sub-Category-1 scheme. Two caveats:
  - The salt is a joint coin bound to `msg_digest[..24]` [READ jorts_keccak.rs:1667-1670]. That blocks collision attacks by requesters, as long as the coin is unbiased.
  - Anza's own Ax design for votes picks n = 24 bytes (Category 3) at the same w = 32 [READ ~/paperbin/2026-alpenglow-whitepaper-v1.2.txt §5.2, Table 13]. Ev80 is a deliberately weaker point in the same design family.
- `Cat1-1TX` (n = 16, "64-bit quantum") is labeled honestly.

**C5. Standard128 "≥ 128-bit quantum". Verdict: narrowed.**
- The theorem uses q ≤ 2⁶¹ [READ :1095-1131]. The WHIR budgets elsewhere use the Q ≤ 2⁶⁴ convention [READ S/lean/Qsag/Protocol/Aggregation/PublicHemQuintic128.lean:274-277].
- At 2⁶⁴ the same formula gives 2⁻¹²⁴ [RAN]. That is a small difference, but the query cap was chosen per claim to make it pass.

**C6. "QROM < 2⁻¹²⁸" for HemQuintic128, Johnson400, RateHalf and QSAGIVC2. Verdict: overclaimed.**
- `publicHemQuintic_budget_lt_128` evaluates `publicHemError`, a formula with hand-written constants (`320*(t+k+1)*(t+k)*r`, `1280*t*(2t+1)^2`, …) that cites CDHZ25 and is not derived from any quantum model [READ PublicHemQuintic128.lean:259-277].
- QSAGIVC2's "checked QROM error accounting" is admitted to have no Lean extractor [READ S/ASSURANCE.md:58; README.md:97].
- The zk-Hem v2 reductions stay conditional on `hRoots`, `merkle400QromBound` and ideal-oracle instantiation [READ ASSURANCE.md:81].
- The Johnson-radius regime is the proven one, not the conjectured capacity regime. That part is sound practice [INFERRED].

**C7. The "Real [BBBV97]/[AHU19] One-Way-to-Hiding" theorem `qrom_o2h_telescoping_disturbance_le`. Verdict: mislabeled; it is the BBBV hybrid bound, not semi-classical O2H.**
- It bounds ‖ψ_H − ψ_H′‖² ≤ 4q·Σ suffixScale·queryMass(S) by telescoping hybrids and Cauchy–Schwarz [READ S/lean/Qsag/Oracle/Qrom.lean:934-990]. There is no semi-classical oracle, no "find" event and no AHU-style `|P_left − P_right| ≤ 2√((q+1)·P_find)`.
- The adversary model:
  - pure-state vectors with **Gaussian-integer amplitudes**;
  - steps are `ScaledUnitary` maps with an integer `scaleSq`, which admit H (scaled), S, CNOT and Toffoli but not T [READ :655-716].
- H + Toffoli is computationally universal, so this restriction is weaker than "no T" suggests [INFERRED]. But the ∀A does not literally range over all unitaries, and there are no mixed states.
- A generic tweakable-preimage lemma *is* derived from this model, with bound 8K(q+1)²/2ⁿ [READ S/lean/Qsag/Protocol/Aggregation/ConcreteSecurityBudget.lean:1990-2040]. That matches the shape of `wotsCQromAdv`, but **no theorem connects either the WOTS+C forgery game or the WHIR budgets to it**.

**C8. "Aeneas MIR extractions connect 174/197 custody functions". Verdict: overclaimed in S; W's ASSURANCE now says so.**
- "Production-called" is a lexical call-site inventory that includes 56 method-name matches [READ S/ASSURANCE.md:17].
- The deployed signature verifier `jorts_keccak` has **0 extracted functions** [RAN grep extraction-coverage.md]. The BeltLatch kernel *is* genuinely the extracted code the SBF program links (`BeltLatchFixedState { record: qsag_verified::BeltLatchKernelRecord }`) [READ S/crates/qsag-core/src/belt_latch.rs:59, 198-222]. That is the strongest verification link in the repository.

**C9. Lean hygiene. Verdict: holds.**
- No `sorry` outside the comparator challenge file `QsagChallenge.lean` (by design).
- The audited axioms are `{propext, Quot.sound}` [RAN grep; READ S/ASSURANCE.md:15].
- The problem is what the statements say (C3–C7), not kernel cheating.

**C10. Beam / Hem aggregation is "0.15× ML-DSA-44". Verdict: wrong in S, fixed in W.**
- 0.15 is the inverted ratio. 2,072,874 B is **6.69× larger** than 128 raw ML-DSA-44 signatures [RAN python; READ W/README.md:57].
- W's own review: at 8 signers the aggregate is 390,821 B against 34,624 B of raw signatures, after 1,042 ms of proving, against 2.17 ms of direct verification [READ W/../docs/foundations/qsag.md:21-33]. "No workshop caller outside QSAG was found verifying a public Hem committee proof" [READ :73-75].
- State of the art: Dovetail compresses 32,768 ML-DSA-44 signatures into about 114 KB, roughly 3.5 B per signer against qsag's 16 KB per signer [READ ~/paperbin/2026-centelles-dao-thaler-dovetail-aggregation-ml-dsa-signatures.txt abstract]. QUASI and deterministic QUASI attest with 1–2 authenticated bytes per party and no SNARK [READ ~/paperbin/2026-ioffe-malkhi-quasi-pq-quorum-attestation-2611.10403.txt; …2612.06526.txt].

**C11. "19-chain classical→PQ migration proofs". Verdict: overclaimed as deployable.**
- They verify in a host example, not in the SBF program [READ S/README.md:95].
- The extractor and code soundness (`hCodeSound` / `ZkHemV2ExtractorSound`) and Merkle-root consistency remain open [READ S/ASSURANCE.md:80].
- No chain verifies them.

**C12. Cut-the-Hash novelty. Verdict: partly holds.**
- "Only the secret-dependent chain hashes go inside MPC; Merkle layers are public" is the natural cut. It is the same family as the NIST threshold-call previews:
  - **Haystack** (Kelsey–Lucks–Lang, CIC 2025): trusted dealer, multi-GiB CRS, LMS/XMSS [READ ~/paperbin/2026-nist-threshold-preview-haystack-…pw01.txt];
  - **TALH/ASPEN**: FORS leaf sharing; ASPEN is a one-round stateful threshold LMS/XMSS [READ …talh-…pw03.txt].
- The Solana path itself is dealer-based (C2), i.e. Haystack/ASPEN-like.
- The paper cites none of these (`grep cozzo|haystack|kelsey|talh` → none in `S/paper/cut-the-hash.typ`) [RAN]. It also misses the earlier MPC-SPHINCS+ cost work by Cozzo–Smart [INFERRED from memory].
- The distinctive bits worth keeping are the quorum-intersection and persistence conditions for stateful leaves (`2q > n + (t−1)`, BeltLatch echoes) [READ jorts_keccak.rs:1798-1800, 1985-1992].

**C13. Threshold ML-DSA-44/65/87 (qsag-cred). Verdict: holds as a design, unaudited, and under-advertised.**
- Honest-majority MPC including SHAKE and `SampleInBall`.
- `w1` and `c` stay shared until every FIPS 204 predicate passes, and the output is stock FIPS 204 [READ S/crates/qsag-cred/src/threshold_mldsa.rs:1-70; threshold_mldsa_shamir.rs:1-45].
- Because nothing about the nonce is opened on aborts, it avoids the summed-nonce key-recovery lower bound that TALUS proves for cheaper designs [READ ~/paperbin/2026-kao-talus-…2603.22109.txt abstract].
- There is no Lean coverage of it [INFERRED; not searched exhaustively].
- **This is the most deployment-relevant code in qsag for 2027** (see the verdict).

### State of the art, December 2026 (what has changed since qsag was designed)
- **Solana native PQ signing.** SIMD-0759 typed signers: ML-DSA-44 (1,312 B public key, 2,420 B signature) can authorize *and pay fees*. It is opt-in, "programs that rely on standard signer checks need no changes", and runs on edgenet. Mainnet asset security is targeted for Feb–Mar 2027 [WEB solana.com/upgrades/post-quantum-transaction-signing; solana.com/news/solana-accelerates-post-quantum-roadmap-to-february-including-consensus].
- **PQ Key Registry** (backup PQ keys registered against existing addresses) for 2027-03-31; Quantumglow by the end of 2027 [WEB galaxy.com/insights/research/solana-post-quantum-pqai-upgrade-…; anza.xyz/blog/solanas-post-quantum-path-in-the-ai-era].
- The SIMD explicitly rejects stateful hash-based schemes for transaction signing, because verification would depend on on-chain state [WEB appdevelopermagazine.com summary of SIMD-0759].
- Consequence: any existing multisig program whose members are ML-DSA-44 typed signers gets t-of-n PQ custody for *all* assets, with no MPC, no state and no custom verifier [INFERRED from "programs need no changes"]. Program-level PQ wallets (e.g. "Vector") already exist [WEB same page].
- **Consensus.** Ax (Alpenglow XMSS, WOTS with target-sum grinding) uses the same signature family as Jorts, at n = 24 [READ alpenglow whitepaper §5.2].
- **Phones.** CryptoKit `SecureEnclave.MLDSA65` and `MLDSA87` exist [WEB developer.apple.com/documentation/cryptokit/secureenclave/mldsa65]. I found no `MLDSA44` [INFERRED]. So Secure Enclave keys do not yet match Solana's only typed scheme.
  - Stateless ML-DSA in the Secure Enclave beats stateful WOTS on a phone: qsag's anti-rollback anchors are TPM NV, a filesystem directory on another mount and VMGenID, with no phone anchor [RAN grep `impl ExternalMonotoneAnchor`].
- **Lattice confidence.** A quasi-polynomial quantum algorithm for module lattices (Anthropic, Nov 2026) is "galactic". Riedinger estimates it thermodynamically infeasible, and it does not affect ML-KEM/ML-DSA parameters [READ ~/paperbin/anthropic2026-galactic-…p01.txt abstract; arxiv2026-thermodynamic-limits-…2612.02416.txt abstract]. It strengthens the *hedge* case for hash-based schemes without breaking anything.

---

## Nonsense / insanity list, ranked by severity

1. **Std128 "dual-auth" guard is self-certifying.** The guard key comes from the payload, so the second factor is security theater, backed by an `rfl` theorem whose docstring makes a false claim [treasury.rs:352-355; examples/solana_pq_treasury.rs:585; JortsKeccakProfiles.lean:1135-1142].
2. **"Threshold custody" on Solana is a one-process trusted dealer** holding every party's shares of every chain step [jorts_keccak.rs:1798-1870]. The flagship demo presents a simulation as a committee.
3. **"PQ treasury" upgradeable under an Ed25519 key** [SOLANA_PQ_CUSTODY.md:17]. It is not PQ until the program is made immutable or PQ-governed.
4. **Security "theorems" that are formula evaluation.** WOTS+C (`wotsC*Adv`) and WHIR (`publicHemError`) are presented as Lean-certified QROM security. The one real reduction excludes the deployed w = 32, n = 20 profile [HulsingClosedMultiHop.lean:3328].
5. **Mislabeled O2H** (BBBV hybrid; restricted Gaussian-integer pure-state adversary), disconnected from the budgets it is cited for [Qrom.lean:934].
6. **Inverted ML-DSA ratio** ("0.15×" for an aggregate 6.69× larger) still in S's README and PERFORMANCE.md. The whole Hem/QSAGIVC2 stack loses to raw ML-DSA, to Dovetail and to QUASI, and has no external consumer.
7. **Cherry-picked query caps**: 2³⁷ for "80-bit", 2⁶¹ for "128-bit" signatures, 2⁶⁴ for WHIR.
8. **Sprawl and twins:**
   - 65 wire magics;
   - three native Poseidon2-12 permutations (`qsag-accel/src/poseidon2.rs:186`, `qsag-core/src/sponge/poseidon2.rs:73`, `qsag-agg/src/sponge.rs:1152`);
   - two `Fp5` (`qsag-agg/src/zk_hem/v2/field5.rs:129`, `qsag-cred/src/blind_vc/fp5.rs:6`);
   - about 8 bespoke signature formats, including stateless Baggy at ≤ 71,654 B and Corduroy at 76,896 B, roughly 10× SLH-DSA-128s, with no external interop;
   - Vulkan "audited VRAM scrubbing" provers;
   - 56 MB of untracked `hardware/` ASIC/FPGA designs;
   - three copies of the code (S, W, stale dregg-sig);
   - W's 5,448-line agent-payment `tab.rs` overlapping `dregg-tab`.
9. **Migration proofs nobody verifies on chain**; extractor soundness is open.
10. **Lexical "174/197 production-called"** coverage is presented as verification breadth while the shipped verifier is unextracted.
11. Minor program issues: rent reserve permanently locked; no rotation; the W pool spend hard-codes another program's opcode `18`; Ev80 1-TX plus the pool deposit is 1,316 B legacy, which exceeds the 1,232 B packet limit [W/../docs/foundations/qsag.md:47-55].

---

## Verdict: does the core idea still make sense in December 2026?

**Was it a good idea in Nov–Dec 2026?** Partly.
- Fitting a hash-based PQ verifier into one Solana transaction under 200k CU, using the native Keccak syscall, was a real and useful measurement.
- WOTS + target sum with grinding is exactly the family Anza picked for Ax.
- Stateful one-time keys plus BFT leaf latching is a serious and interesting state-safety question.

The project then grew into a 800k-line constellation whose assurance claims run well ahead of what is proven, and whose headline items (C2, C3, C10) are wrong or simulated.

**Does it hold up?** For its main use case, no:
- Solana ships native, stateless ML-DSA-44 signers in Q1 2027. Existing multisig programs gain PQ threshold custody for every asset type without code changes.
- A program-level, SOL-only, 1,024-use, Ed25519-upgradeable, stateful vault cannot compete with that.
- PQ aggregation is dominated by Dovetail (lattice) and QUASI (hash-based, no SNARK).

**Recommendation: retire as a product line; narrow what is worth keeping, and merge it into identity.**
1. **Freeze S.**
   - Point its README at an honest status note.
   - At minimum correct "0.15×", "dual-auth" and "threshold" in S's README and docs/SOLANA_PQ_CUSTODY.md, because S is the public repository.
   - Treat W as canonical. Port the 12-12 parametric-height Lean bounds into W, or drop them; they are arithmetic either way.
2. **Keep and extract threshold ML-DSA** (`qsag-cred/src/threshold_mldsa*.rs`, `fips204_ntt.rs`) into the workshop's `identity/crates/dregg-mldsa44` neighborhood, as W's own review already suggests [W/../docs/foundations/qsag.md:69-75]. Its output is stock FIPS 204, so it can be a SIMD-0759 typed signer: t-of-n custody behind one ML-DSA-44 address, with no on-chain program at all.
   - Gates: an external review against TALUS / Quorus-class attacks; confirm the context string equals the typed-signer address, which W commit `39f5170cb` started.
3. **Keep the BeltLatch / stateful-leaf discipline**, the one part with a real extraction link, as the state-safety layer for any hash-based use.
   - Write Cut-the-Hash's quorum-intersection result up as a short note positioned against Haystack and ASPEN.
4. **If a Solana hash-based vault survives, make it a lattice hedge, not a primary wallet.** True dual authorization would require *both* an ML-DSA-44 typed signer *and* a WOTS leaf pinned in the vault, so forging a spend needs both assumptions broken. The minimum bar:
   - an immutable program, or one governed by that same PQ dual authorization;
   - token and stake support via CPI;
   - n ≥ 24 bytes, to match Ax;
   - real distributed signer nodes rather than in-process simulation.
5. **Retire:**
   - Hem / zk-Hem / QSAGIVC2 aggregation;
   - Baggy and Corduroy;
   - Vulkan provers;
   - `hardware/`;
   - migration proofs, unless re-aimed at the Solana registry's recovery path;
   - the formula-evaluation "security bound" theorems, or relabel them as "parameter arithmetic".

---

### Process note
- **Read-only:** I edited and committed nothing in either tree.
- **One slip:** I ran `git fetch ~/dev/qsag main:refs/review/qsag-main` inside the workshop repo, then deleted that ref immediately (`git update-ref -d`). The workshop already held qsag's pre-rewrite history (its archive and backup refs contain `c80a6178`), so the fetch added at most the objects of the 12-12 commit, now unreferenced. After that I diffed with `GIT_ALTERNATE_OBJECT_DIRECTORIES`, which writes nothing.
- No cargo or lake builds were run. [RAN] items are git and python arithmetic only.
