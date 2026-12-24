# Our "Akita" against LayerZero's Akita and Whiteout (2026-12-17)

Since the evening of 2026-12-17 our construction is called **OuterLab71** (ember's name). Sections
1-5 below were written before the rename and call it "Akita"; its identifiers have since been
renamed: `co_akita71` is `co_outerlab71`, `SlabAkita*` is `SlabOuterLab*`, `Akita*` types are
`OuterLab71*`, the semantic VM's `SemAkitaPolicy` is `SemOuterLabPolicy`, `bench_akita` is
`bench_outerlab`, `slab_akita_tiled` is `slab_outerlab_tiled`, and `akita-breakdown.md` /
`akita-setup-deferral.md` are `outerlab-breakdown.md` / `outerlab-setup-deferral.md`. "Akita"
otherwise means the published scheme.

Evaluation by the `lattice` seat. Read-only on code; parameters and protocols unchanged.
Sources: the tree at `f038f8e2a` plus the uncommitted working set; the Akita paper (ePrint
2026/1983, revision 4, 2026-11-23); the Whiteout paper (`people.cs.georgetown.edu/jthaler/whiteout.pdf`,
2026-12-17); the Akita book and README (github.com/LayerZero-Labs/akita); issue akita#120;
PR a16z/jolt#2349; the announcement thread (x.com/SuccinctJT/status/2133639240550330805);
Anthropic, "Galactic quasi-polynomial quantum algorithms for integral and module lattices"
(2026-11). Raw copies of the external sources: the scratchpad of session 01a285cf (not in Git).

## 1. What our construction is

**Our own design under the same name, not the published Akita.** It is a sibling in the
Greyhound family, not a descendant of the LayerZero code:

* First appearance: `~/dev/dsig-v2` commit `18d1b3b` (2026-11-28, ember's agents), "Sub-64 KiB
  Multi-Tier Akita / LaBRADOR Outer Lattice PCS over `Z_p61[X]/(X^64+1)`". Imported into the
  workshop at `6d09caa72` (2026-12-05). No file in the tree cites ePrint 2026/1983, LayerZero,
  Greyhound or Hachi (grep over `dsig-v2/crates`, `dsig-v2/lean`, `docs`); the only Hachi
  citation is `docs/foundations/stream-code.md:43`. The name was borrowed; the code was not.
* The ring moved from `X^64+1` (64 NTT slots) to `Phi_71` early on; `ring64.rs` survives only under
  `cfg(test)` (`dsig-lattice-pcs/src/lib.rs:65-68`).

| | ours (`dsig-lattice-pcs`) | published Akita |
|---|---|---|
| ring | `Z_p61[X]/Phi_71`, degree 70, `p61 = 2^61-1` of order 70 mod 71, so `R_q = GF(p61^70)`, one slot (`ring71.rs:1-27`) | `F_q[X]/(X^d+1)`, d a power of two (64 to 512 per role), q pseudo-Mersenne `2^32-99`, `2^64-59`, `2^128-...`; q = 5 mod 8, two factors (paper §3.2, §4.1) |
| arithmetic | 144-slot CRT domain `(X^128-1)(X^16-C)` over Fp61, exact for products of degree <= 138 (`ring71.rs:16-25`); Lean `Ring71Crt.crt71_mul` | NTT/CRT modelled on the LaBRADOR/Greyhound C code |
| commitment | 2 tiers: `t_i = A leaf_row_i` (rank `kappa_1`), root `u = B (G^-1(t) ‖ blinders ‖ masks)` (rank `kappa_0`), plus row-evaluation commitment `B_v` (`params.rs:117-154`) | 2 tiers: `t_i = A s_i`, `u = B G^-1(t)`, optional binary compression of `u` to 256-512 B (§4.5) |
| small values | Bit / Ternary columns: one limb, 64 values packed per ring, additions only (`tier1_muls == 0`); GeneralFp: 6 balanced base-2^11 limbs (`params.rs:24-111`) | depth-1 identity gadget for small digits and one-hot vectors; 3-bit balanced digits; cost scales with nonzeros |
| what an opening proves | linear form / MLE value at an `Ext5` point via an opening sum-check, plus Hamming weight and FastBool booleanity for Bit columns (`prover.rs:38-60`); the Hamming weight is published | MLE value at an extension point, batched across commitments; exact digit range check |
| norm argument | OuterLab: LaBRADOR-style folding with `C_{28,9}` / `C_{30,11}` challenges, outer commitments of `t` and cross terms, JL projections every round (1 or 2 x 256 rows), exact `l2` on the final witness (`outer_lab.rs:1-32`) | no JL; exact total squared norm certified by sum-check; optional operator-norm rejection of challenges (§6.2) |
| tiers | Everyday80: `delta_0 <= 1.0045`, beta 335, 97.8 classical / 86.1 quantum; Standard128: `delta_0 <= 1.003409`, beta 499, 145.7 / 128.2 (`ring71.rs:1134-1234`) | paper: 128-bit quantum (ADPS16, `0.265 beta`); repo today: 169 quantum / 186 classical, BKZ >= 638 (`how/security.md`) |
| zero knowledge | the plain opening and the slab wrap are not hiding (`dsig-compress/src/lib.rs:20-24`, `params.rs:38-51`); SLBZ (LNP-Lite with uniform-box rejection sampling and Module-LWE blinders, `mlwe_hiding.rs`) is the hiding variant | Whiteout: BlindFold pads, salted commitments (statistical, leftover hash lemma), discrete-Gaussian Sigma-protocol with exact rejection, `~1.013` attempts |
| multi-party | `co_akita71`: N-seat prover over secret-shared witnesses, one receipt (`co_akita71.rs:1-50`) | distributed proving by response chunking (§11) |
| planner | `AkitaShape::with_tier` searches `(l_row, b_t, b_v)` for least bytes (`params.rs:179-228`); `OuterLabPlan::build_for_tier` | offline planner plus an independent validator; MSIS width tables per rank (§12, App. C) |

Parameters as shipped: num_vars 12..28 (`params.rs:185`). The Lean-pinned OuterLab schedules
(`OuterLabSound.lean:2313-2352`, pinned in Rust at `outer_lab.rs:2320-2350`) have SIS ranks 5-21 and
widths of 96-28,937 ring elements.

## 2. Where it is used, and whether each use is live

| use | tier | status |
|---|---|---|
| `dsig-compress::wrap` `SlabAkitaProof` (SPA1): replaces a slab's BinPcs opening by claim batch + parity bridge + one Ring71 opening | Everyday80 (`wrap.rs:9`, `for_layout`) | tests (`tests/wrap.rs`, `tests/slab_akita_tiled.rs`) |
| `panzk-zkvm` semantic VM, `SemAkitaPolicy` (SVA7) | Everyday80 (`sem_vm.rs:5134-5139`) | tests only (`sem_vm_v2.rs`, `sem_vm_fields.rs`) |
| `dsig-sheetpan` chain tip `SheetpanAkitaTipProof` (SSA1) | Standard128 (`step.rs:139-142`) | one test (`flat_sheetpan_ivc.rs:71`), not a registered gate |
| SLBZ v2 (`slab_circuit_slbz`), hiding | caller's choice; callers' tests pick Everyday80 | `layerless_spine.rs` takes it only under `AllowLatticeTransport` and lists it in `lattice_exposure` until a hash proof replaces it (`layerless_spine.rs:25-31`); `qsag-cred::cap_fold` behind feature `cap-fold`; `settlement_wire.rs` codec |
| Bonsai weights (`bonsai-model::four_russians_sumcheck`) | Standard128 Ternary | `dreggference-node` `--prove=stapled` (CLI opt-in, `cli_total.rs:882-980`; `fi_journey.rs:572`). The batched prefill path moved to WHIR; the module says "the Akita path above stays for the homomorphic MPC callers" (`four_russians_sumcheck.rs:36-40`) |
| `co_akita71` | Standard128 | `dsig-dark-coord::proof_workpool`, `bonsai-model::co_stapled_mpc` / `algebraic_mpc`; no binary |
| Solana: `OLB1` OuterLab crank verifier, PikkuFold accumulator | both | in the SBF image (`dsig-solana-sbf/src/program.rs:857-861`); LiteSVM tests verify a bare OuterLab on a 16-128-ring synthetic witness, not an Akita opening of a slab proof (`svm_pq_zk_verifier.rs:3007-3046`) |
| EVM | none | no lattice verifier exists |

### Can the wrap take today's slab or sheetpan proof?

Yes, mechanically: `SlabAkitaProver` is a drop-in for `SlabProver` over the same `Layout` and
coprocessors (`wrap.rs`, `slab_akita_tiled.rs`). But it is **not a wrap of the final proof**: the
inner transcripts (Keccak-GKR, coprocessor sum-checks, wiring) ship unchanged, and only the table's
commitment and opening are replaced (`dsig-compress/src/lib.rs:20-24`). And its verifier is linear
in the table: the bridge's weight `W~(z)` is evaluated over all `2^l1` low indices
(`bridge.rs:361-390`; `DEFAULT_SLAB_BRIDGE_L2 = 0`, so `l1 = n`).

### Measured sizes (run today on hbox, one thread, the integrator's test binaries built 15:05 and 15:49)

`wrap-b4ae7913b0f999ad spine_akita_multi_coprocessor_simd_self_shout_channel_compresses_opening`
and `sem_vm_v2-9aedf24597694b0b scenario5...`; both green. The cost-model column is
`dsig-v2/lean/.lake/build/bin/cost-model profile 18 22` (built 16:28 today), opening only,
transparent.

| table | SlabAkita, Everyday80 (root + batch + bridge + opening) | BinPcs Qrom128, 48 B digests (measured) | common128 chain row, 32 B digests (Lean model) |
|---|---:|---:|---:|
| 2^16 bits (sem_vm ADT tree) | 40,697 B | - | - |
| 2^18 bits (sem_vm Merkle DAG) | 51,754 B (opening 47,268) | 61,704 B | 25,199 B, 0.13M CU, 7 tx |
| 2^20 bits (SIMD + Shout + channel) | 62,669 B (opening 58,023; overhead 4,646) | 99,952 B | 41,014 B, 0.15M CU, 11 tx |

Standard128, the tier comparable to the hash route's 128 bits, from the 2026-12-15 measurements
(`docs/notes/akita-breakdown.md`, `docs/notes/akita-setup-deferral.md`; local arm64, two threads,
busy machine), bare MLE opening of 2^20 dense bits, no bridge or batch:

| tier, 2^20 dense bits | root + proof | verify | verifier's matrix entries touched |
|---|---:|---:|---:|
| Everyday80, one limb | 59,118 B | 26.6 ms | 20,456,064 B |
| Standard128, one limb | 73,922 B | 49.7 ms | 35,142,912 B |
| Standard128, general Fp setup | 127,179 B | 49 ms (commit 276 ms, prove 314 ms, setup 109 ms) | - |

Times for the wrap itself were not printed by any test. The integrator has `bin dsig-lattice-pcs
--example bench_akita`, `test dsig-compress slab_akita_tiled ...` and the LiteSVM OuterLab test
queued for `lattice`; its 16:11 batch had not reached them by 16:45.

### What verifying it would cost on chain (estimate, arithmetic shown)

No measurement exists of an Akita opening verified on Solana or the EVM: the SBF image verifies
a bare OuterLab over 16-128 synthetic rings, and there is no EVM lattice verifier. From the
native verifier's own work:

* **Matrix work.** The Standard128 2^20 verifier references 35.1 MB of NTT matrix entries, i.e.
  30,506 ring entries of 144 slots, so about 4.4M Fp61 multiply-adds plus expanding the matrices
  from the seed (about 17 MB of XOF output at 70 x 8 B per ring). The verifier, not the proof,
  carries the setup: our OuterLab has no setup-product sum-check that would move it out
  (`akita-setup-deferral.md:66-70`); the published Akita does (setup offloading, +3-6 KB).
* **Bridge work.** `W~(z)` costs `2^20` `Ext5` multiply-adds at `l2 = 0`.
* **Solana.** At 10-20 CU a 61-bit multiply-add and about 1 CU a hashed byte, the matrix term alone
  is roughly 60-100M CU, i.e. 45-75 cranks of 1.4M CU, plus about 20 upload transactions for
  74 KB. The hash route's 2^20 opening is 0.15M CU and 11 transactions; today's whole banked
  JoinSplit verifier is 39.2M CU and 145 stage packets (`solana-workloads.md:143-146`).
* **EVM.** 4.4M `MULMOD`s at 8 gas is 35M gas before hashing (about 3M gas for 17 MB through
  `KECCAK256`) and memory expansion: more than a block. Calldata for 74 KB is 1.18M gas.

## 3. Security: what each use rests on

| assumption | where it is sized | what Lean states |
|---|---|---|
| Module-SIS over `Z_p61[X]/Phi_71`, `l2`, for `A`, `B`, `B_v` and every OuterLab round | `sis_rank_ring71_for_tier` (`ring71.rs:1623-1640`): the Micciancio-Regev root-Hermite formula `delta_0 = 2^((log2 beta)^2 / (4 * 70 kappa * log2 q))` with the `71^(1/140)` canonical-embedding factor, Chen 2013 `delta(beta)`, Core-SVP `0.292 beta` classical (BDGL16) and `0.257 beta` quantum (Chailloux-Loyer 2021). Not the lattice-estimator. Ring structure ignored | `OuterLabSound.planSoundnessCheck` on six Everyday80 schedules (nv 16, 20, 24) checks every matrix against `delta_0 <= 1.0045`; **no Standard128 schedule is checked in Lean**; `TailExtraction.ring71_tier_core_svp_bits` is arithmetic on `0.257 * 335` etc., and `BkzBlocksize` that `delta(beta)` reaches the two ceilings at 335 and 499 and not one below |
| relaxed binding and the slack of extraction | `beta_B = 2 b_ext`, `beta_A = 8 * op2_ceil * b_ext` (113 Everyday80, 124 Standard128), `b_ext` from the JL bound `16 B / sqrt(30)` (`params.rs:304-321`, `outer_lab.rs:18-32`) | `multi_ring_outer_lab_sis_bound`, `mulPhi71_sq_le_113`, `standard128_chal30_11_soundness_and_op2`. **Not proved**: the JL lemma (cited, failure `2^-128` per projection), rewinding/forking, and knowledge soundness of the opening as a whole: `OuterWrap.wrap_end_to_end_sound` takes it as the hypothesis `extractor` (`OuterWrap.lean:675-683`) |
| honest-prover norm | an empirical growth factor (68-128 measured, 180-256 used) for `||sum c_i s_i||^2` (`params.rs:266-273`) | completeness only; not stated |
| random oracle / Fiat-Shamir | TurboSHAKE transcripts; challenge selection with 32-64 trials, charged (`2 * 32 / |C_{30,11}| = 2^-131.69` per round; Lean `outerLab_fold_grind64_sound`) | per-round errors and the Standard128 union bound `< 2^-128` (`TailExtraction.standard128_slb_union_bound`); the classical ROM step and any QROM argument are not stated |
| Module-LWE (hiding; SLBZ, coAkita71 only) | `mlwe_hiding.rs`: primal uSVP and dual estimates, uniform blinders on `[-h+1, h]`, thresholds BKZ 312 (Everyday80) / 499 (Standard128); "does not account for hybrid/algebraic" methods (`mlwe_hiding.rs:27-29`) | `Phi71LnpLiteZk.slbz_v2_end_to_end_hvzk_simulatable` with front-end simulatability and the Module-LWE hybrid as hypotheses; SLBZ's row-fold abort term is measured, not bounded |
| the wrap's own steps | claim batch, parity bridge (`< 2^-290`) | proved: `blinded_bridge_sound`, `wrap_two_stage_sound`; but nothing ties the Rust `SlabAkitaVerifier` to that model |

Notes on the estimate. The quantum Core-SVP constant `0.257` is the newer and less conservative one;
Akita uses ADPS16's `0.265` (ours at beta 499 would read 132.2 bits under it). Everyday80 is
86 quantum bits: every SlabAkita and sem_vm comparison in the tree against BinPcs Qrom128 compares
an 86-bit lattice opening with a 128-bit hash opening.

### The 2026-11-30 quantum algorithm and our parameters

What the paper proves (fetched in full): module-lattice results **only for power-of-two
cyclotomics** `Z[x]/(x^n+1)` (p. 5); for other rings of module rank >= 2 it gives only canonical
filtrations and isometries (p. 13). Approximate SVP/SIVP/CVP within `O(kn)` (Thm B, p. 63) in time
`2^(C log^2 m*) beta^C` with `ln m* <= C (k^2 ln 2n + k^4)`; quasi-polynomial only for
`k <= polylog n`, and worse than `2^(kn)` once `k > n^(1/7)` (p. 49). Module-SIS (Thm D(a),
pp. 87-88): for `A` in `R_q^(d x k)` it finds `||y|| <= O(kn) q^(d/k)`, where `k` is the **column
count**. Module-LWE (Thm 9.1): search, rank `d <= polylog n`, `d` samples, `sigma/q < n^(-1/2)`.
Part 2 rests on an unproven sampling hypothesis. It is stated to be "not practical" for ML-KEM and
ML-DSA parameters.

Bearing on ours:

* Our ring `Q(zeta_71)` is outside the module results as stated (prime conductor 71, not a power of
  two). The published Akita's rings are inside that family.
* In both cases the relevant `k` is far outside the regime. For our Module-SIS instances the
  column counts are 96 to 28,937 ring elements against `n = 70`, where `n^(1/7) = 1.84`; for the
  hiding instances the secret rank is `k - kappa` ring elements for the sized `k`. The bound grows as
  `2^(k^8)` in the exponent; it gives nothing at these sizes.
* "Our ring is a field" is a property of `q`, not of the number field. `p61` is inert in
  `Z[zeta_71]`, so `R_q` has no CRT slots and no NTT splitting to project onto (the published
  Akita's book lists CRT-splitting and subfield-projection methods as outside its estimates). But the
  lattices any reduction algorithm works on are `Z[zeta_71]`-modules, and `Q(zeta_71)` is a cyclic
  Galois extension of degree 70 with proper subfields of degree 2, 5, 7, 10, 14 and 35. So: less
  structure modulo `q`, not less structure in the field.
* Not determined: whether the paper's techniques extend to non-power-of-two cyclotomics; the
  constants `C`; whether the sampling hypothesis holds; any effect on decision Module-LWE.

## 4. Against the published Akita and Whiteout

Like for like where the numbers allow. Theirs: paper Table 9 (Ryzen 9 9950X, one thread, 128-bit
quantum ADPS16), the Akita book (current 169-bit parameters), Whiteout Table 4 (M4 Max).
Ours: the 2026-12-15 measurements above (arm64, two threads). Machines, thread counts and security
constants differ; read ratios to an order of magnitude.

| | ours, Standard128 | published Akita |
|---|---|---|
| opening size | 73,922 B at 2^20 dense bits | 61.3 KB at 2^27 (paper, 128-bit); 70.7-84.7 KB across 13 production cases, 75.5 KB for a 2^28 dense fp128 polynomial (repo, 169-bit) |
| size growth | from 2^16 to 2^20, Everyday80: 37.7 to 59.1 KB | `O~(log N)`; 61.3 KB at 2^27, 67.3 KB at 2^35 with setup offloading |
| verifier | 49.7 ms at 2^20 (2 threads) | 7.6 ms at 2^27 (1 thread); 16.2 ms at 2^35 offloaded |
| commit + open | 276 + 314 ms at 2^20 (general setup, 2 threads) | 0.100 + 0.998 s at 2^27 (1 thread) |
| per committed bit, commit + open | about 1.1 us thread-time | about 8.2 ns: two orders of magnitude apart |
| zero-knowledge overhead | SLBZ: separate construction, sizes in `tests/labinius71.rs`; not measured here | Whiteout: +13.4 KiB at 2^20 cycles, +9.5 KiB at 2^24; prover +0.64-0.69 s one thread; verify +6.7-8.4 ms |
| hiding assumption | Module-LWE (uniform blinders) | statistical (salt, leftover hash lemma), classical ROM; MLWE salts would be 2.4-5.7x shorter, proofs within 37 B |
| masking | uniform box with exact rejection; abort leaks one bit whose probability is independent of the witness (`co_akita71.rs` guardrail 3) | discrete Gaussian, exact rejection, expected 1.013 attempts, at most 32 |
| soundness argument | per-round errors in Lean, extraction cited (JL, rewinding), opening knowledge soundness assumed | Thm 10.31: ROM knowledge soundness from Module-SIS, written proof; no QROM; open ledger items in issue #120 (2^-119.72 response ledger; 2^-127.06 extraction term) |

They have and we do not: setup offloading (the verifier stops expanding the CRS); batched openings
across separately formed commitments; a parameter planner with an independent validator and MSIS
width tables per rank; norm checks without JL slack; a written knowledge-soundness proof; a
discrete-Gaussian masking sampler with a stated statistical distance; a 2^35 offloaded mode;
GPU (Metal) proving. We have and they do not: `co_akita71`, one receipt from N seats over
secret-shared witnesses; Lean statements for the per-round algebra and the deployed Everyday80
schedules; an SBF crank verifier for OuterLab; a commitment ring with no CRT slots mod q.

## 5. Judgment

**(a) A lattice wrap of the final proof is not the answer to on-chain size here.**
At 2^20 bits the hash route's common128 chain opening is 41.0 KB, 0.15M CU, 11 transactions
(model; the 32-byte figure is the 48-byte formula with the constant changed). Our lattice opening
at the matching tier is 73.9 KB bare and about 77 KB with the slab wrap's batch and bridge
(+3.0 KB); even the 86-bit Everyday80 wrap is 62.7 KB. Its verifier touches 35 MB of matrix entries and the
bridge adds `2^20` field operations: tens of millions of CU on Solana and more than a block on
the EVM (estimate above). And it adds Module-SIS, with knowledge soundness held as a hypothesis
in Lean. The published Akita is smaller and its verifier much cheaper (setup offloaded), but at
61-85 KB it is still above 41 KB, and it is a whole PCS whose PIOP is over a prime field.
For a JoinSplit the proof is 265-269 KB, of which 181 KB is authentication siblings
(`solana-workloads.md:143-152`); 32-byte digests and the common128 rows attack exactly that term.
Against today's Qrom128 rows the Everyday80 wrap is already smaller at 2^18 (51.8 against 61.7 KB);
against common128 it is larger at every size measured (2^18: 51.8 against 25.2 KB; 2^20: 62.7
against 41.0 KB; 2^21: 67.3 against 47.6 KB). Bytes alone would turn around for large tables:
common128 is 122 KB at 2^26 and 181 KB at 2^28, while a lattice opening grows by a few KB per
doubling (the published Akita: 75.5 KB for a dense 2^28 polynomial). Our Standard128 size at
2^24-2^28 is not measured (`bench_akita` measures Standard128 only at 2^20). Those sizes are the
sheetpan step (2^28), not a JoinSplit (about 2^20), and the on-chain verifier cost grows with them. `layerless_spine`'s policy (lattice transport opt-in,
listed as exposure until re-anchored by a hash proof) is the right shape for whatever stays.

**(b) Worth evaluating as a commitment for small values, but not by porting ours.**
The published system's speed is committing small digits and one-hot vectors with additions, with
no encoding blowup and cost by support. Ours has the same property in its Bit and Ternary columns
(64 values per ring, additions only), yet is about two orders of magnitude slower per bit and
several times slower to verify. What stands in the way: (1) our circuits are over `GF(2^64)` /
`GF(2^320)`; a prime-field commitment needs the parity bridge (O(N) verifier, 320 counts per
slice) or the `R_243` ring switch of LaBinius71 (`Phi_243` mod 2 is `GF(2^162)`), so the lattice
commitment does not compose with the binary sum-checks for free; (2) `dsig-sidecar` is prime-field
but its fields are 255-381-bit curve fields, not `p61` or Akita's pseudo-Mersennes; (3) the
verifier cost on chain. A useful experiment: commit a Bit column with the `R_243` Tier-0 and open
it with a setup-offloaded opening, and compare commit throughput and bytes with the common128
binary opening at 2^24-2^28.

**(c) Stale against today's tree.**
* `ring71.rs:8-9`: "the shipped ring is `crate::ring64`"; Ring64 is test-only.
* `ternary_bonsai.rs:6`: "every `Ring64` element of 64 trits".
* `TailExtraction.lean:5,24,35,423` and `Phi71Field.lean:14` describe `tail.rs` and `lab.rs`, which
  do not exist.
* `wrap.rs:52`: "`AkitaProof` opening (~31-36 KiB)"; measured 47-58 KB.
* The size comparisons in `tests/wrap.rs:550-556` and `sem_vm_v2.rs:459-466` compare Everyday80
  with BinPcs Qrom128 at 48-byte digests; neither tier nor digest is the comparison that matters now.
* Lean checks no Standard128 OuterLab schedule, while the sheetpan tip, Bonsai weights and
  coAkita71 use Standard128.
* The quantum Core-SVP constant (0.257) and the absence of the lattice-estimator: the published
  Akita moved to 169 quantum bits with an estimator-checked planner.
* `bonsai-model` keeps the Akita path only for the MPC callers; the stapled CLI path still commits
  weights with Akita while prefill uses WHIR.
* `fold_ring71.rs` compiles only under `cfg(test)`; PikkuFold has no caller outside its file and
  the SBF program (survey `wraps-recursion-chain.md` §1.5-1.6). Both are research constructions to
  keep, not dead code.

## 6. The published Akita as a replacement, measured (2026-12-17, evening)

Our construction is renamed OuterLab71 (ember, 2026-12-17); "Akita" below means only the
published scheme.

### Licence

`github.com/LayerZero-Labs/akita`: every workspace crate declares `license = "Apache-2.0 OR MIT"`;
the repository carries `LICENSE-APACHE` (Apache License 2.0) and `LICENSE-MIT` ("MIT License,
Copyright (c) 2025 a16z", the standard permission grant). The Whiteout code lives in `a16z/jolt`
(PR 2349, closed unmerged, branch `whiteout/w3-sigma`), which also ships `LICENSE-APACHE` and
`LICENSE-MIT`. Both are permissive: we may depend on it or vendor it, keeping the notices. The
`third_party/lattice-estimator` submodule (malb) is used only for offline cross-checks; it was not
fetched or built, and its licence was not established. Akita's README: "not yet a formally audited
production release", no backward-compatibility guarantees, and the PCS itself "does not provide
zero knowledge".

### How it was run

Cloned outside the repository into `persvati:/home/ember/mdpool/lattice/akita-src` and
`hbox:/tank/lanes/lattice/akita-src`, at two pinned commits:

* **169-bit** (current): `b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96` (main, 2026-12-11), toolchain
  1.99.1 (the same as ours), policy `Quantum169BitADPS16`.
* **128-bit**: `6d135405e`, the parent of `dfdbd7674` ("raise Module-SIS to NIST security category
  3 (169-bit ADPS16)", 2026-10-20). The current code rejects the retired 128-bit policy tag, so this
  is the newest code at 128 bits; it predates later prover work (`e65991cd4` moved one-hot to K=16).

Build scripts read first: the workspace has none outside `profile/akita-recursion` (not built);
the only non-standard one among dependencies is `jolt-algebra`/`jolt-field` (Jolt git revs
`25d87ba` and `1618f4b`), which validates the toolchain through a Python script that runs only
`git` and `cc --version`, and assembles bundled field-arithmetic `.S` files. No network access.
Built with `--features parallel,profile-ci-fp128-base,profile-ci-fp64,transcript-keccak --example
profile` through `swarm-slot`; measured with the repository's own profile harness
(`crates/akita-pcs/examples/profile`): setup, commit, prove, encode, verify, one opening of one
multilinear polynomial at one extension-field point. The harness only runs sizes with a trusted
schedule row: dense fp64 at 2^20, 2^26, 2^28, 2^30; dense fp128 at 2^24-2^30; one-hot fp64 at 2^28
and up (one nonzero per 16 entries). Dense rows are uniformly random full-field values. There is no
harness row for dense small integers (ternary); the paper prices them at gadget depth 1.

Ours: `bench_outerlab --sweep` (then `bench_akita`, added for this, `BENCH_TIERS`, `BENCH_VARS`, `BENCH_KINDS`), the
same statement through `prove_open` / `verify_open`, built in a lane copy of the integrator's
persvati tree. Hash: `cost-model profile` (Lean model; opening bytes, Solana CU and transactions,
one-core prover time; 32-byte digests), with a trit counted as 2 bits.

### One thread, persvati bench core (Zen 5, pinned 4.0 GHz, `bench-mode exec --cpu 2`)

| values N | scheme | values | quantum bits | commitment + proof | commit | prove | verify |
|---|---|---|---|---:|---:|---:|---:|
| 2^20 | OuterLab71 Everyday80 | ternary | 86 | 1,602 + 58,518 B | 130 ms | 461 ms | 40.5 ms |
| 2^20 | OuterLab71 Standard128 | ternary | 128 | 2,136 + 72,780 B | 171 ms | 801 ms | 67.7 ms |
| 2^20 | OuterLab71 Standard128 | Fp61 | 128 | 5,340 + 129,864 B | 309 ms | 1,803 ms | 139 ms |
| 2^20 | Akita 128-bit | fp64 | 128 | 63,452 B | 19.7 ms | 354 ms | 3.9 ms |
| 2^20 | Akita 169-bit | fp64 | 169 | 68,175 B | 23.5 ms | 361 ms | 3.9 ms |
| 2^24 | OuterLab71 Standard128 | ternary | 128 | 2,670 + 98,402 B | 3,852 ms | 4,475 ms | 262 ms |
| 2^24 | OuterLab71 Standard128 | Fp61 | 128 | 5,874 + 176,119 B | 5,512 ms | 13,583 ms | 529 ms |
| 2^24 | Akita 128-bit | fp128 | 128 | 68,217 B | 758 ms | 1,301 ms | 12.8 ms |
| 2^24 | Akita 169-bit | fp128 | 169 | 73,547 B | 694 ms | 1,946 ms | 10.9 ms |
| 2^26 | Akita 128-bit | fp64 | 128 | 66,239 B | 1,238 ms | 1,628 ms | 10.7 ms |
| 2^26 | Akita 169-bit | fp64 | 169 | 72,119 B | 856 ms | 2,593 ms | 8.9 ms |
| 2^28 | OuterLab71 Standard128 | ternary | 128 | 3,204 + 124,110 B | 71,233 ms | 42,783 ms | 1,002 ms (10.8 GB peak) |
| 2^28 | Akita 128-bit | fp64 | 128 | 66,332 B | 8,261 ms | 5,186 ms | 17.9 ms |
| 2^28 | Akita 169-bit | fp64 | 169 | 72,684 B | 4,494 ms | 9,451 ms | 16.9 ms |
| 2^28 | Akita 169-bit | fp128 | 169 | 75,564 B | 10,977 ms | 19,059 ms | 26.5 ms |
| 2^28 | Akita 128-bit | one-hot fp64 | 128 | 64,343 B | 109 ms | 536 ms | 7.4 ms |
| 2^28 | Akita 169-bit | one-hot fp64 | 169 | 70,375 B | 1,693 ms | 1,132 ms | 7.7 ms |
| 2^30 | Akita 169-bit | one-hot fp64 | 169 | 71,940 B | 6,903 ms | 3,040 ms | 11.9 ms |

Akita's proof bytes are the harness's `native_total`; its commitment is not in that figure (the
book gives 256 B compressed). OuterLab71's Everyday80 and Fp61 rows at 2^28 were not run.

The hash commitment, the same N trits as 2N bits, opening only (Lean model, one core):

| bits | Everyday80 chain row | Classical128 chain row | common128 chain row | prover |
|---|---:|---:|---:|---:|
| 2^21 (2^20 trits) | 69,427 B, 0.58M CU, 19 tx | 77,660 B, 0.33M CU, 21 tx | 55,176 B, 0.42M CU, 15 tx | 27 ms |
| 2^25 (2^24 trits) | 143,066 B, 1.09M CU, 38 tx | 162,746 B, 0.80M CU, 43 tx | 107,217 B, 0.76M CU, 29 tx | 215 ms |
| 2^29 (2^28 trits) | 266,819 B, 1.91M CU, 71 tx | 283,284 B, 2.06M CU, 75 tx | 192,145 B, 1.28M CU, 51 tx | 1.97-2.43 s |

All threads on hbox (Akita 169-bit only, `swarm-build`, load average 43 on 24 threads from other
seats): dense fp64 2^20 0.17 + 1.97 s, 2^26 1.66 + 6.50 s, 2^28 7.44 + 15.4 s; dense fp128 2^24
1.34 + 5.13 s, 2^28 17.0 + 21.2 s; one-hot 2^28 2.34 + 4.33 s, 2^30 10.1 + 8.84 s (commit +
prove). Slower than one quiet persvati core: hbox had no idle cores, so these are not a usable
multi-thread figure, and OuterLab71 was not run there.

What the table says. Against OuterLab71 at the comparable tier, Akita commits arbitrary 64-bit
values 5-16 times faster than OuterLab71 commits trits (2^20: 23.5 against 171 ms; 2^28: 4.5
against 71.2 s), proves 2-5 times faster, verifies 17-60 times faster, and its proof stays at
63-76 KB from 2^20 to 2^30 while ours grows from 75 to 127 KB, at 169 quantum bits against our
128. Against the hash rows, Akita's bytes are smaller from 2^24 trits up (73 against 107-163 KB)
and 2.6-3.9 times smaller at 2^28 trits (73 against 192-283 KB); the hash opening proves faster
(2 s against 5-19 s at 2^28) and is the only one with a Solana verifier.

### What adopting it for the model weights would take

* **Fields.** Akita's fields are `2^32-99` (ext 4), `2^64-59` (ext 2) and a 128-bit prime
  `2^128-0x...` (ext 1); its openings are at points of those extensions. Bonsai's weights are
  ternary integers, so committing them in Akita's ring is free of field questions (depth-1 digits,
  no blowup). But Bonsai's matmul sum-check (`four_russians_sumcheck.rs`) runs over
  `B61Ext5 = Fp61[X]/(X^5-X-5)` and produces its weight claim `W~(r_2, r_3)` at an `Fp61^5` point.
  An Akita opening cannot answer a claim at an `Fp61^5` point: the multilinear extension in another
  field is another statement. There is no bridge in the tree for that (our parity bridge goes
  `GF(2^320)` to `Fp61` and costs an O(N) verifier). The clean route is to run the weight side of
  the matmul sum-check in Akita's fp128 field: the integers involved (trits, 10-bit activations,
  exact `PTQ1_0` scales `|M| < 2^40`, sums over K <= 17,408) fit without wrap in 128 bits, and the
  fp16 group scales become a second small-valued polynomial (the `fp128_dense_bounded` schedule
  exists). The rest of the inference proof (VRF sampling, transcript chaining) is field-agnostic
  bytes and hashes.
* **Model root.** "W committed once and opened once per block" is Akita's batched opening:
  claims on separately formed commitments share one proof (paper §1.1). Today a market reply
  carries one OuterLab71 opening per projection, 50,579 B on average (6,878,725 B over 136 checks,
  `market-verify-batch.md:11`); a batched Akita opening per block would be one ~70-76 KB proof for
  all of them. Not measured: the harness's multi-group modes need schedule rows we did not admit.
* **Verifier.** Direct mode scans the setup prefix (the 4-27 ms above). Setup offloading replaces
  the scan with a setup-product sum-check plus one carried prefix opening (`book/src/how/
  setup-offloading.md`), so the verifier no longer recomputes the matrices; it is selected by
  recursive schedule rows (`fp128_onehot_recursive`, `fp64_dense_recursive`, ...) and pays only
  when the verifier runs inside another proof or on chain. OuterLab71 has no counterpart.
* **What stays ours.** `co_outerlab71` (today `co_akita71`): N seats over secret-shared witnesses
  producing one receipt. Akita's distributed proving splits one prover's work; it is not a
  multi-party prover. Akita's commitments are linear (Ajtai), so the same construction could be
  rebuilt over them, but that is new work. Also ours: the SBF OuterLab crank verifier, SLBZ, LNP-Lite,
  PikkuFold, the `R_243` ring switch: research constructions that stay.
* **Dependency footprint.** Eighteen `akita-*` crates plus Jolt's `jolt-field`, `jolt-poly`,
  `jolt-transcript` at a pinned git revision and arkworks; same toolchain (1.99.1).

### Trust

* **Akita**: written proofs. Paper Thm 10.31, knowledge soundness of the Fiat-Shamir opening in the
  classical ROM from Module-SIS; no QROM analysis; the later-fold response model is a completeness
  heuristic; open ledger items in issue #120 (response ledger about 2^-119.72, D64 extraction term
  2^-127.06); Module-SIS priced by their Rust estimator checked against the lattice-estimator, at
  169 quantum bits (ADPS16). Not audited.
* **OuterLab71**: Lean states the per-round algebra and checks the six Everyday80 schedules;
  knowledge soundness of the opening is the hypothesis `extractor`; no Standard128 schedule is
  checked; Module-SIS by a root-Hermite formula and Core-SVP constants, 128.2 quantum bits (CL21).
* **Nothing of Akita is formalised by us.** Adopting it means the Lean side states its opening's
  knowledge soundness as an assumption, as it already does for ours; the difference is that Akita's
  assumption has a published proof behind it and a larger security margin.

### Recommendation

**Replace OuterLab71 with the published Akita for the model weights**, as the lattice option of
the weights path, not as the default: the hash route (WHIR for the batched prefill, the binary
opening on chain) stays the default and the only on-chain route. On every axis measured Akita
dominates OuterLab71 for this statement (bytes, commit, prove, verify, and security margin), and
against the hash rows it wins on bytes from 2^24 values up, which is the weights' regime. The
first step is a prototype: the weight side of the matmul sum-check in fp128, the weights and scale
tables committed once, one batched opening per block, measured against today's 50.6 KB per
projection. **Keep OuterLab71** as a research construction (renamed) and for `co_outerlab71`,
which Akita has no counterpart for; do not extend it for weights.
