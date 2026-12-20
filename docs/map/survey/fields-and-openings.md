# Survey: fields and openings (`dsig-field`, `dsig-binfield`, `dsig-ring-switch`, their Lean)

- Commit read: `95298427` (branch `main`), 2026-12-11.
- Tags: **[R]** read in the cited file, **[I]** inferred.
- Paths are relative to `/Users/ember/dev/dregg-winter-workshop/dsig-v2/` unless they start with
  `panzk/` or `onion/` (relative to the workshop root).

**Read whole (module docs) and by signature.** I read every module header in full for
`crates/dsig-field/src/*` (including `keccak/{pow,bitsliced,simd}.rs`), every module of
`crates/dsig-binfield/src/*`, and every module of `crates/dsig-ring-switch/src/*` including
`bitz_bridge/{zk,zk_leaf,sparse_gkr}.rs`, plus all three manifests. By signature (the `pub` items):
`pcs.rs`, `pcs_plan.rs`, `accounting.rs`, `zk_basefold.rs`, `zk_ligero.rs`, `zk_pcs.rs`,
`zk_bitpcs.rs`, `zk_sumcheck.rs`, `zk_masks.rs`, `merkle.rs`, `transcript.rs`, ring-switch
`params/prover/verifier/seam/bitz_bridge`. I read these bodies: `BinPcsParams::{new_with_pow,
new_with_schedule, with_queries, build_params, for_target, canonical, challenge_rounds_of,
descriptor}`, the head of `verify_inner`, `accounting.rs` lines 1-125 and 500-700,
`ZkBaseFoldParams::{new_with_pow, new_with_schedule}` and `compute_dimensions_payload`,
`ZkPcsParams::qrom_128`, `ZkLigeroParams::new`, `BinZkProfile`, `BitzParams::{new,with_split}`,
`seam.rs` lines 205-298, and the slab's backend selection (`crates/dsig-slab/src/zk.rs` 1-80,
1110-1160). Lean, header in full and theorem list by name: `Spine/Batch.lean`,
`Spine/BinPcsBridge.lean`, every `ConcreteSecurity/*.lean` (BinPcs files read in full),
every `BinField/*.lean` (header only), `Crypto/{ZkBaseFold, CosetZkBaseFold, ZkBitPcs,
ZkSumcheckChar2, BitzZkBridge, BitzZkGkr, BitzZkGkrCompose, BitzZkHvzk, BitzZkLeaf}.lean`.
Callers found by repository-wide `rg` over `*.rs` (excluding `target/`).

**Mid-edit at read time.** `lean/Dsig/Spine/Batch.lean` was clean at session start and is
modified now (1767 lines at my first `wc`, ~1950 when read; it now imports `BinPcsAffine` and
states the affine opening). `lean/Dsig/ConcreteSecurity/BinPcsAffine.lean` is untracked. The
`dsig-sheetpan` in-circuit BinPcs verifier (`circuit.rs`, `circuit_layout.rs`, `gadgets.rs`) is
modified by another lane. See Observation 1 for what this leaves inconsistent.

**Not reached.** `dsig-whir` and `dsig-keccak-gkr` internals (outside my area, used here as
black boxes); the bodies of `zk_basefold.rs` past the parameter code, `zk_ligero.rs` past
`ZkLigeroParams::new`, `bitz_gkr.rs`, `sparse_gkr.rs`, `ext.rs`, `tower.rs`, `clmul.rs`;
the Lean proofs themselves (only statements and headers); the Lean models of `Fp61`/`Ext5`
(not under the directories I was given); `Crypto/HalfDimRingSwitch.lean`,
`Crypto/PadsInterpolation.lean`, `Crypto/BitzMaskedRound.lean` (cited by my area, not in it).

---

## 1. Constructions

### 1. `Fp61`, the prime base field
- **What**: `F_p`, `p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`; two-adic subgroup of order `2^54`. [R] `crates/dsig-field/src/fp.rs:1-8`
- **Where**: `dsig-field/src/fp.rs` (693 lines), type `Fp`; reduction `reduce122` by shifts only. [R]
- **Layer**: field. **Proof system**: `Fp61` with WHIR (prime side).
- **Interface**: `Field` and `FromXof` traits (`field.rs`, shared with the binary fields). [R] `crates/dsig-field/src/field.rs:1-2`
- **Security**: n/a. **Lean**: not in my directories (not reached).
- **Used by**: WHIR, `dsig-piop`, ring switch, BitZ bridge (as `Ext5` claims), every prime-side crate. [I]
- **Overlaps**: none. **State**: unchanged 12-10/11 per `git log`. [R]

### 2. `Ext5`, the prime challenge field
- **What**: `E = F_p[X]/(X^5 - X - 5)`, `|E| ~ 2^304.94`; no intermediate subfield. [R] `crates/dsig-field/src/ext5.rs:1-11`
- **Where**: `ext5.rs` (793 lines), `Ext5`; Karatsuba 15-product multiply; Itoh–Tsujii inverse. [R]
- **Layer**: field. **Proof system**: `Fp61`/WHIR challenges.
- **Interface**: same traits; `pack.rs` encodes it in 305 bits. [R] `crates/dsig-field/src/pack.rs:1-8`
- **Security**: irreducibility checked by a Rust unit test (Rabin). [R] `ext5.rs:3-4`
- **Lean**: not reached. **Used by**: WHIR, ring switch (`r_p` points), BitZ (`r_p : [Ext5]`). [R] `crates/dsig-ring-switch/src/bitz_bridge.rs:792`
- **Overlaps**: `BinExt` plays the same role on the binary side (320 vs ~305 bits). [I]

### 3. `GF2_64` and carryless multiply
- **What**: `GF(2^64) = GF(2)[X]/(X^64+X^4+X^3+X+1)`; multiply = one `clmul_u64` + 9-op reduction. [R] `crates/dsig-binfield/src/gf64.rs:1-4`
- **Where**: `dsig-binfield/src/gf64.rs` (410), `clmul.rs` (1112: PCLMULQDQ, VPCLMULQDQ, PMULL, portable). [R] `clmul.rs:1-2`
- **Layer**: field. **Proof system**: binary (code alphabet of every binary opening).
- **Interface**: `GF2_64(pub u64)`; codewords of `BinPcs` and the ZK openings live here. [R]
- **Lean**: `Dsig.BinField.GF2_64` (model, lawful field, `irreducible_m64` by Ben-Or certificates); `Dsig.BinField.GF64Words` transcribes the Rust `clmul_portable`/`reduce128` and proves `rmul_eq_gmul` and `toKN_gmul` (word-level model of the artifact, transcribed by hand); `Dsig.BinField.Kat` compares Rust products to the model on sample inputs. [R] `lean/Dsig/BinField/GF2_64.lean:1-15`, `GF64Words.lean:1-15`, `Kat.lean:1-10`
- **Used by**: all binary constructions; `dsig-vulkan` mirrors the encoder. [R]
- **State**: unchanged.

### 4. `BinExt = GF(2^320)`, the binary challenge field
- **What**: `GF(2^64)[Y]/(Y^5+Y^2+1)`, `|E| = 2^320`. [R] `crates/dsig-binfield/src/ext.rs:1-6`
- **Where**: `ext.rs` (2976 lines): `BinExt`, `BIN_EXT_BYTES` (40), `dot`, `dot_gf64`, `coset_fold_ext_slice`, `lerp_gf64_ext_slice`. [R]
- **Layer**: field. **Proof system**: binary slab over `GF(2^64)` with `GF(2^320)` challenges.
- **Lean**: `Dsig.BinField.BinExt` (`BinExt320`, irreducibility by Ben-Or certificates); the header says equality of the Rust Karatsuba product with the model "is not proved here", only KATs (`Dsig.BinField.Kat`). [R] `lean/Dsig/BinField/BinExt.lean:4-12`. `ReducibleFalsifier` shows the domain law needs irreducibility. [R]
- **Used by**: every binary opening, sum-check and GKR. [R]
- **Overlaps**: the Solana verifier's `GF(2^192)` and `Gf162Field` (Lean `Crypto/Gf162Field.lean`) are other binary challenge fields (not surveyed). [I]

### 5. Wiedemann tower
- **What**: `GF(2) -> GF(2^2) -> ... -> GF(2^256)` with an explicit verified `Wiedemann64 <-> GF2_64` isomorphism. [R] `crates/dsig-binfield/src/tower.rs:1-7`
- **Where**: `tower.rs` (539), re-exported `Wiedemann8..Wiedemann256`. [R] `lib.rs:38`
- **Layer**: field. **Lean**: none found. **Used by**: not traced (no caller search run). [I: probably tests/compat only]

### 6. Keccak-p, TurboSHAKE256 and proof-of-work
- **What**: `Keccak-p[1600,n_r]`, Keccak-256, SHA3/SHAKE, RFC 9861 TurboSHAKE128/256; the commitment digest is TurboSHAKE256 truncated to 50 bytes (400 bits); 32-byte `Digest32` also exists. PoW: `TurboSHAKE256(seed||nonce)` with `bits` low zero bits. [R] `crates/dsig-field/src/keccak.rs:1-7`, `keccak/pow.rs:1-12`
- **Where**: `keccak.rs` (1126), `keccak/simd.rs` (1351, 8/4/2-way dispatch), `keccak/bitsliced.rs` (373, 64 instances bitsliced: the Keccak-GKR trace layout), `keccak/pow.rs` (449: `grind_pow`, `pow_ok`). [R]
- **Layer**: hash/Merkle. **Proof system**: shared by binary and Circle-P256 provers. [R] `pow.rs:1`
- **Security**: digest 400 bits feeds the envelopes' `4 t^2 / 2^400` and `6380 t^3/2^400` terms. [R] `crates/dsig-binfield/src/accounting.rs:22-24`
- **Lean**: none in my area. **State**: unchanged.

### 7. Poseidon2 (width 16 over `Fp61`)
- **What**: width-16 Poseidon2 with the constants and S-box order "used by the commitment and circuit implementations". [R] `crates/dsig-field/src/poseidon2.rs:1-2`
- **Layer**: hash. **Used by**: not traced. **Overlaps**: TurboSHAKE is the commitment hash of everything in this area; Poseidon2 is the in-circuit-friendly alternative on the prime side. [I]

### 8. Octopus Merkle trees (50-byte and 32-byte)
- **What**: binary Merkle trees with Steiner/Octopus-deduplicated multi-openings (only siblings the verifier cannot recompute). [R] `crates/dsig-field/src/merkle.rs:1-7`
- **Where**: `dsig-field/src/merkle.rs` (`MerkleTree`, `hash_leaves`, `root_from_opening`, `hash_field_leaf`); `dsig-binfield/src/merkle.rs` adds GF2_64/BinExt leaf hashers (`hash_leaf_gf64`, `hash_leaf_ext`, `tree_of_*_fibers`, `bit_reverse`) and a crate-private `MerkleTree32` with `hash_node32` for 32-byte digests. [R] `crates/dsig-binfield/src/merkle.rs:3-37,151-260`
- **Layer**: hash/Merkle. **Interface**: roots are `Digest` (50 B) or `Digest32` (32 B); `ZkDigest` in `zk_basefold.rs:1214` and `LigeroRoot` in `zk_ligero.rs:156` wrap the choice. [R]
- **Security**: 50 B for `BinPcs`, `zk_pcs`, `Standard128`; 32 B for `Everyday80`. [R] `zk_basefold.rs:2-3`, `zk_ligero.rs:11-16`
- **Lean**: no Merkle model; the BinPcs theorem takes `merkleCollision : Prop` as a hypothesis. [R] `lean/Dsig/ConcreteSecurity/BinPcsPlan.lean:169-205`
- **Overlaps**: two digest widths, two tree types, one hash. [R]

### 9. Fiat–Shamir transcript
- **What**: TurboSHAKE256 duplex, capacity 512; length-framed `label|data`; each challenge output is absorbed back. [R] `crates/dsig-field/src/transcript.rs:1-6`
- **Where**: `dsig-field/src/transcript.rs` (`Transcript`), `dsig-binfield/src/transcript.rs` (`BinTranscript` wrapping it: `absorb_gf64`, `absorb_ext`, `challenge_ext`, `challenge_index`). [R] `crates/dsig-binfield/src/transcript.rs:10-70`
- **Layer**: hash/Merkle (FS). **Lean**: none; every hiding/soundness theorem is in the interactive model. [R] e.g. `lean/Dsig/Crypto/ZkBaseFold.lean` header "Model".
- **Overlaps**: one transcript for both characteristics (good). [R]

### 10. Generic sum-check and multilinear helpers (`dsig-field`)
- **What**: canonical univariate-evaluation sum-check verifier and generic multilinear provers; round poly sent as `[p(node_0), p(node_2), ..., p(node_d)]`, `p(1)` derived; little-endian variable order. [R] `crates/dsig-field/src/sumcheck.rs:1-6`, `poly.rs:1-6`
- **Layer**: claim reduction. **Proof system**: generic over `Field` (both characteristics).
- **Used by**: the char-2 masked sum-check reuses the wire format. [R] `crates/dsig-binfield/src/zk_sumcheck.rs:22-24`
- **Overlaps**: `bitz_gkr` sends `(c0,c2,c3)` coefficients instead of evaluations; `BinPcs` fold rounds send `(c0,c2)` and `(e0,e1)`. Three round-message formats in one area. [R] `crates/dsig-ring-switch/src/bitz_gkr.rs` header; `lean/Dsig/Spine/Batch.lean` "affine-fold sum-check" docs.

### 11. Libra mask (prime fields only)
- **What**: Libra round masking `G = sum_i g_i(X_i)`; masks stored as MLE of `2^ell` cells at power points; `RoundMask`, `LimbMaskBank`. Refuses characteristic 2. [R] `crates/dsig-field/src/libra.rs:1-16`; refusal [R] `crates/dsig-binfield/src/zk_sumcheck.rs:5-7`
- **Layer**: claim reduction (ZK). **Proof system**: `Fp61`/`Ext5`.
- **Used by**: `dsig-ring-switch/src/libra.rs` (Libra univariate-sum masking packed into `aux_whir`). [R] `crates/dsig-ring-switch/src/libra.rs:1-2`
- **Lean**: `Dsig.Crypto.HalfDimRingSwitch.libra_masked_sumcheck_simulator_bijection` (cited, not read). [R] `crates/dsig-ring-switch/src/lib.rs:12-14`
- **Overlaps**: construction 12 is its characteristic-2 counterpart.

### 12. Characteristic-2 masked sum-check
- **What**: ZK sum-check over `BinExt` with mask `g(x) = sum_k g_k(x_k) prod_{j!=k} x_j`, hypercube sum `G = sum_k (g_k(0)+g_k(1))`. Verifier returns `MaskQueries` (`e_k = g_k(r_k)`) that the caller must open on a hiding commitment; alone it is not sound. [R] `crates/dsig-binfield/src/zk_sumcheck.rs:1-32`
- **Where**: `zk_sumcheck.rs` (627): `Char2Mask`, `MaskedProver`, `ZkSumcheckProof`, `MaskQueries`, `prove`, `verify`, `simulate`, `dummy_rounds`. [R]
- **Layer**: claim reduction (ZK). **Proof system**: binary.
- **Interface**: consumes a claim `sum f = H` and a mask committed *before* `rho`; produces a point `r`, `f(r)`, and `MaskQueries`. Must be composed with a hiding linear-query opening (via `MaskBank` + `zk_pcs`, or the slab's trace openings). [R] `zk_sumcheck.rs:26-30`
- **Security**: simulator statistical distance `<= n/2^320`. [R] `zk_sumcheck.rs:44-48`
- **Lean**: `Dsig.Crypto.ZkSumcheckChar2`: `maskPoly_cube_sum`, `maskPoly_round`, `acc_closed`, `roundCoeff_eval_is_cube_sum` (closed forms vs the polynomial, over any commutative ring), `char2_masked_sumcheck_simulator_bijection` (hypotheses: `2 = 0`, `rho * rhoInv = 1`, units `P_k`, `Consistent` witnesses with same claim and final), `zero_challenge_count`; falsifiers `falsifier_zero_challenge_unmasks`, `falsifier_libra_mask_vanishes_char2`. Model, Rust mirrors by hand; not modelled: the mask commitment and use of `f(r)`. [R] `lean/Dsig/Crypto/ZkSumcheckChar2.lean` header
- **Used by**: `dsig-slab` (zk spine, every ZK coprocessor), `dsig-twist/zk.rs`, `dsig-keccak-gkr/zk.rs`, `dsig-agg` (`symphony_tick`, `wiring/zk`), `dsig-compress/labinius71.rs`, `panzk-passkey`, `panzk-xorand`, `panzk-zktls`, ring-switch BitZ ZK. [R] (`rg zk_sumcheck`)
- **State**: unchanged 12-10/11.

### 13. `MaskBank` (one hiding commitment for all masks)
- **What**: lays out every `BinExt` mask at protocol-fixed offsets; each revealed mask value becomes a `SparseQuery`; `dense_queries` turns them into `zk_pcs` linear queries. [R] `crates/dsig-binfield/src/zk_masks.rs:1-8`
- **Where**: `zk_masks.rs` (120): `MaskBank`, `MaskLayout::at`, `push_mask`, `message`, `sumcheck_queries`, `dense_queries`. [R]
- **Layer**: commitment glue. **Used by**: slab ZK (banked into the Ligero/coset-BaseFold trace commitments), keccak-gkr zk, twist zk, BitZ ZK, agg, compress. [R] (`rg zk_masks|MaskBank`)
- **Overlaps**: `dsig_field::libra::LimbMaskBank` is the prime-side twin. [R]

### 14. `BinPcs`: the transparent binary opening (affine fold, Johnson radius)
- **What**: commits a bit table `m : {0,1}^n -> F_2` one bit per bit as `2^(n-6)` `GF2_64` words, encodes with the Lin–Chung–Han additive RS code, and opens up to 1024 multilinear claims `m~(z_i) = v_i` (`z_i in BinExt^n`) by ring switching ([DP24]) then one sum-check in lockstep with BaseFold. Not hiding. [R] `crates/dsig-binfield/src/pcs.rs:1-37`, `MAX_CLAIMS` `pcs.rs:159`
- **Where**: `pcs.rs` (2706): `BinPcsParams`, `BinTarget {Qrom128, Classical128, Conventional128 (feature comparison-params)}`, `commit`, `open`, `open_with_canopy`, `open_with_external_pow{,_miner}`, `verify`, `verify_with_external_pow`, `BinCommitment`, `BinProverState`, `BinPcsProof::{to_bytes,from_bytes}`, `fold_pair`, `RingFrobCoeffs`, `ring_tensor`, `lane_evals`, `OpenedFibers::rebuild`. `pcs_plan.rs` (`BinPlan`, `plan`, `BinPcsParams::from_row`) and generated `pcs_plan_rows.rs` (`BIN_PLANS`, 104 rows `n = 13..64` x 2 targets). `accounting.rs` (788, exact bignum `Big`/`Rat`, `proximity`, `rbr`, `soundness_error`, envelopes, `meets`, `least_affine_queries`). Generator `cost-model plan-table-write` (Lean, `Dsig.Cost.PlanTable`) over the measurements of `examples/binpcs_plan_table.rs` (`.tsv`). [R]
- **Layer**: commitment+opening. **Proof system**: binary over `GF(2^64)` codes, `GF(2^320)` challenges.
- **Interface**: `open(params, state, claims: &[(Vec<BinExt>, BinExt)], t) -> BinPcsProof`; `verify(params, commitment, claims, proof, t)`. Verifier recomputes `params.canonical()` and rejects any other params (`pcs.rs:1912-1915`); `canonical()` returns the plan row if the shape matches, else re-sizes any legal shape by the accounting's search (`pcs.rs:368-388`). The shape is bound by `descriptor()` = `b"dsig-binpcs/v3"` + every integer (`pcs.rs:464-478`). Fold round draws `(alpha, beta)` and folds `lo + (x + alpha + beta y)(lo+hi)` (commit 144f3c50 message). [R]
- **Security**: `Classical128` = RBR `<= 2^-192` and classical ROM envelope `t eps + 4t^2/2^400 <= 2^-128` at `t = 2^64`; `Qrom128` = RBR `<= 2^-264` and [CDHZ25] QROM envelope `<= 2^-128`, with grinding credited `floor(pow/2)` in the QROM. RBR = `max(l(K-1)/q, 319 l/q, 2l/q, theta^t 2^-g + mca/q^2)`, `l` from [CWYZ26] Lemma 3.2, `mca` from [CWYZ26] Thm 4.10 per fold with agreement loss `2^(k-j+1)-2`. Accounting in `accounting.rs:1-30, 620-690`; params in `pcs.rs:258-310`. [R] Plan rows e.g. `n=30 c: rate 1/8, folds [6,3,3,3], final 9, pow 24, 116 queries`; QROM rows reach `n = 64`. [R] `pcs_plan_rows.rs`, `lean/Dsig/ConcreteSecurity/BinPcsShipped.lean`
- **Lean**: `Dsig.Spine.Batch` (on disk, mid-edit): `binPcs_opening_sound` (list form over `BinPcsMember`s), `binPcs_opening_sound_single`, `spine_binPcs_sound`, `affine_sumcheck_sound`, `binPcs_ring_switch_sound`, `binPcs_ring_switch_bad`, `fiber_queries_agreement_le`, `subfield_johnson_boundary_obstruction`, model `binPcsVerifyAt`, `binPcsSoundnessError`. Named hypothesis: `CWYZ26_AffineBaseFoldSound p baseFoldAccepts trueFinals merkleCollision` (list size `<= listBound`; folds bad on `<= mcaNum/q^2`; good fibers `<= theta`), shown satisfiable by `CWYZ26_AffineBaseFoldSound_of_rejects`; plus `¬ merkleCollision`. [R] `lean/Dsig/Spine/Batch.lean` header, ~1277-1310, ~1454-1530. Accounting: `Dsig.ConcreteSecurity.BinPcsAffine` (untracked; `accounting.rs` over `Nat` "function for function"; `remark_5_3_instance`, `ceilSqrt_samples`), `BinPcsPlan` (`Row`, `Row.meets`, `Row.tight`, `Row.OpeningSound`, `Row.openingSound_of_meets`, `rows_opening_sound`), `BinPcsShipped` (`shippedRows`, `shippedRows_meet`, `shippedRows_tight`, `shippedRows_opening_sound`, all `decide +kernel`), `Dsig.Spine.BinPcsBridge` (`binPcsSoundnessError_le_rounds_mul_rbr`, `uniform_binPcs_{classical,qrom}128_opening_sound`, `binPcs_pow_opening_sound`, `grover_full_credit_unsound`, `external_pow_*`). The verifier model is a hand-written mirror of `pcs.rs`; the accounting is a hand transcription checked row-by-row by the kernel; the Rust/Lean row agreement is checked by `tests/lean_binpcs_plan.rs` against the `#guard_msgs` text. [R]
- **Used by** (production paths): `dsig-slab` (the spine: `slab.rs`, every coprocessor), `dsig-keccak-gkr` (`prover.rs`/`verifier.rs`, absorbs `target.transcript_tag()`), `dsig-agg` (`batch.rs` at `Qrom128`; `leanxmss.rs`, `symphony_tick.rs`), `dsig-compress` (`wrap.rs`, `labinius71.rs`), `dsig-sheetpan` (in-circuit verifier `circuit.rs`/`gadgets.rs` calls `pcs::fold_pair`; most tests at `Classical128`), `dsig-twist`, `dsig-ring-switch` (BitZ mask table at `Qrom128`), `panzk-zkvm` (`sem_vm.rs`, `layerless_spine.rs` guards `is_deployable`, `settlement_wire.rs` encodes the target), `dsig-lattice-pcs` benches. [R] (`rg`)
- **Overlaps**: the hiding openings 15–18 re-implement BaseFold with the *scalar* fold at the unique-decoding radius. [R] `accounting.rs:26-29`
- **State**: changed on 12-11 by six commits (affine fold + Johnson accounting 144f3c50; one sum-check and elided inner fibers 91386107; `for_target` reads the plan table 053ce1c9; plan table 6b1a0dde; comparison target 26648556; Lean model over any fold schedule 90a68008). Header line 4-7 still says private tables "use `dsig-whir` (`zk = true`) paired with `dsig-piop::prove_zk`" although four binary hiding openings now exist in the same crate (stale). [R] `pcs.rs:4-7`

### 15. `zk_pcs`: Diamond's hiding BaseFold over `BinExt`-valued multilinears
- **What**: hiding commitment to `M : {0,1}^l -> BinExt` with ZK linear-query openings `<M, T_j> = s_j`; [Dia25, Cons. 4.1], batched as in [Binius64 §7.2]. Pads on the top variable, a uniform mask `P''`, affine evaluation domain `X^d0 + span(...)`, one tree of (`Enc P'`, `Enc P''`, salt) fibers. [R] `crates/dsig-binfield/src/zk_pcs.rs:1-40`
- **Where**: `zk_pcs.rs` (1152): `ZkPcsParams::qrom_128`, `commit(params, message, sample)`, `open`, `open_structured`, `verify`, `verify_structured`, `Weight::{Sparse, Ring}`, `LinearQuery`, `Query`, `ZkPcsProof`; wire via `zk_wire.rs`. [R]
- **Layer**: commitment+opening (hiding). **Proof system**: binary, `BinExt` code symbols (40 B/symbol).
- **Interface**: linear queries on a `BinExt` table; one opening per commitment ("a second opening of the same `P''` would not be zero knowledge (the verifier cannot detect one)"). [R] `zk_pcs.rs:50-56`
- **Security**: only `qrom_128`: rate 1/4, folds of 3, no grinding, unique-decoding query count from `accounting::unique_decoding_qrom_queries`; verifier accepts only canonical `qrom_128`. [R] `zk_pcs.rs:82-107`; `accounting.rs:113-118`
- **Lean**: `Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection`, `simulator_view`, `phi_left_inverse`/`phi_right_inverse`; named hypothesis `RightInverse S Ainv` ([Dia25, Lemma 4.4]), constructed for the LCH basis in `Dsig.Crypto.PadsInterpolation` (not read); falsifiers `falsifier_no_pads_reveals_message`, `falsifier_coin_map_must_shift_mask`. Interactive, ideal-commitment model; salted-Merkle hiding and FS not modelled. Soundness of `zk_pcs`: no Lean (the doc defers to `crate::pcs`'s BaseFold plus `J/|K|` and `2^d0/|K|`). [R] `lean/Dsig/Crypto/ZkBaseFold.lean` header; `zk_pcs.rs:25-31`
- **Used by**: `zk_bitpcs` (always), `MaskBank` openings in `dsig-keccak-gkr/src/zk.rs:1331-1617` (production ZK Keccak-GKR), `dsig-ring-switch` BitZ ZK bridge (`bitz_bridge/zk.rs:378-480`) and `bitz_gkr` tests, benches. [R]
- **Overlaps**: same job as `ZkBaseFold` (18) and the Ligero trace opening (19) for linear queries on hidden data; differs in symbol field (BinExt vs GF2_64), fold shape, profile. [R/I]
- **State**: header comment in `qrom_128` updated 12-11 to say it keeps unique decoding while `BinPcs` moved to the affine fold. [R] `zk_pcs.rs:82-86`

### 16. `zk_bitpcs`: hiding packed bit-table commitment with one ZK evaluation claim
- **What**: blinded ring-switch lanes (a top blinding variable `b` whose `b=1` half is uniform bits) + `zk_pcs` on the packed table lifted to `BinExt`. Opens one claim `m~(z) = v`. Prover refuses / verifier rejects points where `blinding_spans` fails. [R] `crates/dsig-binfield/src/zk_bitpcs.rs:1-30`
- **Where**: `zk_bitpcs.rs` (545): `ZkBitParams::qrom_128`, `commit`, `open`, `verify`, `lanes`, `ring_query_at`, `ring_query_weight`, `check_lanes`, `blinding_spans`, `eq_spans_gf320`, `gf2_rank`, `LANE_VARS = 6`, `MIN_SPAN_VARS = 9`. [R]
- **Layer**: commitment+opening (hiding). **Proof system**: binary.
- **Interface**: the caller's protocol must put the factor `1 + b` on every relation (so the claim point has a uniform `z_b`). [R] `zk_bitpcs.rs:9-12`
- **Security**: `qrom_128` only; smallest table `2^18` bits, ~440 kB opening; code is 5x the `GF(2^64)` code of `BinPcs`. [R] `zk_bitpcs.rs:36-40`
- **Lean**: `Dsig.Crypto.ZkBitPcs.lanes_blinding_bijection`, `zk_bitpcs_simulator`, `beta_xor`; hypotheses `Spans` (run-time check), `RightInverse` ([Dia25 L4.4]), and the ring-switch identity for honest packing ([DP24 §3], `pack`/`D`/`sigma` abstract). Soundness: `Dsig.Spine.zkBitPcs_opening_sound` (a false claim passing the lane check survives at most 319 `alpha`s, then hands a false linear query to `zk_pcs`). [R] `lean/Dsig/Crypto/ZkBitPcs.lean` header; `lean/Dsig/Spine/Batch.lean` ~1839
- **Used by**: `dsig-keccak-gkr/src/zk.rs:1310-1586` (production ZK Keccak-GKR boundary table), `dsig-twist/src/umem.rs:234-271` (`commit_umem_bitpcs`; callers only in `dsig-twist/src/zk_tests.rs`), BitZ ZK bridge (`zk_leaf`, `zk`), `dsig-slab/src/zk.rs` imports `LANE_VARS`. [R]
- **Overlaps**: `ZkBaseFold` (18) commits bits as GF2_64 symbols (8 B) instead of BinExt (40 B), and the umem layer offers both. [R] `crates/dsig-twist/src/umem.rs:9-17`

### 17. Frigo–shelat trace bit-packing (the trace-zero claim reduction)
- **What**: reduces batched bit-table claims `sum_j alpha^j M~(z_j) = s` to ONE linear query `<P_M, W_total> = s_total` on the packed `GF2_64` table, using 320 committed trace masks `t_k`, `r`, `b = r^2` (Artin–Schreier: `t^2 + t` is 2-to-1 onto `ker Tr`), with no extra constraints and no restriction on the points. In the slab variant a one-time pad `p_otp` hides `m~(rho)` as `mu_blind`. [R] `crates/dsig-binfield/src/zk_basefold.rs:20-30`, `crates/dsig-slab/src/zk.rs:24-30`
- **Where**: inside both `zk_basefold.rs` (`TRACE_AUX_WORDS = 330`, `SLAB_TRACE_AUX_WORDS = 335`, `ZkBaseFoldTraceParams`) and `zk_ligero.rs` (`ZkTraceParams`, `ZkTraceBitPcs`, `TraceLinearQuery` — `zk_basefold` imports `TraceLinearQuery` from `zk_ligero`). [R] `zk_basefold.rs:72-79`
- **Layer**: claim reduction (ZK). **Proof system**: binary. Cites ePrint 2026/2770. [R] `zk_ligero.rs:2`
- **Lean**: `CosetZkBaseFold.{kerTr_card_half, artin_schreier_fiber_eq_two, trace_mask_uniform_on_kerTr, trace_zero_defect_implies_claim_bit, trace_claim_delta_soundness, trace_eta_batch_soundness}` (for the coset-BaseFold use; nothing for the Ligero use). [R]
- **Used by**: the slab ZK spine under both `ZkPcsMode`s. [R]
- **Overlaps**: `zk_bitpcs`'s blinded ring-switch lanes solve the same "open a bit-table claim without revealing it" problem a different way. [I]

### 18. `ZkBaseFold`: disjoint-coset interleaved ZK BaseFold (`ZKB1`) and its trace variant
- **What**: hiding BaseFold on packed bit tables committed as `GF2_64` symbols on the coset `beta + U^(0)`, `beta = X^d0`, with upper-subcube pads; Frigo–shelat trace-zero reduction (320 trace masks + `r`, `b = r^2`, `TRACE_AUX_WORDS = 330`) turns batched bit-table claims into one linear query; an interleaved `BinExt` mask codeword and Protocol 7.1 mask fold `P^gamma = (1+gamma)P_M + gamma omega`. [R] `crates/dsig-binfield/src/zk_basefold.rs:1-46, 76-79`
- **Where**: `zk_basefold.rs` (4996): `ZkBaseFoldParams::{new, new_with_pow, new_with_schedule, canonical, descriptor}`, `commit_zk_basefold`, `open_zk_basefold`, `verify_zk_basefold`, `open/verify_zk_basefold_interactive`, `simulate_zk_basefold_transcript`, `HvzkCoins`; trace variant `ZkBaseFoldTraceParams` (data words + sparse `b=1` blind prefix + trace masks + `p_otp` + `MaskBank` in one tree; `SLAB_TRACE_AUX_WORDS = 335`), `commit/open/verify_zk_basefold_trace`; `CosetDomain`, `coset_additive_fft_*`, `ZkDigest`; wire magic `ZKBF` v1. [R]
- **Layer**: commitment+opening (hiding). **Proof system**: binary, `GF(2^64)` symbols, `GF(2^320)` challenges.
- **Security**: profile `BinZkProfile::Everyday80` (QROM >= 80 at `t = 2^40`, classical >= 104, 32 B digest, 16 B salt) or `Standard128` (QROM >= 128 at `2^64`, classical >= 200, 50 B digest, 32 B salt); default rate 1/8, 20 grinding bits, Grover-halved in the QROM; unique-decoding radius with `mca_bits = 320 - d0`; parameters searched in `f64` (`compute_dimensions_payload`). Header claims immunity to DKTZ26 (ePrint 2026/2424). [R] `zk_basefold.rs:100-103, 139-145, 445-505`
- **Lean**: `Dsig.Crypto.CosetZkBaseFold` (2141 lines): `unshifted_eval_at_zero_leaks_word0` and `..._beta0_leaks_word1` (refuting the unshifted variant), `disjoint_coset_prefactor_nonzero`, `coset_pad_restriction_surjective` (+ `gf64_`/`binExt_` instances), `interleaved_mask_fold_bijection`, `interleaved_mask_fold_affine_soundness`, `kerTr_card_half`, `artin_schreier_fiber_eq_two`, `trace_mask_uniform_on_kerTr`, `trace_claim_delta_soundness`, `trace_eta_batch_soundness`, `coset_zk_basefold_hvzk_uniform` ("round-0 HVZK simulator bijection"). Model mirrored by hand. No proximity/opening soundness theorem for this opening's BaseFold (none found). [R] header and theorem list
- **Used by**: `dsig-slab/src/zk.rs` when `ZkPcsMode::CosetBaseFold` (non-default); `onion/crates/dregg-onion/src/stamps.rs:107` pins `CosetBaseFold` + `Standard128` (production stamps); `panzk-zkvm` `co_receipt.rs`/`residual_membrane.rs` (mode chosen per call; defaults route to Ligero, tests use both); `dsig-twist/src/umem.rs:165-208` (`commit_umem_basefold`, used by `dsig-slab/src/twist.rs:687-745` and `panzk-zkvm/src/zkml_oracle.rs`, `Everyday80`); `dsig-solana-wire/src/prover.rs` and `panzk-zkvm/src/agent_continuation.rs` reference it. [R]
- **Overlaps**: `zk_pcs`+`zk_bitpcs` (Diamond) and Ligero do the same job. [R]
- **State**: unchanged 12-10/11.

### 19. ZK-Ligero (`ZKO2`) and `ZkTraceBitPcs`
- **What**: one-level Ligero over `GF(2^64)` rows at rate 1/8 with Lagrange MDS blinding (`queries` uniform pads in the lowest novel-basis coefficients), a masked partial row sum-check with a `(tau, beta)` zero-extra-row check, and Frigo–shelat trace bit-packing (`ZkTraceBitPcs`) committing data words, blind prefix, trace masks, `p_otp` and the `MaskBank` in one tree. [R] `crates/dsig-binfield/src/zk_ligero.rs:1-40`
- **Where**: `zk_ligero.rs` (2465): `BinZkProfile`, `ZkLigeroParams::new`, `commit_ligero{,_with_encoder}`, `open_ligero`, `verify_ligero`, `encode_ligero_rows_cpu`, `lch_stage_twiddles`, `ZkTraceParams`, `commit_trace{,_with_encoder}`, `ZkTraceProof`, `TraceLinearQuery`. GPU encoder in `dsig-vulkan/src/ligero.rs` (bit-identical, differential-tested). [R]
- **Layer**: commitment+opening (hiding). **Proof system**: binary; verifier linear in row width (not polylog). [I from `ZkPcsMode` docs "polylogarithmic verifier" for the other mode, `crates/dsig-slab/src/zk.rs:62-66`]
- **Security** (lane HIDING, 2026-12-12): the query count is `accounting::least_hiding_queries` for the profile's target with grinding credited at half in the QROM: `Everyday80` 191 (80.20 bits QROM at `2^40`), `Standard128` 307 (128.49 bits at `2^64`). Until then: hard-coded 192 and 297 with grinding fully credited; 297 reaches 120.19 bits under the shared rule.
- **Lean**: `Dsig.ConcreteSecurity.BinZkPlan` (the rule over exact fractions) and `BinZkShipped` (both profile rows meet, one query fewer misses; `ligero_standard128_at_297_misses`).
- **Used by**: the **default** ZK backend of the slab spine (`ZkPcsMode::Ligero` is `#[default]`, `crates/dsig-slab/src/zk.rs:61-64`; slab ZK default profile `Everyday80`, `zk.rs:12-16`), hence `slab_circuit`, `panzk-zkvm` ZK paths that do not pass `CosetBaseFold`, `dsig-slab/src/gpu.rs`. [R]
- **Overlaps**: 18 is the polylog-verifier alternative committing the same trace payload; both share `BinZkProfile`. [R]
- **State**: unchanged 12-10/11.

### 20. HVZK cross-characteristic ring switch (`prove_ring_switch`)
- **What**: for a bit vector committed once in hiding WHIR over `Fp61`, proves `b~(r_p) = v_p` over `Ext5` and `sum b_i eq_bin(r_bin, i) = v_bin` over `BinExt` with no seam hashing, `O(320 sqrt N)` verifier (two-stage tensor split, parity quotients, `lambda_s` combiner); ZK "by construction" (Libra coupled bridge + 1-bit column blinding + hiding WHIR), no composed theorem. [R] `crates/dsig-ring-switch/src/lib.rs:1-17`
- **Where**: `params.rs` (`RingSwitchParams` with `b_whir`, `aux_whir` from `WhirParams::with_regime(v, JohnsonLinear, true)`; `commit_bits`, `commit_bits_os`, `RingSwitchClaim`, `RingSwitchProof`, `CoupledSumcheckProof`), `prover.rs` (`prove_ring_switch`, `prove_with_aux_columns`), `verifier.rs` (`verify_ring_switch_piop`, `verify_ring_switch` = PIOP + two `dsig_whir::verify`), `tables.rs`, `libra.rs`. [R] `params.rs:58-111`, `verifier.rs:142-152`
- **Layer**: claim reduction across characteristics + commitment (WHIR). **Proof system**: `Fp61` with WHIR, binary claims.
- **Security**: inherits WHIR's JohnsonLinear schedules (Lean `WhirShipped.shippedJLRegime`). [R] `lean/Dsig/ConcreteSecurity/WhirShipped.lean` header
- **Lean**: `HalfDimRingSwitch.libra_masked_sumcheck_simulator_bijection`, `coupled_libra_bridge_affine_bijection` (fixed coins, relative to a shared final value); WHIR hiding not stated; composition not mechanised. [R] `lib.rs:11-17`
- **Used by**: `dsig-agg/src/symphony_tick.rs:56-58` (`commit_bits`, `prove_ring_switch`, `verify_keccak_hvzk_via_ring_switch`); `dsig-compress/src/bridge.rs` uses `tables::alpha_combined_table`. [R]
- **Overlaps**: BitZ bridges (22, 24) do the same `Ext5`-claim-on-bits job from a `BinPcs`/`zk_pcs` commitment instead of a WHIR one; `dsig-compress/labinius71.rs` has its own `prove_ring_switch_with_leaves`/`verify_ring_switch` (a different ring switch, same name). [R]

### 21. Seams: dual-committed seam and Keccak boundary via ring switch
- **What**: `verify_keccak_hvzk_via_ring_switch` discharges a Keccak-GKR `BoundaryClaim (point, value)` by a ring-switch opening of the WHIR commitment `C_p` at `r_bin = point`; `prove/verify_dual_committed_seam` binds `C_p` to a `BinPcs` commitment `C_bin` by absorbing both, squeezing `r_seam`, and requiring both openings to agree (error `log_n / 2^320`). [R] `crates/dsig-ring-switch/src/seam.rs:1-20`
- **Layer**: host protocol / claim reduction (seam). **Used by**: `dsig-agg/symphony_tick.rs` (Keccak one); dual seam: tests (`tests/seam.rs`) [R for keccak; I for dual — no non-test caller found by `rg`].
- **Lean**: none found.

### 22. BitZ bridge (plain): `Ext5` claims on a `BinPcs`-committed bit vector
- **What**: after BitZ (ePrint 2026/2141): masked integer column sums `(hat, R)` published, integer equalities proven "in the exponent" of a generator `g` of `GF(2^320)^*` by two batched grand-product GKRs, leaf sumchecks reduce to one `GF(2^320)` claim on the data commitment (returned to the caller, joined into the table's single `BinPcs` opening) and one on a separate mask `BinPcs` table (opened inside). Not HVZK. [R] `crates/dsig-ring-switch/src/bitz_bridge.rs:1-85`
- **Where**: `bitz_bridge.rs` (1526): `BitzParams::{new, with_split, descriptor}` (`b"dsig-rs/bitz/v1"`), `masked_round`, `simulate_masked_round`, `ext5_eval`, `prove`, `verify`, `commit_and_open`, `verify_opening`, `g_pow`, `U256`, `GENERATOR`; `bitz_bridge/sparse_gkr.rs` (2033, memory-bounded provers, bit-identical messages). [R]
- **Layer**: claim reduction (cross-characteristic). **Proof system**: binary (`BinPcs`) with `Ext5` statements.
- **Interface**: `prove(params, words, r_p, rng, t) -> (v_p, BitzProof, claim)`; the returned claim *must* be opened by the caller's `BinPcs`. [R] `seam.rs:243-245`
- **Security**: exact (no fingerprint): integers `< 2^256 < ord g`; mask table `BinPcsParams::qrom_128(T_VARS + K_VARS + l2_vars)` regardless of the data table's target. [R] `bitz_bridge.rs:39-44, 355`
- **Lean**: `Dsig.Crypto.BitzMaskedRound.bitz_masked_round_abort_distance` for the integer round only (cited). [R] `bitz_bridge.rs:50-56`
- **Used by**: `dsig-slab/src/ext5.rs` (`Ext5Claim` coprocessor), `dsig-slab/src/piop.rs` (dsig-piop descriptors over bit columns), `seam::prove_keccak_bitz`; `dsig-slab/src/intmul.rs` and `channel.rs` reuse `g_pow`/`GENERATOR` and `bitz_gkr`. [R]
- **Overlaps**: 20 (WHIR route), 24 (its ZK version).

### 23. Batched grand-product GKR over `GF(2^320)` (`bitz_gkr`)
- **What**: product-tree GKR from known outputs `V_0` down to one claim on the leaf table; degree-3 sumcheck per layer; `prove_zk`/`verify_zk` add randomized layer extensions `V'_m = V_m~ + y_t(1+y_t)R_m` and char-2 masked sumchecks, returning mask openings for the caller. [R] `crates/dsig-ring-switch/src/bitz_gkr.rs:1-19`
- **Layer**: claim reduction (relation). **Used by**: BitZ bridges; `dsig-slab/src/channel.rs`, `intmul.rs`, `slab_circuit.rs` (`ZkGpLayer`) — so it is a shared slab gadget, not only a bridge part. [R]
- **Lean**: `Dsig.Crypto.BitzZkGkr` (`layer_triple_bijective`, `layer_mask_bijection`, `layer_joint_simulator_bijection`, `vanish_bool`; falsifiers `falsifier_boolean_point_unmasks`, `falsifier_equal_coordinates_leak`), `Dsig.Crypto.BitzZkGkrCompose` (`gkr_zk_composition`, `gkr_zk_full_simulator_bijection`, `gpWitness_honest`, `gpWitness_leafClaim`). ZK only; GKR soundness not in my area's Lean. [R]

### 24. BitZ ZK bridge (`bitz_bridge::zk`)
- **What**: masked integer round + both ZK GKRs + ZK leaf reduction (`zk_leaf`) + ring switching per table as in `zk_bitpcs`, all opened **once** on one `zk_pcs` oracle with three regions (blinded data table, blinded mask table, mask bank) and three linear queries (`verify_structured`). [R] `crates/dsig-ring-switch/src/bitz_bridge/zk.rs:1-35`
- **Where**: `bitz_bridge/zk.rs` (1073: `commit_and_open_zk`, `verify_opening_zk`), `bitz_bridge/zk_leaf.rs` (1062), design doc `bitz_zk.rs` (320). [R]
- **Layer**: claim reduction + hiding commitment. **Proof system**: binary.
- **Security**: `zk_pcs::qrom_128` sizes. [R] `zk.rs:181`
- **Lean**: `Dsig.Crypto.BitzZkLeaf.leaf_zk_simulator` (+ `weighted_coordinate_keeps_zero_slice`), `Dsig.Crypto.BitzZkBridge.bridge_zk_composition` (+ `mapRand_involutive`), `Dsig.Crypto.BitzZkHvzk.bridge_hvzk` / `bridge_hvzk_binExt` / `bridge_hvzk_novel`: statistical HVZK `(n+m) 2^-s` in the interactive model, ideal commitments, no FS, fixed good coins, [Dia25 L4.4] assumed, honest-prover couplings assumed, simulator state `ref t` an argument not constructed. [R] `crates/dsig-ring-switch/src/bitz_zk.rs:5-22`, `lean/Dsig/Crypto/BitzZkHvzk.lean` header
- **Used by**: only `examples/bench_bitz_zk_components.rs:340-351` and its own tests. No production caller. [R] (`rg commit_and_open_zk|verify_opening_zk`)
- **State**: `lib.rs:18-28` says "none of [the ZK components] is wired into `bitz_bridge`. Until a composed zero-knowledge bridge exists, the route ... is `prove_ring_switch`", which contradicts `bitz_bridge.rs:70-80` and `bitz_bridge/zk.rs` (stale crate doc). [R]

### 25. `prove_keccak_bitz`: one `BinPcs` opening for Keccak-GKR + an `Ext5` claim
- **What**: commits `inputs || Keccak(inputs)` once, proves the Keccak-GKR, proves `table~(r_p) = v_p` over `Ext5` with the BitZ bridge, opens all claims together; target fixed at `BinTarget::Qrom128`. [R] `crates/dsig-ring-switch/src/seam.rs:232-262`
- **Layer**: host protocol / composition. **Used by**: `dsig-slab` names it as the `keccak` + `ext5` coprocessors together (`crates/dsig-slab/src/lib.rs:33-35`); `BitzKeccakProof`. [R]
- **Lean**: none.

### 26. Hiding-opening accounting (unique decoding, `f64`)
- **What**: `proximity_radius = (1-rho)/2`, `per_query_bits = -log2((1+rho)/2)`, `mca_bits = 320 - d0`, `rbr_bits`, `least_queries`, `unique_decoding_qrom_queries`; same envelopes in `f64` (`qrom_bits`, `classical_bits`). [R] `crates/dsig-binfield/src/accounting.rs:26-29, 70-118`
- **Layer**: security accounting. **Used by**: `zk_pcs`, `zk_basefold`. Not by `zk_ligero` (own constants). [R]
- **Lean**: none (the exact Lean accounting covers only `BinPcs`). [R]

### 27. Shared substrate: thread pool, RNG, codecs, counters
- **What**: `par` (persistent pool, deterministic task boundaries; replaced rayon on 12-11, commit 873a7f82), `rng` (`SplitMix64` non-crypto for tests; `XofRng` TurboSHAKE stream seeded from the OS for prover coins), `dcbor` (RFC 8949 core deterministic CBOR for descriptors), `pack` (strict 61/305-bit codec), `zk_wire` (canonical LE encoding of binary hiding proofs, count-checked), `opcount`, `memstat`. [R] module headers in `crates/dsig-field/src/{par,rng,dcbor,pack,opcount,memstat}.rs`, `crates/dsig-binfield/src/zk_wire.rs:1-3`
- **Layer**: substrate. **Security note**: `XofRng` is the only source of ZK pads/masks/salts in the callers I read (`zk_pcs::commit` takes a caller `sample` closure that "must be a cryptographic RNG"). [R] `zk_pcs.rs:56-57`

### 28. WHIR concrete security and tiers (Lean only, in my Lean directory)
- **What**: exact-fraction mirror of `crates/dsig-whir/src/schedule.rs` (`Whir.lean`), the shipped plan table (`WhirShipped.lean`: UD rows and JohnsonLinear rows, 16-bit PoW; "no row is in the Johnson regime of `BCIKS20_Thm1_5_Johnson`"), and `SecurityTier.lean` (WHIR `Everyday80`: rbr `<= 2^-169`, QROM 80 at `2^40`, classical 104; `Standard128`: rbr `<= 2^-264`, QROM 128, classical 200; `tier_qrom_and_rom_le`, `tier_rbr_le`). [R] headers
- **Layer**: security accounting. **Proof system**: `Fp61`/WHIR. **Used by**: ring switch (20) via `shippedJLRegime`. [R]
- **Overlaps**: the binary `BinZkProfile` reuses the names `Everyday80`/`Standard128` with different parameters (20-bit vs 16-bit grinding, different envelopes). [R] `zk_ligero.rs:70`, `SecurityTier.lean:43-60`

### 29. Signature parameter checks (Lean only, in `ConcreteSecurity/`)
- **What**: `HashSig.lean` (leanXMSS, leanSPHINCS, XMSS, QUASI-OTS constants pinned against `dsig-agg` by `tests/lean_concrete_security.rs`), `TargetSum.lean` (`targetSum_incomparable`, `coeff_sumPoly`), `Counting.lean`, `Frac.lean`, `Audit.lean` (`#concrete_security_audit`, fails on non-standard axioms, pinned by `#guard_msgs`). [R] headers
- **Layer**: program/statement (parameters). Not openings; listed because they share the directory.

---

## 2. Composition

- **BinPcs ← every binary coprocessor.** The slab (`dsig-slab`) hands `pcs::open` a list of claims `(Vec<BinExt> point, BinExt value)` on the one committed table; Lean `spine_sound` + `binPcs_opening_sound` + `spine_binPcs_sound` compose them. [R] `crates/dsig-slab/src/lib.rs:37-41`; `lean/Dsig/Spine/Batch.lean` header. The slab's own doc says `Dsig.Spine.Batch` "does not model `BinPcs`", which is now stale since Batch states `binPcs_opening_sound`. [R] `crates/dsig-slab/src/lib.rs:40-41`
- **BinPcs parameters → transcripts and wires.** `BinTarget::transcript_tag` (`Classical128 = 0`, `Qrom128 = 1`) is absorbed by `dsig-slab/src/slab.rs:199`, `dsig-keccak-gkr/src/{prover.rs:156,verifier.rs:209}`, `dsig-sheetpan/src/circuit_layout.rs:1139`; `descriptor()` `dsig-binpcs/v3` binds the shape. The settlement wire encodes the same enum with the **opposite** codes (`Qrom128 = 0`, `Classical128 = 1`). [R] `pcs.rs:98-105`, `panzk/crates/panzk-zkvm/src/settlement_wire.rs:1016-1035`
- **Plan table ↔ Lean rows.** `pcs_plan_rows.rs` and `BinPcsShipped.lean` are written together by `examples/binpcs_plan_table.rs`; `tests/lean_binpcs_plan.rs` compares the Rust table to the text inside the Lean file's `#guard_msgs` block (it reads the file with `include_str!`; it does not build Lean). [R] `crates/dsig-binfield/tests/lean_binpcs_plan.rs:1-14`
- **BinPcs fold ↔ in-circuit verifier.** `dsig-sheetpan` re-runs the BaseFold fold inside a circuit by calling `dsig_binfield::pcs::fold_pair` and its own `extract_stage1_openings`; the affine fold changed `fold_pair` and the proof layout on 12-11, and the sheetpan side is being moved now. [R] `crates/dsig-sheetpan/src/gadgets.rs:2470-2565`, `circuit.rs:2585-2588`; commit 144f3c50 message
- **BitZ → BinPcs.** `bitz_bridge::prove` returns one `GF(2^320)` claim that the caller must include in the table's `BinPcs` opening (`seam::prove_keccak_bitz` does this through `prove_committed_with`'s closure). Its mask table is a *second* `BinPcs` at `Qrom128`, opened inside the bridge proof. [R] `seam.rs:236-246`; `bitz_bridge.rs:355`
- **Char-2 masked sum-check → MaskBank → hiding opening.** Every ZK coprocessor's `MaskQueries` become `SparseQuery`s on a `MaskBank` (`zk_masks::sumcheck_queries`) and are opened by: `zk_pcs` (Keccak-GKR ZK, BitZ ZK), or the slab's single trace commitment (`ZkTraceBitPcs` under Ligero, `ZkBaseFoldTrace` under coset BaseFold) together with `mu_blind = m~(rho) + p_otp`. [R] `crates/dsig-slab/src/zk.rs:1-30, 1110-1150`
- **Slab ZK backend switch.** `ZkPcsMode { Ligero (default), CosetBaseFold }`; for `CosetBaseFold` the prover absorbs `b"dsig-spine/zk/pcs/coset-basefold/v1"`, for Ligero nothing, so the mode is domain-separated by presence/absence of a label. Profile id absorbed as `profile.id()`. [R] `crates/dsig-slab/src/zk.rs:53-66, 1150-1160`
- **zk_bitpcs = lanes + zk_pcs.** `zk_bitpcs::open` sends lanes, draws `alpha`, then calls `zk_pcs` with weight `phi_alpha(eq(z_hi,·))`; Lean composes `lanes_blinding_bijection` with `basefold_simulator_bijection` in `zk_bitpcs_simulator`, and soundness hands off via `zkBitPcs_opening_sound` (no Lean soundness for `zk_pcs` itself). [R]
- **Ring switch → WHIR.** `verify_ring_switch` = `verify_ring_switch_piop` returning WHIR claims for `b_whir` and `aux_whir`, then two `dsig_whir::verify`. The `Ext5` side and binary side share the bit vector only through the WHIR commitment. [R] `verifier.rs:142-152`
- **Dual seam.** `C_bin` (a `BinCommitment`) must be absorbed before `r_seam`; the module explains why (for `2^log_n > 320` the `eq_bin` vectors are GF(2)-dependent). [R] `seam.rs:14-20`
- **umem continuation.** `dsig-twist::commit_umem_basefold` gives the slab's Twist memory boundary hiding roots (`ZkBaseFold`, `Everyday80` in `zkml_oracle`), while the slab table itself may be under Ligero: two different hiding openings in one proof. [R] `crates/dsig-slab/src/twist.rs:687-745`; [I] for "one proof"
- **Lean ZK composition chain.** `ZkSumcheckChar2` + `ZkBaseFold` + `ZkBitPcs` + `BitzZkGkr(Compose)` + `BitzZkLeaf` → `BitzZkBridge.bridge_zk_composition` → `BitzZkHvzk.bridge_hvzk`. It covers construction 24, which has no production caller. [R]

---

## 3. Observations

1. **The BinPcs Lean chain is mid-migration and inconsistent on disk.** [R] `Batch.lean` (modified, uncommitted) now defines `BinPcsShape` with `agreement, mcaM, mcaD` and the hypothesis `CWYZ26_AffineBaseFoldSound`; it no longer defines `binPcsAgreement`, `binPcsRbrError` or `BCIKS20_UniqueDecodingBaseFoldSound`, which `Spine/BinPcsBridge.lean`, `ConcreteSecurity/BinPcsPlan.lean` and `Spine/SheetpanIvcBridge.lean` still use (`grep` finds no definitions). The committed `BinPcsShipped.lean` (from 144f3c50) has 10-field rows `⟨13, .classical128, 1, [1], 6, 0, 786433, 18, 53, 463⟩` while the committed `BinPcsPlan.Row` has 8 fields and its header still describes the BCIKS20 unique-decoding query term `((2^r+1)/2^(r+1))^q`. [R] `BinPcsPlan.lean:4-40,54-62`; `BinPcsShipped.lean:18-25`. The Rust gate `tests/lean_binpcs_plan.rs` compares text only, so it passes while the Lean does not build. [I] The commit message says the Lean model "moves in follow-ups". [R]
2. **Five binary openings, three analyses, one of them unchecked.** [R/I] `BinPcs` (transparent, affine fold, Johnson, exact integer accounting proved row by row in Lean); `zk_pcs` / `zk_bitpcs` (Diamond, scalar fold, unique decoding, `f64`, QROM-128 only); `ZkBaseFold` (coset, scalar fold, unique decoding, `f64`, two profiles); ZK-Ligero (hard-coded 192/297 queries, no accounting code, no Lean, until lane HIDING: see 3). The **default** ZK path of the slab spine is Ligero at `Everyday80` (`crates/dsig-slab/src/zk.rs:12-16, 61-64`), the construction with the least checked security. [R]
3. **Ligero credits grinding fully in the QROM.** `BinZkProfile::rbr_bits = queries * 0.830075 + grind_bits` and the header's `>= 128.1` QROM figure for `Standard128` use all 20 grinding bits; `BinPcs` and `ZkBaseFold` halve grinding for the QROM, and Lean `grover_full_credit_unsound` shows a full-credit QROM count fails the halved envelope for BinPcs. At 297 queries the halved figure is ~256.5 RBR bits, below the 264 the other QROM-128 openings are held to. [R] `zk_ligero.rs:9-16,133-135`; `pcs.rs:248-255`; `zk_basefold.rs:456-457`; `BinPcsBridge.lean:24-26`; [I] for the arithmetic and its consequence. The Everyday80 header's "`>= 179` bits classical ROM" equals its RBR figure with no query budget charged. [I] **Resolved 2026-12-12 (lane HIDING):** both hiding openings take their counts from `accounting::least_hiding_queries` (halved grinding in the QROM, exact arithmetic); ZK-Ligero is 191 / 307 queries, ZK-BaseFold's plan table 191 / 307 (308 and 309 at `2^51` and `2^52` words, where the proximity term `2^d0 / |E|` bites), every row proved in `Dsig.ConcreteSecurity.BinZkShipped`.
4. **Same names, different meanings.** `BinZkProfile::{Everyday80, Standard128}` (binary hiding: 20-bit PoW, 32/50 B digests) and WHIR's `SecurityTier` `Everyday80`/`Standard128` (16-bit PoW) share names. `BinTarget` has two byte encodings with opposite values (`transcript_tag` vs `settlement_wire`). Three `prove_ring_switch`-like functions exist (`dsig-ring-switch`, `dsig-compress/labinius71.rs::prove_ring_switch_with_leaves`, and the internal ring switch of `BinPcs`/`zk_bitpcs`). [R]
5. **Stale documentation.** `pcs.rs:4-7` (hiding tables "use `dsig-whir`"); `dsig-ring-switch/src/lib.rs:18-28` (no composed ZK bridge) vs `bitz_bridge.rs:70-80` and `bitz_bridge/zk.rs`; `dsig-slab/src/lib.rs:40-41` ("does not model `BinPcs`"); `notes/theorem-chain.md:86,137,159,380` ("`BinPcs` opening is explicitly unproved (`Batch.lean:19`)") vs `binPcs_opening_sound` now in Batch; `Batch.lean` header names `crates/dsig-spine`, a crate that does not exist (`crates/` has `dsig-slab`). [R]
6. **Constants two places must agree on with no check.** `BinPcsParams::challenge_rounds_of = 4 + word_vars + num_trees + [pow>0]` vs Lean `BinPcsShape.challengeRounds` (checked only via the printed `k=` in the gate text) [R] `pcs.rs:393-397`; `ZkBaseFold`'s `challenge_rounds = 6 + m + num_trees + pow` (different constant, no Lean) [R] `zk_basefold.rs:465`; `TRACE_AUX_WORDS = 330` / `SLAB_TRACE_AUX_WORDS = 335` shared between `zk_basefold` and `zk_ligero` trace layouts and `dsig-slab` [R/I]; the GPU Ligero encoder must stay bit-identical to `encode_ligero_rows_cpu` (differential test only) [R] `dsig-vulkan/src/ligero.rs:16,191`.
7. **Security-profile seams.** BitZ's mask `BinPcs` is always `Qrom128`, and `prove_keccak_bitz` is always `Qrom128`, while slab and sheetpan callers commonly run `Classical128`; a slab proof at `Classical128` containing a BitZ coprocessor carries one sub-opening at another target [R] `bitz_bridge.rs:355`, `seam.rs:243`, [I] for the mix. `zk_pcs`/`zk_bitpcs` have only `qrom_128`, so the Keccak-GKR ZK path is QROM-128 even when the surrounding slab ZK runs `Everyday80`. [R] `zk_pcs.rs:87`, [I] for the mix. `dsig-twist` umem uses `ZkBaseFold` while the slab table defaults to Ligero: two hiding openings, two analyses in one proof. [I]
8. **Hypotheses carried, not discharged.** BinPcs soundness rests on `CWYZ26_AffineBaseFoldSound` (paper theorem as hypothesis) and `¬ merkleCollision`; every ZK theorem rests on the interactive ideal-commitment model, fixed coins, and for Diamond-style openings `RightInverse` ([Dia25 L4.4], constructed in `PadsInterpolation` for the LCH basis per `ZkBaseFold.lean` header). No soundness theorem exists for `zk_pcs`, `ZkBaseFold`'s BaseFold, or Ligero; `ZkBaseFold` has HVZK only at "round 0" (`coset_zk_basefold_hvzk_uniform`). [R]
9. **Vestigial or near-vestigial.** `bitz_bridge::zk` (the only construction with a composed Lean HVZK theorem) has no production caller; `zk_bitpcs` for umem (`commit_umem_bitpcs`) is test-only; `verify/prove_dual_committed_seam` has no non-test caller found; `Wiedemann*` tower callers not found by the searches I ran (not exhaustively checked). [R]/[I]
10. **Load-bearing and small.** `dsig_binfield::pcs::fold_pair` and `ring_tensor`/`RingFrobCoeffs` are imported by `zk_pcs`, `zk_basefold` (`PhiLut`, `dual_*_frob_tables`) and `dsig-sheetpan`'s circuit: a change to the transparent opening's fold reaches the hiding openings' ring-switch weights and the in-circuit verifier. [R] `zk_pcs.rs:65`, `zk_basefold.rs:67`, `dsig-sheetpan/src/gadgets.rs:2470`
