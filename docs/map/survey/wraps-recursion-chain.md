# Survey: wraps, recursion, aggregation and the on-chain verifier (`wraps-recursion-chain`)

* Commit read: `95298427` (branch `main`), 2026-12-11. Working tree had uncommitted edits in
  `dsig-v2/crates/dsig-sheetpan/src/{circuit,circuit_layout,circuit_vm,gadgets}.rs` (594+/236-,
  the step's opening moving to the affine fold) and an untracked
  `dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsAffine.lean`. Facts about sheetpan's opening
  parameters below say which version they describe.
* Tags: **[R]** read in the cited file, **[I]** inferred. Paths are relative to the repo root.
* **Read whole**: every `Cargo.toml` of the seven crates; `dsig-lattice-pcs/src/lib.rs`,
  `dsig-compress/src/lib.rs`, `dsig-sheetpan/src/lib.rs`, `dsig-solana-sbf/src/lib.rs`,
  `qsag-solana-sbf/src/lib.rs`; `dsig-solana-wire/src/pcs.rs:1-186`, `wire.rs:1-246` (constants);
  `dsig-sheetpan/src/step.rs:30-480`, `stmt.rs:1-40`.
* **Read module header doc whole + public signatures**: every module of `dsig-lattice-pcs`,
  `dsig-compress` (including the four section essays inside `labinius71.rs` at `:1-44`,
  `:2925-2958`, `:6574-6610`), `dsig-sheetpan`, `dsig-solana-wire`, `dsig-solana-sbf`,
  `qsag-solana-sbf`, and the top-level modules of `qsag-agg` (`lib`, `recursive`, `zk_hem`,
  `zk_hem/{recursive_ivc,relation,multisig}`, `zk_hem/v2/{protocol,pcs}`, `hem_quintic`, `pcs`,
  `field`, `sponge`, `sig`, `trace`, `arithmetize`, `pool`).
* **Lean read by header and main theorem statements**: `Dsig/Crypto/{OuterWrap, OuterLabSound,
  OuterLabHvzk, PikkuFoldSound, Ring71Fold, TailExtraction, LaBinius71Reduction, Phi71Chal,
  Phi71Field}`, `Dsig/Spine/{SheetpanIvcBridge, SheetpanReceiptSlabEmit, SheetpanObligationDemo}`,
  `PanZk/Zkvm/{SheetpanStepSound, ScopedSheetpan, StraightlineIvcReduction, SortedGapNft, SortedGapNftSlabEmit}`,
  `Dsig/ConcreteSecurity/{SecurityTier, BinPcsAffine (untracked)}`.
* **Notes checked as leads**: `dsig-v2/notes/state-across-proofs.md:40-200`,
  `compress.md:1-80`, `recursion.md:1-60, 795-830`.
* **Not reached**: bodies of `labinius71.rs` (8.8k lines), `outer_lab.rs`, `lnp_lite.rs`,
  `pikkufold.rs`, `circuit.rs`/`gadgets.rs`/`circuit_vm.rs` (the in-circuit verifier), `slab.rs`
  (Solana cursor verifier) beyond its constants; `qsag-agg`'s `zk_hem/v2/*` bodies, `hem_quintic`
  internals and its Lean (`qsag/aeneas/lean-whir`); the `Dsig/Crypto` files outside the lattice
  and wrap theme (`Bitz*`, `CircleP256`, `CosetZkBaseFold`, `ZkBaseFold`,
  `ZkBitPcs`, `ZkSpine`, `ZkSumcheckChar2`, `PadsInterpolation`, `GaloisRingRlweFba`,
  `HalfDimRingSwitch`, `RingSwitchSubfield`, `Gf162Field`, `Phi71LnpLiteZk` beyond one theorem);
  `Ring71Crt*` (35 kernel-checked CRT chunks, by name only).

Local names used throughout:

* **slab**: `dsig-slab`'s proof of coprocessor claims on one committed bit table over `GF(2^64)`
  words with `GF(2^320)` challenges; its opening is **`BinPcs`** (`dsig-binfield/src/pcs.rs`, a
  ring-switching BaseFold over additive Reed-Solomon codes with 50-byte TurboSHAKE256 Merkle
  trees). Both are another lane's area; here they are consumers' foundations.
* **`SLBC`**: the Lean-emitted circuit byte format (`Dsig/Compiler/SlabCircuit*.lean`): word rows
  `(A & B) ^ C = 0` over shifted-XOR forms of 64-bit words, `UniformRowBlock`, `ShoutRead`
  lookups, `IntMul`. It is the one circuit format shared by the off-chain slab, the Ring71
  wraps and the Solana verifier.
* **Everyday80 / Standard128 / Classical128**: security profiles. Their meaning differs per proof
  system; each entry states which.

---

## 1. Constructions

### 1.1 `Ring71`: the field ring `Z_p61[X]/Phi_71(X)` and its challenge sets

* **What**: arithmetic in `R = Fp61[X]/Phi_71 = GF(p61^70)` (`p61 = 2^61 - 1`), NTT, balanced
  decomposition, and the short challenge sets `C_{28,9}` (Everyday80) and `C_{30,11}`
  (Standard128) [R `dsig-lattice-pcs/src/lib.rs:1-12`, `ring71.rs:910-980`].
* **Where**: `dsig-v2/crates/dsig-lattice-pcs/src/ring71.rs` (1,986 lines): `Ring71Coeff`,
  `Ring71Ntt`, `SecurityTier { Everyday80 = 0, Standard128 = 1 }` (`:1117`),
  `sample_chal71_28_9`, `decompose_balanced71`, `sis_rank_ring71_for_tier`,
  `slb_soundness_terms`. `no_std`, compiled with no features [R `lib.rs:8-12`].
* **Layer**: field (ring). **Proof system**: Ring71 lattice.
* **Interface**: elements, challenges drawn from a `dsig_field::transcript::Transcript`
  (TurboSHAKE over Fp61) [R `lib.rs:65-67`].
* **Security**: `SecurityTier::Everyday80` = `delta_0 <= 1.0045`, BKZ `beta = 335`, 97.8-bit
  classical / 86.1-bit quantum Core-SVP; `Standard128` = `delta_0 <= 1.003409`, `beta = 499`,
  145.7 / 128.2 bits [R `ring71.rs:1104-1111, 1164-1202`]. Fold challenge errors with 64-trial
  grinding: `2*64/|C_{28,9}| = 2^-123.33` (Everyday80) [R `ring71.rs:929`].
* **Lean**: `Dsig.Crypto.Phi71Field.irreducible_m71` (Ben-Or with 35 kernel certificates),
  `fold_error`, `labrador_fold_error`, `tier_fold_error`; `Dsig.Crypto.Phi71Chal.chal_length`,
  `chalSet_nodup` [R headers]. A model: the Lean `K m71` is a hand mirror, not the Rust type [I].
* **Used by**: everything below in `dsig-lattice-pcs` and `dsig-compress` [R imports].
* **Overlaps**: the retired `Ring64 = Z_p61[X]/(X^64+1)` kept under `#[cfg(test)]`
  (`ring64.rs`, `lib.rs:66-68`) [R]; `R_q49 = Z_q49[X]/(X^256+1)` of PikkuFold (1.6); `R_243`
  Tier-0 of LaBinius71 (1.10).
* **State**: crate docs say `delta_0 <= 1.0045` gives `>= 128`-bit Module-SIS
  (`lib.rs:4-5`, `params.rs:5-6`, `outer_lab.rs:3-4`), contradicting `ring71.rs:1106-1107`
  (1.0045 is the 86-bit-quantum Everyday80 tier) and Lean `OuterLabSound` header item 5 ("~86
  bits quantum / ~98 bits classical") [R]. See Observations.

### 1.2 OuterLab71: the 2-tier `Ring71` commitment with its linear-form opening

* **What**: commits a column (bits, ternary, sparse one-hot, or general Fp61) as
  `tier1 = A · leaf_row` per row, then `root = B · (digits(tier1) || blinders || masks)`, and
  proves a linear form `sum_x b(x) W(x) = v` (plus booleanity / ternary range) on it
  [R `commit.rs:1-7`, `fold_rel.rs:1-13`, `sumcheck.rs:1-3`, `state-across-proofs.md:150-158`].
* **Where**: `dsig-lattice-pcs/src/{params.rs (OuterLab71Shape, OuterLab71Params::setup*, :117-579),
  commit.rs (OuterLab71Commitment, commit_bits_packed_with_mask :208, commit_fp_*),
  prover.rs (OuterLab71Proof, prove_open_linear_with_mask :168), verifier.rs
  (verify_open_linear_with_mask :95), fold_rel.rs, sumcheck.rs (opening sum-check over Ext5),
  jl.rs, wire.rs, golomb_rice.rs, ajtai_int8.rs, gpu.rs}` [R].
* **Layer**: commitment+opening. **Proof system**: Ring71 lattice (Module-SIS binding; opening
  sum-check over `Ext5 = GF(2^320)`) [R `sumcheck.rs:1-3`].
* **Interface**: consumes a column and a CRS seed; produces `OuterLab71Commitment` (root rings) and
  `OuterLab71Proof`; the claim is a linear form over Fp61 with weights supplied by the caller. Not a
  multilinear-evaluation PCS by itself: a `GF(2^320)` claim must first cross through the bridge
  (1.8) or a ring switch (1.10) [R `wrap.rs:1-10`].
* **Security**: `OuterLab71Params::setup`, `setup_norm1`, `setup_norm1_with_mask` all default to
  `SecurityTier::Everyday80` [R `params.rs:480-495`]; `*_for_tier` variants take Standard128.
  The opening publishes the table's exact Hamming weight (`OuterLab71Proof.weight`) [R `bridge.rs:11`].
  Binding only; not hiding as used by the wrap [R `compress/src/lib.rs:25-26`].
* **Lean**: knowledge soundness of the lattice opening is **not** in Lean; `OuterWrap`
  takes it as hypothesis `extractor` in `wrap_end_to_end_sound` (`OuterWrap.lean:675`) [R header
  "What is assumed"].
* **Used by**: `dsig-compress::wrap` (1.9) [R]; benches [R `examples/bench_outerlab.rs`].
* **Overlaps**: `commit_raw_r243_leaves` Tier-0 in LaBinius71 replaces the OuterLab71 bit-table commit
  [R `labinius71.rs:4-6`].
* **State**: compress.md says `ring64.rs, lab_ring64.rs, challenge.rs` are kept under
  `cfg(test)` and `labrador.rs` was removed (`compress.md:68-72`); only `ring64.rs` exists [R
  `lib.rs:20-69`]. `TailExtraction.lean` describes `crates/dsig-lattice-pcs/src/tail.rs` and
  `Phi71Field.lean` describes `lab.rs`; neither file exists [R]. Stale references.

### 1.3 OuterLab: outer-committed LaBRADOR with an exact-l2 JL tail

* **What**: the recursive norm-and-linear-relation argument behind every Ring71 opening:
  split witness into `r` blocks, fold with `c_0 = 1, c_i in C_{28,9}`, commit block commitments
  and cross terms into outer commitments `u_1, u_2`, check a JL projection every round
  [R `outer_lab.rs:1-22`].
* **Where**: `dsig-lattice-pcs/src/outer_lab.rs` (2,507 lines): `OuterLabPlan`, `OuterLabCrs`,
  `OuterLabProof`, `ExtraTrace`, `commit_round0`, `prove_round0_jl`/`verify_round0_jl`,
  `prove_after_round0_jl`/`verify_after_round0_jl`, `estimate_outer_lab_bytes` [R imports in
  `labinius71.rs`; `outer_lab.rs:103-1280`].
* **Layer**: claim reduction (the opening engine). **Proof system**: Ring71 lattice.
* **Interface**: a witness vector of short ring elements and a batch of linear relations; the
  round-0 split API lets callers inject `ExtraTrace` equations (used by the bridge mask check and
  the LaBinius71 weld) [R `bridge.rs:23-24`, `labinius71.rs:40-44`].
* **Security**: fold error `2/|C| = 2^-129.33` single draw [R `outer_lab.rs:9-10`], `< 2^-123`
  under the 64-trial `fold_nonce` grinding (`LaBinius71Reduction.outerLab_fold_grind64_sound`,
  and `outerLab_grind64_not_below_2_124` shows the single-draw figure does not survive) [R
  header]. JL lemma failure `2^-128` per projection, cited not proved [R `outer_lab.rs:20-22`].
  Not zero knowledge [R `OuterLabHvzk.lean` header].
* **Lean**: `Dsig.Crypto.OuterLabSound` (`buildNextLane_rlc_sound`, `outerLab_round_sound`,
  `jl_trace_3copy_sound`, `multi_ring_outer_lab_sis_bound`, `planSoundnessCheck` run on the six
  deployed `OuterLabPlan` schedules at `nv = 16, 20, 24`) [R header]. A model of
  `outer_lab.rs::build_next_lane`; the deployed plans are fed as concrete numbers, so the plan
  check is about the shipped constants, the algebra about a hand mirror [I]. Not proved: the
  JL lemma, rewinding/forking.
* **Used by**: OuterLab71 (1.2), LNP-Lite tail (1.4), LaBinius71 SLB1/SLBZ/SLBA (1.10-1.12),
  `qsag-cred::cap_fold` via SLBZ [R grep].
* **Overlaps**: none inside the area (the only LaBRADOR).
* **State**: no change 2026-12-10/11 seen in this crate [I from `git log`].

### 1.4 LNP-Lite over `Ring71` (and Module-LWE hiding sizing)

* **What**: a zero-knowledge proof that a committed short witness satisfies a linear relation and
  trace constraints, following ePrint 2026/1289, whose succinct tail is a (non-ZK) OuterLab over
  the rejection-sampled masked opening [R `lnp_lite.rs:1-22`]. `mlwe_hiding.rs` sizes blinders by
  primal-uSVP and dual Core-SVP estimates [R `mlwe_hiding.rs:1-22`].
* **Where**: `dsig-lattice-pcs/src/lnp_lite.rs` (2,113 lines; `LnpLiteCrs`, `LnpLiteProof`,
  `prove_lnp_lite`, `verify_lnp_lite`, `simulate_lnp_lite`), `mlwe_hiding.rs`
  (`mlwe_hiding_min_blinders`, `mlwe_core_svp_beta`) [R].
* **Layer**: commitment+opening (hiding). **Proof system**: Ring71 lattice.
* **Interface**: consumed only by SLBZ v2 (1.11) [R grep].
* **Security**: first projection restarts with prob `<= 2^-128`; extraction rests on Theorem 3
  of ePrint 2026/1289 (cited) [R `labinius71.rs:2947-2952`].
* **Lean**: `Dsig.Crypto.Phi71LnpLiteZk.slbz_v2_end_to_end_hvzk_simulatable` (`:1428`): a
  real/sim transcript bijection under hypotheses `Honest pp pub pv wit`, with "front-end
  simulatability and the Module-LWE hybrid" explicit hypotheses [R statement,
  `labinius71.rs:2954-2958`]. `OuterLabHvzk` proves the exact rejection-sampling counting facts
  (`rejection_accepted_count`, `parity_box_preimage_unique`, `parity_box_rejected_count_le`) [R].
* **Used by**: `dsig-compress::labinius71` (SLBZ) only [R].
* **State**: unchanged in window [I].

### 1.5 `fold_ring71`: multi-instance Ring71 folding (experimental)

* **What**: Cyclo-style `c_0 = 1` folding of `K <= 16` committed linear instances with pre-fold
  JL checks, into one OuterLab [R `fold_ring71.rs:1-22`].
* **Where**: `fold_ring71.rs` (1,503 lines): `FoldPlan`, `FoldInstance`, `prove_folded_ring71`,
  `verify_folded_ring71`. Compiled **only under `#[cfg(all(test, feature = "alloc"))]`** with
  `allow(dead_code)` [R `lib.rs:26-28`].
* **Layer**: wrap/recursion/aggregation. **Proof system**: Ring71.
* **Security / Lean**: `Dsig.Crypto.Ring71Fold` (`sharedLane_fold_sz_28_9_sound`,
  `hetero_fold_multivar_28_9_sound`, `multi_fold_residual_bound`,
  `rewinding_det_exceeds_p61_barrier`) and states plainly it does **not** prove extraction of the
  individual short openings; at `K = 12` the challenge determinant exceeds `p61` [R header].
* **Used by**: tests only [R].
* **Overlaps**: PikkuFold (1.6), SLBA (1.12) — three lattice folding/aggregation designs.

### 1.6 PikkuFold (`TTRP-PikkuFold`) and `Radix8-Ajtai-Dot4`

* **What**: an epoch folding (accumulation) scheme over `R_q49 = Z_q49[X]/(X^256+1)`:
  `cm_acc' = cm_acc + c cm_fresh`, `u_acc' = u_acc + c u_fresh`, worst-case norm
  `B_acc' = B_acc + 18 B_fresh`, a periodic decider every `T_max` epochs; JL by tensor-train
  projections; designed for a Solana PDA accumulator (`14.2 KiB` / `18.3 KiB` PDA) [R
  `pikkufold.rs:1-33`]. `radix8_ajtai.rs` gives INT8-plane Module-SIS commitments over
  `X^256+1` mod `q45`/`q49` [R `radix8_ajtai.rs:1-10`].
* **Where**: `pikkufold.rs` (3,098 lines; `K8`, `PikkuFoldParams`, `Chal256`, `FsTranscript<H>`,
  `init_pka_state`, `apply_periodic_decider`, `SoftwareSha256`), `radix8_ajtai.rs` [R].
* **Layer**: wrap/recursion/aggregation. **Proof system**: its own ring lattice; Fiat-Shamir
  over SHA-256 (`SoftwareSha256`, `pikkufold.rs:754`), not TurboSHAKE or Keccak-256 [R].
* **Security**: Everyday80 `delta_0 <= 1.0045` (`>= 90b` quantum per the doc), Standard128
  `1.003409` [R `pikkufold.rs:27-33`].
* **Lean**: `Dsig.Crypto.PikkuFoldSound` (LS18 invertibility on the byte primes, Q16 spectral
  norm, `pikku_two_transcript_extract_or_sis`, `extractSisCollision_sound_for_deployed_params`);
  not proved: forking lemma, JL lemma, challenge-difference invertibility in the deployed set [R
  header].
* **Used by**: **no caller** outside its own file and `lib.rs` [R grep; also
  `state-across-proofs.md:163-168`]. `radix8_ajtai` is used by `dsig-vulkan` [R grep].
* **Overlaps**: 1.5, 1.12; the on-chain MMR accumulator (1.23) is the only accumulator that
  actually runs on chain.

### 1.7 Ternary-Bonsai weight commitment and `ajtai_int8` kernels

* **What**: norm-1 OuterLab71 commitment of ternary model weights `{-1,0,1}` with additions only, the
  PTQ1_0 codec, and parameter analysis [R `ternary_bonsai.rs:1-22`]; `ajtai_int8` is the INT8/INT16
  GEMM form of Ajtai products used by `commit_fp` [R `ajtai_int8.rs:1-20`].
* **Layer**: commitment (kernel). **Proof system**: Ring71 (doc still says `Ring64` elements of 64
  trits, `ternary_bonsai.rs:6-8`, though Ring64 is test-only) [R].
* **Used by**: `dsig-hypergraph/src/reverse_ad_grad.rs`, `panzk-zkvm/src/zkml_oracle.rs` [R grep].
  Outside the recursion story; listed for completeness.

### 1.8 Blinded parity bridge (`GF(2^320)` claim to one Fp61 linear form)

* **What**: turns `b~(r) = value` over `GF(2^320)` on a committed bit table into one Fp61 linear
  form by publishing integer counts `c' = c + 2m` whose parities give the `GF(2^320)` value
  [R `bridge.rs:1-29`].
* **Where**: `dsig-compress/src/bridge.rs` (818 lines): `BridgeClaim` (`weight_at`),
  `BridgeProof`, `prove_bridge`, `prove_bridge_with_masks`, `sample_bridge_masks`,
  `verify_bridge` [R `lib.rs:36-39`].
* **Layer**: claim reduction. **Proof system**: crosses binary slab (`GF(2^320)`) to Ring71.
* **Interface**: needs the masks `m` committed in the same OuterLab71 root before `eta`; the mask
  check `sum eta^i m_i = mask_eval` rides OuterLab round 0's `ExtraTrace` [R `bridge.rs:20-24`].
* **Security**: forged counts pass with `< (320·2^l2 - 1)/|Ext5| < 2^-290` [R `bridge.rs:26-29`].
  Leakage: masks are finite, so counts near range boundaries leak; the Hamming weight is public
  [R `bridge.rs:11-13`].
* **Lean**: `Dsig.Crypto.OuterWrap.blinded_bridge_sound` (`:1009`), `bridge_bad_challenges_le`,
  `wrap_two_stage_sound` (`:504`), `wrap_two_stage_sound_ext5` (`:968`),
  `wrap_end_to_end_sound` (`:675`, hypothesis `extractor` for the lattice layer; hypotheses
  `inner` and `link` for the inner protocol, taken without the batch's own `2n/2^320` term) [R
  header].
* **Used by**: `wrap.rs` (1.9) [R].
* **Overlaps**: LaBinius71's ring switch to `GF(2^162)` replaces it (1.10) [R
  `labinius71.rs:4-6`].

### 1.9 The OuterLab71 wrap: `WrappedProof` (leanXMSS) and `SlabOuterLabProof` (`SPA1`)

* **What**: replaces a slab's `BinPcs` commitment and opening by an OuterLab71 commitment plus
  `claim_batch` + bridge + one Ring71 opening; the inner transcripts (Keccak-GKR, coprocessors,
  wiring) ship as they are. It is not recursion: nothing is verified inside another proof [R
  `compress/src/lib.rs:1-26`].
* **Where**: `dsig-compress/src/wrap.rs` (861 lines): `WrapParams` (`:74`), `WrappedProof`,
  `prove_wrapped`/`verify_wrapped` (`:353-419`), `SlabOuterLabParams::{new, for_layout,
  with_bridge_l2}` (`:460-487`), `SlabOuterLabProver::{commit, run, push_claims, open}`
  (`:751-804`), `SlabOuterLabVerifier`, `SlabOuterLabProof` (magic `SPA1`, `:52`),
  `verify_slab_outerlab_in<V: ClaimView>`; `leanxmss.rs` (the leanXMSS aggregate over it) [R].
  CRS expansion cached in a process `OnceLock` keyed by `(bit_vars, mask_counts)` (`:60-70`) [R].
* **Layer**: wrap. **Proof system**: binary slab front (`GF(2^64)` table, `GF(2^320)` claims,
  `BinTranscript`) + Ring71 back.
* **Interface**: `SlabOuterLabProver` is a drop-in for `SlabProver`: same `Layout`, same coprocessors
  (`run`), claims collected and batched by `dsig_slab::claim_batch` [R `step.rs:409-464`]. Size
  at `2^20` bits: 63.3 KiB outer vs BinPcs [R `compress.md:29-30`].
* **Security**: `cached_outerlab` calls `OuterLab71Params::setup_norm1_with_mask`, i.e. **Everyday80**
  (`wrap.rs:67`, `params.rs:492-495`) [R], while `wrap.rs:9-10` and `compress.md:16-17` state
  "`>= 128`-bit Module-SIS soundness" [R]. Not zero knowledge [R `lib.rs:25-26`,
  `leanxmss.rs:5-6`].
* **Lean**: `OuterWrap` (1.8). Nothing ties the Rust `SlabOuterLabVerifier` to the Lean model [I].
* **Used by**: `dsig-sheetpan::step::prove_sheetpan_outerlab_tip` (1.15);
  `panzk-zkvm/src/sem_vm.rs:56-62` as a backend of `sem_vm` [R grep]; tests
  `dsig-compress/tests/{wrap,slab_outerlab_tiled}.rs`, `dsig-slab/tests/slab_law1_ast_gate.rs` [R].
* **Overlaps**: SLB1 (1.10) and SLBZ (1.11) are successors with a different Tier-0 and a ring
  switch instead of the bridge.
* **State**: `ef71965c` (2026-12-11) "compare OuterLab71 with BinPcs above their crossover" (test).

### 1.10 LaBinius71 `SLB1`: `R_243` Tier-0 + ring switch + Ring71 OuterLab weld

* **What**: commits the bit table in `R_243 = Z[X]/Phi_243` (whose reduction mod 2 is
  `GF(2^162)`, so booleanity is free), ring-switches the batched `GF(2^320)` claim to
  `GF(2^162)` (DP24, tensor verifier `O(N)`), folds Tier-0 rows with weight-46 challenges and
  welds to one Ring71 OuterLab proof over CRT equations mod three 15-bit primes [R
  `labinius71.rs:1-44`].
* **Where**: `dsig-compress/src/labinius71.rs` sections 1-8 (`:168-2636`): `SlabLaBinius71Params`,
  `SlabLaBinius71Prover`/`Verifier`, `prove_slab_labinius71`, `verify_slab_labinius71`,
  `commit_slab_labinius71(_os)`, `RingSwitchProof`, `Gf162`; magic `SLB1` (`:93`) [R].
* **Layer**: wrap. **Proof system**: binary slab front → `GF(2^162)` → Ring71.
* **Security**: Standard128 union bound `< 2^-128.64` summed in `ring71::slb_soundness_terms`;
  row-fold grinding `64/|C_243| = 2^-129.60` [R `labinius71.rs:31-36`]. Transparent.
* **Lean**: `Dsig.Crypto.LaBinius71Reduction` (`labinius71_parity_fold`, `crt_no_wrap_p61`,
  `rowFold_grind64_sound`, `extractLaBinius71Sis_relaxed_opening`,
  `committedRoot_opening_sound`, falsifier `missing_root_check_allows_rogue_witness`);
  `TailExtraction.standard128_slb_union_bound` adds the per-term bounds, which are "stated there
  and derived in the Rust doc ... not mechanized" [R headers].
* **Used by**: tests only (`dsig-compress/tests/labinius71.rs`) [R grep].
* **Overlaps**: 1.9 (predecessor), 1.11 (hiding successor).

### 1.11 SLBZ v2 (`SLBZ`, and `SLZ2` for whole SLBC circuits): zero-knowledge LaBinius71

* **What**: SLB1 with a masked binary front end, LNP-Lite over the Ring71 witness, and an
  OuterLab tail whose witness is only simulatable values; `slab_circuit_slbz` runs any
  Lean-emitted `SLBC` circuit (`LoadedSlabCircuit` of `dsig-slab`, coprocessors `IntMulZkCo`,
  `SelfShoutZkCo`, `WiringZk`) under it [R `labinius71.rs:2925-2958`,
  `slab_circuit_slbz.rs:1-10`].
* **Where**: `labinius71.rs` section 9 (`:2923-6571`; `ZkSlabLaBinius71Prover/Verifier`,
  `SlabLaBinius71ZkParams`, `simulate_zk_binary_view`, magic `SLBZ` `:2960`, wire version 2);
  `slab_circuit_slbz.rs` (309 lines; `slab_circuit_slbz_params` `:169`,
  `prove_slab_circuit_slbz_v2` `:186`, `verify_slab_circuit_slbz_v2` `:263`, magic `SLZ2` `:30`,
  up to 16 prove attempts on rejection) [R].
* **Layer**: wrap (hiding). **Proof system**: binary slab front + Ring71, tier selectable.
* **Interface**: `(circuit, pub_io, tier)` → `SlabCircuitSlbzProof`; verifier rejects a tier
  mismatch (`TierMismatch`) [R `slab_circuit_slbz.rs:26-30`].
* **Security**: HVZK with one witness-dependent statistical term (row-fold abort probability,
  "no analytic bound is claimed; measured") [R `labinius71.rs:2939-2943`].
* **Lean**: `Phi71LnpLiteZk.slbz_v2_end_to_end_hvzk_simulatable`, `OuterLabHvzk` (1.4) [R].
* **Used by**: `qsag-cred/src/cap_fold.rs:677-692` (`present_slbz_v2`), `panzk-zkvm/src/
  {zklean.rs:811, zkhol_circuit.rs:934, layerless_spine.rs:4793, settlement_wire.rs:15,1378}` [R
  grep]; the callers' tests pick `SecurityTier::Everyday80` [R `zklean.rs:809`,
  `cap_fold.rs:912`, `layerless_spine.rs:4579,4790`]. This is the most-used wrap in the tree [I].
* **Overlaps**: the binary-field hiding slab (`dsig-slab::zk`, ZK-Ligero / CosetBaseFold) does
  the same job over hashes; this replaces that opening [R `slab_circuit_slbz.rs:8-10`].

### 1.12 SLBA: transparent multi-client batch aggregation into one OuterLab

* **What**: up to `U` clients each run the SLB1 front end and hand a `Tier0FoldedSubmission`;
  the aggregator proves all their CRT and parity relations in one shared OuterLab, optionally on
  a valid subset [R `labinius71.rs:6574-6604`].
* **Where**: `labinius71.rs` section 10 (`:6571-`): `AggregatedLaBinius71Params/Proof`,
  `aggregate_labinius71_into_single_outer_lab`, `aggregate_valid_subset`,
  `verify_aggregated_labinius71(_subset)`, magic `SLBA` (`:6610`) [R].
* **Layer**: aggregation. **Proof system**: Ring71.
* **Security**: hides nothing; Tier-0 row commitments are deterministic and unsalted
  (dictionary-testable) [R `:6580-6590`]. A shielded variant is listed as not provided [R
  `:6598-6604`].
* **Lean**: none specific [I].
* **Used by**: tests only [R grep].

### 1.13 The receipt-chain relation and the standalone receipt step proof

* **What**: a conservation receipt (`BushelReceipt`: four 400-bit `Digest50`s + seven words)
  extends a chain state (`256`-bit rolling TurboSHAKE256 root, last nullifier, running balance
  `net`) if the nullifier strictly ascends, the era is not before the anchor era, the asset
  matches and `net + amt_in = net_next + amt_out` exactly [R `receipt_step.rs:1-35`]. Proved on
  its own (hiding) as an `SLBC` circuit of `RECEIPT_BATCH` receipts.
* **Where**: `dsig-sheetpan/src/receipt_step.rs` (863 lines): `RECEIPT_SLOT_SLBC`
  (`descriptors/sheetpan_receipt_slot.slbc`, `:55`), `RECEIPT_STEP_SLBC` (`:58`),
  `ReceiptChainState`, `prove_bushel_receipt_step` (`:581`, via
  `dsig_slab::slab_circuit::prove_slab_circuit` with a `BinZkProfile` and `ZkPcsMode`),
  `verify_bushel_receipt_chain` [R].
* **Layer**: program/statement. **Proof system**: binary slab (hiding mode).
* **Lean**: `Dsig.Spine.SheetpanReceiptSlabEmit` emits both circuits (slot: 64 words, 22 AND rows;
  batch: `68 + 1063 n` words, 26 public words) with `sheetpanReceiptBatchCircuit_sound`,
  `receiptStepOk_conservation` [R header]. The constraints are Lean-authored; Rust only runs
  them [R `receipt_step.rs:10-21`].
* **Used by**: the IVC step (1.14) uses the slot circuit as its SIMD word system [R
  `receipt_step.rs:32-35`]; `verify_bushel_receipt_*` by tests [I].

### 1.14 Sheetpan flat recursive IVC step (`SSP1`) and its in-circuit verifier

* **What**: each step absorbs `BATCH_LANES = 64` receipts into the chain and verifies the parent
  step proof **inside the circuit** (transcript sponge, sum-checks, `BinPcs` opening with Merkle
  paths and a top-8 canopy), under one fixed `StepVk`; statement
  `StepStmt { step_vk_digest, genesis_state, current_state, height, total_txs }` [R
  `stmt.rs:27-38`, `step.rs:1-6`, `lib.rs:9-14`].
* **Where**: `dsig-sheetpan/src/step.rs` (`SheetpanStepProof` `:36`, `prove_sheetpan_step`
  `:352`, `prove_sheetpan_step_from_witness` `:289`, `verify_sheetpan_step` `:366`);
  `circuit.rs` (`StepVk` `:70-101`, `synthesize_step_witness`), `circuit_layout.rs` (segment map
  and parent-transcript recorder), `circuit_vm.rs` (compiles every verifier equation of the parent
  into an `EvalVmProgram`), `vm.rs` (`EvalVmBuilder`), `unified.rs` (`UnifiedStepCo`: one inner
  sum-check carrying regions, links, the parent `TranscriptCheckSpec` and the step's 5 prior
  claims), `transcript_tape.rs` (the duplex sponge as two polynomial identities, error
  `<= 344/2^320`), `structured.rs`, `gadgets.rs` (sum-check chains, 12-layer Keccak-GKR verifier,
  BaseFold fold layouts), `bshout.rs`, `fft_gkr.rs`, `ring_frob_gkr.rs`. About 22k lines [R
  headers, `wc`].
* **Layer**: wrap/recursion/aggregation (IVC). **Proof system**: binary slab over `GF(2^64)` /
  `GF(2^320)` with `BinTranscript` (TurboSHAKE, 12-round Keccak-p) and `BinPcs` [R `lib.rs:1-2`,
  `transcript_tape.rs:4-11`].
* **Interface**: `prove_sheetpan_step(vk, genesis, prev, receipts: &[BushelReceipt; 64],
  parent: Option<&SheetpanStepProof>, seed: [u8; 32]) -> (SheetpanStepProof, ReceiptChainTip)`;
  `verify_sheetpan_step(vk, proof)` runs `SlabVerifier` with four coprocessors and `finish` [R
  `step.rs:352-406`]. The proof carries prover-only canopy leaves the verifier ignores [R
  `step.rs:30-48`]. Transparent (non-hiding) [I: `SlabProver::commit_with_params`, no ZK mode].
* **Security** (HEAD): `STEP_BIT_VARS = 28`, rate 1/8, `STEP_FINAL_VARS = 12`,
  `STEP_POW_BITS = 20`, `STEP_Q = 208`, `STEP_KECCAK_INSTANCES = 16,384` [R `git show
  HEAD:.../circuit_layout.rs:44-61`]. **Working tree**: `STEP_Q = 116`, a new `L_q` coordinate
  and `beta_k` fold challenges (affine fold) [R `git diff`]. Classical128 envelope in Lean.
* **Lean** (names updated 2026-12-17): `Dsig.Spine.SheetpanIvcBridge` (`sheetpan_rbr_error_le_192`,
  `sheetpan_binPcs_pow_opening_sound`, `encodeFramed_inj`, `sheetpan_q_query_union_bound`), now at
  `Q = 116, pow_bits = 20` (`sheetpan_queries_116_minimal`); `PanZk.Zkvm.ScopedSheetpan`
  (`ScopedSheetpan: knowledge_sound`, `ScopedSheetpan: receipt_contract`,
  `ScopedSheetpan: unreachable_accept_bound`); `PanZk.Zkvm.StraightlineIvcReduction`
  (`StraightlineIvcReduction: straightline_ivc_knowledge_sound`,
  `StraightlineIvcReduction: straightline_ivc_error_bound`: `(H+1) eps_step + Q(Q-1)/2N`,
  assumption `StepSound`) [R]. The fields of `ScopedSheetpan: ReceiptLowering`: `plan`
  (`SlabPlan.Lowers`, a hand model of the Rust loader), `split` (`ReceiptClaimsSplit`),
  `coprocessors` (`ReceiptCoprocessorsSound`), and **`link`** (what the recursive verifier part of
  the step circuit enforces; that part is not Lean-emitted). So the in-circuit verifier, the
  recursion itself, is a hypothesis.
* **Used by**: `block.rs` (1.17); tests `flat_sheetpan_ivc.rs`, `spine_block_e2e.rs`;
  `dsig-v2/notes/recursion/sheetpan_step_profile.rs` [R grep]. No production caller outside the
  crate [R grep].
* **Overlaps**: the planned `sem_vm` self-verification (recursion.md recommends "Do not build
  recursion on sheetpan (A0): its verifier circuit is a hand-laid Rust emitter for exactly its
  own proof shape, at 90-99% of its capacity, with no Lean connection" [R `recursion.md:47-50`]);
  qsag's `recursive_ivc` is not recursion (1.26).
* **State**: mid-edit (affine fold). `circuit_layout.rs:1` header says `bit_vars = 26`; the
  constant is 28 [R]. Measured 45-53 s/step, 670 KB/proof (earlier logs) and 32.3 s on bb2 [R
  `state-across-proofs.md:68-71`, `recursion.md:55-57`].

### 1.15 Sheetpan OuterLab71 tip (`SSA1` wire, inner `SPA1`)

* **What**: the chain-tip step proved with `SlabOuterLabProver` instead of `SlabProver`, still
  verifying a pure-Keccak parent in-circuit; replaces only the last opening [R `step.rs:407-464`].
* **Where**: `step.rs`: `SheetpanOuterLabTipProof` (`:161`), `prove_sheetpan_outerlab_tip` (`:409`),
  `verify_sheetpan_outerlab_tip` (`:467`); `block.rs::export_sheetpan_outerlab_tip` (`:781`) [R].
* **Layer**: wrap. **Proof system**: binary slab + Ring71 Everyday80 (1.9).
* **Interface**: `UnifiedStepCo` gets `prior_claims: &[]` here, while the transparent step passes
  the 5 collected claims; the OuterLab71 prover batches claims itself [R `step.rs:330 vs 447`; I].
* **Used by**: `export_sheetpan_outerlab_tip` only after the block verifier passes [R `lib.rs:37-41`].
* **State**: the step magic is `SSA1` (`step.rs:28`); `lib.rs:11` and `step.rs:2,159` call the
  tip `SPA1`, which is the inner `SlabOuterLabProof` magic (`wrap.rs:52`) [R]. Cosmetic.

### 1.16 Sorted-gap nullifier tree batch insertion, and its weld with receipts (`SNB1`)

* **What**: a depth-`D` TurboShake Merkle tree over 400-bit gap leaves `(lo, hi)` partitioning
  `(0, 2^400-1)`; a run-grouped batch inserts sorted nullifiers by splitting one gap per run and
  appending tail slots; state digest `TurboShake12("NFT_STATE_V1" || root || next_free)`.
  `nft_step` proves receipts (slot circuit) and the insertion in one slab [R
  `sorted_gap_nft.rs:1-35`, `nft_step.rs:1-22`].
* **Where**: `dsig-sheetpan/src/sorted_gap_nft.rs` (1,827 lines; `SortedGapTree`,
  `prove_batch_nullifier_insert`/`verify_batch_nullifier_insert`, `GapNftPlan`; 43 pinned SLBC
  artifacts `artifacts/sorted_gap_nft/gap_{frame,bridge_leaf,bridge_node,lane_d1..d40}.slbc`
  `:475-521`); `nft_step.rs` (`SheetpanNftBlockProof` `:123`, magic `SNB1`,
  `prove_sheetpan_nft_block` `:313`, `verify_sheetpan_nft_block` `:486`,
  `verify_sheetpan_nft_chain` `:538`) [R].
* **Layer**: program/statement (on coprocessors `WordAndCo`, `SimdWordAndCo`,
  `KeccakSponge1BlockCo`, `ChannelCo`, `Wiring`). **Proof system**: binary slab.
* **Lean**: `PanZk.Zkvm.SortedGapNft` (`batch_insert_preserves_partition`,
  `batch_insert_sound_or_collision`, teeth `naive_1to1_fails_same_gap_completeness`,
  `boundary_eq_allows_double_spend`); `PanZk.Zkvm.SortedGapNftSlabEmit` (`gapLane_sound`,
  `gapLane_merkle`, `gapFrame_sound`, `gapBridge_sound`) — the circuits are emitted from Lean [R
  headers].
* **Used by**: `block.rs` (1.17); `panzk-zkvm` re-exports the module
  (`panzk-zkvm/src/lib.rs:92`) and proves the layerless spine's eternal nullifier insertions as
  chains of these blocks (`spine_sheetpan.rs:1-20`) [R]. Production path for panzk's light
  client [I].
* **Overlaps**: the on-chain fraud-proof twin in `dreggference-wire/src/spine_vault.rs:45-50`:
  same gap discipline with 32-byte keys and `keccak256`, depth `SPINE_NFT_DEPTH` [R]. Different
  hash, key width (256 vs 400 bits) and tree; nothing checks the two agree [I].
* **State**: `SortedGapNftSlabEmit` header names `panzk-zkvm/src/sorted_gap_nft.rs`; the file is
  in `dsig-sheetpan` [R]. Insertion is **not** a constraint of the recursive step; it is checked
  block by block [R `lib.rs:17-21`].

### 1.17 Spine block and `VerifiedBlockBundle`

* **What**: one verifier for a recursive step + the block's tree insertion + a hiding batch proof
  discharging every object receipt under an admitted circuit; the last lane is a seal carrying the
  tree states and the digest of the block's object statements [R `block.rs:1-44`].
* **Where**: `dsig-sheetpan/src/block.rs` (953 lines): `SpineParams` (`:120`, `admitted_vk_root`),
  `VerifiedBlockBundle` (`:168`, private fields), `SpineHeader`, `SpineTip`, `SheetpanSpineBlock`,
  `verify_block_body` (`:484`), `verify_sheetpan_block` (`:598`), `verify_sheetpan_chain`
  (`:626`), `prove_block_body` (`:654`), `prove_sheetpan_block` (`:750`),
  `export_sheetpan_outerlab_tip` (`:781`); `const _ = assert_hiding::<SlabBatchProof>()` (`:90`) [R].
* **Layer**: host protocol. **Proof system**: binary slab (step: transparent; objects: hiding).
* **Interface**: what the step proof alone proves is the receipt chain; tree insertion and object
  proofs are verified per block, so a verifier without a verified tip replays every block [R
  `block.rs:36-44`].
* **Lean**: `Dsig.Spine.SheetpanObligationDemo` (test object circuit) [R]; no theorem for the
  block composition [I].
* **Used by**: tests `spine_block_e2e.rs` [R].

### 1.18 Solana tower field `GF(2^16) ⊂ GF(2^64) ⊂ GF(2^192)`

* **What**: Wiedemann/Binius tower `T_0..T_6` with table-driven `T_4 = GF(2^16)` multiplication
  (`LOG16`/`EXP16`, 256 + 515 KiB in `.rodata`), `T_6 = GF(2^64)` by Karatsuba, and
  `Ext3 = T_6[Y]/(Y^3+Y+1)` (`GF(2^192)`) [R `dsig-solana-wire/src/field.rs:1-16`,
  `build.rs:1-11`].
* **Where**: `field.rs` (1,208 lines; `GF2_64`, `Ext3`, `PreMulGf64`, `PreMulExt3`,
  `CosetDomain`, `eq_at_index`), `build.rs` [R].
* **Layer**: field. **Proof system**: the Solana verifier's `GF(2^192)`.
* **Overlaps**: the off-chain slab's `GF(2^64)` is the **polynomial basis**
  `GF(2)[X]/(X^64+X^4+X^3+X+1)` with `BinExt = GF(2^64)[Y]/(Y^5+Y^2+1)` (`GF(2^320)`)
  [R `dsig-binfield/src/lib.rs:5-8`, `gf64.rs:1`]. `dsig-binfield::tower` has a Wiedemann tower
  with a verified isomorphism to `GF2_64` (`lib.rs:7-8`) [R], but `dsig-solana-wire` does not use
  it (no dependency on `dsig-binfield`) [R Cargo.toml]. Word-level circuits (AND/XOR/shift of
  64-bit words) mean the same in both; field elements and proofs do not transfer [I].
* **Lean**: none found (no Lean file mentions `SolanaKeccakSlab`, `SLIR` or this tower) [R grep].

### 1.19 Solana Keccak-256 transcript and Merkle hashing

* **What**: `sol_keccak256` syscall on chain, bit-identical pure-Rust Keccak-256 (0x01 padding,
  rate 136, 24 rounds) on host; a 36-byte-state Fiat-Shamir transcript with `Ext3` challenges, PoW
  check and sorted unique query sampling [R `keccak.rs:1-2`, `transcript.rs:10-169`].
* **Layer**: hash/Merkle. **Proof system**: Solana verifier.
* **Overlaps**: off-chain uses 50-byte TurboSHAKE256 (12-round Keccak-p) Merkle digests and
  `BinTranscript` duplex [R `dsig-binfield/src/lib.rs:9-11`, `transcript_tape.rs:4-11`].
  A test cross-checks Keccak-256 against `dsig_field::keccak::keccak256` (`keccak.rs:245-258`)
  [R].

### 1.20 `SolanaKeccakBaseFold`: the on-chain opening

* **What**: disjoint-coset interleaved zero-knowledge BaseFold over `(GF(2^64), Ext3)` with
  32-byte Keccak-256 octopus-deduplicated Merkle trees, Stage-0 salted leaves, and HKKTW26
  pre-query PoW [R `pcs.rs:1-21`].
* **Where**: `dsig-solana-wire/src/pcs.rs` (546 lines): `BaseFoldParams::everyday80(word_vars)`
  for `word_vars in 8..=13` (code vars 11..15, fold schedules, `num_trees` 5..7), `descriptor`
  (16 bytes bound into the transcript), `verify_octopus_merkle`, `fold_pair`, `fold_fiber_4`,
  `ring_switch_lhs_in_place`, `ring_switch_w_final` [R `pcs.rs:45-399`].
* **Layer**: commitment+opening. **Proof system**: Solana `GF(2^192)`.
* **Security**: analysed at the **unique decoding radius** (`delta = 7/16`, rate 1/8, 0.83
  bits/query); `q = 190` queries, `pow_bits = 24`; Everyday80 = `>= 81.29` QROM bits at
  `t = 2^40` and `>= 109.99` classical at `t = 2^64`, per-dimension table at `pcs.rs:15-19`; the
  BCIKS20 MCA term `192 - d0` caps classical security at large dimensions [R `pcs.rs:5-21`].
  Constants are fixed (`pcs.rs:27-36`): this is the chain's own choice, not inherited.
* **Lean**: none [R grep].
* **Overlaps**: off-chain `BinPcs` (Johnson-radius affine fold as of 2026-12-11, 2^-128-class
  profiles) [R `BinPcsAffine.lean` header, untracked]; "the separate host QROM-128 profile uses
  `Ext5 = GF(2^320)`" [R `pcs.rs:21`].

### 1.21 `SolanaKeccakSlab` v2: the on-chain proof system (WPRG / SLBC→SLIR, prover and cursor verifier)

* **What**: proves the AND-row relation `(A & B) ^ C = 0` over shifted-XOR forms of 64-bit words,
  with `ShoutRead` public lookups, public I/O and multi-statement batching `B in {1,2,4,8}`, via
  an outer sum-check, a Shout GKR, an inner sum-check, a Galois-Vandermonde ring switch and the
  BaseFold of 1.20 [R `slab.rs:1-12`, `prover.rs:1-8`]. Two circuit formats: Lean `WPRG` v1
  (36-byte header word circuits) and Lean `SLBC` v1/v2, lowered once to `SLIR` (flat rows,
  `UniformRowBlock` kept as templates, `ShoutRead` with `addr_bits <= 8` as range rows and mux
  trees, `IntMul` as 5 glue rows + a 64-instance Horner block) [R `slbc.rs:1-24`].
* **Where**: `dsig-solana-wire/src/slab.rs` (2,899 lines; `PROOF_MAGIC = b"SLAB"`, version 2;
  crank steps `STEP_OUTER..STEP_DONE` plus `STEP_OUTER_EQ..STEP_WEIGHT_FOLD` and
  `STEP_SLIR_CONST/WEIGHTS`, `:31-85`); `wprg.rs` (`WprgView`, `ShoutSpec`, `VkView::hvzk` `:659`);
  `slbc.rs` (`lower_and_rows`, `lower_tail`, `LowerSink`, `SlirChecker`); `prover.rs` (host, `std`:
  `prove_solana_slab(_batch)` `:467-480`, `encode_slbc_vk_payload` `:1362`, `extend_slbc_witness`
  `:1519`, `prove_slbc_for_sbf` `:1560`, `LeanWprgBuilder`, `SlbcBuilder`, `os_entropy` `:38`) [R].
* **Layer**: on-chain (the proof system and its constraint formats). **Proof system**: Solana
  `GF(2^192)` / Keccak-256.
* **Limits** (all its own choices, in constants): word vars `8..=13`, row vars `4..=13`
  (`wprg.rs:12-19`); fixed scratch for `<= 2^9` words/rows, larger circuits use a scratch tail
  (`wprg.rs:27`, `slab.rs:9-12`); `MAX_SHOUT_READS = 64`, `MAX_SHOUT_LOG_T = 8` (`wprg.rs:31-32`);
  SLBC: `MAX_SLBC_PUB = 64`, `MAX_SBF_ADDR_BITS = 8`, `MAX_SLBC_TABLES = 16`,
  `MAX_SLIR_BLOCKS = 64`, `MAX_BLOCK_REFS = 128` (`slbc.rs:41-53`); batch `<= 8`
  (`wire.rs:136-137`); proof `<= 640 KiB` with a compile-time worst-case bound
  (`wire.rs:85-134`); VK `<= 1 MiB` (`wire.rs:81`) [R].
* **Security**: Everyday80 only (1.20); HVZK exactly when `VkView::hvzk` (every SLBC VK, and WPRG
  VKs without ShoutRead) and the prover's 32 bytes of entropy are secret [R `lib.rs:3-5`].
  Blinding moved from a u64 SplitMix64 seed to 32 bytes of keyed entropy in `387ce4ba`
  (2026-12-10) [R git log].
* **Lean**: none for the verifier, the SLIR lowering, or the ring switch [R grep]. The circuits it
  runs are Lean-emitted.
* **Used by**: `dsig-solana-sbf` (1.22); `dreggference-sdk/src/spine_vault.rs:425-430`
  (`OUTBOX_SPINE_SLBC` = `panzk-zkvm/descriptors/prefix_spine_d4.slbc`, proved with
  `prove_slbc_for_sbf`); `dreggference-wire/src/spine_outbox.rs:34-41`
  (`SPINE_OUTBOX_SLBC_VK_DIGEST`) [R].
* **Overlaps**: the off-chain `dsig-slab::slab_circuit::LoadedSlabCircuit` lowers the same `SLBC`
  bytes to slab coprocessors (`WordAndCo`, `IntMulCo`, `SelfShoutCo`, `Wiring`); this crate has
  its own independent decoder and lowering (no dependency on `dsig-slab`) [R Cargo.toml,
  `slab_circuit_slbz.rs:5-7`].

### 1.22 `dsig-solana-sbf`: the Pinocchio program (VK/stage PDAs, cranks, receipts)

* **What**: frozen reusable VK PDAs (`OP_INIT_VK`/`WRITE`/`FREEZE`, SLIR checked byte for byte at
  freeze), ephemeral stage PDAs holding a proof, `OP_VERIFY_CRANK` (`<= 1.4M CU/tx`, multiple
  transactions per proof), `OP_FINALIZE_EPHEMERAL_CLOSE` emitting an 80-byte `PQVERF02` receipt
  via return data, MMR ops, close ops [R `program.rs:1-15`, `wire.rs:8-41`].
* **Where**: `dsig-v2/crates/dsig-solana-sbf/src/program.rs` (699 lines; `process` `:183`); own
  `[workspace]`, `crate-type = ["cdylib","lib"]`, release `lto = "fat"`, `overflow-checks = false`
  [R Cargo.toml]. Tests `tests/svm_pq_zk_verifier.rs` (LiteSVM Agave 4.3.2, CU measurement,
  tamper suite, `B = 4`) [R header].
* **Layer**: on-chain. **Receipt**: `RECEIPT_VK_DIGEST`, `RECEIPT_STATEMENTS_ROOT`,
  `RECEIPT_BATCH_COUNT`, `RECEIPT_TIER`, `RECEIPT_PROOF_LEN` (`wire.rs:159-165`) [R].
* **Used by**: `dreggference` spine vault (CPI consumer of a verified stage) [R
  `spine_vault.rs` header item 3].
* **State**: review notes record the pre-funded-PDA and MMR-squatting fixes, and a deployment
  risk: `CreateAccountAllowPrefund` is feature-gated (SIMD-0312) [R
  `docs/review/notes/onchain_zk_verifier_recheck.md:5-20`].

### 1.23 Statement MMR accumulator

* **What**: a 1,680-byte, 32-peak Keccak-256 Merkle Mountain Range of verified statements, with a
  16-entry recent ring; append `O(trailing_ones)` hashes, inclusion `< 1,000 CU` recent /
  `< 5,000 CU` older [R `mmr.rs:1-8`].
* **Where**: `dsig-solana-wire/src/mmr.rs` (`hash_stmt_leaf`, `mmr_init`, `mmr_append`,
  `mmr_verify_inclusion`, host `HostMmr`); PDA `[MMR_SEED, namespace, pinned_vk_digest]` [R].
* **Layer**: on-chain (hash/Merkle accumulator). Not a proof accumulator: it records that
  statements were verified [I].
* **Used by**: only `dsig-solana-*` [R `onchain_zk_verifier_recheck.md:29`].

### 1.24 Hem K-to-1 signature aggregation over quintic Goldilocks (`QSAGHQM2`)

* **What**: a public, deterministic proof that `K` committee members' hash-based signatures
  (`JortsPoseidon2` WOTS+C/XMSS or `CorduroyPoseidon2` FORS hypertree) verify, as one
  multilinear sum-check proof over `Fp5 = F_p[X]/(X^5-3)`, `p = 2^64-2^32+1`, opened by WHIR [R
  `qsag-agg/src/lib.rs:1-12`, `hem_quintic.rs:1-3`, `trace.rs:1-2`].
* **Where**: `qsag/crates/qsag-agg/src/hem_quintic.rs` (`prove_hem_quintic_128`,
  `verify_hem_quintic_128`, profiles `TurboShake400` / `Poseidon2Gl24`), `pcs.rs` (shared WHIR
  geometry), `trace.rs`, `arithmetize.rs`, `sig.rs`, `sponge.rs`; verifier acceptance gates call
  `qsag-whir-verified` (`hem_quintic.rs:179-254`) [R].
* **Layer**: wrap/recursion/aggregation. **Proof system**: Goldilocks `Fp5` with WHIR
  (Johnson radius, 400-bit digests) [R `recursive.rs:10`].
* **Security**: "`[DKT26]` `< 2^-128` QROM" [R `lib.rs:3`]; accounting in `zk_hem/bounds.rs`,
  `zk_hem/v2/bounds.rs` (not read).
* **Lean**: the WHIR and Canopy verification kernels are in `qsag/aeneas/qsag-whir-verified`,
  "extracted via Charon + Aeneas to Lean 4 (`aeneas/lean-whir`)" [R its `lib.rs:1-6`]: the
  only construction in this area whose Lean is about the artifact Rust runs [I; Lean not read].
* **Used by**: `qsag-quorum/src/hem_quorum.rs`, `qsag-cli`, examples `mock_solana_alpenglow.rs`,
  `mock_ethereum_beam.rs` [R grep]. Never verified on chain [R: no Solana crate depends on it].

### 1.25 zk-Hem v2 (`QSAGZKH2` / split `QSAGZKS2`)

* **What**: committed-mask zero-knowledge SNARK for R1CS-plus-Poseidon2-S-box relations with
  LogUp, over `Fp5`, with collaborative split Stage-0 proving [R `zk_hem/v2/protocol.rs:1-8`,
  `zk_hem/relation.rs:1-21`, `zk_hem/v2/pcs.rs:1-7`]. Backs `zk_hem::multisig` (fixed-capacity
  threshold multisig) and `qsag-cred` presentations [R `lib.rs:15-17`, `multisig.rs:1-30`].
* **Layer**: relation + commitment+opening (hiding). **Proof system**: Goldilocks `Fp5` WHIR.
* **Security**: `SECURITY.md` V2 (not read).
* **Overlaps**: SLBZ v2 (1.11) is the other hiding wrap; `qsag-cred::cap_fold` uses SLBZ, not
  zk-Hem, for folded capability presentations [R `cap_fold.rs:36,677`].

### 1.26 High-arity committee aggregation (`QSAGIVC2`, module `recursive_ivc`) and `HierarchicalHemAggregate`

* **What**: one stacked witness commitment for up to 131,072 `(shard, signer)` pairs, a row
  sum-check, a cubic instance reduction and a column sum-check ending in one WHIR opening,
  "natively without in-circuit WHIR verification"; public sum-checks reveal witness evaluations
  [R `recursive_ivc.rs:1-13`, `high_arity_ivc.rs:1-5`]. `HierarchicalHemAggregate`
  (`QSAGHEM\x04`) bundles verified regional `HemQuinticProof`s under a cSHAKE256 root [R
  `recursive.rs:1-12`].
* **Layer**: aggregation (batching, not recursion despite the names) [R `recursive.rs:12`].
* **Proof system**: Goldilocks `Fp5` WHIR.
* **Used by**: `qsag-agg` tests [R files list]; others not traced.

### 1.27 `qsag-solana-sbf`: PQ treasury (signature verification on chain)

* **What**: a fixed-root Solana treasury that spends on a hash-based signature verified on
  chain: `Everyday80-1TX` (one transaction `<= 1,232 B`), `Standard128` dual-auth (Jorts +
  one-use WOTS+C guard, 5 staged chunks + 1 verify tx), `Cat1-1TX` [R `lib.rs:1-4`,
  `wire.rs:13-72`].
* **Where**: `qsag/crates/qsag-solana-sbf/src/treasury.rs` calls
  `qsag_core::jorts_keccak::{verify_jorts_ev80_wire, verify_jorts_cat1_wire,
  verify_jorts_std128_wire, verify_guard_std128_wire}` over `sol_keccak256`
  (`treasury.rs:9-15, 456-611`) [R].
* **Layer**: on-chain. **Proof system**: none (direct signature check). It does **not** depend on
  `qsag-agg` [R Cargo.toml], so it is not a second path for aggregated proofs.
* **Overlaps**: the same "Everyday80 / Standard128" names as the Ring71 tiers and the Solana slab,
  with a different meaning (signature parameter sets) [I].

---

## 2. Composition

**Which proofs reach the chain, and how** [R unless tagged]:

1. **Native `SolanaKeccakSlab` proofs of Lean `WPRG`/`SLBC` circuits** are the only proofs a
   Solana program verifies. Path: Lean emits `SLBC` → `encode_slbc_vk_payload` (host lowering to
   `SLIR`) → `OP_INIT_VK`/`OP_WRITE_VK`/`OP_FREEZE_VK` (program re-lowers and checks `SLIR` byte
   for byte, `slbc.rs:17-20`) → host `prove_slbc_for_sbf` → stage upload → `OP_VERIFY_CRANK`
   across transactions → `OP_FINALIZE_EPHEMERAL_CLOSE` (receipt `PQVERF02`) or
   `OP_FINALIZE_APPEND_MMR`. In production code the one circuit on this path is
   `prefixSpineSlabCircuit 4` (outbox payouts of `dreggference`'s `ZkSpineVault`).
2. **Off-chain slab proofs, SLBZ/OuterLab71 wraps, sheetpan step proofs and Hem aggregates never reach
   the chain.** The sheetpan chain reaches Solana only optimistically: an asserter posts a
   `SpineTip` (hash of fields), and fraud proofs re-check one thing on chain: the header fold,
   one sorted-gap insertion step (re-implemented with keccak256, 32-byte keys), or one lane's
   object proof via a verified stage of the `SolanaKeccakSlab` verifier
   (`dreggference-wire/src/spine_vault.rs:1-50`). So a lane's object circuit must exist in **two**
   proof systems: binary-slab hiding (`block.rs` `SlabBatchProof`) off chain and
   `SolanaKeccakSlab` on chain [I].
3. **Signatures** reach the chain directly (`qsag-solana-sbf`), without any proof system.

Edges:

* **Lean `SLBC` bytes → three provers**: `dsig-slab::LoadedSlabCircuit` (BinPcs, hiding or not),
  `dsig-compress::slab_circuit_slbz` (Ring71 SLBZ), `dsig-solana-wire::slbc` (SLIR,
  `SolanaKeccakSlab`). Seam: the `SLBC` byte format; the Solana side has its own decoder with
  narrower limits (`addr_bits <= 8`, `<= 2^13` words/rows, `<= 64` public words). A circuit that
  is valid off chain may be refused at `OP_FREEZE_VK` [I].
* **Slab → OuterLab71 wrap**: `SlabOuterLabProver::commit(params, layout, words, stmt, rng, t)` takes the
  same `Layout` and coprocessors as `SlabProver`; claims are `GF(2^320)` evaluation points on the
  packed table, batched by `dsig_slab::claim_batch::prove_claim_batch` into one `T~(r) = v`, then
  `bridge::prove_bridge` → Fp61 linear form → `prove_open_linear_with_mask` (`wrap.rs:1-10`).
* **Slab → SLB1/SLBZ**: same `claim_batch` front, then `RingSwitchProof` `GF(2^320) → GF(2^162)`,
  Tier-0 `R_243` row fold, OuterLab weld (`labinius71.rs:19-44`); SLBZ adds `LnpLiteProof`.
* **Receipt circuit → IVC step**: `RECEIPT_SLOT_SLBC` is the step's `SimdWordAndCo` word system
  (`batch_sys`); the chain digest is computed on the step's `KeccakCo` (`receipt_step.rs:32-35`).
* **Parent step proof → child step circuit**: `SheetpanStepProof::to_parent_input()` →
  `ParentProofInput` → `synthesize_step_witness` (`step.rs:50`, `:362`); the parent's whole
  `BinTranscript` is re-checked by `TranscriptCheckSpec` inside `UnifiedStepCo`; the
  `step_vk_digest` (50-byte TurboSHAKE256, `stmt.rs:28`) pins `StepVk` including the
  `EvalVmProgram` constants (`vm.rs:16-17`).
* **IVC step + NFT block + object batch → block**: `verify_sheetpan_block` checks the step, that
  the block's receipts take the previous root to `current_state`, the `SheetpanNftBlockProof`
  from the seal's `prev_commit` to `post_commit`, and each object receipt's batch member whose
  `SLBC` digest equals the receipt's `vk_digest` and whose `obligation_tag` equals
  `step_proof_tag` (`block.rs:26-35, 391`).
* **Sheetpan → Lean**: `ScopedSheetpan: knowledge_sound` composes `straightline_ivc_knowledge_sound`
  with the fixed-log contract that `ScopedSheetpan: receipt_contract` builds from a
  `ReceiptLowering`, whose `link` field is the unproved in-circuit verifier (`ReceiptLowering`
  docstring).
* **Panzk layerless spine → sheetpan NFT blocks**: `SheetpanCursor::advance` turns sorted eternal
  nullifiers into receipts of `SheetpanNftBlockProof`s (`panzk-zkvm/src/spine_sheetpan.rs:4-10`).
* **Hem → WHIR kernels**: every `qsag-agg` verifier acceptance gate routes through
  `qsag-whir-verified` (`hem_quintic.rs:179-254`).

Constants that two places must agree on, with or without a check:

* `SPINE_OUTBOX_SLBC_VK_DIGEST` (`dreggference-wire/src/spine_outbox.rs:41`) ↔
  `encode_slbc_vk_payload(prefix_spine_d4.slbc)`: checked by a test
  (`dreggference-sdk/tests/svm_spine_vault.rs:809`) [R].
* `BaseFoldParams::descriptor` is absorbed into the transcript, so host and chain parameters must
  match byte for byte (`pcs.rs:160-184`) [R]; same constants in one crate.
* Off-chain `SEAL_LANE`/`BATCH_LANES` ↔ on-chain `SPINE_SEAL_LANE`/`SPINE_LANES`: mirrored by doc
  comment (`spine_vault.rs:19-20, 81-83`), check not found [I].
* Sorted-gap tree off chain (400-bit keys, TurboShake12, `Digest50`) ↔ on-chain fraud-proof tree
  (256-bit keys, keccak256): two different trees for the "same" spine; nothing proves one is the
  image of the other [I].
* Sheetpan `STEP_Q`/`STEP_POW_BITS` (Rust) ↔ `Q = 208`, `pow_bits = 20` (Lean
  `SheetpanIvcBridge`, `SheetpanStepSound`): Lean restates them as numbers; the working tree
  changes `STEP_Q` to 116 [R]. No mechanical link [I].
* `SecurityTier` byte: `dsig-lattice-pcs::ring71::SecurityTier` (0 = Everyday80, 1 = Standard128)
  vs `dsig-solana-wire::pcs::TIER_EVERYDAY80 = 1` [R `ring71.rs:1117-1121`, `pcs.rs:27`]: two
  unrelated tier encodings under one name [I].

---

## 3. Observations

1. **The on-chain verifier is a separate proof system that shares only the circuit format.**
   Field basis (Wiedemann tower, `GF(2^192)` challenges vs polynomial-basis `GF(2^64)` with
   `GF(2^320)`), hash (Keccak-256 24-round, 32-byte digests vs TurboSHAKE 12-round, 50-byte
   digests), opening (unique-decoding BaseFold, 190 queries, 24 PoW bits vs `BinPcs` at the
   Johnson radius with the affine fold), security (Everyday80: 81 QROM bits at `2^40` vs
   Classical128/QROM128 off chain), SLBC lowering (own decoder, narrower limits), Lean (none vs
   emitted circuits + PIOP soundness). No off-chain proof can be posted; every on-chain statement
   is re-proved from scratch in this system [R §1.18-1.21; I].
2. **No recursion or wrap reaches the chain.** The sheetpan chain is bridged optimistically with
   fraud proofs that re-implement the nullifier tree in a different hash and key width
   (`spine_vault.rs:45-50`); the 670 KB step proof and the Ring71 tip are verified only off chain.
   The "compression" constructions (OuterLab71, SLB1, SLBZ, SLBA, PikkuFold) all live in Fp61/`q49`
   rings with no Solana verifier; PikkuFold was designed for a Solana PDA and has no caller [R;
   I].
3. **The recursion's own verifier is the weakest link.** `ScopedSheetpan: receipt_contract` assumes
   `ReceiptLowering.link`, what the recursive verifier part of the step circuit enforces, which is
   not Lean-emitted, and `ReceiptLowering.plan` (`SlabPlan` is a hand model of the Rust loader). The in-circuit verifier is ~10k lines of hand-laid Rust (`circuit.rs`,
   `circuit_vm.rs`, `gadgets.rs`, `circuit_layout.rs`) and is being edited now for the affine
   fold. `recursion.md:47-50` already recommends not building recursion on it [R].
4. **Security level stated as 128 where the code uses the 80-class tier.** `dsig-lattice-pcs`
   `lib.rs:4-5`, `params.rs:5-6`, `outer_lab.rs:3-4`, `dsig-compress/src/wrap.rs:9-10` and
   `notes/compress.md:16-17` say `delta_0 <= 1.0045` is `>= 128`-bit Module-SIS; `ring71.rs:1106-1111`
   and `OuterLabSound.lean` say 1.0045 is Everyday80 (86.1-bit quantum, 97.8-bit classical Core-SVP).
   `SlabOuterLabParams` always uses that tier (`wrap.rs:67` → `setup_norm1_with_mask`), so the
   sheetpan OuterLab71 tip and `sem_vm`'s OuterLab71 backend are Everyday80 lattice proofs on top of a
   Classical128 binary front. The OuterLab fold is also `2^-123` under 64-trial grinding, not the
   `2^-129.33` the module header states (`LaBinius71Reduction.outerLab_grind64_not_below_2_124`)
   [R].
   *Since 2026-12-23:* no constructor picks a tier. `SlabOuterLabParams`, `WrapParams` and the
   `sem_vm` backend take one, or take the proof's `BinTarget` (`dsig_compress::tier_for_target`:
   `Standard128` for every 128-bit target), and the headers named here give both tiers' figures
   with the fold's error after its nonces; `dsig-v2/notes/compress.md` has the table and sizes.
5. **Lean pins sheetpan parameters that the working tree is changing.** `SheetpanIvcBridge` and
   `SheetpanStepSound` proved `Q = 208` is minimal and `Q = 207` fails `2^-128` under the unique
   decoding accounting (since restated at `Q = 116` with the affine fold:
   `SheetpanIvcBridge: sheetpan_queries_116_minimal`); the working tree sets `STEP_Q = 116` with the affine fold; the untracked
   `BinPcsAffine.lean` covers `dsig-binfield`'s accounting, not these sheetpan theorems [R]. Once
   the edit lands, the sheetpan Lean describes a verifier that no longer exists unless it is
   restated [I].
6. **Many wraps, one with users.** OuterLab71 `SPA1` (users: sheetpan tip, `sem_vm` backend), SLB1
   (tests only), SLBZ/`SLZ2` (users: panzk zklean/zkhol/layerless spine/settlement wire,
   qsag-cred cap_fold), SLBA (tests only), `fold_ring71` (cfg(test)), PikkuFold (no caller). Five
   magics (`SPA1`, `SLB1`, `SLBZ`, `SLZ2`, `SLBA`) plus `SSA1` around one idea (replace the
   table's opening with a lattice one). SLBZ supersedes SLB1; OuterLab71's bridge leaks the Hamming
   weight and is not hiding [R §1.9-1.12; I].
7. **Three lattice folding designs, none proved knowledge-sound end to end.** `fold_ring71`
   (Lean: extraction of the short openings explicitly not proved, determinant barrier at
   `K = 12`), PikkuFold (forking and JL lemmas not proved), SLBA (transparent, unsalted). No
   proof-carrying accumulation is in use anywhere [R §1.5, 1.6, 1.12].
8. **"recursive" in qsag names batching.** `qsag-agg::recursive` and `zk_hem::recursive_ivc`
   (`QSAGIVC2`) verify the WHIR opening natively, not in a circuit (`recursive.rs:12`,
   `recursive_ivc.rs:8`); the only recursion in the area is sheetpan [R].
9. **`qsag-solana-sbf` is not a proof verifier.** It checks Jorts/WOTS+C signatures with
   `sol_keccak256`; it does not depend on `qsag-agg`. Hem aggregates have no on-chain path; the
   `mock_solana_alpenglow` example is off chain [R].
10. **VK size cap vs the outbox circuit: check.** `MAX_VK_BYTES = 1,048,576` and `OP_INIT_VK`
    rejects larger (`wire.rs:81`, `program.rs:193`), while `spine_outbox.rs:37-38` describes the
    pinned outbox VK as "a `1,487,244 B` payload" (the `.slbc` alone is 743,642 B). Either the
    comment is stale or that rail cannot freeze its VK; a test freezes it
    (`svm_spine_vault.rs:747`), which I did not run [R; I].
11. **Two sorted-gap trees and one stale pointer.** The off-chain tree (400-bit, TurboShake12,
    Lean-emitted circuits, proved in `PanZk.Zkvm.SortedGapNft*`) and the on-chain fraud-proof tree
    (256-bit, keccak256, Rust only) share a discipline but nothing checks the correspondence;
    `SortedGapNftSlabEmit` names `panzk-zkvm/src/sorted_gap_nft.rs`, the module is in
    `dsig-sheetpan` (re-exported) [R].
12. **Stale docs** [R]: `circuit_layout.rs:1` (`bit_vars = 26`, constant 28);
    `compress.md:68-72` (files `lab_ring64.rs`, `challenge.rs` that do not exist);
    `TailExtraction.lean` (`tail.rs`) and `Phi71Field.lean` (`lab.rs`) describe removed files;
    `ternary_bonsai.rs:6-8` speaks of `Ring64` elements; `lib.rs:11` / `step.rs:2,159` call the
    sheetpan tip `SPA1` though its wire magic is `SSA1`.
13. **Fiat-Shamir hashes multiply** [R]: `BinTranscript` (TurboSHAKE256 duplex) for slab, wraps
    and sheetpan; `dsig_field::transcript::Transcript` for Ring71 challenges; Keccak-256 on
    Solana; SHA-256 in PikkuFold; cSHAKE256 and Poseidon2 in qsag. Each wrap that bridges two
    systems runs "one Fiat-Shamir sponge end-to-end" (`compress.md:32`) only within itself [I].
