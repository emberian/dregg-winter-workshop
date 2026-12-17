# Survey: slab and coprocessors

Commit read: `b2ef0bf4` (branch `main`), 2026-12-11. Working tree at survey time: `dsig-v2/lean/Dsig/Spine/Batch.lean`
and `dsig-v2/lean/Dsig/Spine/BinPcsBridge.lean` were modified and uncommitted (another lane, the opening's affine fold;
`Batch.lean` grew from 1,767 to about 1,950 lines while I read it). Nothing else in my area was dirty.

Paths below are relative to `/Users/ember/dev/dregg-winter-workshop/` unless they start with `crates/` or `lean/`,
which are under `dsig-v2/`.

**Read whole.** The module headers (`//!` blocks) of every file in `crates/dsig-slab/src`, `crates/dsig-keccak-gkr/src`,
`crates/dsig-twist/src` and `crates/dsig-agg/src` (except `sphincs/{fors,wots,hash,scheme}.rs`). The four `Cargo.toml`s.
`crates/dsig-slab/src/lib.rs`. The module docs of `lean/Dsig/Spine/{Batch,ClaimBatch,Tiling,Wiring,WiringBlocks,Circuit}.lean`,
`lean/Dsig/Piop/PointerLink{Sound,Parts,Batch,BinExt,Mirror,Rust,Zk}.lean`, `lean/Dsig/Piop/KeccakRmfe.lean`,
`lean/Dsig/Piop/{TwistEndToEnd,TwistEndToEndBinExt,TwistEndToEndChar2,TwistWideEndToEnd,TwistWideVerifier,SlabExtractorBridge}.lean`,
`panzk/lean/PanZk/Zkvm/{PortChecks,ActivationChannel,BinExtRecursion}.lean` (first 50 lines),
`lean/Dsig/Crypto/ZkSpine.lean` (first 55 lines), `lean/Dsig/Compiler/SlabPiopSound.lean` (doc),
`lean/Dsig/Emit/WotsMerkleWiringStmt.lean` (doc), `lean/Dsig/ConcreteSecurity/HashSig.lean` (doc), `dsig-v2/notes/ports.md`
sections 1-5.

**Read by signature (and selected bodies).** Every `pub` item of every `dsig-slab` source file (grep of `pub fn/struct/enum/trait/const`
and every `impl CoProver/CoVerifier/ZkCoProver/ZkCoVerifier`); bodies of `slab.rs` (commit, open, finish, bind, consolidate),
`zk.rs` (traits, `commit_with_mode` head), `slab_circuit.rs` (`SlabCircuitPlan`, `prove_slab_circuit`, `verify_slab_circuit`),
`pointer_link.rs` (coin order around `bind`, lines 783-875), `self_shout.rs` (struct and one-hot polynomial),
`dsig-keccak-gkr/src/prover.rs` (`prove`, `prove_committed`, `prove_committed_with`), `dsig-agg/src/leanxmss.rs` (aggregate
prove/verify), `dsig-agg/src/symphony_tick.rs` (wired-call prove/verify). Theorem statements of `spine_sound`,
`claim_batch_sound`, `mle_tiledView`, `tiled_claim_iff`. All other Lean theorems by name only.

**Callers** were found with `rg -w <TypeName>` over every `.rs` in the repository (excluding `target/`).

**Not reached.** The bodies of `word_ops.rs` (6,241 lines), `binext_mul.rs`, `intmul.rs`, `channel.rs`, `shout.rs`,
`self_shout.rs`, `wiring.rs` beyond its header, `dsig-twist/src/{protocol,zk,umem}.rs`, `dsig-keccak-gkr/src/{layer,zk}.rs`,
`dsig-agg/src/{wiring.rs,wiring/relation.rs,quasi.rs,guardrail_envelope.rs,threshold.rs}` bodies; the 63 files of
`lean/Dsig/Piop` beyond the ones named (in particular the 27 `Twist*.lean` beyond their docs); `lean/Dsig/Spine/{BinPcsBridge,
SheetpanIvcBridge,SheetpanReceiptSlabEmit,SheetpanObligationDemo}.lean` (the first is the opening model, excluded; the sheetpan ones
belong to the sheetpan lane); `notes/{twist,keccak-gkr,claim-batch,tiling,pointer-link,state-across-proofs}.md`. Whether each
coprocessor absorbs its own public configuration into the transcript was not checked (see Observations).

Tags: **[R]** read in the cited file, **[I]** inferred.

---

## 0. Vocabulary

- **Slab / table** `m`: one committed bit table `m : {0,1}^n -> F_2`, packed 64 bits per `u64` word, bit `b` of word `w` at index
  `64 w + b` (`crates/dsig-slab/src/lib.rs:1-8` [R]). Committed with `BinPcs` (`dsig_binfield::pcs`) in the transparent spine and with
  `ZK-Ligero(GF2^64)` or coset ZK-BaseFold in the hiding spine.
- **Spine**: the old name of the slab. Transcript labels (`b"dsig-spine/..."`, `slab.rs`, `zk.rs:52-57`), Lean docs
  (`Dsig.Spine.*`, `ZkSpine.lean:7`, `Spine/Wiring.lean:6`, `Spine/Circuit.lean:10`) and comments still say `dsig-spine`;
  the crate is `dsig-slab`, there is no `crates/dsig-spine` [R `ls dsig-v2/crates`].
- **Segment**: an aligned sub-cube of the table (`layout.rs:3-7` [R]).
- **Coprocessor**: a proof system for one relation on some segments, run on the shared transcript after the root is absorbed,
  returning multilinear claims `m~(z) = v` over `BinExt = GF(2^320) = GF(2^64)[Y]/(Y^5+Y^2+1)` (`lib.rs:5-8` [R]). Two trait pairs:
  `CoProver/CoVerifier` (`slab.rs:97-112` [R]) and `ZkCoProver/ZkCoVerifier` (`zk.rs:134-158` [R]).
- **Port**: a group of words in a lane (row) of a host segment that must equal a record elsewhere (`notes/ports.md:3-4` [R]).
- **Proof-system family of everything in this file unless stated**: binary slab over `GF(2^64)` words with `GF(2^320)` challenges
  ("binary slab"). Exceptions: `piop.rs`/`ext5.rs` (bridge from `Fp61`/`Ext5`), `guardrail_envelope.rs` (`dsig-piop` over `dsig-whir`,
  `Fp61`), the signature schemes (no proof system).

---

## 1. Constructions

### 1.1 Layout and tiling

- **What**: the segment layout of the logical table, and the *tiled* committed table that stores only each segment's live entries
  plus one padding instance per `Pad::Repeat` axis; maps a claim on the logical table to a linear claim on the committed table.
- **Where**: `crates/dsig-slab/src/layout.rs` (745 lines): `Layout::{new, tiled, lift, lift_sub, terms, committed_table, descriptor,
  is_tiled, committed_vars}`, `Segment`, `SegId`, `Axis::{whole, zero, repeat}`, `Pad::{Zero, Repeat}`, `prefix_weight`,
  `MIN_TABLE_VARS = 13` (`layout.rs:41-562` [R]). `impl ClaimView for Layout` (`layout.rs:562` [R]).
- **Layer**: commitment+opening (table shape) / claim reduction (the view).
- **Proof system**: binary slab.
- **Interface**: consumes named segments with axes; produces `Layout` (bit positions, segment lift `seg~(z) = P~(z, sel)`), and for a
  tiled layout the term list `sum_T c_T(z) W~(pi_T(z))` (`layout.rs:15-32` [R]). Both sides derive the pieces; nothing about them is
  sent (`layout.rs:19-20` [R]). Must be composed with the claim batch (1.2), which is the only consumer of tiled claims.
- **Security**: exact identity, no error.
- **Lean**: `Dsig.Spine.Tiling` (`lean/Dsig/Spine/Tiling.lean`): `mle_pieceAt`, `mle_tiledView`, `tiled_claim_iff`, `mle_eqInd`, `mle_lt`,
  teeth `tooth_misplaced_piece`, `tooth_copy_weight`, instance `instance_identity` [R]. Hypotheses: `Piece.WF`, point length
  equals `Piece.vars` [R `Tiling.lean:343-372`]. Model of the formulas; not an extraction of `Layout::terms` [I]. `Dsig.Spine.Batch.mle_lift`
  for the untiled lift [R `Batch.lean:82`].
- **Used by**: every slab user; tiled layouts by `panzk-zkvm` `sem_vm` (`Axis::repeat` in `sem_vm.rs:2162-2174` [R]) and
  `dsig-compress` tests `slab_outerlab_tiled.rs` [R rg].
- **Overlaps**: none inside the area. The hiding spine does not use tiling: `ZkSlabProver::commit_with_mode` requires
  `data.len() == layout.words()` (the logical table) and `zk.rs` never calls `committed_table` or `is_tiled` [R `zk.rs:1091-1103`, rg].
- **State**: tiling landed 2026-12-11 (`1c31a285`) [R git log].

### 1.2 Claim batch

- **What**: reduces K linear claims `sum_k c_k <m, w_k> = v` (product-form weights) on one packed bit table to one plain claim
  `m~(r) = e` by a `gamma`-combination and a degree-2 sum-check.
- **Where**: `crates/dsig-slab/src/claim_batch.rs` (471 lines + `claim_batch/tests.rs` 360): `Term::{eq, weight_at, eval}`, trait
  `ClaimView`, `Identity`, `ClaimBatchProof`, `prove_claim_batch[_in]`, `verify_claim_batch[_in]` (`claim_batch.rs:53-442` [R]).
- **Layer**: claim reduction.
- **Proof system**: binary slab.
- **Interface**: consumes claims `(Vec<BinExt>, BinExt)` plus a `ClaimView` (a `Layout` or `Identity(n)`) and the packed words; produces
  `ClaimBatchProof` (`2 * rounds + 1` `BinExt` values on the wire, `slab.rs:160` [R]) and one claim at a fresh point. Every claim is absorbed before
  `gamma` (`claim_batch.rs:41-42` [R]). Must be followed by a `BinPcs` opening of that one claim.
- **Security**: `(K - 1 + 2n) / 2^320` (`claim_batch.rs:36-40` [R]).
- **Lean**: `Dsig.Spine.ClaimBatch.claim_batch_sound` (`ClaimBatch.lean:308`) [R]: hypotheses `S.Nodup`, weight lengths `= n`, a false
  claim, and the honest partial sums `Tsum`/round polynomials `G` with `hinit`, `hG`, `hdeg`, `hsum`, `hfinal` as hypotheses (the
  sum-check model's standard form). Also `batchSum_eq_rlc`, `mle_batchWeight`, falsifiers `falsifier_moved_value`,
  `falsifier_values_after_eta` [R]. Model of the formulas, cited from Rust by name (`claim_batch.rs:36`) [R].
- **Used by**: `SlabProver::open`/`SlabVerifier::finish` whenever there are two claims or more or the layout is tiled
  (`slab.rs:169-193` [R]); `dsig-compress` `wrap.rs`, `labinius71.rs`, `lib.rs` (the OuterLab71 wrap) [R rg]. Production.
- **Overlaps**: (a) the hiding spine has its own masked batch (`zk.rs` `BatchOracle`, `BatchSumcheckProof`, `zk.rs:429-645` [R]);
  (b) `dsig-keccak-gkr::prove_committed_with` and the `dsig-agg` tick hand several claims straight to `pcs::open`, which batches them
  itself (`dsig-keccak-gkr/src/prover.rs:162-176` [R]); (c) `pointer_link::fold_shared` / `PointerLinkCo::prove_batch` is a local
  claim batch for claims sharing a block of variables (`pointer_link.rs:60-63` [R]), reused by the adjacent and aligned links.
- **State**: added 2026-12-10 (`c399761d`), extended to tiling 2026-12-11 [R git log].

### 1.3 Transparent slab spine (`SlabProver` / `SlabVerifier`)

- **What**: commit the table once, run any number of coprocessors on the shared transcript, open every claim with one `BinPcs` opening.
- **Where**: `crates/dsig-slab/src/slab.rs` (448 lines): `Bits`, `CoProver`, `CoVerifier`, `Claim = (Vec<BinExt>, BinExt)`,
  `SlabOpening {commitment, batch: Option<ClaimBatchProof>, pcs}` wire tag `SPO2`, `SlabProver::{commit, commit_with_params, run, open,
  open_with_canopy, open_with_external_pow, push_claims, take_claims}`, `SlabVerifier::{new, new_with_params, run, finish,
  finish_with_external_pow}` (`slab.rs:17-448` [R]).
- **Layer**: commitment+opening (the composition point of all coprocessors).
- **Proof system**: binary slab, `BinPcs` (TurboSHAKE Merkle, Ligero-style lanes, ring switch, BaseFold).
- **Interface**: `commit(layout, words, BinTarget, statement, t)` binds the layout descriptor, the target tag, the PCS params, the statement
  and the root (`slab.rs:197-203` [R]); `run` absorbs a run counter then the coprocessor (`slab.rs:416-424` [R]); `finish` is the only
  point where accepted coprocessor claims become established ("Until this returns `Ok`, nothing a coprocessor accepted is
  established", `slab.rs:425-427` [R]).
- **Security**: `BinTarget::{Qrom128, Classical128, ...comparison-only}` (`dsig-binfield/src/pcs.rs:72-90` [R]); opening error accounted in
  `dsig-binfield` (opening lane). Coprocessor errors are per-coprocessor and stated in each module header; no file sums them [I].
- **Lean**: `Dsig.Spine.Batch.spine_sound` (`Batch.lean:140`) [R]: for an abstract table `m : List Bool -> R` and abstract
  `Coprocessor := {claims, relation : Prop}`, with hypothesis `contract : forall c, (all claims hold) -> c.relation`, a failed relation
  survives at most `K - 1` batching challenges. `spine_binPcs_sound` (`Batch.lean:1793`) composes with the `BinPcs` model (opening lane).
  `lib.rs:39-41` [R] says this explicitly: it "does not model `BinPcs`, the transcript or any coprocessor's own error".
- **Used by**: `panzk-zkvm` (`sem_vm.rs`, `lib.rs`, `bundle.rs`, `simd_jit.rs`), `panzk-xorand`, `panzk-voleith` examples,
  `dsig-sheetpan` (11 files), `dsig-compress` tests, `hfhss` spike [R rg `SlabProver`]. Production.
- **Overlaps**: `dsig-keccak-gkr::prove_committed_with` is a one-coprocessor spine of its own (commit `Input||Output`, GKR, extra
  claims from a closure, one `pcs::open`) (`prover.rs:132-176` [R]), used by all of `dsig-agg`. `dsig-twist::layout` is another
  self-contained instantiation on `BinPcs` (`dsig-twist/src/layout.rs:1-6` [R]).
- **State**: tiling and claim batch changed it 2026-12-10/11. Labels still `dsig-spine/*`.

### 1.4 Hiding slab spine (`ZkSlabProver` / `ZkSlabVerifier`)

- **What**: zero-knowledge version of 1.3: data half plus a sparse random blinding prefix (32 words) and all masks in one commitment;
  coprocessors run masked sum-checks and return claims whose values are hidden by blinding coordinates; one masked batch sum-check
  and one blinded opening.
- **Where**: `crates/dsig-slab/src/zk.rs` (1,854 lines): `ZkPcsMode::{Ligero, CosetBaseFold}`, `SPARSE_BLIND_WORDS = 32`,
  `Blinding::{Segment{coord, span}, Table}`, `ZkClaim`, `ZkBits`, `ZkProved`, `ZkCoProver`, `ZkCoVerifier`, `check_regions`,
  `check_claims`, `sparse_table_blinding_holds`, `gf2_rank_wide`, `ZkOpening`, `ZkCosetBaseFoldOpening`, `ZkSlabOpening`,
  `ZkSlabProver::{commit, commit_with_profile, commit_coset_basefold, commit_with_mode, run, open_slab, open, open_coset_basefold}`,
  `ZkSlabVerifier::{new, new_with_profile, new_coset_basefold, new_with_mode, run, finish, finish_coset_basefold, finish_slab}`, sealed
  `HidingProof` (`zk.rs:61-1661` [R]). Aliases `HidingSlabProver/Verifier` (`lib.rs:107-111` [R]).
- **Layer**: commitment+opening.
- **Proof system**: binary slab with `ZK-Ligero(GF2^64)` + Frigo-shelat trace packing (`ZKO2`) or coset ZK-BaseFold (`ZKB1`)
  (`zk.rs:6-29, 61-68` [R]).
- **Interface**: `commit_with_mode(layout, data, shapes, statement, profile, mode, rng, t)`; `shapes` are every coprocessor's
  `mask_degrees`, fixed before commit (`zk.rs:1091-1110` [R]). Claims carry a `Blinding` and must pass `check_regions`/`check_claims`
  (joint `GF(2)`-span of their `eq` vectors over 320 bits).
- **Security**: `BinZkProfile::Everyday80` is the default (80 bits QROM at t = 2^40: 191 Ligero queries, rate 1/8, 20-bit PoW),
  `Standard128` opt-in (128 bits QROM at t = 2^64: 307 queries); counts from `accounting::least_hiding_queries`, rows proved in
  `Dsig.ConcreteSecurity.BinZkShipped` (lane HIDING, 2026-12-12; until then 192 and 297, the latter 120 bits under the shared rule).
  Callers pass the profile explicitly (e.g. `prove_slab_circuit(.., profile, mode, ..)`, `slab_circuit.rs:999-1007` [R]).
- **Lean**: `Dsig.Crypto.ZkSpine` (`lean/Dsig/Crypto/ZkSpine.lean`, 1,237 lines): `spine_simulator`, `ring_switch_identity`,
  `zk_bitpcs_simulator_packed` (HVZK by a coin bijection; hypothesis `JointSpans`) [R doc lines 1-55]. Soundness of the opening:
  `Dsig.Spine.Batch.zkBitPcs_opening_sound` (`Batch.lean:1839`) [R name]. No Lean theorem for the masked batch sum-check of `zk.rs` itself
  that I found [I].
- **Used by**: `prove_slab_circuit` (1.17) and through it `onion`, `qsag`, `dsig-certs`, `dsig-sheetpan` `receipt_step`, panzk
  `bushel_host`, `zklean`, `zkhol_circuit`, `layerless_spine`; directly `panzk-zkvm` `sem_vm`/`zk.rs`/`bundle.rs`, `panzk-zktls`,
  `panzk-passkey`, `panzk-xorand`, `dsig-compress` `labinius71.rs` [R rg]. Production.
- **Overlaps**: `dsig-keccak-gkr::zk::prove_zk_committed_with` + `ZkBitPcs` + `MaskBank` is a separate hiding spine used by `dsig-agg`
  (1.22, 1.24). `gpu.rs` offloads its commitment and dense sum-checks (Vulkan, bit-exact, `gpu.rs:1-29` [R]).
- **State**: no tiling (see 1.1). Labels `dsig-spine/zk/*`.

### 1.5 Wiring (`Wiring`, `WordWiring`, `WiringZk`)

- **What**: public copy (`m(p) = m(q)`) and constant (`m(p) = c`) constraints between table positions, by one random-weighted zero test
  rearranged as `sum_x W(x) m(x) = target`, proved per touched block of the layout's cover.
- **Where**: `crates/dsig-slab/src/wiring.rs` (3,194 lines): `Wiring::{equal, fix, equal_run, fix_word, equal_word_slice, equal_strided,
  fix_zero_strided, fix_word_slice, holds, touched_blocks}`, `StridedCopy`, `StridedZero`, `FixedWordSlice`, `WiringPart`, `WiringProof`,
  `cover`; `WordWiring` (word-granular, 64x fewer constraints, `wiring.rs:1867-1876`), `WordWiringProof`; `WiringZk<'a>(&Wiring)`,
  `WiringZkProof` (`wiring.rs:2236-2244`); `codec::{Writer, Reader}` shared by most coprocessors [R].
- **Layer**: relation/coprocessor (connection: public linear relation).
- **Proof system**: binary slab.
- **Interface**: transparent: per touched block one partial sum `s_B` and one degree-2 sum-check over the block's variables, ending in
  `m~(rho_B || sel_B)` (`wiring.rs:18-30` [R]). `WiringZk`: one masked sum-check over the whole table incl. blinding half, one
  `Blinding::Table` claim (`wiring.rs:35-36, 2236-2240` [R]).
- **Security**: `ceil(log2 M)/|E|` for the weighting plus `2 v_B/|E|` per block sum-check (`wiring.rs:8-12, 28-30` [R]).
- **Lean**: `Dsig.Spine.Wiring`: `wiring_zero_test`, `wiring_rearrangement`, `wiring_sumcheck_sound`; `Dsig.Spine.WiringBlocks`:
  `wiring_block_claim_sound`, `wiring_blocks_sound`, `wiring_sumcheck_sound_one_block`, `falsifier_shifted_delta` [R names and docs].
  Model; docs cite `crates/dsig-spine/src/wiring.rs` (old path) [R `Wiring.lean:6,14`]. Nothing for `WordWiring` or `WiringZk`
  specifically [I from rg].
- **Used by**: `WiringZk`: `slab_circuit` (production), `panzk-zkvm` `sem_vm`, `zk.rs`, `bundle.rs`, `layerless_spine`, `panzk-zktls`,
  `panzk-xorand` (`chacha20.rs`, `blake3.rs`), `dsig-compress` `labinius71`, `slab_circuit_slbz` [R rg]. `Wiring`: `circuit.rs`
  copies, many sheetpan/panzk callers. `WordWiring`: only `dsig-sheetpan/src/structured.rs` [R rg].
- **Overlaps**: aligned link (1.9) is the same kind of fact ("a public linear relation between two committed tables", `aligned_link.rs:10`)
  with a verifier independent of the lane count; `dsig-agg` sponge wiring (1.23) is a parallel implementation of public `GF(2)` linear
  equations on a Keccak boundary table, with its own sum-check and own Lean (`wiringStmt_sound`); `KeccakSponge1BlockCo`'s pad check
  (1.21) does by one rank-1 check what `Wiring` would do with one constant per padded bit (`keccak.rs:12-15` [R]).
- **State**: block split 2026-12-10 (`3df387a0` touched its codec) [R git log].

### 1.6 Pointer link (`PointerLinkCo`)

- **What**: lookups from enabled ports of host lanes into a committed *target* (parts of records, optionally indexed) through a
  committed one-hot pointer per port per lane; Hotwire (ePrint 2026/3226 sections 4, 5.2) restricted to lookups, no state link
  (`pointer_link.rs:1-68` [R]).
- **Where**: `crates/dsig-slab/src/pointer_link.rs` (1,181 lines + `pointer_link/tests.rs` 711): `LinkTarget::{words, records, columns,
  placement, entry_vars}`, `TargetPart`, `LinkPort::indexed`, `LinkHost::{port_vars, ptr_seg_vars}`, `PointerLinkCo::{chunk_widths,
  encode_pointer, new, widths, fill_pointers}`, `PointerLinkProof`, `HostLinkProof`, local `ClaimBatchProof`, `fold_shared`,
  `prove_batch` [R]. `examples/link_cost.rs` measures it.
- **Layer**: relation/coprocessor (connection: lookup).
- **Proof system**: binary slab.
- **Interface**: commits a pointer segment beside each host (`(lane << (6+port_vars)) | (port << 6) | b`, `d` one-hot chunks per
  pointer word, `pointer_link.rs:24-30`). Coins `tau_b, gamma_c, gamma_a, tau_k, mu, alpha`; prover sends `rv`; index sum-check (degree 2
  over entry vars), row sum-check per host (degree `max(d+2, 3)`), `lambda, lambda2` drawn **after** the host shares
  (`pointer_link.rs:46-49, 810-818` [R]); per-segment claim batch. Produces one claim per part and two per host (`notes/ports.md:11` [R]).
- **Security**: sum of Schwartz-Zippel terms over `2^320`; the module points to Hotwire Thm 5.5 / Lemma 4.2 (`pointer_link.rs:65-68` [R]).
- **Lean**: `Dsig.Piop.PointerLinkSound` (`lookup_link_rejects`, `index_sum_sub_rv`, `lambda_separation`, `port_defect_rejects`,
  `rust_order_attack`, `rust_order_attack_sum_zero`, `attack_instance`), `PointerLinkBatch` (`pointer_product`,
  `batched_onehot_rejects`, bound weaker than the paper by `Q - 1`), `PointerLinkMirror` (`mirror_identity_onehot`, `mirror_witness`,
  `mirror_rejects`), `PointerLinkParts` (`rust_placement_sound`, `mle_placed`, `mle_entryTable`, `entryTable_at`, falsifiers
  `misaligned_selector_wrong`, `overlap_xor_forges`, `gap_zero_port_passes`), `PointerLinkRust` (Rust-form transcriptions
  `compressRs_eq`, `mirrorPiRs_eq`, `idxEvalRs_eq`, `entryEvalRs_eq`, `rowSummandRs_eq`, `rowTargetRs_eq`, `row_identity`),
  `PointerLinkBinExt` (bounds at `BinExt320`) [R names/docs]. The Rust-form files are hand transcriptions of named Rust functions proved
  equal to the model in characteristic 2 [R `PointerLinkRust.lean:1-26`]. The masked/transparent sum-checks themselves are cited, not
  re-proved here. `gap_zero_port_passes` makes a target with gaps require a coordinate no enabled port can zero (`PointerLinkParts.lean:37-39`).
- **Used by**: `panzk-zkvm` `sem_vm` transparent and OuterLab71 modes (calls, arena, hash ports) (`sem_vm.rs:44-57` [R]);
  `notes/ports/ports_bench.rs`, `examples/link_cost.rs` [R rg]. Production in `sem_vm`.
- **Overlaps**: self-Shout (1.12) proves the same relation for a one-column arena with a different one-hot encoding (base-4 digits with
  an `(e_1, e_2)` guard vs mirror identity); the pointer-link header itself names "the write-once arena is one part with `s = 6` and one
  column" (`pointer_link.rs:11-12` [R]). Channel (1.10) was the earlier bus for calls; `43384d72` (2026-12-09) moved `sem_vm` calls to
  pointer links [R git log].
- **State**: many changes 2026-12-09..11 (`43384d72`, `9a584253`, `55db89f4`, `94c4da67`, `e3626794`) [R git log]. **Stale Lean doc**:
  `PointerLinkSound.lean:25-39` says "`PointerLinkCo::bind` draws `λ` and `λ2` with the other coefficients, **before** the prover sends
  `rv`" and presents `rust_order_attack` as an attack on the Rust; the Rust now draws them after the shares (`pointer_link.rs:810-818`,
  `draw_row_coins`) and its own doc cites `lambda_separation` as the soundness of that order [R both]. The theorems are still valid; the
  prose describes a fixed defect as current.

### 1.7 Hiding pointer link (`PointerLinkZkCo`)

- **What**: the relation of 1.6 as one masked sum-check over `(j, u, b)` whose public claim is `H = lambda sum alpha pi(s)`, plus one masked
  linear sum-check over the whole table; all coins drawn before the first prover message (`pointer_link_zk.rs:1-49` [R]).
- **Where**: `crates/dsig-slab/src/pointer_link_zk.rs` (945 lines + tests 417): `PointerLinkZkCo::{blind_seg_vars, new, widths,
  fill_pointers, fill_blind}`, `PointerLinkZkProof`, `LinkOracle`, `LinearWeights` (streamed through `bit_stream::WordStreamOracle`) [R].
- **Layer**: relation/coprocessor (connection: lookup, hiding).
- **Proof system**: hiding binary slab (1.4).
- **Interface**: needs its own uniform `blind_seg` segment (512 bits per revealed final, `pointer_link_zk.rs:69-70`); returns one
  `Blinding::Table` claim. Checks at run time that `eq(sigma, .)` spans `GF(2^320)` and `rho_b c != 0` (`pointer_link_zk.rs:39-41` [R]).
- **Security**: degrees `2`, `max(d+2,3)`, `d+3`; Lean error `(2 w_i + m_k + Q + 1)/|S|` for one-hotness and `(6 + C + m_k + P)/|S|` for
  lookups [R `PointerLinkZk.lean:25-30`]. HVZK "in the interactive model with fixed coins; nothing here is mechanised"
  (`pointer_link_zk.rs:61-62` [R]). Prover time is not constant: building `access` skips disabled ports (`pointer_link_zk.rs:74-76` [R]).
- **Lean**: `Dsig.Piop.PointerLinkZk`: `hostBracketRs_eq`, `linkClaimRs_eq`, `fused_sum_identity`, `zk_mirror_rejects`,
  `zk_lookup_rejects`, `fused_lookup_part`, falsifiers [R]. Explicitly out of scope: the masked sum-check itself, and hiding (left to
  `Dsig.Crypto.ZkSpine` hypotheses) [R `PointerLinkZk.lean:34-38`].
- **Used by**: `panzk-zkvm` `sem_vm` hiding mode (calls, arena, hash ports) (`sem_vm.rs:57, 2462-2506, 4012` [R]); `sem_vm_v2.rs` tests.
- **Overlaps**: `SelfShoutZkCo` (hiding arena lookup) and `ChannelZkCo` (hiding bus).
- **State**: `94c4da67` 2026-12-11 (reads only column words for `T_kc~(r)`).

### 1.8 Adjacent link (`AdjacentLinkCo`)

- **What**: an enabled port of lane `u` equals the record of lane `u + 1` of the same segment (a self-call answered by the next row);
  nothing committed beside the table (`adjacent_link.rs:1-12` [R]).
- **Where**: `crates/dsig-slab/src/adjacent_link.rs` (524 lines): `AdjacentHost`, `AdjacentLinkCo::new`, `AdjacentLinkProof`,
  `successor_eval`, `successor_table` [R]. Reuses `pointer_link::{LinkPort, fold_shared, PointerLinkCo::prove_batch}` (`adjacent_link.rs:45` [R]).
- **Layer**: relation/coprocessor (connection: adjacency/shift).
- **Proof system**: binary slab, transparent only (no `ZkCoProver` impl anywhere [R rg `impl.*ZkCoProver for`]).
- **Interface**: shift check (degree 3 over lanes) ending at `rho`; lane batch (degree 2) through the successor relation `S(rho, v)`
  evaluated by the verifier in `O(lane_vars)`; word batch; one claim per host (`adjacent_link.rs:14-31` [R]). Last lane's enabled port
  is false by construction.
- **Security**: `(6 + C) + (lane_vars + P) + 3 lane_vars + 2 lane_vars + 2 stride_vars` over `2^320` (`adjacent_link.rs:33-37` [R]).
- **Lean**: `PanZk.Zkvm.PortChecks` (panzk, not dsig-v2): `shift_link_rejects` (corollary of `lookup_link_rejects` with
  `sigma(u) = u + 1`), `shift_link_complete`, `shiftDefect_cube`, `shift_check_sound` (with `Tsum`/`G` hypotheses like
  `claim_batch_sound`), `succEval_bits`, `succ_sum`, `mle_succTab` [R `PortChecks.lean:5-54`]. Model with Rust-named functions
  (`shiftSummand`, `succEval` = `successor_eval`).
- **Used by**: `panzk-zkvm` `sem_vm` transparent mode (`sem_vm.rs:2282-2296, 3776` [R]); `notes/ports/ports_bench.rs`; tests in
  `panzk-zkvm/tests/sem_vm_ports.rs` [R rg]. New.
- **Overlaps**: a special case of the pointer link with a fixed pointer (stated in both Rust and Lean).
- **State**: new 2026-12-11 (`d8aa6112`).

### 1.9 Aligned link (`AlignedLinkCo`)

- **What**: for every lane `u`, a port's words equal entry `u` of a companion `TargetPart` of exactly `2^lane_vars` entries; no enable,
  no sum-check over rows (`aligned_link.rs:1-21` [R]).
- **Where**: `crates/dsig-slab/src/aligned_link.rs` (333 lines): `AlignedHost`, `AlignedPort`, `AlignedLinkCo::new`, `AlignedLinkProof` [R].
- **Layer**: relation/coprocessor (connection: alignment).
- **Proof system**: binary slab, transparent only.
- **Interface**: per port and column one value `x_tau~(rho)` giving two evaluation claims (host and companion), each side batched by
  `PointerLinkCo::prove_batch`; one claim per host plus one per companion.
- **Security**: `(6 + lane_vars)/|E|` plus the batches' sum-check errors (`aligned_link.rs:19-21` [R]).
- **Lean**: `PanZk.Zkvm.PortChecks.aligned_link_rejects`, `aligned_link_sound` [R `PortChecks.lean:46-54`]; `PanZk.Zkvm.SemVmRefine`
  `aligned_gives_hHash`, `AlignedFact` (`notes/ports.md` section 5 [R]).
- **Used by**: `panzk-zkvm` `sem_vm` transparent mode, companions `KeccakCo` (25-word permutation) and `KeccakSponge1BlockCo`
  (`sem_vm.rs:2310-2335` [R]; `notes/ports.md:31-37` [R]).
- **Overlaps**: `Wiring` (public linear relation between two segments) at verifier cost independent of lanes; pointer link with
  `sigma(u) = u` and no enable.
- **State**: new 2026-12-11.

### 1.10 Multiset channel (`ChannelCo`, `ChannelZkCo`)

- **What**: multiplicative multiset equality between emit ports and receive ports pointing into existing segments:
  `prod_{Emit}(gamma + a) = prod_{Recv}(gamma + b)` over `GF(2^320)`, because additive LogUp is unsound in characteristic 2
  (`channel.rs:1-12` [R]).
- **Where**: `crates/dsig-slab/src/channel.rs` (3,428 lines): `ChannelPort`, `ChannelCo {emit, recv}` (alias `RaggedChannelCo`),
  `ChannelProof`, `ChannelPortProof`, `prove_ragged_grand_product`, `verify_ragged_grand_product`, `RaggedGpLayer`,
  `RaggedGrandProductProof`, `ChannelZkCo` (with `new_oblivious`), `ChannelZkProof`, `ChannelZkActiveProof` [R]. Uses
  `dsig_ring_switch::bitz_gkr` (`channel.rs:59` [R]).
- **Layer**: relation/coprocessor (connection: bus/channel).
- **Proof system**: binary slab; grand-product GKR (`OnePad_nu`, Binius64 App. C) then a degree-3 leaf sum-check and a linear sum-check.
- **Interface**: zero extra committed columns; one claim per active port (transparent) or one `Blinding::Table` claim (hiding).
  Oblivious mode fixes every port to a public `CondSClk` bucket and runs in constant time (`channel.rs:47-51` [R]).
- **Security**: `max(|Emit|, |Recv|)/2^320` for the identity (`channel.rs:11` [R]) plus GKR/sum-check terms (not totalled in the header).
- **Lean**: relation only: `PanZk.Zkvm.ActivationChannel` (`char2_logup_unsound_duplication`, `channel_poly_eq_iff_multiset_eq`,
  `channel_eval_sound_bound[_binExt320]`, `proc_activation_trace_sound`, `proc_activation_channel_poly_sound`) [R doc]. Nothing models
  the `OnePad` GKR or the leaf/linear sum-checks of `channel.rs`; no Lean file names `channel.rs` or `ChannelCo` [R rg]. The GKR's
  ZK building blocks have `Dsig.Crypto.BitzZkGkr*` (ring-switch lane) [R rg names only].
- **Used by**: `ChannelCo`: `dsig-sheetpan/src/sorted_gap_nft.rs` (production), `dsig-compress/tests/wrap.rs` [R rg].
  `ChannelZkCo`: `dsig-slab/tests/zk_slab.rs` only [R rg].
- **Overlaps**: pointer link (now carries `sem_vm` calls/returns), Twist (memory). The hiding channel has no production caller.
- **State**: unchanged in the window [R git log].

### 1.11 Public-table Shout (`ShoutCo`, `ShoutZkCo`)

- **What**: `N` read queries `(addr_i, val_i)` with `val_i = T[addr_i]` into a public, possibly concatenated table of size `2^log_k`,
  with an explicit characteristic-2 one-hot guard for base-4 digits (`e_1 = 1` and `e_2 = 0`, which excludes Hamming weight 3)
  (`shout.rs:1-19` [R]).
- **Where**: `crates/dsig-slab/src/shout.rs` (1,901 lines): `ShoutDigitBase::{Base4, Base2}`, `ShoutTable::{from_tables, global_addr,
  read, digits}`, `ShoutQuery`, `ShoutError`, `ShoutProof`, `ShoutCo`, `ShoutZkProof`, `ShoutZkCo` [R].
- **Layer**: relation/coprocessor (connection: lookup into a public table).
- **Proof system**: binary slab.
- **Interface/Security**: not read beyond the header [I].
- **Lean**: none for the protocol. The base-4 guard is not modelled anywhere I found (rg for `Base4|e_2|weightThree` hits only the
  pointer-link files and unrelated ones) [R rg]. `Dsig.Compiler.MultiBackendPiop.shoutOneHotRead_sound` is over `Fp61`, not this [R name].
- **Used by**: **no caller outside its own module tests** (`shout.rs:1724`) [R rg `-w ShoutCo`, `-w ShoutZkCo`]. `self_shout.rs` borrows
  `ShoutDigitBase`, `blind_elem_weight`, `read_blind_elem` (`self_shout.rs:22-23` [R]).
- **Overlaps**: self-Shout (1.12), pointer link (1.6), and `dsig-sheetpan/src/bshout.rs` (`BinExtShoutSpec`, base-4 with the same
  `(e_1, e_2)` guard, folded into sheetpan's step sum-check) [R `bshout.rs:1-12`].
- **State**: unchanged.

### 1.12 Self-Shout (`SelfShoutCo`, `SelfShoutZkCo`)

- **What**: read-only lookups into a committed write-once arena segment (append-only log, closure cells, SSA frames), no Twist, no
  increment or timestamp columns (`self_shout.rs:1-10` [R]).
- **Where**: `crates/dsig-slab/src/self_shout.rs` (2,292 lines): `SelfShoutCo {arena_seg, query_seg, log_k, log_n, val_bit_vars, base}`,
  `SelfShoutProof`, `SelfShoutZkCo`, `SelfShoutZkProof`, `one_hot_poly` (`e_1 + 1 + beta e_2 + beta^2 (a0 + r1 + r3) + beta^3 (a1 + r2 + r3)`
  ties the base-4 indicators to the address bits) (`self_shout.rs:142-167` [R]); `MIN_ARENA_ZK_DATA_VARS = 10`.
- **Layer**: relation/coprocessor (connection: lookup into a committed table).
- **Proof system**: binary slab; hiding version uses `Blinding::Segment` for both arena and query claims (`self_shout.rs:9-10` [R]).
- **Interface**: committed one-hot digits in the query segment; sum-checks labelled `k`, `prod`, `one-hot`, `linear` (labels
  `self_shout.rs:27-48` [R]).
- **Security**: not read [I].
- **Lean**: no protocol model. Relation: `Dsig.Compiler.SlabPiopSound.ShoutHolds` + `read_sound` (what the coprocessor must establish
  for `SlabCircuit.Sat`) [R `SlabPiopSound.lean:251, 497`], used with the coprocessor's soundness as the hypothesis `contract`
  [R `SlabPiopSound.lean:27-31`].
- **Used by**: `SelfShoutZkCo`: `slab_circuit` (every read `shoutTables` entry, production), `dsig-compress` `labinius71.rs`,
  `slab_circuit_slbz.rs`. `SelfShoutCo`: `dsig-sheetpan` (`circuit.rs`, `circuit_layout.rs`, `circuit_vm.rs`, `gadgets.rs`, `vm.rs`,
  `step.rs`), `panzk-xorand/src/simd.rs`, tests [R rg].
- **Overlaps**: pointer link (same relation for a one-column arena; different one-hot check: mirror identity vs `(e_1, e_2)` guard;
  pointer link has a Lean protocol proof, self-Shout does not), public Shout, sheetpan `bshout`.
- **State**: unchanged in the window.

### 1.13 Twist memory argument (crate `dsig-twist`)

- **What**: read/write memory consistency (Setty-Thaler "Twist and Shout", ePrint 2025/105) over `GF(2)` bit columns: `T` cycles, `K`
  64-bit cells, each cycle reads one cell and writes one; reduces consistency to `ColumnClaim`s on committed columns
  (`dsig-twist/src/lib.rs:1-12` [R]).
- **Where**: `crates/dsig-twist/src` (5,745 lines incl. tests): `protocol.rs` (`TwistProof`, `prove`, `verify`, `claim_holds`), `params.rs`,
  `witness.rs` (`Cycle`, `Op`, `TwistWitness`), `reference.rs` (a second prover over explicit tables, for tests), `zk.rs` (`prove_zk`,
  `verify_zk`, `prove_zk_continuation[_with_mode]`, `verify_zk_continuation`, `ZkWitness`, `ZkTwistProof`, `ZkContinuationProof`,
  `mask_degrees`, span ranks `INC_SPAN_RANK = 960`, `WA_SPAN_RANK = 640`), `umem.rs` (hiding memory snapshot commitments
  `commit/open/verify_umem_basefold`, `commit/open/verify_umem_bitpcs`), `layout.rs` (self-contained `BinPcs` instantiation),
  `sumcheck.rs` [R headers, signatures]. Deps: `dsig-field`, `dsig-binfield` only.
- **Layer**: relation/coprocessor (connection: read/write memory); `umem` is commitment+opening for continuation boundaries.
- **Proof system**: commitment-agnostic PIOP with `BinExt` challenges; ZK variant uses `zk_sumcheck` masks.
- **Interface**: caller places columns and opens claims. ZK: the caller must commit masks and blinded columns **before** `prove_zk`, and
  discharge the three `MaskQueries`; `verify_zk` alone is not sound (test
  `regression_adaptive_mask_is_caught_only_by_the_mask_queries`) (`dsig-twist/src/zk.rs:29-38` [R]).
- **Security**: `notes/twist.md` (not read). ZK span check refuses unless rank 960 (`zk.rs:40-51` [R]).
- **Lean**: transparent only. `Dsig.Piop.TwistEndToEnd.twist_one_bit_sound`, `TwistEndToEndBinExt.twist_one_bit_sound_binExt`,
  `TwistEndToEndChar2.twist_one_bit_sound_binExt_rs` (the checks written as `protocol.rs`/`sumcheck.rs` compute them, `acceptsRs_iff`,
  `claimsHoldRs_iff`), `TwistWideEndToEnd.twist_wide_sound[_binExt]` (one-hot digits) [R docs]. About 9,500 lines of `Twist*.lean` [R wc].
  Hand transcription, not extraction (`TwistEndToEnd.lean:25-28` says the char-2 identification is a separate file, which exists:
  `TwistEndToEndChar2`). No Lean for `zk.rs` or `umem.rs` in `dsig-v2/lean`; `panzk/lean/PanZk/Bushel/{PrefixUmem,CoreCalculus}.lean`
  mention ZK Twist [R rg, not read].
- **Used by**: through 1.14.
- **Overlaps**: self-Shout is the write-once special case without Twist (`self_shout.rs:3-6` [R]).
- **State**: unchanged in the window.

### 1.14 Twist on the slab (`TwistCo`, `TwistZkCo`, `UmemTwistZk`, umem chains)

- **What**: adapters running 1.13 on segments of the slab (`addr`, `rv`, `wv`, `inc`), one-bit address digits only; plus hiding
  continuation chaining `Init_Commit -> Final_Commit` across turns.
- **Where**: `crates/dsig-slab/src/twist.rs` (755 lines): `params`, `segments`, `zk_segments`, `TwistCo::{new, position, fill}`,
  `TwistZkCo`, `UmemTwistZk::{for_prover, for_verifier, boundary, fill, position}`, `UmemTwistSlabProof`, `UmemTurnProof`,
  `UmemChainProof`, `prove_umem_turn`, `verify_umem_turn`, `prove_umem_chain`, `verify_umem_chain` (`twist.rs:32-717` [R]).
- **Layer**: relation/coprocessor; `prove_umem_chain` is wrap/recursion-adjacent (chaining turns by commitment equality).
- **Proof system**: binary slab (transparent and hiding); umem roots by coset ZK-BaseFold or `ZkBitPcs`.
- **Interface**: read-only cycles need `wa = ra`, `wv = rv` imposed by `Wiring` (`twist.rs:18-19` [R]). Hiding: claims on `wa` and `inc`
  share a region needing joint rank 640, so `log_t >= 10` in practice (`twist.rs:196-205` [R]).
- **Lean**: as 1.13 (transparent); none for the adapters or umem chains.
- **Used by**: `TwistCo`/`TwistZkCo`: `panzk-zkvm` `bundle.rs`, `lib.rs`, `zk.rs`; `UmemTwistZk`: panzk `bushel_host/agent.rs`,
  `prefix_umem.rs`, `zkml_oracle.rs`, `catena_umem.rs`, `agent_continuation.rs` (also `prove_umem_chain`) [R rg]. Production in panzk.
- **Overlaps**: none in the area.

### 1.15 Word AND/shift family (`WordSystem` `WPRG`, `WordAndCo`, `SimdWordAndCo`, `RaggedSimdWordAndCo`, `WordAndZkCo`)

- **What**: Binius64-style rows `(A(w) & B(w)) ^ C(w) = 0` on all 64 bits of committed words, `A, B, C` `GF(2)`-linear forms of shifted
  words plus a constant; lane-batched (SIMD) and multi-region ragged variants with rank-1 inner collapse (`word_ops.rs:1-28` [R]).
- **Where**: `crates/dsig-slab/src/word_ops.rs` (6,241 lines): `ShiftOp`, `PackedWordTerm`, `WordLin`, `BitAndEntry`, `WordBlockRef`,
  `UniformWordBlock`, `WordSystem` (`to_bytes`/`from_bytes`, magic `WPRG` v1), `WordSystemComposer`, `WordAndCo`/`WordAndProof`,
  `SimdWordAndCo`/`SimdWordAndProof`, `RaggedRegionSpec`, `RaggedSimdWordAndCo`/`RaggedSimdWordAndProof`, `WordAndZkCo`/`WordAndZkProof`
  (`word_ops.rs:82-4924` [R]). The same file also holds application gadgets: `ChaCha20Layout`, `fill_chacha20_witness`,
  `add32_pair_witness`, `IntMul64Row`, `WordCircuitBundle` (full Lean `WPRG` word circuit), `LoweredWordMulCircuit`
  (`word_ops.rs:729-2014` [R]).
- **Layer**: relation/coprocessor; `WPRG` is a constraint format (Lean `PanZk.Zkvm.WordCompile.{encode,decode}WordCircuitWprg`,
  `word_ops.rs` docs [R]).
- **Proof system**: binary slab. `SimdWordAndCo` verifier `O(|terms| + log B)` (`word_ops.rs:3750-3760` [R]); `WordAndZkCo` uses a
  `b = 1` half with four random quadrants (`word_ops.rs:26-28` [R]).
- **Interface**: one claim on the segment (transparent: "Final committed segment evaluation"; ZK: `Blinding::Segment`).
- **Lean**: relation only: `Dsig.Compiler.SlabPiopSound.WordAndHolds` (`SlabPiopSound.lean:236`), `Dsig.Compiler.SlabCircuit` (the format),
  `PanZk.Zkvm.WordCompile`, `SemVmRefine` [R rg]. I found no Lean statement of the AND zero-check or the rank-1 collapse's soundness
  (rg for `wordAnd|andCheck|rank-1` in theorem names found none) [R rg].
- **Used by**: `WordAndZkCo` in `slab_circuit` (production), `panzk-zkvm` `sem_vm` (hiding; also proves Keccak-p as tiled `WPRG` AND
  rows in ZK mode, `sem_vm.rs:203-327` [R]), `layerless_spine`, `bundle.rs`, `panzk-zktls`; `SimdWordAndCo` in `sem_vm`, `simd_jit`,
  sheetpan (5 files); `RaggedSimdWordAndCo` in `sem_vm`; `WordAndCo` in `sem_vm`, `bundle.rs`, `sorted_gap_nft`, `labinius71` test [R rg].
- **Overlaps**: `CircuitCo` (bit gates) proves the same kind of relation at bit granularity; `SLBC` AND rows (1.17) lower onto
  `WordAndZkCo`; there is no hiding SIMD or ragged variant (no `ZkCoProver` impl other than `WordAndZkCo` [R rg]).
- **State**: `d8d63b4c` (2026-12-10, `tile_lanes` as one `UniformWordBlock`).

### 1.16 Integer multiplication (`IntMulCo`, `IntMulZkCo`)

- **What**: batches of `N` unsigned `130 x 130 -> 260` (and `64 x 64 -> 128`) multiplications, proved in the multiplicative group of
  `GF(2^320)` (order `2^320 - 1 > 2^261`, no wraparound) by a base-exponent GKR pinning `S = g^a`, Frobenius squaring (linear, zero extra
  words) and a product GKR checking `g^{ab - c} = 1` (`intmul.rs:1-29` [R]). Also Poly1305 step helpers.
- **Where**: `crates/dsig-slab/src/intmul.rs` (2,079 lines): `verify_generator_order`, `g_pow_u260`, `mul_u130`, `IntMulInstance::{from_u64,
  from_u64_parts, as_u64_mul}`, `IntMulMode::{General, FixedBase}`, `Poly1305Step`, `poly1305_steps`, `clamp_poly1305_r`,
  `IntMulCo`, `IntMulProof`, `IntMulZkCo`, `IntMulZkProof` [R]. Uses `dsig_ring_switch::bitz_bridge::{GENERATOR, ORDER_FACTORS, g_pow}` and
  `bitz_gkr` (`intmul.rs:42-47` [R]).
- **Layer**: relation/coprocessor.
- **Proof system**: binary slab (GKR from `dsig-ring-switch`).
- **Interface**: transparent: one claim on a `SLOT_VARS + log_n` segment; hiding: a `b = 1` half whose quarters hide `Q`, `v_S`, `v_b` and
  the final `Blinding::Segment` claim (`intmul.rs:24-29` [R]).
- **Lean**: relation only: `SlabPiopSound.IntMulHolds`, `mulRow_sound`, tooth `mul_upper_pin_load_bearing` [R names]. No protocol model.
- **Used by**: `IntMulZkCo` in `slab_circuit` (production), `sem_vm`, `bundle.rs`, `labinius71`, `panzk-zktls`; `IntMulCo` in `sem_vm`,
  `bundle.rs` [R rg].
- **Overlaps**: `IntMul64Row` in `word_ops.rs` lowers to it; `BinExtMulCo` (1.18) shares the Frobenius-linearity idea.

### 1.17 `SLBC` slab-circuit interpreter (`slab_circuit.rs`)

- **What**: the only Rust that turns Lean-emitted `SLBC` v1/v2 circuit bytes (`Dsig.Compiler.SlabCircuit`, `encodeSlabCircuitSlbc`) into
  constraints, and one hiding prover/verifier for `SlabCircuit.Sat pub_io witness` (`slab_circuit.rs:1-37` [R]).
- **Where**: `crates/dsig-slab/src/slab_circuit.rs` (2,063 lines): `LoadedSlabCircuit` (`from_slbc_bytes`, `check_witness`,
  `build_plan`, `fill_table_words`, `statement_bytes`), `SlabCircuitPlan {layout, word_co, mul_co, shout_cos, wiring}`,
  `SlabCircuitProof`, `prove_slab_circuit`, `verify_slab_circuit`, `SlabBatchItem`, `SlabBatchProof`, `prove_slab_circuit_batch`,
  `verify_slab_circuit_batch`, `encode/decode_coprocessor_proofs`, `SLAB_CIRCUIT_TRANSCRIPT_TAG` (`slab_circuit.rs:63-1536` [R]).
- **Layer**: constraint format + compiler/frontend (lowering) + program/statement (fixed composition of four coprocessors).
- **Proof system**: hiding binary slab (1.4) only.
- **Interface**: AND rows and v2 `UniformRowBlock` templates -> one `WordAndZkCo` (kept compact, verifier folds templates in closed form);
  `mulRows` -> one `IntMulZkCo` pinned by `WiringZk`, upper operand bits fixed to 0; each read table -> one shared-address
  `SelfShoutZkCo`; `pubIoWords` fixed. Statement absorbed: 50-byte digest of the `SLBC` bytes, `pub_io`, caller `context`
  (`slab_circuit.rs:7-32` [R]). Run order: word, mul, shouts, wiring, open (`slab_circuit.rs:999-1031` [R]).
- **Security**: caller-chosen `BinZkProfile` and `ZkPcsMode` [R].
- **Lean**: `Dsig.Compiler.SlabPiopSound.slabClaimsHold_implies_slabCircuitSat`, `sat_of_relations`, `slabSpine_sound`,
  `slab_unsat_opening_bound` [R names]. Assumed: the lowering is modelled by reading the Rust (`SlabPlan.Lowers`, `planWiring`), "no
  theorem relates them to the Rust code"; each coprocessor's soundness is the hypothesis `contract`; the `SLBC` v2 block expansion equals
  `allAndRows`/`allShoutReads` "by inspection" (`SlabPiopSound.lean:21-39` [R]). `Dsig.Piop.SlabExtractorBridge.slab_circuit_knowledge_
  soundness_bridge` composes it with the Fp61 PIOP extractor through a `SlabPiopCompilation` relation (`SlabExtractorBridge.lean:5-24` [R]).
- **Used by**: `onion/crates/dregg-onion/src/stamps.rs`, `qsag-cred/src/cap_fold.rs`, `dsig-certs` (`ranked_reasons_zk`,
  `symbolic_bisim_zk`), `dsig-sheetpan` (`receipt_step`, `block` batch), panzk (`residual_membrane`, `layerless_spine` batch,
  `bushel_host`, `prefix_umem_circuit`, `zkhol_circuit`, `zklean`), `blinded_port` [R rg]. The most-used entry point of the crate.
- **Overlaps**: `dsig-compress/src/slab_circuit_slbz.rs` (an `SLBZ` variant, not read); `WordCircuitBundle` (`WPRG` word circuits, a
  second Lean-emitted format consumed in `word_ops.rs`); `CircuitTable` (`circuit.rs`, a third, text format).
- **State**: unchanged in the window.

### 1.18 Binary-extension multiplication (`BinExtMulCo`, `SimdBinExtMulCo`, `BinExtMulZkCo`)

- **What**: rows of `GF(2^320)` products over 512-bit slots (5 words data, 3 words forced zero), with arbitrary Frobenius powers applied to
  operands at no extra gates, flat CSR `BinExtSystem` (`binext_mul.rs:1-15` [R]).
- **Where**: `crates/dsig-slab/src/binext_mul.rs` (2,574 lines): `SLOT_WORD_STRIDE = 8`, `SLOT_BIT_VARS = 9`, `apply_frob`,
  `tilde_beta_frob`, `PackedBinExtTerm`, `BinExtLin`, `BinExtSystem`, `BinExtMulCo`, `SimdBinExtMulCo`, `BinExtMulZkCo` and proofs [R].
- **Layer**: relation/coprocessor (field arithmetic of the challenge field itself; used for recursion).
- **Proof system**: binary slab.
- **Lean**: `PanZk.Zkvm.BinExtRecursion` (panzk): `binExtSlot_eq_iff_bits_and_tail`, `binExtMul_and_tail_unique`,
  tooth `tail_unconstrained_without_pad_check`, `mle_stepWeightTab_eq_evalStepWeight`, `binExtMul_end_to_end_sound_binExt320` with error
  `(4m + 3s + 29)/2^320`; it "aligns the challenge draw order with `binext_mul.rs`" (`BinExtRecursion.lean:7-38` [R]). A model of the
  transparent `BinExtMulCo`; `SimdBinExtMulCo` (what `sem_vm` runs) and `BinExtMulZkCo` not covered by name (`SemVmRefine.lean:1668-1671`
  says the proof is for `BinExtMulCo` and `sem_vm` runs the SIMD one) [R].
- **Used by**: `SimdBinExtMulCo`/`BinExtMulZkCo` in `panzk-zkvm` `sem_vm` field rows (`7977baf2`, 2026-12-11); `BinExtMulCo` in
  `dsig-sheetpan/src/fft_gkr.rs`, `labinius71` test, `notes/recursion/binext_mul_cost.rs` [R rg].

### 1.19 Boolean gate circuit (`CircuitCo`, `CircuitZkCo`)

- **What**: Lean-emitted `GF(2)` gate table (`panzk-zkvm-emit gates`, `PanZk.Zkvm.BinaryCircuit.rows`), one degree-4 zero-check over the
  rows plus operand copies via `Wiring` (`circuit.rs:1-26` [R]).
- **Where**: `crates/dsig-slab/src/circuit.rs` (554 lines): `Wire`, `CircuitRow`, `CircuitTable::{parse, eval, ...}` (text format),
  `CircuitCo::{new, position, fill, copies}`, `CircuitProof`, `CircuitZkCo`, `CircuitZkProof` [R].
- **Layer**: relation/coprocessor + constraint format.
- **Lean**: `Dsig.Spine.Circuit`: `rowDefect_eq_zero_iff`, `circuit_zero_check_sound`, `circuit_sumcheck_sound[_deg]`,
  `circuit_sumcheck_deg4_sound`, `circuit_contract`, `circuit_contract_on_table`, `binary_region_sound`, falsifiers [R names/doc].
  Docs cite `crates/dsig-spine/src/circuit.rs:40` (stale path) [R `Circuit.lean:21`].
- **Used by**: `CircuitCo`: `panzk-zkvm/src/lib.rs`, slab tests; `CircuitZkCo`: slab tests only [R rg].
- **Overlaps**: word AND family at word granularity.

### 1.20 Keccak-p GKR (crate `dsig-keccak-gkr`, transparent)

- **What**: batched `Keccak-p[1600]` (12 or 24 rounds) as a GKR over `GF(2^320)` on 1-bit-per-bit boundary tables; one GKR layer per
  round; 16 instances packed by a reverse multiplication-friendly embedding (Hashcaster 2 / leanVM) so one carry-less product carries
  `chi`'s AND for all 16; theta/rho/pi as a transpose on the claim weights, no wiring sum-check (`dsig-keccak-gkr/src/lib.rs:1-26`,
  `layer.rs:1-48` [R]).
- **Where**: `crates/dsig-keccak-gkr/src` (5,224 lines): `Variant::{TurboShake12, Keccak24, Keccak24Checkpointed}`, `ROW_VARS = 11`,
  `boundary_words`, `stacked_boundary_words`, `GkrProof`, `prove`, `verify`, `BoundaryClaim`, `Boundary`, `prove_committed`,
  `prove_committed_with`, `verify_committed[_with[_target]]`, `BatchCommitProof`, `rmfe` (`embed`, `project`), `power`
  (`draw_generator`) [R].
- **Layer**: relation/coprocessor; `prove_committed_with` is also a small spine (commit + GKR + extra claims + one opening).
- **Proof system**: binary (`BinPcs` directly, not the slab, in the committed path).
- **Interface**: `prove` returns boundary claims (Input, Output, Midpoint when checkpointed); `prove_committed_with` commits
  `Input||Output` with `BinPcs` at a `BinTarget`, runs the GKR, takes extra claims from a closure, opens `[Output, Input, extra..]` in one
  `pcs::open` (`prover.rs:132-176` [R]). Committed path refuses checkpointed variants (`assert!(!variant.mixed())`, `prover.rs:147`).
- **Security**: per layer `46 + 3/pack round + 3/position round + 2` over `2^320` (`layer.rs:47-48` [R]); `s` redraw `< 2^-159`
  (`power.rs:6-8` [R]).
- **Lean**: `Dsig.Piop.KeccakRmfe.project_clmul_embed`, `chi_pack`, teeth `perturbed_embedding_fails`, `identity_needs_the_ranges` (the packing
  identity on the Rust constants) [R]. **No Lean for the GKR layers' soundness** (rg for `keccak_gkr|layer.rs` hits only `KeccakRmfe.lean`,
  `Piop/Core.lean`, `Ir/UnifiedSatAndDcbor.lean`) [R rg].
- **Used by**: `dsig-slab::keccak` (1.21), `dsig-agg` (`batch`, `leanxmss`, `wiring`, `quasi`, `symphony_tick`), `dsig-sheetpan` (6 files),
  `dsig-compress` (`wrap.rs`, `leanxmss.rs`), `dsig-ring-switch::seam`, `dsig-vulkan` [R rg]. Production.
- **State**: rewritten 2026-12-11: RMFE-packed layers (`d60c2c1d`), x86 cofactor kernel (`7b1fa933`).

### 1.21 Keccak on the slab (`KeccakCo`, `KeccakSponge1BlockCo`)

- **What**: `KeccakCo`: `Output = Keccak-p(Input)` for every instance of a segment in the stacked boundary layout, bits `1600..2048` zero;
  "says nothing about what the `Input` half holds". `KeccakSponge1BlockCo`: one-block sponge pinning capacity and padding by one rank-1
  linear check over `(instance, bit)` instead of `Wiring` entries (`keccak.rs:1-15` [R]).
- **Where**: `crates/dsig-slab/src/keccak.rs` (543 lines): `KeccakCo::vars`, `RATE_BYTES = 136`, `KeccakSponge1BlockCo::{new, pad_bit,
  input_state, output_state, fill, fill_states, bit_position}`, `SpongeProof`, `SpongeError` [R].
- **Layer**: relation/coprocessor.
- **Proof system**: binary slab, transparent only (no hiding Keccak coprocessor on the hiding slab [R rg]).
- **Lean**: none for the pad check or the adapter.
- **Used by**: `sem_vm` (companions of aligned/pointer hash ports), `dsig-sheetpan` (6 files incl. `sorted_gap_nft`, `unified`),
  `panzk-xorand/src/simd.rs`, `dsig-compress` tests, slab tests and examples [R rg].
- **State**: `bc312239` 2026-12-11 (pad check binds instances first).

### 1.22 Keccak-p GKR, hiding (`dsig_keccak_gkr::zk`)

- **What**: Libra-masked HVZK Keccak GKR (Keccak24, TurboShake12); every round masked by `zk_sumcheck`, every intermediate value hidden
  by a vanishing linear mask; all mask checks emitted as `SparseQuery` obligations on the caller's `MaskBank` (`zk.rs:1-8` [R]). "The hiding
  variant keeps its own layer protocol" (not the RMFE one) (`lib.rs:26` [R]).
- **Where**: `crates/dsig-keccak-gkr/src/zk.rs` (1,816 lines): `prove_zk`, `verify_zk`, `prove_zk_committed[_with]`, `verify_zk_committed[_with]`,
  `ZkKeccakMasks`, `ZkKeccakLayout`, `zk_keccak_layout`, `ZkBatchCommitProof`, `ZkExtraClaim`, `zk_main_degrees`, `zk_wiring_degrees` [R].
- **Layer**: relation/coprocessor + its own hiding spine (`ZkBitPcs` + `MaskBank` `ZkPcs`).
- **Lean**: none found.
- **Used by**: `dsig-agg::symphony_tick::{prove,verify}_zk_wired_calls` only (`symphony_tick.rs:47-48, 756, 805` [R]).
- **Overlaps**: the hiding slab proves Keccak-p as `WPRG` AND rows instead (`sem_vm` ZK mode, `blinded_port`'s 300-row
  `Keccak-p[1600,12]`); two hiding Keccak paths that do not share code [I from 1.15, 1.26].

### 1.23 Sponge wiring over a Keccak boundary table (`dsig_agg::wiring`)

- **What**: proves how committed `Keccak-f` permutations are connected (sponge chaining, multi-block absorbs, 16-byte digest copies,
  expected roots) as public `GF(2)` equations `T[x] + c_x + sum_{y in S_x} T[y] = 0`, read off the Lean-proved `wots_merkle_wiring`
  descriptor; one random-point zero test, a sum-check over `hi` then over `lo`, ending in one claim `T~(r_lo, r_hi)` added to the table's
  opening (`dsig-agg/src/wiring.rs:1-48`, `wiring/relation.rs:1-38` [R]).
- **Where**: `crates/dsig-agg/src/wiring.rs` (1,803), `wiring/relation.rs` (1,079), `wiring/zk.rs` (157), `wiring/derive_kat.rs` (415):
  `WOTS_MERKLE_CBOR` (from `crates/dsig-piop/descriptors/wots_merkle_wiring.dsig.cbor`), `wots_merkle_descriptor`, `Seg`, `Call`,
  `public_witness`, `descriptor_witness`, `prove`, `verify`, `check_direct`, `WiringProof`; `xmss_calls::{XmssHint, append}` [R].
- **Layer**: relation/coprocessor (connection: public linear wiring), descriptor-driven.
- **Proof system**: binary (`BinPcs` via `dsig-keccak-gkr::prove_committed_with`); ZK variant via `ZkWiringProof` in `symphony_tick`.
- **Security**: `n / 2^320` for the zero test (`wiring.rs:25-26` [R]).
- **Lean**: `Dsig.Emit.WotsMerkleWiringStmt.wiringStmt_sound`, `Dsig.Emit.WotsMerkleWiringDerive` (`deriveWiring`, proved to meet
  `wiringStmt_sound`'s hypotheses), `compileWotsMerkleWiringDescriptor_sound` (destination uniqueness assumed) [R docs]. Differential KAT
  against Lean in `wiring/derive_kat.rs` with `tests/kat/wiring_derive.txt` [R header]. The sum-check of `wiring.rs` itself is not modelled [I].
- **Used by**: `symphony_tick` (wired ticks), `leanxmss` aggregation, `quasi` tick, `dsig-compress/src/leanxmss.rs`, `dsig-satkat/src/agg.rs`
  [R rg].
- **Overlaps**: slab `Wiring` (1.5) + `KeccakSponge1BlockCo` (1.21) + pointer link to a sponge target part (1.6) is the slab's way to wire
  sponges; `dsig-sheetpan` has its own. Different sum-check, different Lean, different callers [I].

### 1.24 Wired tick aggregation and PIOP Keccak discharge (`dsig_agg::symphony_tick`)

- **What**: one committed Keccak-GKR + wiring sum-check + one `BinPcs` opening proving a tick of XMSS, leanSPHINCS and QUASI members;
  a hiding variant (Libra-masked GKR + masked wiring over `ZkBitPcs`); and a discharge of `dsig_piop`'s `KeccakObligation`s through the
  Keccak-GKR and ring-switch openings against `Fp61` WHIR commitments (`symphony_tick.rs:1-37` [R]).
- **Where**: `crates/dsig-agg/src/symphony_tick.rs` (1,555 lines): `TickMember`, `TickWitness`, `TickStatement`, `TickHint`, `trace_tick`,
  `wired_calls`, `prove/verify_wired_calls[_at]`, `prove/verify_wired_tick[_traced]`, `ZkWiringProof`, `ZkWiredTickProof`,
  `prove/verify_zk_wired_calls`, `prove/verify_zk_wired_tick`, `seam_params`, `SeamOracle`, `CallDischarge`, `KeccakDischargeProof`,
  `prove_keccak_discharge`, `verify_keccak_discharge`, `line_restriction`, `bits_mle` [R].
- **Layer**: wrap/recursion/aggregation; the discharge is a cross-field seam (claim reduction).
- **Proof system**: binary `BinPcs` / `ZkBitPcs`; discharge spans `Fp61` WHIR and `GF(2^320)`.
- **Interface**: `prove_wired_calls_at(calls, inputs, target, t)` requires `inputs.len()` a power of two `>= 4`, uses `Variant::Keccak24`
  (`symphony_tick.rs:623-639` [R]). Unwired Keccak-only ticks are test-only (`symphony_tick.rs:20-22` [R]).
- **Lean**: through 1.23 and `HashSig` constants; none for the tick composition [I].
- **Used by**: `leanxmss`, `quasi`; tests and examples [R rg].
- **Overlaps**: `dsig-ring-switch::seam::verify_keccak_hvzk_via_ring_switch` discharges the same kind of Keccak boundary claim by a ring-switch
  opening (`dsig-ring-switch/src/seam.rs:1-20` [R]); `dsig-slab` `lib.rs:34-35` says `KeccakCo` + `Ext5Claim` "together are
  `dsig_ring_switch::seam::prove_keccak_bitz`" [R]. Three Keccak-obligation seams [I].

### 1.25 leanXMSS verification and aggregation (`dsig_agg::leanxmss`)

- **What**: leanXMSS (two height-16 XMSS layers over WOTS+C, `v = 58`, target sum 106, 186 permutations per verification), byte-compatible
  `verify`; aggregation of a strictly ascending claim list into one wired Keccak-GKR + `BinPcs` proof with public per-signature `Hint`s
  (leaf index, digests); not zero knowledge (`leanxmss.rs:1-27` [R]); a hiding variant exists.
- **Where**: `crates/dsig-agg/src/leanxmss.rs` (628 lines): `PublicKey`, `Signature`, `verify[_traced]`, `AggregateStatement`,
  `AggregateProof {hints, batch, wiring}`, `trace_aggregate`, `prove_aggregate[_traced]`, `verify_aggregate[_at]`, `ZkAggregateProof`,
  `prove/verify_zk_aggregate` (`leanxmss.rs:113-624` [R]).
- **Layer**: program/statement + wrap/recursion/aggregation.
- **Security**: default `BinTarget::Qrom128`; `Classical128` selectable ("the classical ROM level the reference aggregator targets"); a proof
  for one target does not verify under the other (`leanxmss.rs:553-580` [R]). Hash-level constants in `Dsig.ConcreteSecurity.HashSig`,
  pinned against Rust by `tests/lean_concrete_security.rs` [R].
- **Used by**: `dsig-compress/src/leanxmss.rs` (compression wrap), tests [R rg].

### 1.26 Signature schemes and MPC (`sphincs`, `xmss`, `quasi`, `threshold`, `batch`)

- **What**: leanSPHINCS (SLH-DSA + WOTS+C over Keccak-256, 515 permutations per verification, `sphincs/mod.rs:1-10`); stateful XMSS on the
  leanSPHINCS hash (82 permutations, `xmss.rs:1-13`); QUASI quorum attestation (RS `[96,32]` over `GF(2^8)`, QUASI-OTS shares, ePrint
  2026/2810, `quasi.rs:1-77`) with `prove/verify_quasi_tick`; 2-of-3 replicated-sharing threshold signing at the secret cut (semi-honest,
  trusted dealer, `threshold.rs:1-16`); `trace_sphincs_batch` (`batch.rs`) [R headers].
- **Layer**: program/statement (signatures), substrate (MPC for `threshold`), host protocol (QUASI committee).
- **Proof system**: none (they are what the Keccak proofs verify).
- **Lean**: `Dsig.ConcreteSecurity.HashSig` (encodings, fresh-query counting, FORS cover; quantum line is the named hypothesis
  `HRS16_Thm1_AvgSearch`) [R doc]. QUASI's committee bounds are the paper's, "not re-derived here" (`quasi.rs:45-48` [R]).
- **Used by**: `xmss` by `keygate-broker` (guardrail), `dsig-calltree` (`calltree`, `receipt`), `dsig-satkat` [R rg]; the rest inside `dsig-agg`.

### 1.27 Envelopes (`envelope`, `guardrail_envelope`)

- **What**: `BoundEnvelope`: caller supplies `expected_anchor` and `expected_vk` and the envelope is refused on mismatch (L0 / wide-anchor
  law by API shape) (`envelope.rs:1-5` [R]). Guardrail envelope: private agent state under salted `Poseidon2` commitments in an XMSS-notarised
  Merkle accumulator; per-turn HVZK proofs of the Lean-emitted `guardrail_turn_ext5` descriptor with `dsig_piop::prove_zk` over
  `dsig-whir`; nullifiers and a two-point slash line (`guardrail_envelope.rs:1-37` [R]).
- **Layer**: host protocol.
- **Proof system**: `Fp61`/`Ext5` PIOP with WHIR (guardrail); none (envelope).
- **Lean**: `Dsig.Emit.GuardrailTurnSound` exists [R rg, not read].
- **Used by**: guardrail by `keygate-broker/src/guardrail.rs`, `dsig-satkat`, `dsig-compress/examples/guardrail_split.rs` [R rg].
- **Overlaps**: not a slab construction; lives in `dsig-agg` beside the binary aggregation [I].

### 1.28 `dsig-piop` descriptor on the slab (`PiopProver`/`PiopVerifier`, `PiopMap`) and bare `Ext5` claims (`Ext5Claim`)

- **What**: runs an `Fp61` `dsig-piop` descriptor whose committed columns are bit columns of a segment; its `Ext5` evaluation claims are
  grouped by point, reduced to one segment claim, and bridged to one `GF(2^320)` table claim by `dsig_ring_switch::bitz_bridge`
  (`piop.rs:1-32`, `ext5.rs:1-4` [R]). Descriptors with Keccak calls are refused (`piop.rs:31-32` [R]).
- **Where**: `crates/dsig-slab/src/piop.rs` (465 lines): `MIN_SEGMENT_VARS = 13`, `MAX_WIDTH = 60`, `ColumnMap`, `TableMap`, `PiopMap::{new,
  tables, deferred, segments, position, fill, matches}`, `PiopSlabProof`, `PiopProver`, `PiopVerifier`; `ext5.rs` (79 lines): `Ext5Claim::of` [R].
- **Layer**: claim reduction (cross-field seam).
- **Proof system**: `Fp61`/`Ext5` PIOP above, binary slab below.
- **Security**: `col_vars / |Ext5|` for the column point (`piop.rs:25-28` [R]) plus the bridge's (ring-switch lane).
- **Lean**: not covered in my area (bridge Lean `Dsig.Crypto.BitzZk*` is the ring-switch lane's) [I].
- **Used by**: `panzk-zkvm/src/lib.rs`, `panzk-xorand/examples/sha256.rs`, slab tests; `Ext5Claim` in tests and `slab_outerlab_tiled.rs` only [R rg].

### 1.29 Blinded two-prover port (`blinded_port.rs`)

- **What**: two provers holding disjoint private witnesses each produce a hiding slab proof (a Lean-authored `SLBC` leg circuit) against
  one public 50-byte port anchor `C_port = TurboSHAKE256("BLIND_PORT_V1" || y_port || r_port)[..50]`, enforced in-circuit by 300 rows of
  `Keccak-p[1600,12]` (`blinded_port.rs:1-29` [R]).
- **Where**: `crates/dsig-slab/src/blinded_port.rs` (491 lines): `BUYER_LEG_SLBC`, `SELLER_LEG_SLBC` (pinned bytes in `descriptors/`),
  `compute_blinded_port_anchor`, `PortAnchorTicket`, `PortSide::{Left, Right}`, `turboshake12_commit_trace`, `BlindedPortLegSpec`,
  `prove_blinded_port_leg`, `verify_blinded_port_leg`, `verify_blinded_port_composition` [R].
- **Layer**: host protocol (composition of two proofs through a hash anchor).
- **Lean**: `Dsig.Category.BlindedPortZk` (composition and hiding), `Dsig.Category.BlindedPortSlabEmit` (`SlabCircuit.Sat` implies the
  relation) [R doc refs, not read].
- **Used by**: `panzk-zkvm/src/co_receipt.rs` [R rg].
- **Overlaps**: a fourth way to connect two tables, across proofs, by a hash commitment rather than a shared table [I].

---

## 2. Composition

**Inside the slab.**

- Every transparent coprocessor -> `SlabVerifier::run` -> `Vec<Claim>` (`(Vec<BinExt>, BinExt)` on the *logical* table, length
  `layout.bit_vars()`, `check_claims` in `slab.rs:207-210`) -> `consolidated` -> `verify_claim_batch_in(layout, ..)` -> one claim on the
  *committed* table -> `pcs::verify` (`slab.rs:169-193, 425-433` [R]). Seam: `Claim`; `ClaimView for Layout`; wire tag `SPO2`.
- Every hiding coprocessor -> `ZkSlabVerifier::run` -> `(Vec<ZkClaim>, Vec<MaskQueries>)` -> `check_regions`/`check_claims` -> masked batch
  -> one `ZkTraceBitPcs`/coset BaseFold opening of data, blinding and every mask (`zk.rs:17-29, 1489-1612` [R]). Seam: `ZkClaim{Blinding}`,
  `mask_degrees` fixed before commit (`shapes`).
- Lean seam: `Dsig.Spine.Batch.spine_sound` takes each coprocessor's soundness as the hypothesis `contract`; per-coprocessor files prove
  that contract for wiring, circuit, pointer link (transparent and ZK, up to the sum-check), adjacent, aligned, BinExtMul, Twist. The
  composition of a concrete set of coprocessors with `spine_sound` is done for `SlabCircuit` only (`slabSpine_sound`, contracts still
  hypotheses) [R].
- `adjacent_link`, `aligned_link` -> `pointer_link::{fold_shared, PointerLinkCo::prove_batch, LinkPort, ClaimBatchProof, scaled_lut}`
  (`adjacent_link.rs:45`, `aligned_link.rs:28-30` [R]). A change to the pointer link's local batch changes all three.
- `circuit.rs` -> `Wiring` (operand copies via `CircuitCo::copies`) [R]. `twist.rs` -> `Wiring` (read-only cycles) [R]. `slab_circuit.rs`
  -> `WordAndZkCo` + `IntMulZkCo` + `SelfShoutZkCo` + `WiringZk` in that order [R].
- `self_shout.rs` -> `shout::{ShoutDigitBase, blind_elem_weight, read_blind_elem}` [R]: public Shout has no caller but is a dependency.
- `channel.rs`, `intmul.rs` -> `dsig_ring_switch::bitz_gkr` (grand-product GKR, ZK GKR); `intmul.rs` -> `bitz_bridge::{GENERATOR,
  ORDER_FACTORS, g_pow}`; `piop.rs`/`ext5.rs` -> `bitz_bridge` (the Ext5 -> `GF(2^320)` claim bridge) [R].
- Many coprocessors -> `wiring::codec::{Reader, Writer}` (proof byte format) [R imports].

**Out of the slab.**

- `dsig-keccak-gkr` -> `dsig-binfield::pcs` directly (`prove_committed_with`), independent of the slab; `dsig-slab::keccak::KeccakCo` wraps
  the uncommitted `prove`/`verify` and lifts the two boundary claims to the segment [R `keccak.rs:1-8`, `prover.rs`].
- `dsig-agg` never depends on `dsig-slab` (`dsig-agg/Cargo.toml` [R]): its aggregations are `dsig-keccak-gkr::prove_committed_with` +
  `dsig_agg::wiring::prove` as the `extra` closure, one `BinPcs` opening (`symphony_tick.rs:623-662` [R]).
- `dsig_agg::wiring` <- `dsig-piop/descriptors/wots_merkle_wiring.dsig.cbor` (Lean-emitted; both sides absorb its pin) [R `wiring.rs:9-13, 76`].
- `symphony_tick` discharge <- `dsig_piop::verify`'s `KeccakObligation`s, -> ring-switch openings of `Fp61` WHIR commitments [R header].
- `slab_circuit` <- `SLBC` bytes from Lean `Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc`; statement digest binds them [R].
- `word_ops::WordCircuitBundle` <- `WPRG` bytes from Lean `PanZk.Zkvm.WordCompile.encodeWordCircuitWprg` [R].
- `circuit::CircuitTable::parse` <- text from `panzk-zkvm-emit gates` [R].
- `TwistCo`/`UmemTwistZk` <- `dsig-twist` (columns, `ColumnClaim`, `ZkContinuationProof`, `UmemRoot`) [R].
- `dsig-compress` (OuterLab71 wrap) -> `prove_claim_batch` [R rg]; the slab's claims and `SlabOpening` are what it wraps (other lane).
- `panzk-zkvm sem_vm` is the main client of every link (pointer, pointer-ZK, adjacent, aligned), `KeccakCo`/`KeccakSponge1BlockCo` as aligned
  companions, word AND (all variants), intmul, BinExtMul SIMD; its port kinds are chosen per port by the Lean program
  (`SemVmRegionsEmit.execPorts_kinds`, `notes/ports.md` section 5 [R]).

**Constants two places must agree on (checked or not).**

- Spine statement label set `dsig-spine/*` in `slab.rs`/`zk.rs` vs each coprocessor's own labels: per-coprocessor, unchecked except by tests [I].
- `ROW_VARS = 11`, stacked boundary layout: `dsig-keccak-gkr::layout`, `KeccakCo::vars`, `KeccakSponge1BlockCo::bit_position`,
  `dsig_agg::wiring` (`(lo, hi)`, `lo` = 11 row bits, `wiring.rs:31-33`), and the Lean statement encoding (`row 2048 p + 8 c + k`,
  `WotsMerkleWiringStmt.lean:10`) [R]. Shared through the crate constant in Rust; the Lean side is a separate number [I].
- `SLOT_WORD_STRIDE = 8`/`SLOT_BIT_VARS = 9` (binext slots) vs Lean `BinExtRecursion` 512-bit slot basis [R].
- RMFE `EMBED`/`PROJECT` constants: checked by `KeccakRmfe` on the Lean side and by `rmfe.rs` tests on the Rust side against the same tables
  (`rmfe.rs:11-16` [R]); no extraction.
- leanXMSS / leanSPHINCS / XMSS / QUASI parameters: pinned Lean lines compared in `dsig-agg/tests/lean_concrete_security.rs` [R]. Checked.
- `wiring_derive` KAT: Rust derivation vs Lean `deriveWiring`, `tests/kat/wiring_derive.txt` [R]. Checked.
- `SLBC` v2 block expansion order (`allAndRows`/`allShoutReads`) vs Rust loader: "by inspection" [R `SlabPiopSound.lean:32-36`]. Unchecked by
  a theorem (`tests/slbc_codec_kat.rs` exists, not read).

---

## 3. Observations

1. **Ten ways to connect two tables, five live in production paths [I, from 1.5-1.14, 1.23, 1.29].** Public wiring (`Wiring` /
   `WordWiring` / `WiringZk`), pointer lookup (`PointerLinkCo` / `PointerLinkZkCo`), adjacency (`AdjacentLinkCo`), alignment
   (`AlignedLinkCo`), multiset channel (`ChannelCo` / `ChannelZkCo`), public-table Shout (`ShoutCo` / `ShoutZkCo`), committed-arena Shout
   (`SelfShoutCo` / `SelfShoutZkCo`), Twist memory, the `dsig-agg` descriptor wiring, and the cross-proof hash anchor (`blinded_port`). Plus
   `dsig-sheetpan`'s `bshout` outside the area. Status: `ShoutCo`/`ShoutZkCo` have **no caller** [R rg]; `ChannelZkCo` is test-only [R rg];
   `ChannelCo` survives in `sorted_gap_nft` and a compress test after `sem_vm` moved calls to pointer links (`43384d72`); `WordWiring` has one
   caller (`structured.rs`). Adjacent and aligned are new and transparent-only.
2. **Two lookup protocols for the same relation [R].** `PointerLinkCo` (mirror-identity one-hot, Hotwire) and `SelfShoutCo` (base-4
   digits, `(e_1, e_2)` Hamming guard) both prove "this port reads entry `addr` of a committed arena"; the pointer-link header names the
   arena as a one-part, one-column target (`pointer_link.rs:11-12`). Only the pointer link has Lean protocol soundness (seven files); the
   self-Shout, which `slab_circuit` (the crate's most-used entry point) depends on, has only its relation (`ShoutHolds`) and enters
   `slabSpine_sound` as the hypothesis `contract`.
3. **Lean coverage of coprocessor protocols is uneven [R rg, I].** Protocol-level soundness exists for: claim batch, tiling, wiring
   (+blocks), gate circuit, pointer link (transparent and hiding, up to the masked sum-check), adjacent, aligned (panzk `PortChecks`),
   BinExtMul (transparent, panzk `BinExtRecursion`), Twist (transparent one-bit and wide). Relation only: channel (`ActivationChannel`),
   word AND, intmul, self-Shout (`SlabPiopSound`). Nothing: public Shout, the Keccak GKR layers (only the RMFE identity), hiding Keccak GKR,
   `KeccakSponge1BlockCo`'s pad check, the SIMD/ragged rank-1 collapse, `SimdBinExtMulCo` (what `sem_vm` runs), ZK Twist and umem chains,
   the hiding spine's masked batch sum-check, `dsig_agg::wiring`'s sum-check. The Lean that exists is a model with hand transcriptions
   (`*Rs_eq`) of named Rust functions, never extracted.
4. **Keccak is proved five ways [R, I].** `KeccakCo` (slab GKR, transparent); `dsig-keccak-gkr::prove_committed_with` (own `BinPcs`,
   `dsig-agg`); `dsig-keccak-gkr::zk` (own hiding spine with its own layer protocol, `dsig-agg` only); Keccak-p as `WPRG` AND rows on the
   hiding slab (`sem_vm` ZK mode); and as `SLBC` AND rows (`blinded_port`). The hiding slab has no Keccak coprocessor, so hiding Keccak on the
   slab costs AND rows rather than GKR [I]. Three seams discharge Keccak boundary claims across fields (`symphony_tick` discharge,
   `dsig-ring-switch::seam`, `KeccakCo + Ext5Claim`).
5. **Two spines, two sponge wirings [R].** `dsig-agg` does not depend on `dsig-slab`; its tick/leanXMSS aggregation is a second spine
   (GKR + extra claims + one `pcs::open`) with a second sponge-wiring construction (descriptor-derived, Lean `wiringStmt_sound`, KAT against
   Lean), while the slab wires sponges with `Wiring` + `KeccakSponge1BlockCo` + pointer/aligned links (Lean `PortChecks` and pointer-link
   files). The two do not share code or Lean.
6. **Tiling stops at the hiding spine [R].** `ZkSlabProver::commit_with_mode` commits `layout.words()` (logical) and `zk.rs` never reads
   `is_tiled`/`committed_table`. A tiled layout given to the hiding spine commits the full logical table [I]; the saving of 2026-12-11 is
   transparent-only. Likewise adjacent/aligned links, `KeccakCo`, SIMD/ragged word AND have no hiding twin, so `sem_vm` ZK mode falls back to
   pointer-link-ZK and AND rows for the same ports [R `sem_vm.rs` imports, rg].
7. **The spine does not bind coprocessor configuration [R/I].** `bind` absorbs the layout descriptor, target, PCS params, statement and root
   (`slab.rs:197-203`); `run` absorbs only a counter. Whether a coprocessor's public parameters (wiring lists, link hosts/targets, word
   systems) are in the transcript is each coprocessor's obligation ("Must absorb everything `verify` does", `slab.rs:100`); `slab_circuit`
   covers it by absorbing the `SLBC` digest. I did not check the other coprocessors' binding [not reached].
8. **Security level is chosen per call, default asymmetric [R].** Transparent spine: `BinTarget::Qrom128` default in `dsig-agg`.
   Hiding spine: `BinZkProfile::Everyday80` default (80 bits QROM at t = 2^40); `Standard128` opt-in (128 at t = 2^64). No file sums coprocessor
   Schwartz-Zippel errors with the opening's [I]; each module states its own in its header with different counting conventions (some
   per-`|E|` terms, Lean bounds per variable weaker than the paper by `Q - 1`, `PointerLinkBatch.lean:17-19`).
9. **Stale documentation [R].** `PointerLinkSound.lean:25-39` describes the Rust coin order as the attackable one; the Rust was fixed
   (`pointer_link.rs:810-818`). Lean docs and transcript labels name `crates/dsig-spine` (`ZkSpine.lean:7`, `Spine/Wiring.lean:6,14`,
   `Spine/Circuit.lean:10,21`, labels in `slab.rs`, `zk.rs`, `wiring.rs`, `binext_mul.rs`, `self_shout.rs`); the crate is `dsig-slab`. Labels
   are wire-format and renaming them changes every proof's bytes [I]. `lib.rs:39-41` is accurate about what `spine_sound` does not model.
10. **Application code inside coprocessor modules [R].** `word_ops.rs` carries ChaCha20 layout and witness filling and the `WPRG` bundle
    loader; `intmul.rs` carries Poly1305; `channel.rs` exports the ragged grand product as free functions. Three Lean-emitted circuit formats
    land in this crate (`SLBC` in `slab_circuit.rs`, `WPRG` in `word_ops.rs`, the gate text table in `circuit.rs`) [R].
11. **Load-bearing hypotheses in the Lean seams [R].** `SlabPiopSound` models the Rust lowering by reading it (`SlabPlan.Lowers`), with
    coprocessor soundness as `contract`; `SlabExtractorBridge` composes through `SlabPiopCompilation` (a relation between two semantics, not
    extracted); `claim_batch_sound`, `shift_check_sound` take the honest sum-check partial sums as hypotheses tied at both ends. The tooth
    `tooth_missing_pubIoWords_prefix_breaks_sat_extraction` and `mul_upper_pin_load_bearing` show those pins matter.
12. **Mid-edit.** `lean/Dsig/Spine/Batch.lean` (opening model, affine fold) was changing during the survey; theorem names after line ~1300
    may have moved [R git status].
