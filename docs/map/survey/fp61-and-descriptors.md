# Survey: the `Fp61` proof system and the descriptor pipeline

- Commit read: `95298427` (branch `main`), working tree on 2026-12-11. Paths below are relative to
  `/Users/ember/dev/dregg-winter-workshop/dsig-v2/` unless they start with another top-level
  directory of the workshop.
- Surveyor area: `fp61-and-descriptors`.
- Mid-edit on disk while reading (other lanes): `lean/Dsig/Spine/Batch.lean` modified and
  `lean/Dsig/ConcreteSecurity/BinPcsAffine.lean` untracked (binary lane, not read);
  `crates/dsig-sheetpan/*` modified (not my area). Nothing in my crates was dirty.
- Changed on 2026-12-10/11 inside my area: Rust only in `dsig-vulkan` (`gkr.rs`, `cpu.rs`,
  `lib.rs`, `tests/differential.rs`, follow-on of the Keccak-GKR RMFE change `0fec8af8`); Lean
  `Piop/{KeccakRmfe,BitVecReducer,Ext5Field,PiopKat,PiopZkKat,PiopZkEvalChecks,PiopZkSoundMain,SlabExtractorBridge,PointerLinkParts}`,
  `Compiler/{FutamuraSlabEmit,SlabPiopSound}`, `Emit/*Falsifiers*`, `Emit/Dcbor.lean` (linear-time
  decode), `ConcreteSecurity/{BinPcsPlan,BinPcsShipped,Audit}` and `lean-real` (toolchain move to
  Lean `v4.37.0-rc2`, axiom checks relaxed to a subset of the standard three) [R: `git log --since=2026-12-09`].
  The prime-field Rust stack itself (`dsig-piop`, `dsig-whir`, `dsig-hypergraph`, `dsig-realcrypto`,
  `dsig-certs`, `dsig-calltree`, `dsig-dark-coord`, `dsig-circle-p256`) did not change in those two days.

What was read, and how:

- **Whole**: every crate manifest in the area (dependency and feature sections) and the reverse
  dependency map over every `Cargo.toml` in the workshop; `README.md`, `GROUNDING.md`;
  `notes/theorem-chain.md` lines 1-122 (action list, summary, cross-cutting gaps) and its outline;
  every module header (`//!` block) of every `src/*.rs` in `dsig-piop`, `dsig-whir`,
  `dsig-ring-switch`, `dsig-calltree`, `dsig-hypergraph` (the eight prover modules), `dsig-catena`,
  `dsig-circle-p256`, `dsig-realcrypto`, `dsig-certs`, `dsig-satkat`, `dsig-dark-coord` (main
  modules), `dsig-vulkan`; every module header of `lean/Dsig/Compiler/**`, `lean/Dsig/Category/*`,
  `lean/Dsig/Ir/*`, `lean/Dsig/Piop/*` (pointer-link files skipped as instructed);
  `lean/Dsig/ConcreteSecurity/{Whir,WhirShipped,SecurityTier}.lean` headers and theorem lists;
  all of `lean-arklib/` and `lean-real/` (headers, theorem lists, lakefiles, toolchains, manifests).
- **By signature** (`pub fn/struct/enum/const` lists): `dsig-piop/src/{zk,zk/unified,zk/ring71_tail,ir,ir/loader,oracle}.rs`,
  all of `dsig-whir/src`, `dsig-ring-switch/src`, `dsig-calltree/src`, `dsig-circle-p256/src`,
  `dsig-realcrypto/src`.
- **Bodies read in part**: `dsig-piop/src/zk.rs:44-80, 196-225, 340-420, 1630-1680`;
  `dsig-whir/src/params.rs:1-72`, `schedule.rs:83-135, 869-900`, `plans.rs:100-160`;
  `dsig-piop/src/ir.rs:95-106`; `dsig-piop/tests/law1_ast_gate.rs` (tables and header);
  `dsig-circle-p256/src/{quad_gkr.rs:181-200, ecdsa.rs` grep for `QuadEntry`};
  `dsig-slab/src/piop.rs:1-40`, `dsig-slab/src/ext5.rs` header (the seam from the binary side);
  `lean/Dsig/ConcreteSecurity/SecurityTier.lean:140-165`; `lean/Main.lean` emitter target list.
- **Not reached**: `lean/Dsig/Emit/**` beyond file names, theorem names and the headers quoted by
  Rust; `lean/Dsig/Hypergraph/*` beyond `OpticSound.lean`'s header and theorem grep; the bodies of
  the provers (`zk.rs` 3845 lines, `unified.rs`, `pair.rs`, `pancake_catena_weld.rs` 4145 lines,
  `gr128_flow_fba.rs` 5484 lines, `dark_fba.rs`, `ecdsa.rs`); `dsig-certs` beyond headers;
  `notes/theorem-chain.md` beyond line 122; `notes/law1-inventory.md`; `lean/Dsig/Crypto/*`
  except `CircleP256.lean`'s header (the binary lane owns most of `Crypto/`).

Local names used throughout (defined once here):

- **`Fp61`**: the prime `p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`. It is **not** the Mersenne prime
  `2^61 - 1`. **`Ext5`** (also called `E`) is `Fp61[X]/(X^5 - X - 5)`, `|E| ~ 2^304.94`.
- **Descriptor**: a constraint system authored in Lean as a `CanonicalDescriptor`, serialised to
  canonical dCBOR (`.dsig.cbor`) and pinned by `TurboSHAKE256(bytes, 0x21, 32)`.
- **`Sat` / `SatEval`**: the Lean satisfaction relation of a descriptor; `SatEval` adds its
  polynomial "eval checks". Neither covers `keccakCalls`.
- **Law #1**: "relations are authored in Lean" (`GROUNDING.md`), enforced in Rust by a lint,
  `crates/dsig-piop/tests/law1_ast_gate.rs`.
- **SLBC**: the binary slab's circuit format (`SlabCircuit`, magic `SLBC`), also authored in
  `lean/Dsig/Compiler/`.
- **Binary slab**: the other proof system (`dsig-binfield`, `dsig-slab`; `GF(2^64)` tables,
  `GF(2^320)` challenges, `BinPcs` opening). Called `dsig-spine` before 2026-12-07 (crate deleted
  `97c85194`); several documents still use the old name.

---

## 1. Constructions

### 1.1 The field `Fp61` and its extension `Ext5`

- **What**: base field for every commitment in this family and challenge field `Ext5` for every
  sumcheck and opening point.
- **Where**: `crates/dsig-field/src/{fp.rs, ext5.rs, field.rs}` (crate header `dsig-field/src/lib.rs:1-11`,
  `#![no_std]`-capable) [R]. Shared by both proof systems and by ~35 crates across the workshop
  (reverse-dependency scan) [R].
- **Layer**: field. **Proof system**: `Fp61` family (also used inside the binary family's bridges).
- **Interface**: `Fp`, `Ext5`; canonical encodings 8 bytes / 40 bytes (`dsig-whir/src/proof.rs:1-5`) [R].
- **Security**: `|E| >= 2^304.942` is what every calculator credits (`dsig-whir/src/schedule.rs` header) [R].
- **Lean**: `Dsig.Piop.Core` (`p61_isPrime`, `Fp61` ops, `LawfulField`; `lean/Dsig/Piop/Core.lean:1-20`);
  `Dsig.Piop.Ext5Field.irreducible_m5` (Ben-Or certificate, `lean/Dsig/Piop/Ext5Field.lean`);
  `Dsig.Piop.SparseMvIntPoly` (the `Ext5` model of `dsig-field/src/ext5.rs`);
  `Dsig.Piop.BitVecReducer` (three reducers mod `p61`, including the Rust `rustReduce122` and an
  hfhss RTL reducer, exact below `firstFailure`; changed 2026-12-10). `lean-real/DsigReal/WhirUD.lean:35`
  and `lean-arklib/DsigArk/Field.lean:65` each prove `fieldP_prime` again with Mathlib [R].
  These are models Rust mirrors by hand, except `BitVecReducer`, which transcribes the Rust function.
- **Overlaps**: `dsig-vulkan/src/m61_gemm.rs` works modulo the Mersenne `M61 = 2^61 - 1` (header) [R]:
  a different prime with a near-identical name, used by `hfhss/crates/dark-3pc-core/src/mpc/gemm_m61.rs` [R].
- **State**: stable.

### 1.2 Shared hashing, Merkle trees, transcript, Libra masks, Poseidon2 (from `dsig-field`)

- **What**: TurboSHAKE256 400-bit Merkle trees (`dsig_field::merkle`), Fiat-Shamir `Transcript`,
  `XofRng`, Libra univariate-sum sumcheck masking (`dsig_field::libra`, header quoted at
  `dsig-field/src/libra.rs:1-20`), width-16 Poseidon2 over `Fp61` (`dsig_field::poseidon2`).
- **Layer**: hash/Merkle and claim-reduction helpers. **Proof system**: `Fp61` (Merkle and transcript also
  used by the binary side).
- **Interface**: Libra: commit a mask `G = sum g_i(X_i)`, send `S_G`, run sumcheck on `F + rho G`,
  reveal `g_i(r_i)` as ordinary multilinear claims on committed cells [R libra.rs header].
- **Lean**: Libra masked sumcheck simulator bijection at fixed coins,
  `Dsig.Crypto.HalfDimRingSwitch.libra_masked_sumcheck_simulator_bijection` (cited at
  `dsig-piop/src/zk.rs:6-8`) [R citation, theorem not opened].
- **Used by**: `dsig-piop` zk, `dsig-ring-switch`, `dsig-hypergraph` zk adjoint, `dsig-dark-coord` proof [R imports].
- **Overlaps**: Poseidon2 has a second implementation, `crates/dsig-dark-coord/src/poseidon2.rs`
  (header: same width-16, `x^3`, `R_F=8`, `R_P=22`, constants checked against Lean
  `Dsig.Emit.Guardrail.permute`) while `dsig-calltree/src/commit.rs:13` uses
  `dsig_field::poseidon2::compress` [R]. Char-2 masking is a separate design in
  `dsig-ring-switch/src/bitz_zk.rs` ("Libra refuses characteristic two") [R].

### 1.3 WHIR polynomial commitment (single commitment)

- **What**: multilinear WHIR (ACFY24) over `Fp61` with `Ext5` points; commits base-field hypercube
  tables, opens at points of `E^n` [R `dsig-whir/src/lib.rs:1-15`].
- **Where**: `crates/dsig-whir/src/{prover.rs (540), verifier.rs (586), domain.rs, sumcheck.rs, merkle.rs, stack.rs, proof.rs}`;
  `commit`, `commit_os`, `open`, `verify`, `verify_rounds_with_round0`,
  `verify_claims_and_rounds_with_round0`; types `WhirParams`, `Commitment`, `WhirProof`,
  `ProverState`; `stack_columns`/`stacked_point` put `c` columns in one table [R]. ~9.1k lines.
- **Layer**: commitment+opening. **Proof system**: `Fp61` with WHIR.
- **Interface**: in: `&[Fp]` evaluations; claims `(point in Ext5^n, value)`; a `Transcript`. Out:
  `Commitment` (50-byte root), `WhirProof`. Strict canonical byte encoding, rejects trailing bytes [R proof.rs header].
- **Security**: hiding mode (`zk.rs`): blinded oracle `Z = f + X^N B`, mask line `g = Fold + beta R`;
  statistical HVZK argued in prose (Lemmas A-D) with `Pr[not Good] ~ 2^-240`; "Not covered: more
  than one opening of the same commitment ..., malicious verifiers, quantum Fiat-Shamir programming"
  [R `dsig-whir/src/zk.rs` header]. Soundness numbers from the calculator (1.5).
- **Lean**: hiding: none ("The hiding of `dsig-whir`: not stated in Lean", `dsig-piop/src/zk.rs:11`) [R].
  Soundness: only the schedule arithmetic (1.5); no model of the WHIR verifier (`WhirShipped.lean`
  header: "no definition connects them to the WHIR verifier of `crates/dsig-whir/src/verifier.rs`") [R].
- **Used by**: `dsig-piop` (zk mode, `zk.rs:61-62`), `dsig-ring-switch`, `dsig-hypergraph`
  (every commitment, `lib.rs` last line), `dsig-dark-coord` (uses internals: `domain`, `merkle`,
  `sumcheck`, `verify_claims_and_rounds_with_round0` from `proof.rs`), `dsig-lattice-pcs`,
  `dsig-agg/src/symphony_tick.rs`, `aikwua-telemetry`, `panzk-passkey` (manifest) [R grep].
  Optional GPU path `dsig-whir/src/gpu.rs` (`--features vulkan`, "bit-identical to CPU") [R].
- **Overlaps**: `BinPcs` (binary slab) is the binary-field counterpart; Circle-BaseFold (1.24) is a
  third PCS family; `dsig-dark-coord`'s "combined-leaf collaborative WHIR" reassembles WHIR from its
  internals (`proof.rs` header) [R].
- **State**: no change 12-10/11. `crates/dsig-whir/src/bin/whir_bench.rs` deleted since 12-05 [R diff].

### 1.4 WHIR shared-rounds / staggered opening (`pair`) and Round-0 primitives

- **What**: opens two (or three, with a split-batch remainder `rem`) commitments of possibly unequal
  sizes through one combined oracle `G(b,x) = (1-b) f_A(x) + b g_B(x)` [R `pair.rs` header].
  `round0.rs`: a single hiding Round-0 for hybrid tails (WHIR Round-0 + a non-Merkle algebraic tail) [R].
- **Where**: `dsig-whir/src/pair.rs` (1562), `pair/degree_cap.rs`, `round0.rs` (488);
  `open_pair`, `open_pair_with_rem`, `verify_pair`, `verify_pair_with_rem`, `PairParams::{shipped, staggered, staggered_for_tier, staggered_with_grinding_for_tier}`,
  `round0_params`, `prove_round0`, `verify_round0_opening` [R].
- **Layer**: commitment+opening. **Proof system**: `Fp61` WHIR.
- **Interface**: same claims as 1.3, two or three commitments.
- **Security**: `PairParams::staggered_for_tier` computes a schedule at run time and caches it in a
  `Mutex<HashMap>` keyed by `(n_a, n_b, n_rem, grind, tier)` (`pair.rs:139-169`) [R].
- **Lean**: `WhirShipped.shippedPairs` covers the table `PAIR_PLANS` (equal sizes, `n` = 8..30);
  the staggered three-commitment schedules have no Lean lines: the only two were the linked `F_p`
  P-256 shapes in `lean/Dsig/Crypto/JointP256Opening.lean`, deleted with that descriptor (b606afdc2).
- **Used by**: `dsig-piop` `WhirPlan::Pair` "whenever `psi` exists" (`zk.rs:411-418`) [R]; that is every
  hiding-mode descriptor with a bus.
- **State**: see observation O3 (runtime-computed schedules outside the Lean pin).

### 1.5 WHIR soundness calculator, shipped plans, security tiers

- **What**: from `(num_vars, fold, regime, target, zk)` to a schedule with every round-by-round error
  term, QROM/ROM levels at `2^64` queries, proof-size bound [R `schedule.rs` header].
- **Where**: `dsig-whir/src/schedule.rs` (2066), `plans.rs` (`PLANS`, `PAIR_PLANS`, generated by
  `examples/plan_table`), `params.rs` (`SecurityTier`, `WhirParams::{new, for_tier, with_regime, optimized, ...}`) [R].
- **Layer**: commitment+opening (parameters). **Proof system**: `Fp61` WHIR.
- **Security**: regimes `UniqueDecoding` (BCIKS20 Thm 1.4), `Johnson` (BCIKS20 1.5 / BCGM25 L9.3),
  `JohnsonLinear` (DKT26 ePrint 2026/2056 Thm 5.12, "machine-checked" via ArkLib `a5aa267`), `ChaiFan`
  (cited only, never chosen) (`schedule.rs:83-130`) [R]. Shipped `PLANS`: unique decoding at small and
  largest `n`, Johnson-linear in between, all with 16-bit grinding (`plans.rs:100-115`) [R].
  Tiers: `Everyday80` (>= 80-bit QROM at `2^40` quantum queries, `eps_RBR <= 2^-168`, >= 104-bit ROM)
  and `Standard128` (>= 128-bit QROM at `2^64`, >= 200-bit ROM) (`params.rs:5-66`) [R].
  `Schedule::for_tier` reuses the `Standard128` plan's domains and folds and recomputes queries at
  `config_target_bits() = 32.01` for `Everyday80` (`schedule.rs:869-888`) [R].
- **Lean**: `Dsig.ConcreteSecurity.Whir` (exact-fraction transcription of the calculator; `check`
  decided by kernel), `WhirShipped` (`shippedUD_rbr/qrom/rom`, `shippedJL_*`, `shippedPairs*`,
  negative checks such as `shipped_one_fewer_query_fails`, `shipped_envelope_fails_at_129_bits`),
  `SecurityTier` (`tier_rbr_le`, `tier_qrom_and_rom_le`, `everyday80ZkRows_terms_le`, rows for
  `n = 8..20`, zk only) [R headers and theorem lists]. Named hypotheses (uninterpreted
  `Unmodelled` fields): `BCIKS20_Thm1_4_UniqueDecoding`, `BCIKS20_Thm1_5_Johnson`,
  `DKT26_Thm5_12_JohnsonLinear_Preprint`, `ACFY24_Thm5_2_RbrTerms`, `ProofOfWork_RbrTerms_AsAnalysed`,
  `CDHZ25_QromEnvelope`, `RomEnvelope_AsStated` (`Whir.lean` header) [R]. These are about a
  transcription of the calculator, checked line-for-line by `dsig-whir/tests/lean_concrete_security.rs`
  (descriptor lines compared, including `rbr_sixteenths`) [R].
  Side trees discharge some named hypotheses with Mathlib (1.6).
- **Used by**: every WHIR user. **Overlaps**: `BinPcsPlan`/`BinPcsShipped` are the binary analogue
  (changed 2026-12-11 by the binary lane) [R git log].
- **State**: doc/code disagreement on the default tier, see O6.

### 1.6 `lean-real` and `lean-arklib` (side Lean packages)

- **What**: Mathlib-dependent proofs kept out of `lean/` so that `lake build Dsig` stays Mathlib-free
  (`lean-real/lakefile.toml` comment) [R]. Both `require dsig` from `../lean` [R].
- **Where**: `lean-real/DsigReal/{ReedSolomon (310), WhirUD (180), WhirJohnson (148), Audit (207)}.lean`,
  toolchain `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`. `lean-arklib/DsigArk/{Field (87), Johnson (252), JL (315), Axioms (44)}.lean`,
  toolchain `v4.33.1`, requires ArkLib `a5aa2677` [R].
- **Layer**: commitment+opening (proximity theory). **Proof system**: `Fp61` WHIR.
- **Interface / content**: `lean-real`: RS codes over a field, `eq_of_close`, the Johnson bound
  `johnson`, `badChallenges_card_le` under `BCIKS20_Thm4_1` (a named hypothesis about defined objects),
  `ud_of_BCIKS20_Thm4_1` (proves `BCIKS20_Thm1_4_UniqueDecoding` for the RS interpretation),
  `shippedUD_*_rs`, `rsList_johnson`, `shippedJL_*_rs` (still assuming
  `DKT26_Thm5_12_JohnsonLinearMca_Preprint`). `lean-arklib`: `arkMca_le_jlCodeMca` from ArkLib's
  `ReedSolomon.johnson_lineMCA_probability`, `arkList_johnson`, `arkModel_DKT26`,
  `shippedJL_rbr_ark`/`qrom`/`rom`, `shippedPairsJL_*_ark`; axioms pinned to the standard three
  (`DsigArk/Axioms.lean`) [R].
- **What still assumed**: `ACFY24_Thm5_2_RbrTerms`, `ProofOfWork_RbrTerms_AsAnalysed`,
  `PairRbrTerms_AsAnalysed`, `PairProofOfWork_RbrTerms_AsAnalysed`, `CDHZ25_QromEnvelope`,
  `RomEnvelope_AsStated` ("no model of the WHIR verifier ... defines `rbr`, `qrom` or `rom`",
  `DsigArk/JL.lean` header) [R].
- **Used by**: nothing imports them; they are leaves [R: lakefiles]. The `Regime::JohnsonLinear`
  doc in Rust cites the ArkLib proof (`schedule.rs:88-93`) [R].
- **State**: `lean-real` moved to `v4.37.0-rc2` on 2026-12-10 (`12b5d01f`). `lean-arklib` stays on
  `v4.33.1` while it builds `../lean`, which is now `v4.37.0-rc2` (`lean/lean-toolchain`) [R]; whether
  `dsig` still builds under `v4.33.1` is unknown [I]. Comments in `lean-arklib/lakefile.toml` and
  `DsigArk/Johnson.lean` still say `lean-real` is on `v4.36.0` [R stale]. The two packages state the
  JL agreement event differently (ArkLib's `IsMCA` vs `ReedSolomon.badChallenges`) and do not
  identify them (`WhirJohnson.lean` header) [R].

### 1.7 Descriptor IR and pinned dCBOR loader

- **What**: the constraint format of this family. Tables of committed, public, preprocessed columns;
  `poly_gates`, `logup_pulls`, `linmem_buses`, `before_bounds`, `keccak_gkr_calls`, `eval_checks`,
  optional `second_phase` [R `dsig-piop/src/lib.rs:12-19`].
- **Where**: `dsig-piop/src/ir.rs` (947), `ir/loader.rs` (703); `PiopDescriptor::from_canonical_dcbor(bytes, pin)`
  is the only constructor (private fields); `DCBOR_PIN_DOMAIN = 0x21`; `MAX_BYTES = 2^24`;
  `canonical_dcbor_without(bytes, drop)` for weakened descriptors (satkat) [R].
- **Layer**: constraint format. **Proof system**: `Fp61`.
- **Interface**: bytes + caller-supplied 32-byte pin -> validated `PiopDescriptor`. Rust mirrors Lean
  bounds `maxTupleArity`, `maxPullSources`, `maxBuses`, `evalDegreeMax` as constants with doc links
  (`loader.rs` header) [R].
- **Lean**: `Dsig.Ir.UnifiedSatAndDcbor` (`CanonicalDescriptor`, `validateDescriptor`, `Sat`,
  `checkSatBool_iff_sat`, `decodeDescriptorBytes_encodeDescriptorBytes`), `Dsig.Ir.SatFast`
  (`checkSatBool_eq_fast`, `csimp`), `Dsig.Ir.ValidateFast` (`validateDescriptor_of_fastValidate`),
  `Dsig.Ir.EvalCheck` (`SatEval`), `Dsig.Ir.SecondPhase` (`SatAt`, `phaseMerge`), `Dsig.Ir.LogUpBridge`,
  `Dsig.Ir.IntReflect` [R headers]. These are the spec; Rust's loader and interpreter are not proved to
  refine them (theorem-chain gap 2, `notes/theorem-chain.md:76-79`) [R]. The bytes are equal by pin
  and `lake exe dsig-emit --check` [R GROUNDING].
- **Used by**: every descriptor crate (`dsig-realcrypto`, `dsig-certs`, `dsig-agg`, `dsig-calltree`,
  `dsig-dark-coord` tape loader, `dsig-slab/src/piop.rs`, `aikwua-telemetry`, `keygate-broker`,
  `panzk-passkey/src/json.rs` reads preprocessed columns) [R grep].
- **Overlaps**: SLBC (1.21) is the binary family's constraint format, emitted by the same
  `dsig-emit`; `dsig-dark-coord`'s `R1csTape` (`ClearingR1csEmit`) is a third Lean-emitted format
  read by its own loader `tape_loader.rs` [R]; `dsig-hypergraph` loads Lean-emitted hypergraph bundles
  (not descriptors) through `open_hypergraph/loader.rs` [R].

### 1.8 Plain PIOP (`prove` / `verify`, `_deferring`)

- **What**: interactive-oracle proof that a witness satisfies a descriptor, ending in evaluation
  claims. Per table, gates batched by `gamma` into one `eq(tau,x)`-weighted zerocheck; every bus is a
  fractional-sum identity proved by batched LogUp-GKR (Papini-Haboeck), checked inverse-free
  (`N = 0, D != 0`) [R `lib.rs:21-33`, `logup.rs` header].
- **Where**: `dsig-piop/src/{prover.rs, verifier.rs, protocol.rs, logup.rs, sumcheck.rs, oracle.rs, proof.rs, witness.rs}` (~1.6k);
  `prove`, `prove_deferring`, `verify`, `verify_deferring`; `trait Oracle`, `IdealOracle`,
  `Claims { commitments, eval claims, keccak }`, `EvalClaim`, `KeccakObligation`, `Proof` (40-byte
  `Ext5` messages, length-prefixed commitment blobs) [R].
- **Layer**: claim reduction. **Proof system**: `Fp61` PIOP; the commitment is pluggable.
- **Interface**: in: `Witness` + `Transcript`. Out: `Proof` + `Claims`: list of
  `MLE(column)(point) = value` with `point in Ext5^n` little-endian, plus Keccak obligations. A
  `_deferring` variant treats chosen public columns as committed, returning claims for them
  ("sound only against a binding of those columns that `t` absorbed before this call") [R prover/verifier headers].
  Guarantee meaningful only after (a) claims are discharged by a binding commitment, (b) every Keccak
  obligation is discharged ("Accepting a proof with `keccak` non-empty and not discharging it is unsound", `oracle.rs`) [R].
- **Lean**: `Dsig.Piop.Verifier.interactive` (`PiopVerifier.lean`: the Rust `verify_deferring`
  step for step over an abstract channel); `zerocheck_sound` (`PiopSound.lean:669`);
  `piop_sound` (`PiopSoundSat.lean:1306`: `¬ Sat d pub C` bounds the accepting runs whose claims hold
  on `C`); `piop_sound_phase2`, `piop_extract_phase2` (`PiopSoundPhase2.lean:70`); bus soundness in
  `PiopSoundBus`, `PiopSoundGkr`, `PiopSoundBal`; falsifiers `PiopSoundFalsifiers`,
  `PiopSoundBusFalsifiers`; Fiat-Shamir channel `PiopFs.fsChan` used only by the differential KAT
  `PiopKat.lean` against the Rust verifier [R headers]. Hypotheses: `FpHom ι`,
  `validateDescriptor d = .ok ()`, claims hold on `C` (that is, an ideal PCS). Interactive model;
  FS not mechanised (GROUNDING L2) [R]. The model is "total where the Rust is not" on unvalidated
  descriptors (`PiopVerifier.lean` header) [R].
- **Used by**: `dsig-slab/src/piop.rs` (`prove_deferring`/`verify_deferring` with `SlabOracle`,
  `:358, :414`) -> `panzk-zkvm` SHA-256 (`ShaProof::Fp`, `panzk/crates/panzk-zkvm/src/lib.rs:242-246, 855`)
  and `panzk-xorand/examples/sha256.rs` [R]; `dsig-satkat` (IdealOracle discharge) [R].
- **Overlaps**: hiding mode 1.9 reruns the same relation with masking; the binary slab's own
  coprocessors (`WordAndZkCo`, `SelfShoutZkCo`) do the same jobs for SLBC.
- **State**: theorem-chain gap 1 ("No Lean statement exists" for `verify accepts ⇒ Sat`) is now
  closed for the interactive model by `piop_sound`; the summary table at `notes/theorem-chain.md:58-66`
  still says "verifier half missing" [R both]; the action list row 3 is updated [R].

### 1.9 Hiding PIOP (`prove_zk` / `verify_zk_*`, two-phase)

- **What**: the same relation with Libra-masked sumchecks, hypercube column blinding
  (`m = max(n+2, 5)` variables), committed blinded denominator inverses `psi` per group of bus terms
  and one global masked channel sumcheck; WHIR hiding openings; optional second phase whose challenge
  is drawn after absorbing caller bytes (another proof's commitment) [R `zk.rs:1-58`].
- **Where**: `dsig-piop/src/zk.rs` (3845); `prove_zk`, `prove_zk_with_tier`, `prove_zk_os*`,
  `commit_zk`, `commit_zk_with_target`, `ZkCommitted::draw_phase2`, `ZkPhase2::finish`,
  `verify_zk_closed[_with_tier]`, `verify_zk_open[_with_tier]` (returns `KeccakPending`, which panics
  on drop if obligations remain, `zk.rs:196-199`), `verify_zk2_*`, `verify_zk_unopened` (claims only);
  `ZkPiopProof`, `WhirOpenings::{Separate, Pair, Ring71Tail}`, `psi_group_size`, `PSI_GROUP_SIZES = [4,2,1]` [R].
- **Layer**: claim reduction (+ PCS binding). **Proof system**: `Fp61` + WHIR.
- **Interface**: in: `Witness`, `XofRng`, `Transcript`, tier. Out: `ZkPiopProof` (self-contained,
  WHIR openings inside) + Keccak obligations. Verifier: `PublicInputs` + proof -> `Ok` or pending obligations.
- **Security**: tier selects WHIR schedule; schedule descriptor is absorbed, so a proof made under one
  tier fails under the other (`zk.rs:207-210`) [R]. Defaults: see O6.
- **Lean**: soundness: `Dsig.Piop.ZkVerifier` (`PiopZkVerifier.lean`, `zInteractive`, the Rust
  `verify_zk` up to openings), `piop_zk_sound` (`PiopZkSoundMain.lean:3486`), `piop_zk_extract`
  (`:3554`), `piop_zk_sound_phase2` (`:4011`), against `SatEval` / `SatEvalAt`; `PiopZkGroup`,
  `PiopZkEvalChecks`, `PiopZkFs` + `PiopZkKat` (differential vs `verify_zk_unopened`) [R headers].
  Model scope: `n + 2` blinded variables, "matching `zk.rs` directly for all tables with `log_rows ≥ 3`"
  (`PiopZkSoundMain.lean` header) [R]. GROUNDING L1 records the mismatch on small tables and that some
  generated parity vectors are accepted by Rust and rejected by Lean [R]. Zero knowledge: "**no composed
  zero-knowledge theorem exists**" (`zk.rs:3`); column blinding and blinded inverses have "no theorem"
  (`zk.rs:9-10`) [R].
- **Used by** (production paths): `dsig-agg/src/guardrail_envelope.rs` -> `keygate-broker/src/guardrail.rs`
  (`ZkPiopProof`); `aikwua-telemetry/src/state_chain.rs` (`prove_zk`, `verify_zk_closed_with_tier`);
  `dsig-calltree/src/calltree.rs:432,474`; `dsig-certs` circuits; `dsig-realcrypto` circuits
  (their only callers are tests, examples and `dsig-satkat`; see O8) [R grep].
- **Overlaps**: `dsig-hypergraph`'s masked reverse-adjoint prover (1.17) and `dsig-dark-coord`'s
  Spartan prover (1.27) are two more hiding `Fp61` provers with their own Libra use and WHIR wiring.
- **State**: `zk.rs:15` and theorem-chain gap 1 are stale for soundness in the interactive model; the
  `sha256_circuit.rs` and `mldsa65_circuit.rs` headers still say PIOP soundness "is not mechanised in
  Lean" (`dsig-realcrypto/src/sha256_circuit.rs:13-16`) [R stale].

### 1.10 Unified linked two-phase mode (wire magics `ZKU1` / `ZKU2`) and the `Ring71` tail

- **What**: a second hiding prover path, selected automatically for any descriptor with
  `supports_unified_linked()` (joint phase-2 opening, no Keccak calls, gate degree <= 3;
  `ir.rs:97-103`): one unified Libra sumcheck, adaptive blinding, `(4+1)` Kronecker `psi` opening,
  nested `EvalCollapse`, a 61-bit packed codec (`zk/unified.rs` header) [R]. Default target
  `LinkedTailTarget::Qrom128` closes with staggered WHIR (`ZKU1`); opt-in `ClassicalHeuristicFs`
  closes WHIR Round-0 with a `Ring71` + outer-committed LaBRADOR tail from `dsig-lattice-pcs` (`ZKU2`),
  documented "NOT 128-bit QROM" (`zk.rs:382-396`, `zk/ring71_tail.rs:1-24`) [R].
- **Where**: `dsig-piop/src/zk/unified.rs` (2315), `zk/ring71_tail.rs` (493); `UnifiedLinkedProof`,
  `CollapseProof`, `Ring71TailProof`, `LINKED_PSI_GROUP = 13`, grinding 24/16 bits [R].
- **Layer**: claim reduction + commitment. **Proof system**: `Fp61` WHIR; `ZKU2` mixes in `Ring71` lattice.
- **Lean**: none for the unified path: no file under `lean/Dsig/Piop/` mentions `unified`,
  `EvalCollapse` or `ZKU1` [R grep].
- **Used by**: no pinned descriptor since the linked `F_p` P-256 descriptor (`p256_ecdsa_a_linked`,
  `dsig-realcrypto/src/p256_link.rs`) was retired (b606afdc2). Its own loader test plants a
  synthetic non-P-256 descriptor that qualifies (`ir/loader/tests.rs:386`) [R].
- **State**: see O4.

### 1.11 Keccak obligations (the PIOP's external seam)

- **What**: `keccak_gkr_calls` in a descriptor name bit-table boundaries (`2048` rows per instance,
  rows `1600..2048` zero) whose permutation relation the PIOP does not check; verifiers return them
  as `KeccakObligation`s [R `oracle.rs` header, `ir.rs:829`].
- **Discharged by**: `IdealOracle::keccak_relation` (tests/satkat) or a Keccak-GKR proof
  (`dsig-keccak-gkr`, binary) through `dsig_ring_switch::seam::verify_keccak_hvzk_via_ring_switch` or
  `prove_keccak_bitz` [R `seam.rs`]. `dsig-slab/src/piop.rs:38-40` refuses descriptors with Keccak calls [R].
- **Lean**: `Sat` has no Keccak conjunct (`PiopSoundSat.lean` header) [R].
- **State**: ML-DSA-65 moved its nine permutations into the descriptor (`kf`, `kpin`, `kpout`
  tables; "The descriptor has no coprocessor call, so `Sat` is the whole relation",
  `mldsa65_circuit.rs:11-16`) [R]; README still says its "`KeccakPermutationRelation` discharge
  remains open" (`README.md` Assumptions) [R]. Which statement holds for the `mlDsa65` (non-K)
  descriptor was not checked [I].

### 1.12 Ring switching over WHIR (`prove_ring_switch`)

- **What**: for a bit vector `b` committed once in hiding WHIR over `Fp61`, prove both `b~(r_p) = v_p`
  over `Ext5` and `sum b_i eq_bin(r_bin, i) = v_bin` over `BinExt = GF(2^64)[Y]/(Y^5+Y^2+1)` (i.e. a
  `GF(2^320)` MLE value) with `O(320 sqrt N)` verifier [R `dsig-ring-switch/src/lib.rs:1-19`].
- **Where**: `dsig-ring-switch/src/{prover.rs, verifier.rs, params.rs, tables.rs, libra.rs}`;
  `commit_bits[_os]`, `prove_ring_switch[_os]`, `verify_ring_switch`, `verify_ring_switch_piop`;
  `RingSwitchParams`, `WitnessCommitment(WhirCommitment)`, `RingSwitchProof` [R].
- **Layer**: claim reduction (cross-characteristic). **Proof system**: both (commitment in `Fp61` WHIR,
  claim also in `GF(2^320)`).
- **Interface**: in: bits, `r_p in Ext5^L`, `r_bin in BinExt^L`. Out: both values plus WHIR claims.
- **Security**: WHIR schedule `with_regime(n, JohnsonLinear, true)` (`WhirShipped.shippedJLRegime`
  "opened by `dsig-ring-switch`") [R]. HVZK "by construction"; Lean has fixed-coin bijections
  `libra_masked_sumcheck_simulator_bijection`, `coupled_libra_bridge_affine_bijection`; composition not
  mechanised (`lib.rs:11-17`) [R].
- **Used by**: `dsig-agg/src/symphony_tick.rs:56` (imports `CoupledSumcheckProof` etc.) [R];
  `seam.rs` consumers (1.14). Not used by `dsig-slab` [R grep].
- **Overlaps**: BitZ bridge (1.13) does the same crossing in the other direction (commit in binary,
  claim in `Ext5`).

### 1.13 BitZ bridge and `GF(2^320)` grand-product GKR (`bitz_bridge`, `bitz_gkr`)

- **What**: bits committed once in binary `BinPcs`; an `Ext5` claim `bits~(r_p) = v_p` becomes masked
  integer column sums proved "in the exponent" of a generator of `GF(2^320)^*` by batched grand-product
  GKRs; returns one `GF(2^320)` claim on the same commitment for the caller's single opening (ePrint
  2026/2141) [R `bitz_bridge.rs:1-40`].
- **Where**: `dsig-ring-switch/src/bitz_bridge.rs` (1526), `bitz_bridge/{sparse_gkr.rs (2033), zk.rs, zk_leaf.rs}`,
  `bitz_gkr.rs` (1207), `bitz_zk.rs` (design note, 320); `GENERATOR`, `ORDER_FACTORS`, `g_pow`,
  `BitzProof`, `BitzParams`, `ZkGrandProductProof`, `ZkGpLayer` [R].
- **Layer**: claim reduction (cross-characteristic). **Proof system**: binary slab (`GF(2^320)`),
  consuming `Fp61`/`Ext5` claims.
- **Security**: integer identities exact because values stay below the order of `g` (`p < (2^320-1)/l1`
  with ~250 bits slack) [R]. ZK: only the masked integer round has a Lean bound,
  `Dsig.Crypto.BitzMaskedRound.bitz_masked_round_abort_distance`; "The composed bridge is **not**
  HVZK" in this module (`bitz_bridge.rs` header); `bitz_zk.rs` documents a composed design with
  `Dsig.Crypto.BitzZkBridge.bridge_zk_composition` and `BitzZkHvzk.bridge_hvzk` under stated
  hypotheses (Dia25 Lemma 4.4, good coins, ideal commitments, no FS) [R]. Module claims are
  inconsistent with each other about whether a ZK bridge exists (lib.rs: "none of them is wired into
  `bitz_bridge`"; but `bitz_bridge/zk.rs`, `zk_leaf.rs` exist and changed since 12-05) [R files, I which is current].
- **Used by**: `dsig-slab/src/{ext5.rs, piop.rs:40, intmul.rs:42-43, channel.rs:59, slab_circuit.rs:42}` [R].
  Note `dsig-slab` imports the generic grand-product GKR and `GF(2^320)` generator from this crate for
  its own coprocessors (`intmul`, `slab_circuit`, `channel`) [R], so the binary slab depends on the
  crate named for the crossing.
- **State**: modified since 12-05 (`sparse_gkr.rs` +1004/-, `zk_leaf.rs` 400) but not on 12-10/11 [R diff].

### 1.14 Seam verifiers (`seam.rs`)

- **What**: `verify_keccak_hvzk_via_ring_switch` discharges a Keccak-GKR `BoundaryClaim` by a
  ring-switch opening of the `Fp61` commitment; `prove_/verify_dual_committed_seam` binds an `Fp61`
  commitment `C_p` and a binary commitment `C_bin` to the same bit vector by agreeing at `r_seam`
  drawn after both are absorbed (`log_n / 2^320`); `prove_/verify_keccak_bitz` shares a `BinPcs`
  opening between BitZ and a Keccak-GKR [R `seam.rs` header, signatures].
- **Layer**: claim reduction / wrap. **Proof system**: both.
- **Used by**: tests `dsig-ring-switch/tests/seam.rs`; `dsig-slab/src/lib.rs:35` cites
  `prove_keccak_bitz` as the pattern [R]. Production callers of `verify_dual_committed_seam` not found [I, grep of `dsig_ring_switch::` callers].

### 1.15 Region IR and its three compilers

- **What**: the open region hypergraph IR (`Region`: word nodes with Pancake 64-bit wrapping
  semantics, `Gamma`, `Theta`, `Embed`/`Narrow`, `Box` holding an `Fp61` hypergraph) and three
  lowerings of it, each to a different proof system:
  1. `Dsig.Compiler.RegionDescriptor.compileRegionW` -> an `Fp61` `CanonicalDescriptor`
     (one row per word; `compileRegionW_sound` `WordCompile.lean:752`, `compileRegion_sound`
     `Compile.lean:71` wraps it, `compileRegion_complete`, `compileRegion_valid`; bit-gate twin
     `compileRegionBit` kept) [R headers]. Hypotheses: `IsWord`/`WordBackendOk`, cost `<= 2^24`.
     This is the panzk "path A" link 6A (`notes/theorem-chain.md:318`) [R].
  2. `Dsig.Hypergraph.Weld.lowerChecked` (`lean/Dsig/Hypergraph/WeldCheck.lean:319`,
     `lowerChecked_sound`) -> an `OpenHypergraph` proved by `Optic + Shout` (1.17-1.18), called from
     Rust via `dsigc` (`pancake_catena_weld.rs` header) [R]. Words limited to `<= 59` bits [R].
  3. `Dsig.Compiler.WRegion` / `CatenaLower` (`lowerCatenaToWRegion_sound`, `CatenaLower.lean:417`)
     and `FutamuraWordMembrane` -> `FutamuraSlabEmit` -> SLBC (binary slab), exact 64-bit words [R headers].
- **Where (Lean)**: `lean/Dsig/Compiler/RegionDescriptor/*` (~6.1k), `PanCatenaWeld.lean` (1823),
  `WRegion.lean` (1485), `CatenaLower.lean` (2649), `FutamuraWordMembrane.lean` (2030),
  `FutamuraSlabEmit.lean` (4207, changed 12-10). Rust: `dsig-hypergraph/src/pancake_catena_weld.rs`
  (4145; Pancake parser, `pan_to_region`, `prove_region`, `verify_region`, `emit_pancake_source`),
  `dsig-catena/src/{bridge.rs, lean.rs, umem_program.rs}` [R].
- **Layer**: compiler/frontend. **Proof system**: targets all of `Fp61` descriptor PIOP, `Fp61`
  hypergraph prover, binary slab.
- **Lean status**: the Rust `Region::eval` is checked against Lean `URegion.run` only by examples on
  pinned regions (`Dsig.Compiler.CatenaRegions`, generated by `dsig-catena/tests/lean_regions.rs`) [R].
- **Overlaps**: three back ends for one IR; also `Dsig.Compiler.Rvsdg`, `LcnfToRvsdg`,
  `MultiBackendPiop` (one-hot read checker, Prony power sums, a row-SIS bound and sparse CCS over `Fp61`; its backend plan and bit-cost crossover, which were definitions unfolded by their own theorems, were deleted 2026-12-17; Lean-only, no Rust consumer found) [R statements, I consumer].
- **State**: `dsig-catena/src/lib.rs:20-36` still describes a Rust `lower` with `softfloat.rs`; neither
  file exists (`ls crates/dsig-catena/src` = `bridge.rs lean.rs lib.rs sources.rs umem_program.rs`) [R].

### 1.16 `dsig-catena`: upstream Catena kernels to regions

- **What**: runs the real `catena-lang` compiler (git `dfad8743`), takes `report.unpacked_products`,
  sends them as dCBOR to `dsigc serve`, gets back Lean-lowered `WRegion` / `Weld.Region`; caches
  lowerings by `program_digest` + name in a pin bundle [R `lib.rs`, `bridge.rs` headers].
- **Where**: `crates/dsig-catena` (~4.7k incl. tests); `CatenaProgram::compile`, `catena_to_region`,
  `catena_to_wregion`, `eval_wregion`, `region_pin_key`, `catena_umem_program` [R].
- **Layer**: compiler/frontend. **Proof system**: feeds 1.15 back ends 2 and 3.
- **Used by**: no crate depends on `dsig-catena` (reverse-dependency scan) [R]; its outputs reach
  `panzk-zkvm` as pinned bundles through `dsig_hypergraph::dsigc::KERNEL_PINS_CBOR` [R `kernel_receipt.rs` header, I path].
- **State**: Law #1 `OPEN_MOVES = []` (`law1_ast_gate.rs:309-311`) [R]; `GROUNDING.md` still lists
  `OPEN_MOVES` as "1 file, 9 sites: `dsig-catena/src/lower.rs`" [R stale].

### 1.17 Open hypergraphs and the reverse-adjoint (optic) sumcheck prover

- **What**: a separate `Fp61` proof system. A functional hypergraph `f` is proved by running the
  reverse pass on a random cotangent: linear ops move the claim, each layer's bilinear monomials get one
  degree-3 sumcheck, inputs reduced to one WHIR opening; only inputs are committed [R `optic_adjoint.rs` header].
  `prove_optic_adjoint_zk` is the masked variant over caller-held hiding WHIR tables.
- **Where**: `dsig-hypergraph/src/{open_hypergraph.rs (1374), open_hypergraph/loader.rs, optic_adjoint.rs (921), reverse_ad_grad.rs, chained_training.rs (793)}`;
  `OpenHypergraph`, `Op`, `QTerm`, `prove_optic_adjoint`, `verify_optic_adjoint`, `AdjointProof` [R].
- **Layer**: relation/coprocessor + claim reduction. **Proof system**: `Fp61` + WHIR (not `dsig-piop`;
  `dsig-hypergraph` does not depend on `dsig-piop`, manifest) [R].
- **Lean**: `Dsig.Hypergraph.OpticSound.toOptic_vjp` (the optic functor is the transposed Jacobian),
  `Dsig.Category.HypergraphOptic.mulLayer_sumcheck_soundness[_fp61]` (`:1524-1550`, one layer),
  `Dsig.Hypergraph.Extract.extractNet_certified` [R]. No theorem about `verify_optic_adjoint` or its
  composition (no Lean file names it; grep) [R grep]. ZK argument in prose only ("not mechanized",
  `veiled_region.rs` header) [R].
- **Used by**: 1.18-1.20 and `panzk-zkvm` (`bushel_host.rs`, `zkml_oracle.rs`, `catena_umem.rs`,
  `agent_continuation.rs`) [R grep]; `dsig-lattice-pcs`, `dragons-breath-condenser` (manifest) [R].
- **Overlaps**: the descriptor PIOP proves the same kind of statement with committed columns; the
  GKR-style "commit only inputs" approach is also Circle-P256's Quad-GKR (1.25).

### 1.18 Shout lookups over `Fp61` and `Optic + Shout`

- **What**: read-only memory checking with `d`-dimensional virtual one-hot addresses (Setty-Thaler-Wahby);
  `{0,1}` indicator columns committed in WHIR over `Fp61`; `prove_optic_with_shout` cuts
  `Op::Lookup` edges and binds the input commitment and the Shout commitment at a random seam point
  [R `shout_lookup.rs`, `optic_shout.rs` headers].
- **Where**: `dsig-hypergraph/src/shout_lookup.rs` (677), `optic_shout.rs` (723) [R].
- **Layer**: relation/coprocessor. **Proof system**: `Fp61` + WHIR.
- **Lean**: `Dsig.Compiler.MultiBackendPiop.shoutOneHotRead_sound` (`:178`) about a model [R].
- **Used by**: weld regions (8-bit-limb range checks into one 256-entry table), `kernel_receipt`,
  `panzk-zkvm/src/zkml_oracle.rs` (`verify_optic_with_shout`) [R].
- **Overlaps**: `dsig-piop` LogUp pulls (same job, different argument); binary `SelfShoutZkCo` /
  "Binary Shout" in the slab (same argument family, other field). The header says "WHIR over a prime
  field has no ring-switching reduction ... it is not done here" (`shout_lookup.rs`), although
  `dsig-ring-switch` exists [R both].

### 1.19 Veiled regions, `Umem` ports, carried commitments

- **What**: `umem_ports`: a region kernel bound to ROM/RAM pages by coeffect-typed ports, proved as one
  `Optic + Shout` step with public page images. `veiled_region`: the same with pages behind hiding WHIR
  commitments (`CarriedCommitment`: each post-page committed twice, one opened now, one carried with a
  pending claim) [R headers].
- **Where**: `dsig-hypergraph/src/umem_ports.rs` (614), `veiled_region.rs` (972), `coeffects.rs` (767) [R].
- **Layer**: machine (memory) / host protocol. **Proof system**: `Fp61` + WHIR.
- **Lean**: `Dsig.Compiler.Coeffects` for the grading [R]; none for veiled soundness/ZK ("not mechanized,
  it assumes one opening per commitment, and the lowering to one-hot selectors is written in Rust, not
  emitted by the Lean compiler", `veiled_region.rs` header) [R].
- **Used by**: `panzk-zkvm/src/catena_umem.rs` [R]; `dsig-catena/src/umem_program.rs` [R].
- **Overlaps**: binary `Twist` memory (`dsig-twist`) and `sem_vm` ports on the binary side [I].
- **State**: Law #1 concern, see O9.

### 1.20 Kernel receipts, chained training, Ternary Bonsai

- **What**: `HypergraphComputeReceipt` (one `Optic+Shout+WHIR` proof bound to a kernel digest and caller
  context, plus a `CoeffectCertificate`); `ChainedLearningReceipt` (K SGD steps over hiding weight
  commitments); `ternary_bonsai`: self-adjoint Hadamard-1024 + ternary optic prover for one 27B model
  shape [R headers].
- **Where**: `dsig-hypergraph/src/{kernel_receipt.rs (529), chained_training.rs, ternary_bonsai.rs (1223), dsigc.rs (463)}` [R].
- **Layer**: program/statement. **Proof system**: `Fp61` + WHIR.
- **Used by**: `panzk-zkvm` (`agent_continuation.rs`, `bushel_host`, `zkml_oracle.rs`) [R].

### 1.21 SLBC circuit format and its Lean (binary family, authored in this area's directory)

- **What**: the binary slab's constraint format: `SlabWordAndRow`, `SlabIntMul64Row`, `ShoutTableDecl`/
  `ShoutReadRow`, uniform row blocks; encoder/decoder with roundtrip proof [R `SlabCircuit.lean`,
  `SlabCircuitCodec.lean` headers].
- **Where**: `lean/Dsig/Compiler/{SlabCircuit (434), SlabCircuitCodec (603), SlabCircuitKat, SlabDsl (649), SlabGadgets, SlabKeccak (736), SlabPiopSound (758), UniformRowBlockSound (1635), FutamuraSlabEmit}`;
  `lean/Dsig/Piop/SlabExtractorBridge.lean`; `lean/Dsig/Category/BlindedPortSlabEmit.lean` [R].
- **Layer**: constraint format. **Proof system**: binary slab.
- **Lean**: `decodeSlabCircuitSlbc_encode`; `slabClaimsHold_implies_slabCircuitSat`
  (`SlabPiopSound.lean:583`, four coprocessor relations => `SlabCircuit.Sat`);
  `SlabExtractorBridge` composes `piop_zk_extract` with it through an interface `SlabPiopCompilation`
  that is assumed per circuit, with falsifier `tooth_missing_pubIoWords_prefix_breaks_sat_extraction`
  (`:153`) [R]. Note this bridge reuses the `Fp61` hiding-PIOP extractor's acceptance threshold for a
  binary circuit (header) [R]; how a slab proof is a `piop_zk` run was not read [I].
- **Used by**: `dsig-slab/src/slab_circuit.rs` loader; `dsig-certs` SLBC apps (1.23) [R].
- **Overlaps**: the `Fp61` descriptor (1.7) is the parallel format; both come out of `lake exe dsig-emit`
  (`lean/Main.lean:133-222`) [R].

### 1.22 Lean-emitted application descriptors in `dsig-realcrypto`

- **What**: HVZK proofs of standard relations as pinned descriptors, Rust fills columns by name:
  SHA-256 compression (`compileSha256CompressDescriptor 7`, 128 rows); AES-128-GCM tag (`aes128GcmDescriptor m`)
  and GCTR with selective disclosure (`aes128GcmPtDescriptor m n`); P-256 ECDSA (`p256EcdsaDescriptor`,
  `p256ModmulDescriptor`, layouts `LAYOUT`, `LAYOUT_A`, `LAYOUT_A_SHARED`); ML-DSA-65 verify
  (`mlDsa65DescriptorK`, with in-descriptor Keccak-f) and its residue variant [R module headers].
- **Where**: `dsig-realcrypto/src/{sha256_circuit.rs, aes128_gcm_circuit.rs (985), p256_ecdsa_circuit.rs (1082), mldsa65_circuit.rs (1021), mldsa65_residue_circuit.rs, pinned.rs, proof_size.rs}`;
  Lean `lean/Dsig/Emit/{Sha256Compress*, Aes128Gcm*, P256*, P256/*, MlDsa*, MlDsa/*, RealCryptoDescriptors}.lean` [R names].
- **Layer**: program/statement. **Proof system**: `Fp61` hiding PIOP (1.9/1.10).
- **Lean**: `sha256Compress_sound_block`, `aes128GcmPtDescriptor_sound_key`, `mlDsa65K_sound_witness`,
  `p256Ecdsa_sound` (statements per `notes/theorem-chain.md` claim 2; not re-read) [R names from Rust headers].
  They conclude `Sat ⇒ relation`; composed with 1.9's `piop_zk_sound` only in the interactive ideal-PCS model [I].
- **Used by**: `sha256_circuit` by `panzk-zkvm`, `panzk-xorand`, `dsig-slab` (through `dsig_slab::piop`,
  i.e. proved on the binary slab) [R grep]; the others only by `dsig-realcrypto` tests/examples and
  `dsig-satkat` (O8) [R grep]. Native primitives (`sha256`, `p256_ecdsa`, `mldsa65`, `mlkem*`) are used
  widely (panzk, aikwua, identity, hfhss) [R].
- **Overlaps**: P-256 ECDSA is proved two ways: this `Fp61` descriptor (standalone) and the
  sidecar's Lean-emitted circuit over `F_{p256}` (1.25), which is the passkey's P-256 half; the
  passkey's binary half (VOLE-in-the-head) is tied to it by the MAC link [R `dsig-sidecar` headers].
  SHA-256: this descriptor over WHIR, the same descriptor over the binary slab, and `XorAnd`
  (`panzk-zkvm/src/lib.rs:242-246`) [R].

### 1.23 Certificate descriptors and checkers (`dsig-certs`)

- **What**: "angelic certificates": a witness synthesizer plus a checker mirroring a Lean checker
  definition for definition (`dsig-certs/src/lib.rs` table) [R]. Three kinds:
  - **on the `Fp61` descriptor PIOP**: `datalog`, `stratified`, `horn`, `linear` (heap machine),
    `farkas_circuit`, `tropical_circuit`, `lp_bound_circuit`, `nfa_absence` (bound to a 4-limb Poseidon2
    word commitment), `buchi_progress` [R headers, `dsig_piop::` imports];
  - **on the binary slab** (SLBC circuits via `dsig_slab::slab_circuit`): `ranked_reasons_zk`,
    `symbolic_bisim_zk` (added since 12-05) [R headers, `dsig_slab` uses];
  - **checkers only, no proof**: `reg_aut`, `lrat_farkas`, `atl_tropical`, `delta_spine`, `bisim`,
    `dpo_inet`, `tu_sos`, `rmfe`, `regex` [R headers].
- **Layer**: program/statement. **Proof system**: `Fp61` and binary, per module.
- **Lean**: soundness theorems as listed in `lib.rs` (e.g. `compileDatalogDescriptor_sound`,
  `compileStratDescriptor_sound`, `upgradeGateCircuit_sound`, `glSlabCircuit_sat_iff_isGlEquilibrium`) [R names].
  The checker mirrors are by-hand Rust transcriptions; the Lean models are not run against them except
  through satkat for descriptor-backed ones [I].
- **Used by**: `dsig-dark-coord` (`lrat_farkas::check_farkas_unsat` in `cce.rs`), `dsig-satkat` [R].
- **Overlaps**: the `Fp61` and SLBC versions of Datalog-like fixpoints coexist (Datalog/Strat on `Fp61`;
  ranked reasons/WFS on SLBC) [R].

### 1.24 `dsig-calltree`: call-tree receipts

- **What**: three-hop agent workflow receipt: an XMSS-signed transcript (salted public segments,
  Poseidon2-committed private segments); one HVZK proof for hop 1 (JSON automaton `DetVpa` with redacted
  spans bound in-circuit to the signed commitments); hop 2 a public dCBOR manifest checked by the
  Lean-emitted hedge automaton directly; hop 3 recomputed byte for byte; stratified Datalog authorization
  over public facts [R `lib.rs` and module headers].
- **Where**: `crates/dsig-calltree` (~4.2k incl. tests); `TranscriptSigner`, `prepare_calltree`,
  `prove_calltree_receipt`, `verify_calltree_receipt`, `Receipt` (`RECEIPT_VERSION = 3`),
  descriptors `calltree_json` (pin `5c5f9b93...`), `calltree_policy` (pin `737e5dd7...`) [R].
- **Layer**: host protocol. **Proof system**: `Fp61` hiding PIOP + XMSS from `dsig-agg` [R `calltree.rs:23`].
- **Lean**: `Dsig.CallTree.CallTree` (`callTreeJson_sound`, `callTreeJson_commit_sound`,
  `callTreePolicy_sat_iff`, `zkPackSegmentLimbs_inj`) and `Dsig.CallTree.Authorization`
  (`authorized_sound`); `calltree::authorize` checks the public clauses of `Authorized` by name.
- **Used by**: `dsig-satkat` only; demo `examples/agentic_calltree_demo.rs` [R].
- **State**: `exfil.rs` and `calltree_exfil.dsig.cbor` removed since 12-05 [R diff]. `net.rs` is
  plaintext loopback framing, not TLS (header) [R].

### 1.25 `dsig-sidecar` (native-field prover; a third proof system)

- **What**: native proof over `C(F_{p256})` (the circle group of the P-256 base field, 2-adicity 96):
  hiding one-round interleaved Circle-BaseFold PCS, ZK layered "Quad-GKR", a 3-repetition `GF(2^128)`
  MAC link by multiplicative sign encoding, and P-256 ECDSA (`e G + r Q - s R = O`) standalone and
  passkey-linked, over the Lean-emitted circuit `Dsig.Sidecar.P256.circuit`
  (`circuits/p256_ecdsa.qcir`). Linked proof of one signature (17b6a1a33): 83,319 B at
  `Everyday80`, 160,217 B at `Standard128`.
- **Where**: `crates/dsig-sidecar` (was `dsig-circle-p256`, ~13.6k): `basefold.rs` (`CircleBaseFoldParams`,
  `CircleP256Profile::{Everyday80, Standard128}`, `commit/open/verify`), `quad_gkr.rs` (`QuadProgram`,
  `prove/verify`), `mac_link.rs`, `linked.rs`, `p256.rs` (`P256Linked`, `P256LinkedProof`), `fp256.rs`.
  The hand-written `ecdsa.rs` (`CircleEcdsaLinked`) was deleted in 2329569fb.
- **Layer**: commitment+opening, claim reduction, relation, program. **Proof system**: Circle-BaseFold over
  `F_{p256}` (challenges `Fp256` or `Fp256Ext2`); not `Fp61` at all.
- **Security**: Everyday80: >= 80-bit QROM at `2^40`, BCIKS20 Johnson, `rho = 1/32`, grind 20, 73 queries;
  Standard128: 128-bit QROM, `Fp256Ext2` challenges, grind 22, 100 queries (`basefold.rs` header) [R].
  `basefold.rs` doc says `PAD_SLOTS = 1024` while the constant is `832` (`basefold.rs:35`) [R inconsistent].
- **Lean**: `lean/Dsig/Sidecar/P256.lean` (`p256Sidecar_sound`: the emitted circuit holding gives
  `Rel Q e r s`; FIPS 186-5 verification under the named group-law hypothesis `GroupLaw`, proved
  in the Mathlib project as `DsigReal.P256Group.groupLaw`, with `DsigReal.EcdsaSidecar.p256_verify`
  the hypothesis-free statement) and
  `lean/Dsig/Crypto/CircleP256.lean` (circle group law, `g96` order, sign encoding, deployed
  schedules); `tests/lean_concrete_security.rs` pins parameters against its `#guard_msgs`.
- **Used by**: `panzk-passkey/src/zk_passkey.rs` (`P256Linked::commit` / `verify`, `P256LinkedProof`,
  wire magic `PL02`): this is the passkey's P-256 half.
- **Overlaps**: 1.22's P-256 descriptor. The MAC challenge derivation (`panzk-passkey/mac/v2`) is
  implemented twice: `dsig-sidecar/src/mac_link.rs` and `panzk-passkey`'s `mac`; the `F_p` copy in
  `dsig-realcrypto/src/p256_link.rs` was deleted with the linked descriptor (b606afdc2).
  It uses `dsig_binfield::clmul::clmul_u64` (`mac_link.rs:9`) [R].

### 1.26 `dsig-satkat`: Lean/Rust satisfaction KATs

- **What**: for every pinned descriptor, honest witness and named mutations; Lean `dsig-satcheck`
  computes verdicts and failing constraints; Rust must agree, and the Lean-weakened descriptor must accept
  the mutation (`lib.rs:1-24`) [R].
- **Where**: `crates/dsig-satkat` (`src/{piop,agg,certs,realcrypto,calltree}.rs`, `kat/*.txt`,
  `tests/sat_kat.rs`, `bin/satkat-write.rs`); Lean `lean/SatCheck.lean`, `Dsig.Ir.SatFast` [R].
- **Layer**: verification harness. **Proof system**: `Fp61` descriptors only (dark-coord R1CS tapes,
  hypergraph bundles and SLBC circuits are not descriptors and not covered; theorem-chain row 12) [R].
- **State**: `kat/calltree.txt` lost 8 lines since 12-05 with the exfil removal [R diff].

### 1.27 `dsig-dark-coord`: collaborative Spartan + WHIR prover and dark coordination

- **What**: (a) a 3-custodian collaborative ZK prover over `Fp61` (two-stage Libra-masked Spartan
  sumcheck + "combined-leaf collaborative `dsig-whir`") for a Lean-emitted R1CS tape
  (`Dsig.DarkCoord.ClearingR1csEmit`) [R `proof.rs`, `tape_loader.rs` headers]; (b) replicated
  3-party MPC with abort against one active custodian (sacrificed triples, `active.rs`), `committee.rs`
  ring links; (c) applications: `dark_fba` (single-good batch auction), `dark_dispatch`, `cce`
  (coarse correlated equilibrium with Farkas lock), `gr128_flow_fba` (threshold RLWE over
  `GR(2^128,5)` with QuickSilver-style checks, 5484 lines, new since 12-05), `optcert/*` (LP certificates) [R headers].
- **Layer**: claim reduction + commitment (a), substrate (MPC) (b), program (c).
  **Proof system**: (a) `Fp61` + WHIR (schedules `Schedule::optimized(n, JohnsonLinear, 128, true)`,
  `WhirShipped.shippedJLOptimized`) [R]; `gr128_flow_fba` uses Galois-ring VOLE checks, not WHIR [R header].
- **Lean**: `Dsig.DarkCoord.*` (`FbaSound`, `DarkFbaSound`, `ClearingR1csEmit`, `CollabProverPrivacy`,
  `DispatchLocalSound`, ...) [R file list, not opened].
- **Used by**: `panzk/crates/panzk-zkvm/src/dark_batch.rs:28` (`dark_fba::{Epoch, Manifest, ...}`) [R].
- **Overlaps**: a third `Fp61` prover beside `dsig-piop` and the hypergraph prover; its own Poseidon2 (1.2);
  its own R1CS format (1.7). Law #1 `TAPE_HOME` exemption for `proof.rs`/`tape_loader.rs` [R gate].
- **State**: `shielded_fba.rs` (2959 lines) and `emit_shielded_fba.rs` deleted since 12-05 [R diff].

### 1.28 `dsig-vulkan`: GPU kernels

- **What**: raw-`dlopen` Vulkan runtime with kernels bit-identical to CPU code: Keccak-p traces, a
  `chi` sumcheck round, 400-bit Merkle trees, `Ring71` CRT/OuterLab71 commitments, WHIR LDE/fold, `GF(2^320)`
  sumcheck kernels, `GF(2)` WMMA Ligero encoding, Radix8-Ajtai, `M61` GEMM [R headers].
- **Layer**: substrate (acceleration). **Proof system**: both, plus lattice.
- **Used by**: `dsig-whir/src/gpu.rs`, `dsig-slab/src/{gpu.rs, bit_stream.rs}`, `dsig-lattice-pcs/src/gpu.rs`,
  `hfhss dark-3pc-core` [R]. Workspace provers default to CPU (README) [R].
- **State**: changed 2026-12-11: `gkr.rs`/`cpu.rs` now say the `chi` round kernel is for "the layer
  protocol as it was before its RMFE packing ... the prover no longer runs it" (`gkr.rs`, `cpu.rs` headers) [R]:
  a kept GPU port of a retired protocol.

### 1.29 Law #1 gate

- **What**: a `syn`/lexical lint scanning every crate under `crates/` for constraint authoring outside the
  IR home, with explicit exemption tables (`IR_HOME`, `TAPE_HOME`, `SCOPED_HOMES`, `AUTHORING_ALLOWLIST`, ...)
  [R `law1_ast_gate.rs:1-75`].
- **Layer**: enforcement. **Proof system**: n/a.
- **State**: "Known blind spots: ... a relation that exists only as specialized prover arithmetic ... has
  no shape to find" (`:63-67`) [R]. See O9.

### 1.30 Lean-only designs in this area (no Rust consumer found)

- `Dsig.Category.OpenPiop` (cospan composition of open modules, fractional-bus Kirchhoff laws),
  `Dsig.Category.BlindedPortZk` (two-prover blinded port composition with salted TurboSHAKE anchors,
  `blindedPort_compose_or_collision`) and `BlindedPortSlabEmit` (its SLBC leg, emitted to `dsig-slab`
  descriptors via `lean/Main.lean:166`) [R]. `Dsig.Compiler.{Rvsdg, LcnfToRvsdg, MultiBackendPiop,
  SlottedEgraph, ProofcellCatena, ZeroCopyParser}`: compiler designs; `SlottedEgraph` has a Rust twin
  `dsig-hypergraph/src/slotted_egraph.rs` (1537), `ZeroCopyParser` a Rust twin `zero_copy_parser.rs` [R].
  `ProofcellCatena.lean` header says "Lean `4.36.0`" [R stale]. `Dsig.Piop.{Twist*, KeccakRmfe,
  SparseSyndromeSketch, BatchedOpening}` sit in the `Piop` directory but are about binary crates
  (`dsig-twist`, `dsig-keccak-gkr`) or are standalone lemmas [R headers].

---

## 2. Composition

Edges, each with its seam.

1. **Lean emitter -> both constraint formats.** `lake exe dsig-emit` (`lean/Main.lean:133-222`) writes
   `.dsig.cbor` for `dsig-piop`, `dsig-agg`, `dsig-calltree`, `dsig-certs`, `dsig-realcrypto`,
   `dsig-dark-coord` (R1CS tape), `dsig-hypergraph` bundles, and `.slbc` for `dsig-slab`, `dsig-certs`,
   `dsig-sheetpan` [R]. Seam: file bytes + pin (`0x21` domain); `--check` compares bytes [R GROUNDING].
2. **Descriptor -> plain PIOP -> commitment.** `PiopDescriptor` -> `prove`/`verify` -> `Claims`
   (`EvalClaim` with `Ext5` points) -> an `Oracle` impl must discharge [R]. The Lean soundness
   (`piop_sound`) assumes the claims hold on the committed columns; any `Oracle` whose binding is weaker
   than that weakens the composite, and nothing connects a concrete `Oracle` to that hypothesis [I].
3. **Descriptor PIOP (`Fp61`) -> binary slab.** `dsig_slab::piop::{PiopMap, PiopProver, PiopVerifier}`
   maps each descriptor column to weighted bit columns of a slab segment, runs `dsig_piop::prove_deferring`
   with `SlabOracle`, groups claims by `(table, point)`, sends per-bit-column `Ext5` values, draws `r_c`
   (error `col_vars / |Ext5|`), and turns the result into one `GF(2^320)` table claim via the BitZ bridge
   (`dsig-slab/src/piop.rs:1-40`, `ext5.rs`) [R]. Shape crossing: `Ext5` claim on bits -> masked integer
   sums -> `GF(2^320)` claim joined to the slab's single `BinPcs` opening. Users: `panzk-zkvm` SHA-256
   (`ShaProof::Fp`), `panzk-xorand` example [R]. Not hiding: the plain PIOP is used, and BitZ's composed
   bridge is "not HVZK" (`bitz_bridge.rs` header) [R]; whether `panzk-zkvm` relies on hiding for this
   segment was not checked [I].
4. **`Fp61` commitment -> binary claims (ring switch).** `WitnessCommitment(WhirCommitment)` ->
   `prove_ring_switch` -> `(v_p in Ext5, v_bin in BinExt)` + WHIR claims [R]. Consumer: `dsig-agg`
   symphony tick [R]. `verify_keccak_hvzk_via_ring_switch` hands a Keccak-GKR `BoundaryClaim` to this route [R].
5. **Two commitments of one bit vector.** `verify_dual_committed_seam`: absorb `C_p` and `C_bin`, squeeze
   `r_seam`, both openings must give the same `v_bin`; the order of absorption is load-bearing
   (`seam.rs` header explains why) [R].
6. **Keccak obligations out of the PIOP.** `KeccakObligation { (table,column) in/out, instances }` ->
   `IdealOracle::keccak_relation` or a Keccak-GKR + ring switch/BitZ [R]. `verify_zk_closed` refuses to
   return while obligations remain; `KeccakPending` panics on drop if undischarged (`zk.rs:196-221`) [R].
   `Sat` does not contain the obligation [R].
7. **Hiding PIOP -> WHIR.** `zk.rs` chooses `WhirPlan::{Separate, Pair, Ring71Tail}` from the descriptor;
   prover and verifier derive it independently (`zk.rs:411-419`) [R]. Tier enters as the absorbed WHIR
   schedule descriptor [R]. The Lean soundness stops "up to its WHIR openings" (`PiopZkVerifier.lean`) [R];
   WHIR's own soundness is the calculator arithmetic under named hypotheses (1.5); WHIR hiding is not stated.
8. **Two-phase link.** `commit_zk` -> caller absorbs external bytes (e.g. VOLE or binary commitment) ->
   `draw_phase2` -> `finish`; verifier `verify_zk2_closed` with a `Phase2Values` callback computing
   second-phase public columns from the challenge [R `zk.rs:44-57, 226-280`]. Lean: `piop_sound_phase2`
   (first-phase columns fixed before `c`) [R]. Used by the P-256 MAC link: the binary half
   (VOLE-in-the-head) and the `Fp61` half committed the same 768 bits and checked MACs under challenges
   derived by TurboSHAKE from a link string. That `Fp61` half (`p256_link.rs`) was retired in b606afdc2;
   the passkey's P-256 half is the sidecar's linked proof (1.25). `dsig-piop`'s `phase2_parity` KAT
   still exercises the two-phase path.
9. **Region IR -> three back ends** (1.15): `compileRegionW` (`Fp61` descriptor), `lowerChecked`
   (`Fp61` hypergraph), `WRegion`/`FutamuraSlabEmit` (SLBC). Rust reaches the second and third only
   through `dsigc serve` or pinned bundles (`dsig-catena/src/bridge.rs` header) [R]. The weld back end
   limits words to 59 bits; `WRegion` is exact 64-bit (`WRegion.lean` header: "replaces the 59-bit
   `Fp61`-clipped word semantics") [R].
10. **SLBC <-> `Fp61` PIOP extraction in Lean.** `SlabExtractorBridge` composes `piop_zk_extract` (an
    `Fp61` hiding-PIOP theorem) with `slabClaimsHold_implies_slabCircuitSat` through the assumed
    per-circuit relation `SlabPiopCompilation` [R header]. The Rust slab does not run `dsig_piop::zk`
    for SLBC circuits [I: slab imports only `prove_deferring`/`verify_deferring` and BitZ], so what
    instantiates this composition in code is unclear [I].
11. **Hypergraph prover <- `dsig-piop`?** None. `dsig-hypergraph` depends on `dsig-field` and `dsig-whir`
    only (manifest) [R]: its claims go straight to WHIR, not through `Claims`/`Oracle`.
12. **Pinned P-256 schedules shared across crates.** None remain for `Fp61`: the two staggered schedules
    `JointP256Opening.lean` pinned were deleted with the linked descriptor (b606afdc2).
13. **Constants that must agree with no shared code**: MAC challenge derivation `panzk-passkey/mac/v2`
    (two copies, 1.25); Poseidon2 round constants (two Rust copies; dark-coord's checked against Lean
    `Dsig.Emit.Guardrail.permute`, `dsig-field`'s presumably too) [R/I]; `BinExt = GF(2^64)[Y]/(Y^5+Y^2+1)`
    appears in ring-switch (`lib.rs:6`) and as the `GR(2^128,5)` modulus in `gr128_flow_fba.rs` (header) [R];
    the `n + 2` vs `max(n+2,5)` blinding shape between Lean and Rust (1.9) [R].

### Which applications sit on which system

| application | proof system | evidence |
|---|---|---|
| keygate guardrail (`dsig-agg::guardrail_envelope`) | `Fp61` hiding PIOP | `keygate-broker/src/guardrail.rs:37` [R] |
| aikwua telemetry state chain | `Fp61` hiding PIOP, tiered | `aikwua-telemetry/src/state_chain.rs` [R] |
| calltree receipts | `Fp61` hiding PIOP | 1.24 |
| `dsig-certs` Datalog/Strat/Horn/Farkas/LP/tropical/NFA/Büchi | `Fp61` hiding PIOP | 1.23 |
| `dsig-certs` ranked reasons, symbolic bisim upgrade gate | binary slab (SLBC) | 1.23 |
| realcrypto AES-GCM, P-256, ML-DSA-65 descriptors | `Fp61` hiding PIOP; tests and satkat only | O8 |
| SHA-256 compression in panzk-zkvm | `Fp61` descriptor, plain PIOP on the binary slab via BitZ (or XorAnd) | edge 3 |
| panzk passkey | Circle-P256 (prime half) + VOLE-in-the-head (binary half) | 1.25 |
| panzk Catena/Umem kernels, zkml oracle, bushel host | `Fp61` hypergraph prover (Optic+Shout+WHIR) | 1.17-1.20 |
| dark FBA in panzk-zkvm | dark-coord MPC (+ its Spartan/WHIR prover) | 1.27 |
| symphony tick (`dsig-agg`) | ring switch over `Fp61` WHIR | 1.12 |

---

## 3. Observations

O1. **Three `Fp61` provers, one Lean soundness story.** `dsig-piop` (descriptor PIOP, `piop_sound` and
`piop_zk_sound` in Lean), `dsig-hypergraph` (reverse-adjoint optic sumcheck + Shout, only per-layer and
model lemmas), and `dsig-dark-coord` (Spartan over a Lean-emitted R1CS tape) each wire Libra and WHIR
themselves (1.9, 1.17, 1.27) [R]. They share field, Libra and WHIR, not the PIOP. The hypergraph prover
carries production panzk paths (Catena/Umem, zkml oracle) with no protocol-level soundness theorem [R grep].
Converging the hypergraph prover onto descriptors (the `compileRegionW` back end already exists for word
regions) or giving it a `Claims`-style seam is the natural candidate [I].

O2. **One region IR, three back ends with different word semantics.** 59-bit clipped (`lowerChecked`
weld), 64-bit word descriptor (`compileRegionW`, used by panzk path A), exact 64-bit SLBC (`WRegion`,
Futamura). Region evaluation is checked against Lean only by examples on pinned regions (1.15) [R].
Which back end each consumer uses is decided by which crate it calls, not by a cost model;
`MultiBackendPiop.lean` no longer describes a backend choice (deleted 2026-12-17: it was a counter with literal zeros); nothing in the tree prices or chooses a backend [R].

O3. **WHIR schedules that ship but are not pinned in Lean.** `Everyday80` is the documented default,
but Lean `SecurityTier.everyday80ZkRows` covers only `n = 8..20` with zk (`SecurityTier.lean:140-158`)
while `Schedule::for_tier` serves any `n` in `PLANS` and non-zk too (`schedule.rs:869-888`) [R]; the
staggered pair schedules used for every bus-carrying hiding descriptor are computed at run time
(`pair.rs:139-169`) and only two of them have Lean lines [R]. The `debug_assert!`s in `for_tier` are the
only check on those, and they vanish in release builds (`schedule.rs:885-886`) [R]. Lean `Whir.lean`
also says the Johnson-linear Lean bound and the `f64` value "agree on every pinned line ... which is
checked, not proved" [R].

O4. **The unified linked path is outside the Lean model and is selected by schema.** Any two-phase
descriptor with joint opening, degree <= 3 gates and no Keccak calls goes through `zk/unified.rs`
(2315 lines; `EvalCollapse`, Kronecker `psi`, 61-bit codec) [R `ir.rs:97-103`]; `PiopZkVerifier.lean`
models the non-unified verifier and no Lean file names the unified one [R grep]. So `piop_zk_sound` does
not describe the verifier that runs for the P-256 link. The `ZKU2` `Ring71` tail is explicitly below
the QROM target and is rejected by default verifiers [R], so it is a guarded, not a silent, weakening.

O5. **Many stale documents disagree with the code** (each read): `README.md` names `dsig-spine` (deleted
2026-12-07), `lean/Dsig/CondenserSlashSound.lean` and hypergraph condenser slashing (both deleted
2026-12-06), and says ML-DSA's Keccak discharge is open while `mldsa65_circuit.rs:11-16` says the
descriptor contains its permutations; `GROUNDING.md` lists `OPEN_MOVES` with `dsig-catena/src/lower.rs`
while the gate has `OPEN_MOVES = []`; `notes/theorem-chain.md` summary says no `verify ⇒ Sat` theorem
exists, while `piop_sound`/`piop_zk_sound` now exist; `dsig-catena/src/lib.rs` describes the deleted Rust
`lower`/`softfloat.rs`; `sha256_circuit.rs:13-16` says PIOP soundness is not mechanised; `basefold.rs`
doc `PAD_SLOTS = 1024` vs const `832`; `lean-arklib` comments name `lean-real` at `v4.36.0`;
`ProofcellCatena.lean` says Lean `4.36.0`.

O6. **Default tier contradicts itself.** `SecurityTier` derives `#[default] Everyday80` and every doc says
"`Everyday80` default" (`params.rs:5-17`), but `prove_zk`, `prove_zk_os` and `verify_zk_closed` hard-code
`SecurityTier::Standard128` (`zk.rs:204-205, 1641, 1662`) [R]. The two are mutually rejecting by design
(the schedule is absorbed), so a caller mixing `prove_zk` with a `*_with_tier(Default::default())`
verifier fails closed, but anyone reading "default" gets the wrong security level in prose [I].

O7. **The binary slab depends on the "ring switch" crate for its own core.** `dsig-slab` imports the
`GF(2^320)` grand-product GKR, generator and `g_pow` from `dsig_ring_switch::{bitz_gkr, bitz_bridge}`
for `intmul`, `slab_circuit` and `channel` (1.13) [R]. The crossing crate is thus a binary-family
library plus the WHIR-based ring switch, which only `dsig-agg` symphony tick uses [R]. Two cross-field
routes exist in opposite directions (WHIR-committed bits -> binary claim; BinPcs-committed bits ->
`Ext5` claim), with different ZK status [R].

O8. **Most realcrypto descriptor circuits have no production caller.** AES-GCM, P-256 ECDSA,
ML-DSA-65 and residue circuits are called only by `dsig-realcrypto` tests/examples and
`dsig-satkat` [R grep]; the deployed passkey uses the sidecar (1.25) instead, and
`aikwua` uses native `mldsa65` verification, not the circuit [R]. They are still the main load on the
unified/staggered WHIR code paths (O3, O4) [I].

O9. **Law #1 has one visible hole in my area** (the other, the Rust-assembled Circle-P256 ECDSA
template, closed in 2329569fb: the sidecar loads the Lean-emitted circuit). `veiled_region.rs` says its one-hot-selector lowering "is written in Rust, not
emitted by the Lean compiler", via `OpenHypergraph::lower_for_veil` (`open_hypergraph.rs:1035-1063`),
which is not among the `SCOPED_HOMES` items for that file (`law1_ast_gate.rs:141-170`) [R]. Both fit
the gate's documented blind spot ("specialized prover arithmetic") [R], so the gate passing is not
evidence about them [I].

O10. **Duplicate implementations that must stay equal with nothing checking them**: the passkey MAC
challenge derivation (three copies, no cross-test found) [R/I]; Poseidon2 in `dsig-field` and
`dsig-dark-coord` [R]; `Fp61`-prime proofs in three Lean packages (`Core.p61_isPrime`,
`DsigReal.fieldP_prime`, `DsigArk.fieldP_prime`) [R, harmless]; the RS/Johnson arguments repeated in
`lean-arklib/DsigArk/Johnson.lean` "because that package is on Lean v4.36.0 and this one on v4.33.1" [R].

O11. **`lean-arklib` may no longer build.** It is pinned to Lean `v4.33.1` and requires `dsig` at
`../lean`, which moved to `v4.37.0-rc2` on 2026-12-10 [R toolchains]; that commit touched `lean-real` but
not `lean-arklib` [R git log]. The `JohnsonLinear` regime's "proven" status in Rust
(`Regime::is_proven`, `schedule.rs:110-117`) rests on this package [R]. Not built here (read-only) [I].

O12. **ZK is per-component everywhere in this family.** `dsig-piop` zk: Libra bijection only, column
blinding and blinded inverses unproved, WHIR hiding unstated, composition unproved (`zk.rs:1-15`);
WHIR zk: prose lemmas, one opening per commitment assumed (`dsig-whir/src/zk.rs`); hypergraph veiled:
prose, one opening per commitment (`veiled_region.rs`); ring switch: by construction (1.12) [R]. The
"one opening per commitment" assumption is load-bearing for `CarriedCommitment` (opened once, carried
once) and for `dsig-piop` (anchor cells sent "only when it has no other claim", `zk.rs:357-360`) [R/I].

O13. **Vestigial GPU kernel.** `dsig-vulkan`'s `chi` round kernel and its CPU reference are kept for a
Keccak-GKR layer protocol the prover stopped running on 2026-12-11 (`gkr.rs`, `cpu.rs` headers) [R].

## Not reached

`lean/Dsig/Emit/**` statements (I relied on names and Rust headers); `lean/Dsig/Hypergraph/**` beyond
one header; `lean/Dsig/DarkCoord/**`, `lean/Dsig/CallTree/**`; prover bodies (`zk.rs`, `unified.rs`,
`pair.rs`, `pancake_catena_weld.rs`, `dark_fba.rs`, `gr128_flow_fba.rs`, `ecdsa.rs`); `notes/law1-inventory.md`;
`notes/theorem-chain.md` after line 122; whether `panzk-zkvm` needs hiding on its `ShaProof::Fp` segment;
`dsig-agg` (wiring, guardrail, symphony tick) beyond its import lines.
