# The semantic zkVM

A zkVM usually proves a CPU: a program counter, a fetch/decode table, a register file, and a
memory argument, with the source program reduced to an instruction trace. The machine described
here has none of the first three. Its instruction set is the *semantics of the source language*:
a Pancake/crepLang function is lowered to a region (single-entry, single-exit, RVSDG `γ` for a
conditional and `θ` for a loop), every operation is meant to be proved in the algebra where it
is cheapest, and all of those proofs speak about columns of **one committed bit table**. The
second clause is the design; section 3.3 says where the first slice falls short of it.

This document is written against the code in two repositories:

* `panzk` (this one): the Lean port of Pancake/crepLang, the verified compiler from a crepLang
  fragment to a dsig descriptor, the OpenTheory checker, and the vertical slice.
* [`dsig-v2`](https://github.com/emberian/dsig-v2): fields, commitments and provers. Paths below
  that begin with `crates/dsig-` or `lean/Dsig/` are in that repository.

Every component is marked **reused** (exists, cited by path), **new** (built for this machine,
cited by path) or **open** (not built; the text says what is missing). Section 9 is the chain of
theorems with the same marks.

## 1. The IR

### 1.1 Regions

The control skeleton is the region calculus that already exists twice:

* Lean, `lean/Dsig/Compiler/PanCatenaWeld.lean`: `Region : Nat → Nat → Type` with `prim`,
  `const`, `wire`, `seq`, `par`, `gamma`, `theta`, `lut`, `matVec`, `hadamard`, `optic`, and its
  denotation `Region.eval`. **Reused.**
* Rust, `crates/dsig-hypergraph/src/pancake_catena_weld.rs`: `Region { inputs, nodes, outputs }`
  with `Node::{Const, Word, Shift, Gamma, Theta, Embed, Narrow, Box}` and port types
  `Ty::{Word, Field, Index}`. **Reused.**

`γ` and `θ` are the only control. A `γ` runs both arms and selects; a `θ` is unrolled to its trip
count. There is no program counter because a region has no position to count: the proof is about
the region's wires, and the wires are fixed by the program text.

The compiler of this repository goes `FStmt` → `fragRegion` (`lean/PanZk/Compile/ToRegion.lean`)
→ `compileRegion` (`lean/Dsig/Compiler/RegionDescriptor/`) → a descriptor of boolean gates.
**Reused**, unchanged.

### 1.2 Exact machine types

A value of the IR has one of the following types. The third column is how many bits of the
committed table one value occupies; nothing else is ever committed for it.

| Type | Values | Committed bits |
| --- | --- | --- |
| `u8`, `u32`, `u64`, `u256` | machine integers | 8, 32, 64, 256 |
| `bytes n` | `n` bytes | `8 n` |
| `bool` | one bit | 1 |
| `Ram K` | `K` cells of 64 bits, read and written over time | section 4 |
| `Lut` | a public table | 0 (public) |
| `tensor` | `F_p` tensors of a `Box` | 61 per entry |

What exists: the compiler produces `u64` only (`Word` is `BitVec 64`, one wire per bit), with
4-limb little-endian `u256` arithmetic and modular reduction verified on top of it in
`lean/PanZk/Compile/AngelicCert.lean` and `crates/panzk-zkvm/src/angelic_cert.rs` (section 1.5).
`u32` and `bytes` appear in the slice as views of the same bit columns: the 32-bit words of
SHA-256 and the byte order of a `Ram` cell are index arithmetic in the wiring (section 3.2), not
new proof machinery; `LoadByte`/`StoreByte`/`Load32`/`Store32` are proved in `Subword.lean`.
Native standalone `u8` registers are not exercised. `Lut` (`Region.lut`, proved by
`crates/dsig-hypergraph/src/shout_lookup.rs`) and `tensor` (`Node::Box`, the optic prover) exist
but commit in WHIR over `F_p`; putting them on the bit table is the adapter of section 3.3
applied to their columns. **Open.**

### 1.3 Qualifiers: `pub` and `sec`

Every interface bit of a program (a bit of an input, of an output) is `pub` or `sec`.

* `pub`: the verifier knows the bit. It is a constant constraint of the wiring (section 3.2)
  on the bit's position in the table.
* `sec`: the bit is existentially quantified. It is committed and constrained only by the
  coprocessors that read it.

There is no separate public-input argument. The public column `pub` of a compiled descriptor
(`lean/Dsig/Compiler/RegionDescriptor/Descriptor.lean`) is proved as a committed bit column
(`dsig_piop::prove_deferring`), and the qualifier decides whether a row of it is pinned. The
statement proved is `∃ sec. program(pub, sec) = pub'`.

**Is `sec` hidden?** In the zero-knowledge slice, yes, in the sense and under the hypotheses of
section 2.1. `System::embedded_zk` (`crates/panzk-zkvm/src/zk.rs`) proves the same statement with
the same wiring, with every coprocessor in zero knowledge on the hiding spine:
- the program and each SHA-256 block as XOR-AND rows (`panzk_xorand::zk::XorAndZkCo`);
- the memory as Twist in zero knowledge (`dsig_spine::twist::TwistZkCo`);
- the wiring masked over the whole table.

The plain slice (`System::embedded_with`, both SHA-256 backends) is not zero-knowledge. There
`sec` means "not part of the statement": its `BinPcs` openings and the `F_p` backend's BitZ
bridge reveal linear views of the witness.

**What Lean says about it.** `compile_sound` is stated for a fully public column. The statement
needed here, "a public column that agrees with the statement on the pinned bits only, hence
`∃` the rest", is not yet a theorem; the compiler lane has it as a requested extension.
**Open** (owner: `panzk-vcompiler`).

### 1.4 `@witness` hints, `pub`/`sec` app-glue, and typed coprocessor FFI

`lean/PanZk/Zkvm/AppGlue.lean`, `lean/PanZk/Zkvm/CodecGlue.lean`, `crates/panzk-zkvm/src/app_glue.rs`,
`crates/panzk-zkvm/examples/zk_jwt_or_cose_glue.rs`, `crates/panzk-zkvm/tests/app_glue.rs`. **New.**

Pancake is the programmable application logic and glue around verified coprocessors and zero-copy
parsers — not a re-implementation of SHA or AEAD in Pancake loops.

* **Surface AST & verified lowering (`AppGlue.lean`):**
  - `Qual` (`pub` / `sec`), `VarDecl`, and zero-copy `SliceDecl` separate public statement inputs
    from secret registers and memory slices.
  - Angelic `@witness` blocks (`GlueStmt.witness dstVar guard`) allocate an unconstrained
    prover-filled register immediately guarded by a Pancake assertion accumulated into `resultVar`.
    `AppGlue.angelic_witness_sound` proves that any accepting externalized run (`ok = true`,
    `resultVar = 0`, handlers accepting) implies the existence of an angelic witness assignment
    `w_angelic : Nat → Word` satisfying every asserted predicate (`assertZero`, `assertEq`,
    `assertLt`, `witness` guards) and every typed coprocessor call. The negative falsifier
    `unguarded_angelic_witness_allows_forged_value` proves that omitting the guard admits forged
    witness values.
  - Typed coprocessor FFI (`CoprocKind`: `@sha256`, `@blake3`, `@chacha20_poly1305`, `@dfa`)
    exposes 1-line FFI calls over shared memory slices with Lean-checked call IDs, word counts, and
    XOR-AND wire-offset formulas (`sha256MsgWireOffset`, `blake3MsgWireOffset`,
    `chacha20PtWireOffset`) matching `crates/panzk-xorand`.
* **Reusable zero-copy dCBOR/COSE & JWT slice decoders (`CodecGlue.lean`, `app_glue.rs`):**
  - `coseGlueProg` (`cose_slice_glue_sound`) decodes a secret 77-byte ES256 `COSE_Key` || 32-byte
    blind in-place using 3 masked word assertions (`0` nonlinear glue rows!) composed with 1-line
    `@sha256` or `@blake3` FFI, lifting via `Cose.es256Key_iff` to `es256Key cose = some (beNat qx, beNat y)`.
  - `jwtGlueProg` (`jwt_claims_slice_glue_sound`) locates a public `M`-word claim substring inside a
    secret `N`-word (`8 N`-byte) zero-copy JWT payload using an angelic `@witness` word offset
    guarded by `wIdx < N - M + 1` and a branchless constant-time mux, composed with 1-line `@blake3`
    or `@sha256` FFI on the exact same slice. Negative falsifiers (`cose_tampered_alg_rejected`,
    `jwt_out_of_range_witness_offset_rejected`, and `tests/app_glue.rs`) confirm that tampered
    headers, claims, digests, tags, or out-of-range offsets are rejected.
* **Measured sub-second zero-knowledge app-glue (`examples/zk_jwt_or_cose_glue.rs`):**
  Compiled to a single unified XOR-AND circuit and proved in zero knowledge under `panzk-voleith`
  `Params::qrom_s()` (**128.66-bit post-quantum QROM ZK**, release build on x86-64 Linux):

| Zero-copy app-glue workload (`qrom-s`, 128.66 QROM bits) | Total rows (glue + coproc) | Compile | Prove | Verify | Proof size |
| --- | ---: | ---: | ---: | ---: | ---: |
| JWT claims slice (`128 B`, `@witness` offset + `@blake3`) | 26,401 (3,873 + 22,528) | 133.2 ms | 184.5 ms | 197.8 ms | 86.37 KB |
| dCBOR/COSE_Key ES256 (`109 B`, `@blake3`) | 22,528 (0 + 22,528) | 57.7 ms | 134.9 ms | 155.2 ms | 75.19 KB |
| dCBOR/COSE_Key ES256 (`109 B`, `@sha256`) | 46,592 (0 + 46,592) | 64.0 ms | 246.8 ms | 204.8 ms | 141.35 KB |
| ChaCha20-Poly1305 AEAD (`32 B` AAD + `64 B` PT, 1-line FFI) | 224,044 (0 + 224,044) | 319.7 ms | 978.2 ms | 810.9 ms | 624.32 KB |

### 1.5 Verified angelic `@witness` certificates & multi-word `u256` arithmetic

`lean/PanZk/Compile/AngelicCert.lean`, `crates/panzk-zkvm/src/angelic_cert.rs`,
`crates/panzk-zkvm/tests/angelic_certs.rs`, `crates/panzk-zkvm/examples/zk_angelic_certs.rs`. **New.**

Builds three composable, Lean-verified Pancake zkVM certificate primitives (`0 sorry`,
`0 native_decide`, `#guard_msgs`-pinned `[propext, Classical.choice, Quot.sound]`) wired directly
into `panzk-zkvm`'s `app_glue` XOR-AND + `panzk-voleith` prover and CakeML `Target A` dual-target
checks:

* **Multi-word `U256` arithmetic & angelic modular reduction (`U256AddGlue`, `U256ModWitnessGlue`):**
  - Exact 4-limb ripple-carry addition (`u256AddStmt_sound`), ripple-borrow subtraction and
    unsigned `<` comparison (`u256Sub_borrow_iff_lt`), and typed Twist-RAM `RecordLayout` views
    proved end-to-end through `TwistRam.twistRam_binary_sound` (`u256RecordAdd_twistRam_binary_sound`).
  - Angelic `@witness (q, r)` 256-bit modular reduction (`u256ModReduce_sound`) checking `r < M`
    and non-overflowing `q * M + r = x`, paired with negative falsifier
    `u256_mod_forged_remainder_ge_modulus_rejected`.
* **Overflow-guarded angelic `@farkas_cert` linear-infeasibility certificates (`FarkasCertGlue`):**
  - Self-contained integer Farkas lemma (`farkas_cert_infeasible`) composed with an overflow-free
    signed 64-bit Pancake checker over Twist RAM (`farkas_twistRam_binary_sound`), enforcing
    `y_i < 2^16`, `y^T A = 0`, and signed `y^T b <s 0`.
  - Negative falsifier `farkas_unbounded_witness_wraparound_forges_feasible_system` proves that
    omitting the `y_i < 2^16` range guard allows a cheating prover to forge `y^T A ≡ 0 (mod 2^64)`
    on a feasible system.
* **Parameterized angelic `@merkle_verify` inclusion proofs (`MerkleVerifyGlue`):**
  - Depth-`D` `AppGlue` program (`merkleVerifyProg`) over `@blake3` or `@sha256` with guarded
    direction bits `dir_d ∈ {0, 1}`, branchless constant-time conditional swap, and 1-line typed
    FFI per level (`merkle_verify_angelic_sound`, plus falsifier `merkle_flipped_direction_bit_rejected`).

Measured on Linux AMD EPYC-Milan (32 threads, `--release`, `target-cpu=native`,
`panzk-voleith` `Params::qrom_s()`, `tau = 14`, 128-bit QROM ZK,
`cargo run --release -p panzk-zkvm --example zk_angelic_certs`):

| Angelic certificate workload (`qrom-s`, 128-bit QROM) | Total rows | Claims | Prove (ms) | Verify (ms) | Proof size (B) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `u256_add` (4-limb ripple-carry) | 957 | 320 | 413.0 | 350.4 | 14,444 |
| `u256_mod_witness` (angelic `q, r`, `r < M`) | 43,565 | 704 | 837.8 | 871.4 | 88,906 |
| `farkas_cert` (`6 × 4` infeasible LP) | 1,590 | 704 | 406.5 | 335.3 | 15,547 |
| `merkle_d4_blake3` (depth 4, `@blake3`) | 46,328 | 2,560 | 749.8 | 747.6 | 93,395 |
| `merkle_d4_sha256` (depth 4, `@sha256`) | 187,640 | 3,584 | 1,917.4 | 1,947.1 | 339,811 |
| `merkle_d8_blake3` (depth 8, `@blake3`) | 92,656 | 4,864 | 1,252.5 | 1,063.9 | 174,058 |
| `merkle_d8_sha256` (depth 8, `@sha256`) | 375,280 | 6,912 | 3,327.6 | 3,526.4 | 667,410 |

## 2. The commitment spine

`crates/dsig-spine` in dsig-v2. **New.**

**One table.** A proof commits a single bit table `m : {0,1}^n → F_2` with `BinPcs`
(`crates/dsig-binfield/src/pcs.rs`, **reused**): one committed bit per bit, a 50-byte Merkle
root, and one opening that proves any number of claims `m~(z_i) = v_i` over `E = GF(2^320)`
together, batched by powers of a challenge.

**Layout.** `src/layout.rs`. The table is cut into *segments*, aligned sub-cubes. A claim
`(z, v)` on a segment is the claim `(z ‖ sel, v)` on the table, `sel` the segment's offset bits
as constants (`Layout::lift`; Lean `Dsig.Spine.mle_lift`).

**Protocol.** `src/spine.rs`, generalizing
`crates/dsig-ring-switch/src/seam.rs::prove_keccak_bitz`, which fixed two provers on a table
owned by the Keccak crate:

1. `SpineProver::commit`: the table is committed once; the layout, the statement and the root
   are absorbed.
2. `SpineProver::run(coprocessor)`, any number of times, on the same transcript. A coprocessor
   (`CoProver` / `CoVerifier`) writes its own messages and returns claims on the table.
3. `SpineProver::open`: one `pcs::open` for all claims.

`SpineVerifier` replays step 2 with each coprocessor's verifier and checks the one opening.

**Soundness of the batching.** `lean/Dsig/Spine/Batch.lean`. `batch_bad_challenges_le`: `K`
claims combined by powers of `η`, at least one false, combine to the true combination for at
most `K - 1` of any distinct challenges. `spine_sound`: if every coprocessor's relation follows
from its own claims being true of the table, and some relation fails, then at most `K - 1`
challenges make the opening's statement true. Teeth: adding claims without a challenge accepts
a false pair; the bound is attained; dropping the selector reads another segment. **Proved.**
Not proved there: that an accepted `BinPcs` proof establishes the combined statement (the
binding of the commitment and the soundness of its ring-switching and BaseFold phases).
**Open.**

### 2.1 The zero-knowledge spine

`crates/dsig-spine/src/zk.rs`, `crates/dsig-binfield/src/zk_bitpcs.rs`,
`lean/Dsig/Crypto/ZkBaseFold.lean`, `lean/Dsig/Crypto/ZkBitPcs.lean` (dsig-v2). **New.**

* **Hiding bit table.** `zk_bitpcs` commits a packed bit table and opens one claim; in the model
  of the Lean theorems below its view depends on the table only through the claim. The table's top variable is a blinding variable whose half holds
  uniform bits; each of the 64 ring-switch lanes is masked by its own blinding bits; the ring
  switch's linear query is opened by `zk_pcs`, the zero-knowledge BaseFold of Diamond's
  Construction 4.1 (built by the `dsig-realcrypto-zk` lane).
* **Masks.** Every sumcheck mask of a proof is drawn before the first challenge, kept in one
  `MaskBank` and committed with `zk_pcs`; every mask value a verifier reads is opened from it.
* **Claims** are hidden by blinding bits. A coprocessor's claim says which: its own segment's
  blinding rows (the regions of different claims must be disjoint sub-cubes), or the table's blinding half jointly
  with the final lanes. All claims are batched to one point by a masked sumcheck and opened once.
* **Run-time conditions.** Hiding needs each blinding coordinate to be nonzero and the `GF(2)`-span
  of the relevant `eq` values to be all of `GF(2^320)`. Both are computed, and a failing point is
  rejected, so the unproved bound on how rarely they fail (`bitz_zk.rs` §7, "Lemma S") costs
  completeness only.
* **Coprocessors with a zero-knowledge mode:** the gate circuit (an extra row variable of
  uniform blinding rows, the zero-check masked) and the wiring (masked over the whole table).

* **Zero-knowledge modes of the slice's coprocessors.**
  - *Gate circuit:* an extra row variable of uniform blinding rows; the zero-check is masked.
  - *Wiring:* masked over the whole table.
  - *XOR-AND rows,* used for the program and for SHA-256 (`crates/panzk-xorand/src/zk.rs`,
    panzk). A sub-cube of padding rows carries `a, b, c` on fresh random wires, so the revealed
    `a~, b~, c~` are hidden (a rank check at run time). The inner claim is hidden by a
    blinding half of the wire segment.
  - *Twist* (`TwistZkCo`): every column gets a blinding half, and the trace has `2^10` cycles.
* **Claims that share a region** (Twist's two claims on a write-address column, or on the
  increment column) are accepted when their `eq` vectors have full joint rank. A segment-blinded
  claim may not weigh the blinding half or another group's region (`check_regions`).

Lean (**proved**, in the interactive ideal-commitment model with fixed verifier coins):
* `Dsig.Crypto.ZkSpine.spine_simulator`: one coin map sends the view of one satisfying data table
  to another's. The map flips the random bits jointly, shifts every masked sumcheck's mask, and
  applies Diamond's simulator to the table's and the mask bank's openings. It is a bijection
  with an explicit inverse.
  - The view holds the revealed claims, the lanes, every masked sumcheck transcript, both
    openings' BaseFold views and their salts.
  - The theorem uses `char2_masked_sumcheck_simulator_bijection`, `basefold_simulator_bijection`
    (twice) and `ring_switch_identity`.
* `ring_switch_identity` proves the ring switch's packing identity, which the bit-table opening's
  simulator had assumed; `zk_bitpcs_simulator_packed` is that simulator with it discharged.
* `Dsig.Crypto.PadsInterpolation.pads_right_inverse` proves the algebra of Diamond's Lemma 4.4:
  Newton interpolation, and a degree-triangular basis spans the polynomials of low degree.
  `spine_simulator_of_triangular_pads` is the spine's simulator without Lemma 4.4 as a
  hypothesis. What it needs of the concrete novel basis is tested on the shipped domain:
  `pads_factor_has_no_zero_on_the_domain` (with a linear-subspace control that has `2^l` zeros)
  and `high_basis_is_the_factor_times_the_low_basis`.
* Earlier parts: `lanes_blinding_bijection`, `zk_bitpcs_simulator`, `basefold_simulator_bijection`.

Negative results:
- In Lean, without pads or without blinding two tables with the same claim are told apart.
- In Lean, a claim and a lane that share their only random bit separate two data tables, so the
  joint condition is needed.
- In Rust, a plain `BinPcs` opening lets a distinguisher read a data bit off the lanes.
- In Rust, the plain XOR-AND coprocessor's claim names the hashed block. With the
  zero-knowledge coprocessor the same check matches neither block, and random bits solved at the
  revealed points reproduce one block's revealed values from the other's.

**Hypotheses that remain** (listed in `ZkSpine.lean`):
* `JointSpans`, the joint surjectivity of the random bits onto claims and lanes. The run-time
  checks are meant to give it: per-claim rank, joint rank for shared regions, the support rule,
  and the blinding half's joint rank. The argument is in `zk.rs` and is not mechanised.
* That the novel basis is degree-triangular, which is its definition, not checked.
* Each coprocessor's completeness, and that it sends nothing but sumcheck transcripts and claim
  values (linear forms in the table).
* Unit challenges, which fail with probability at most `n / |F|` per sumcheck.

**Not modelled:** hiding of the salted Merkle layer, and zero knowledge after Fiat–Shamir. Both
are standard random-oracle arguments.

**Cost.** Correctness runs on a loaded shared box (`notes/results/2026-11-30-zero-knowledge.md`):
- a 9,000-gate circuit with its wiring: 885,120 bytes;
- the zero-knowledge slice at a 32-byte payload: a `2^20`-bit table and a 1,039,940-byte proof,
  of which 1,019,300 bytes are its two `zk_pcs` openings (the table's and the mask bank's);
- the bit table is committed as `GF(2^320)` values, five times the `GF(2^64)` code of `BinPcs`,
  and the smallest hiding table is `2^18` bits.

Idle-box timings with `-C target-cpu=native` are queued on a dedicated 32-core EPYC host.

## 3. Coprocessors

Contract: *if every claim a coprocessor's verifier returns is true of the committed table,
then except with the coprocessor's own error its relation holds on its segments.*

### 3.1 Native characteristic 2

* **Keccak** (`src/keccak.rs`): `crates/dsig-keccak-gkr`, **reused**; the adapter derives the
  prover's claims by replaying the verifier on a copy of the transcript.
* **Boolean gate circuits** (`src/circuit.rs`): section 3.4.
* **Twist RAM** (`src/twist.rs`): section 4.
* **Wiring** (`src/wiring.rs`): section 3.2.

### 3.2 Wiring: copy and constant constraints

The statement lists pairs `(p_i, q_i)` of table positions ("these bits are equal") and pairs
`(p_i, c_i)` ("this bit is `c_i`"). With `r` drawn after the commitment, all hold iff

    Σ_x W_r(x) · m(x) = Σ_i eq(r, i) c_i,     W_r(x) = Σ_i eq(r, i) ([x = p_i] + [x = q_i])

except with probability `⌈log #constraints⌉ / |E|`. One degree-2 sumcheck over the table reduces
this to one claim `m~(ρ)`; the verifier computes `W_r~(ρ)` from the public list.

Wiring is how coprocessors compose and how `pub` is enforced. In the slice it carries 20,884
copies (18,436 of them the operand copies of the program's gates) and 35,552 constants in 1,480
bytes and 7 ms of proving. It replaces the copy
constraints, the public-input argument and the precompile I/O tables of a CPU-style zkVM.
**New**; tested with teeth. In Lean, `Dsig.Spine.Wiring.wiring_zero_test` (**proved**): if a
constraint fails, the weighted sum of the defects vanishes at no more than an `n / |S|` fraction
of the points `r` (an instance of the Twist lane's `batched_zero_count`). The rearrangement of
that sum into `Σ_x W_r(x) m(x)` and the sumcheck that reduces it to one claim are argued in the
module header and **not proved**. **Open.**

### 3.3 Prime-field coprocessors: any Law #1 descriptor

`src/piop.rs`. `crates/dsig-piop` (**reused**) proves a Lean-emitted descriptor over `F_p`,
`p = 2^61 - 2^54 + 1`, ending in evaluation claims `column~(r) = v` over `Ext5`. The adapter
makes the spine its commitment scheme:

* A committed column is a list of bit columns of a segment with weights: a width-1 column is
  itself; a width-`w` column is `w` bit columns with weights `2^b`. Every assignment the map can
  express is an assignment of the descriptor, so its soundness is untouched.
* A *public* column can be **deferred** (`dsig_piop::prove_deferring`, a small **new** extension
  of `crates/dsig-piop/src/{prover,verifier,protocol}.rs`): it is not absorbed with the
  statement and its evaluations come back as claims. This is how `pub` becomes committed bits,
  and how the `H_out` of a SHA-256 compression becomes bits that wiring routes into `Ram`.
* The claims of a table at one point `r` are folded along a random column point `r_c` into one
  `Ext5` claim on the segment, and the BitZ bridge
  (`crates/dsig-ring-switch/src/bitz_bridge.rs`, **reused**) turns it into one `E`-claim on the
  same bits. Each bridge commits and opens a small mask table of its own: the only commitment
  outside the spine.

The slice's instance is the SHA-256 compression of `crates/dsig-realcrypto/src/sha256_circuit.rs`
with its pinned descriptor (**reused**). The fold along `r_c` and the bridge are **not proved in
Lean**. **Open.** It is nine tenths of the slice's prover on this backend (section 8): a
compression is a circuit of 32-bit additions and bitwise functions, and proving it over `F_p`
and bridging back costs what the compiled program cost before section 3.4. Section 3.5 is the
`GF(2)` replacement, which the slice and the passkey can select instead.

### 3.4 Boolean gate circuits over `GF(2)`

`crates/dsig-spine/src/circuit.rs`, `lean/PanZk/Zkvm/BinaryCircuit.lean`,
`lean/PanZk/Zkvm/BinaryCompile.lean`. **New.**

The compiler lowers a fragment statement to a boolean gate circuit (`regionGates` in
`lean/Dsig/Compiler/RegionDescriptor/Compile.lean`, **reused**) and that circuit to an `F_p`
descriptor. A gate is natively a `GF(2)` polynomial, so the slice skips the descriptor:

* `gateRow` writes each gate as selector bits `(live, c0, c1x, c1y, c2)` with
  `o = c0 + c1x x + c1y y + c2 x y`, and its operand wires. `panzk-zkvm-emit gates` prints the
  rows; the Rust never computes a selector.
* `CircuitCo` checks every row with one degree-4 zero-check over `GF(2^320)` and returns one
  claim on each wire column `o, x, y`. The operand copies `x(r) = o(opx)`, `y(r) = o(opy)` are
  wiring pairs. Every committed value is a bit, so there is no range check and no bridge.
* `CircuitTable::eval` runs the rows forward: the circuit's witness generator.

Lean (**proved**): `rowSat_eval` (wires satisfying the rows and copies are the circuit's values),
`rowSat_complete`, `binary_region_sound` / `binary_region_complete` (the shape of
`compileRegion_sound` / `_complete`), `binary_region_eval` (with nothing public, the input rows
decode to some input words and the output rows hold the region's value on them), and
`binary_compile_sound`: if the wires satisfy the table of a statement's circuit and both `ok`
ports hold `1`, crepLang evaluates the statement from the state on the input rows to the state on
the output rows. Every port is a committed wire, so pinning any of them to public bits is the
masked statement of section 1.3, with no range side condition. Teeth: a false output violates its
row; without the operand copies it satisfies every row equation; the `x y` selector separates
`xor` from `or`. In Rust (`crates/dsig-spine/tests/spine.rs`): on random well-formed tables a
wrong output bit is rejected by the zero-check, and a row that reads a wrong operand but
satisfies its own equation is rejected by the wiring and accepted without that one copy.

Not proved: the zero-check and its sumcheck (argued in the module header, error
`5 n / |E|`), the same gap as link 17. The interpreter of the rows, `row_poly`, is a named Law #1
allowlist entry.

### 3.5 AND constraints with XOR operands over `GF(2)`

`crates/panzk-xorand`, `lean/PanZk/Zkvm/XorAnd.lean`, `lean/PanZk/Zkvm/Sha256XorAnd.lean`,
`lean/PanZk/Zkvm/GatesXorAnd.lean`. **New** (lane `explore-zkvm`; the exploration that chose it
is `notes/explore-zkvm.md`).

A row says `w(out) = A(w) B(w) + C(w)` for XOR forms `A, B, C` over committed wires: R1CS over
`GF(2)` with one fresh wire per row, the shape of BinarySpartan (ePrint 2026/1656) and of
Binius64's AND constraints. XOR, rotation, shift and copying are forms and cost no row.
`XorAndCo` checks a circuit on one segment with an outer degree-3 zero-check over the rows and an
inner degree-2 sumcheck that reduces the three forms to one claim on the committed bits.

* **SHA-256.** `compressW` builds FIPS 180-4 §6.2.2 in 23,296 rows on 24,064 wires (a `2^15`
  segment); an addition is 32 rows with the carries as forms, never committed.
  `sha256_xorand_sound` (**proved**): an assignment satisfying `shaCircuit` whose input wires hold
  `hin` and `m` has outputs holding `Dsig.Emit.RealCrypto.sha256Compress hin m`, the specification
  of section 3.3's descriptor. `panzk-xorand-emit` prints it; `check` ties the artifact to it.
* **The program.** `lower` writes the binary gate table of section 3.4 as rows whose forms read
  the operand wires; `lowerSat` (**proved**) gives `binary_compile_sound`'s hypothesis, so the
  program needs no operand copies. `panzk-zkvm-emit xorand` prints it, and the slice refuses a
  lowered table that is not row for row the lowering of its gate table.
* **Backends.** `panzk_zkvm::Backend::XorAnd` checks both the program and every block's
  compression this way. The passkey includes its SHA-256 calls in the binary VOLE circuit.
  `Backend::Fp` (sections 3.3 and 3.4) stays the default.

Not proved: the two sumchecks (the gap of links 16b and 17), and completeness of the circuit in
Lean (tested on random blocks). Zero knowledge: none.

## 4. Memory: Twist over committed bits

The argument is `crates/dsig-twist` with `notes/twist.md` and
`lean/Dsig/Piop/Twist*.lean`, built by the `dsig-twist` lane. This lane's part is the adapter
`crates/dsig-spine/src/twist.rs` and the way the slice uses it.

**Why Twist** (Setty–Thaler, ePrint 2025/105) and not timestamp checking (Blum et al., Spice).
Timestamps need an order on integers, so a range check per access, and a grand product; neither
is native to characteristic 2. Twist needs Booleanity, Hamming weight one of each address
chunk, and increments. Over a one-bit-per-bit commitment Booleanity is free. At chunk size 2
(`d = log K`, the only setting the adapter places) a one-hot chunk `(1 + a, a)` is one
committed bit, so no weight argument exists at all. That is a soundness matter here and not
only cost: in characteristic 2 the check `Σ_k ra(k, j) = 1` proves odd weight, and a three-hot
address reads the XOR of three cells (the Twist crate's `tooth_address_column_of_weight_three`
is this attack against wider digits).

**On the spine.** Four segments: the read and write address bits stacked in one, and the read
values, written values and increments. `TwistCo` reads the witness back out of the committed
table, so what is proved is what is committed. One cycle reads a cell and then writes a cell.

**In the slice.** The initial memory is all zero and public. The secret message enters as `k + 2`
*input cycles* that write it, with `pub` addresses and `sec` values; a read-only cycle is one
whose write address and written value are wired to its read address and read value. For a
32-byte payload: 16 cells, 32 cycles, 6,400 committed bits, a 4,040-byte proof, 0.2 ms of
proving.

**Soundness.** `Dsig.Piop.Twist.twist_identities_iff` (the pointwise identities are memory
consistency) and `twist_read_write_zero_check` (the error of the batched zero-check), by the
Twist lane; see `notes/twist.md` for what is open there. Teeth on the spine
(`crates/dsig-spine/tests/spine.rs`): a wrong read value, a stale read, a read of an unwritten
cell that claims a value (accepted only by a verifier told that initial image), and a flipped
address bit, each rejected by the Twist verifier.

### 4.1 First-class Twist RAM event ports in the compiler

`lean/PanZk/Compile/TwistRam.lean`. **New.**

The original `fragRegion` lowering (`lean/PanZk/Compile/ToRegion.lean`) expanded every `load` and
`store` into an `O(ncells)` port-mux tree over all `L.ncells` memory cells (`O(ncells^2)` gates
for linear-time memory programs). `TwistRam.twistRegion` eliminates memory muxing altogether by
lowering any `FStmt` (including `ite` and bounded `while` loops) to a memory-free pure region with
explicit RAM event ports `(live, isWrite, addr, val)` per static memory access site (`O(1)` ports
per access, completely independent of `ncells`).

* **Soundness (`twistRam_sound`, `twistRam_binary_sound`) and completeness (`twistRam_complete`):**
  proved in Lean with zero `sorry`s against `Dsig.Piop.Twist.twist_identities_iff` (`TwistRealizes`
  + `checkRam_of_twistRealizes` + `texec_sound_mexec`). If the memory-free compiled region holds
  (in either the `F_p` word descriptor or the `GF(2)` binary gate table) and the Twist memory
  consistency identities hold on the emitted `(live, isWrite, addr, val)` port sequence, then
  `mexec` and `Crep.evaluate` run from the initial memory to the Twist final memory.
* **Measured gate-count win:** on a 4-access load/store program (`swapProg`), `fragRegion` requires
  **1,652** rows at `ncells = 16` and **18,836** rows at `ncells = 64`, whereas
  `TwistRam.twistRegion` (whose signature takes no `ncells` parameter at all) stays strictly
  constant at **94** rows (**17.6×** smaller at 16 cells, **200.4×** smaller at 64 cells;
  proved in `twist_gate_count_beats_mux`).
* **Teeth:** dropping Twist memory consistency or dropping the `live` guard on a branch allows a
  forged load value (`tooth_twist_forged_load_without_consistency`,
  `tooth_twist_dropped_live_guard`).

## 5. Effects: memory and coprocessor calls as events

`lean/PanZk/Zkvm/Events.lean`. **New.**

Pancake's semantics threads a memory and an FFI oracle through evaluation; its interaction-tree
semantics makes an `ExtCall` a visible event answered by the environment. The zkVM takes the
second view for both effects. A program is a list of `Step`s:

* `pure s`: a memory-free statement of the compiled fragment (`ite` and bounded `while`
  included);
* `load x q r a`: `q := a; r := Load q; x := r`;
* `store q qv a v`: `q := a; qv := v; Store q qv`;
* `call pre qin qout`: run the memory-free `pre`, read the cells addressed by the variables
  `qin`, apply the coprocessor's function, write the result to the cells addressed by `qout`
  (the shape of crepLang's `ExtCall`, whose pointers are variables).

`Step.ext` is the externalized statement: memory-free in every case, a load becomes
`q := a; x := r`. `q` is a *request* variable, `r` a *response* variable. `Step.handle` is the
handlers' check for one step on a memory of their own.

* `run_sound` (**proved**): if the handlers accept every step of the externalized run, the
  source program (real loads, stores and calls) run on the handlers' initial memory ends in the
  externalized run's final state with the handlers' final memory.
* `run_ext`, `seqAll_ext_memFree` (**proved**): the externalized run is `mexec` of one
  memory-free statement, the one handed to the compiler.
* `execAll_eq_mexec` (**proved**): a program without calls is `mexec` of one statement of the
  fragment with memory, which `mexec_sound` relates to `Crep.evaluate`.
* Teeth: a wrong response is rejected; a handler that checks only the address accepts a run
  whose loaded value is wrong, and the conclusion of `run_sound` is then false.

**What is restricted, and what is missing.**

* **Events inside `ite`** (`lean/PanZk/Zkvm/GuardedEvents.lean`, **proved**). A load or store
  may run under a guard variable, `GStep.when g st`:
  - its source semantics is the fragment's own `ite (var g) st skip`, under which a disabled
    load assigns nothing and a disabled store writes nothing;
  - its externalized statement is `ite (var g) st.ext skip`, still memory-free;
  - its handler checks the event when `g != 0` and does nothing otherwise.

  The results:
  - `grun_sound` is `run_sound` for programs of guarded steps;
  - `flatIte_exec`: a conditional with one event in each arm runs, in the source semantics,
    exactly as two fresh guard assignments (`gt := c != 0`, `ge := c = 0`) followed by the two
    guarded events;
  - `flatIteSteps_exec` and `flatNestedIte_exec`: exact flattening for multi-event arms (arbitrary
    lists of loads and stores) and nested conditionals with composed outer guard
    `(gOuter != 0) & (c != 0)` / `(gOuter != 0) & (c = 0)`;
  - `disabled_load_is_accepted_and_an_unguarded_handler_refuses_it` shows the guard in the
    handler is needed.

  What a disabled event is in the proof system is the wiring's choice; in Rust it is an access
  that changes nothing, a read-only cycle or a read-modify-write that writes back what it read,
  and that is tested, not proved. **Open:** a `while` body with events,
  which needs its bound's copies each guarded by that copy's live flag, with `mloop`'s clock and
  `ok` bookkeeping flattened. The slice's program has no events inside control flow.
* `Step.handle` reads a response from the state *before* its step and a request from the state
  *after* it. The proof system reads responses from the *initial* state and requests from the
  *final* state of the whole run (those are the rows the wiring can name). The two agree when
  no later step assigns a request variable and no step assigns a response variable, which
  holds for the slice by inspection and is **not a theorem**. **Open.**
* The source form of a load keeps `q` and `r` as variables. That it computes what
  `x := Load a` computes on the other variables is a ghost-variable erasure. **Open.**
* A `call` is not related to `Crep.evaluate`: the Lean port's `ExtCall` answers with a fixed
  test oracle (`deterministicOracle`), not a parameter. **Open.**
* Completeness (every accepted source run has responses the handlers accept) is exercised by
  the honest run in Rust and is **not a theorem**. **Open.**

### 5.1 Structured RVSDG `θ`-regions and lifted Pancake/crepLang fragment

The compiled fragment in `lean/PanZk/Compile/` lifts four earlier restrictions, all proved in Lean
with zero `sorry`s and standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Per-loop tight bounds and structured `Region.theta`** (`Recognize.lean`, `ProcRecognize.lean`,
   `FragSem.lean`, `Correct.lean`, `ToRegion.lean`, `ProcToRegion.lean`, `PanEntry.lean`):
   - `FStmt.ofCrepWith` and `Proc.Stmt.ofCrepWith` attach an independent trip bound to each loop
     site instead of stamping `initial.clock` uniformly onto every nested loop.
   - `lowerPanToRegion_while_is_theta` and `lowerPanToRegion_proc_while_is_theta` lower `while`
     directly to structured `Region.theta`, with tight soundness (`recognized_sound_with`) and
     tight completeness (`FStmt.FitsExec`, `mexec_complete_tight`, `compile_complete_tight`,
     `recognized_complete_with`).
   - Measured cost win: on a 2-deep nested loop (`nestedLoopCrep`, bounds `[3, 2]` vs uniform
     `50`), circuit size drops from **46,425** to **217** rows (**213.9×** smaller,
     `nested_loop_per_bound_win`); on two sequential loops (`seqLoopCrep`), from **1,429** to
     **99** rows (**14.4×** smaller, `seq_loop_per_bound_win`).
2. **Parameterized entry functions (`fn.params != []`)** (`ProcSem.lean`, `PanEntry.lean`,
   `PanCorrect.lean`, `PanSafe.lean`, `Artifact.lean`, `Emit.lean`):
   - `panEntryParams`, `pan_params_sound`, `pan_params_complete`, `pan_params_valid`,
     `PanSafeParams`, `panSafeParamsB` (`panSafeParamsB_iff`), `pan_params_sound_strong`, and
     `buildPanParamsArtifact` / `emitted_pan_params_sound` prove end-to-end soundness for entry
     calls `.Call none start (args.map .Const)` without assuming evaluation existence or
     non-error.
3. **Acyclic internal `Call`s** (`lean/PanZk/Compile/CallInline.lean`):
   - Bounded call-graph inlining (`inlineCalls`, `captureRet`) supports both tail calls
     (`.Call none f args`) and non-tail calls (`.Call (some (rt, cont, none)) f args`), with
     explicit return-flag continuation guards (`rf == 0`) and loop exits (`if rf != 0 break`).
   - `inlineCalls_sound` and `pan_inline_sound` prove bit-exact simulation against `Crep.evaluate`
     and multi-function `Pan.evaluate` (demonstrated on a 3-function call graph
     `main → twice → add`, plus `#tooth tooth_inline_needs_rf_guard`).
4. **Subword memory loads and stores (`LoadByte`, `StoreByte`, `Load32`, `Store32`)**
   (`lean/PanZk/Compile/Subword.lean`):
   - `SExp` / `SStmt` lower aligned and unaligned byte accesses and 4-byte-aligned 32-bit word
     accesses via shift/mask operations on 64-bit words, with explicit 4-byte alignment checks
     (`checkAlign4`), proved bit-exact against `PanZk.Pancake.Machine` (`memLoadByte_eq_extract`,
     `memStoreByte_eq_patch`, `memLoad32_eq_extract`, `memStore32_eq_patch`).
   - `subword_sound` (word-descriptor backend) and `subword_twist_sound` (`O(1)` Twist-RAM
     backend) prove end-to-end soundness, accompanied by alignment, endianness, and sibling-byte
     preservation teeth (`tooth_load32_misaligned_rejected`, `tooth_subword_endianness_matters`,
     `tooth_storeByte_store32_preserves_siblings`).
5. **`PanSafe`-discharged artifact soundness and concrete non-vacuity** (`Artifact.lean`):
   - `emitted_pan_sound` and `emitted_pan_sound_decode` discharge both `hev` and `hres` directly
     via `PanSafe` (no run is assumed to exist or succeed).
   - `emitted_sound_inhabited`, `emitted_pan_sound_inhabited`, and
     `emitted_pan_params_sound_inhabited` machine-check by kernel `decide` (no `native_decide`)
     that `buildArtifact`, `buildPanArtifact`, and `buildPanParamsArtifact` return `.ok a` with
     canonical decodable CBOR on concrete programs.

### 5.2 End-to-end HOL4 `panSem` compiler bridge (`HolMeta/CompilerBridge.lean`, `PanSemArticleBridge.lean`)

`lean/PanZk/HolMeta/CompilerBridge.lean`, `lean/PanZk/HolMeta/PanSemArticleBridge.lean`,
`lean/PanZk/HolMeta/PanSemPort.lean`, `lean/PanZk/HolMeta/LinkFastSem.lean`,
`lean/PanZk/HolMeta/BoolDefsTrue.lean`, `articles/pancake/{gen_prelude.py,min.ot.art.xz,bool.ot.art.xz}`. **New.**

Connects `HOL4.panSem.evaluate` directly from the vendored CakeML OpenTheory article closure
(`articles/pancake/ORDER`, **101 articles**, `articles/pancake/MISSING` **empty**) to every
compiled Pancake construct (`0 sorry`, `0 native_decide`, `#guard_msgs`-pinned
`[propext, Classical.choice, Quot.sound]`):

* **Closed `articles/pancake/MISSING` (`min`, `bool`):** `articles/pancake/gen_prelude.py` emits
  kernel-verified OpenTheory v6 prelude articles `min.ot.art.xz` (`104` lines, `1` export, `0` open
  axioms) and `bool.ot.art.xz` (`823,381` lines, `156` exports, `16` `defineConst` for all non-base
  `HOL4.bool.*` constants, `1` `defineTypeOp` for `HOL4.bool.itself`, and `132` derived classical
  HOL theorems strictly from the `13` base axioms of `BoolDefs.axioms`).
  - `min` + `bool` + `marker` + `normalForms` + `sat` links unconditionally under `panzk-art --link`
    (`BASE` / exit `0`, `VLINK verified: definitions=40 (cdefs=39 tdefs=1) open=914 distinct=13`,
    `RESIDUAL stdBaseDischarged=914 residual=0 distinctResidual=0`; `marker`, `normalForms`, `sat`
    each link with `open=0`).
  - Linking the full 101-article closure (`articles/pancake/check.sh`) with lazy DAG type-matching
    (`LinkFastSem.tmTyMatchF` / `tmTyMatchF_sound`) reduces `LINK` open axioms by **95.4%**
    (`4,667 → 214`), `VLINK` open axioms by **95.9%** (`270,967 → 11,107`, `3,462` definitions:
    `3,332` `cdefs` + `130` `tdefs`), and `RESIDUAL` non-`bool_defs` axioms by **94.3%**
    (`180,297 → 10,193`, `stdBaseDischarged=914`, `distinctResidual=148` upstream `.otd` axioms;
    `panLang` and `pan_common` have `open=0`, and `panSem` has only `3` open `.otd` size equations).
* **Concrete `PanSemArticleBridge` (eliminating abstract `PanEvaluateEquations`):**
  - `PanSemArticleBridge.lean` encodes the exact typed OpenTheory ASTs for all 18 `noShMem` defining
    clauses of `articles/pancake/panSem.ot.art.xz` export `[139]` (`clause0_Skip .. clause19_ExtCall`),
    verified live by `panzk-art --check-port` (`PORT_CHECK OK ... export [139] matches exact
    AST+types of all 18 noShMem + 2 ShMem HOL4.panSem.evaluate defining equations`).
  - `panEvaluateEquations_of_article_export` derives the full `PanEvaluateEquations` record from
    `checkPanSemEvaluateExact th = true` + `StdBase M` + `PanSemArticleModel M`, and
    `linked_article_pan_evaluate_port` composes it with `LinkFastSem.linkFastSem_residual_sound`
    and `pan_evaluate_port` over `linkModel (eLD Dx) V`.
* **Concrete linked-article compiler soundness (`CompilerBridge.lean` §5):**
  - `hol_linked_article_panSem_entry_sound` and `hol_linked_article_panSem_params_sound`:
    parameterless and parameterized entries with structured `θ`-loops (`entryRegion` / `compileRegion`).
  - `hol_linked_article_panSem_callInline_sound`: multi-function acyclic `Call`/`DecCall` graphs
    (`CallInline.pan_inline_sound`).
  - `hol_linked_article_panSem_twistRam_binary_sound`: `O(1)` memory-free `TwistRam.twistRegion`
    over `GF(2)` binary gate tables + `Dsig.Piop.Twist.twist_identities_iff`.
  - `hol_linked_article_panSem_subword_twist_sound`: subword loads/stores (`LoadByte`, `StoreByte`,
    `Load32`, `Store32`) over Twist RAM.
  - Together with the model-polymorphic `hol_panSem_*` theorems (including
    `hol_panSem_appGlue_witness_sound` for angelic `@witness` + parameterized typed FFI via
    `evalWithOracle`).

**Honest remaining boundary:** `linked_article_pan_evaluate_port` and
`hol_linked_article_panSem_*` eliminate the abstract `PanEvaluateEquations` hypothesis completely
and consume the exact checked AST+types of `panSem.ot.art.xz` export `[139]` from the linked
101-article closure; what remains explicit is supplying a structural `PanSemArticleModel`
interpretation of HOL4's `panSem` carrier types/constructors in `linkModel (eLD Dx) V` together
with `Sat` of the `148` distinct residual upstream `.otd` axioms (such as `INFINITY_AX`, `prog_size`,
`shape_size`, and `exp_size`).

## 6. The vertical slice

`lean/PanZk/Zkvm/Slice.lean`, `crates/panzk-zkvm/sha-msg.sexp`, `crates/panzk-zkvm`. **New.**

    cell 0              magic            u64, "panzkv01"
    cell 1              payload length   u64, must be 8 k
    cells 2 .. 2 + k    payload          8 k bytes
    cells 2 + k .. 6 + k digest buffer   32 bytes, written by the call

    x6 := Load base;  x7 := Load (base + 8)
    call sha256 [base+16 .. base+16+8(k-1)] -> [base+16+8k .. base+40+8k]
    x8..x11 := Load (base + 16 + 8k ..)
    x5 := (x6 ^ MAGIC) | (x7 ^ 8k) | (x8 ^ D0) | (x9 ^ D1) | (x10 ^ D2) | (x11 ^ D3)

This is `PanZk.Zkvm.sliceK k`, with gate tables embedded for `k` = 4, 8, 16 (32, 64 and 128
bytes, one to three SHA-256 blocks).

Public: `base`, the digest `D`, and that the run ends normally with `x5 = 0`. Secret: the
message. The statement: *there is a message with this magic and length whose payload hashes to
`D`.*

How it is built: `PanZk.Zkvm.slice` is the program as steps; `panzk-zkvm-emit` prints
`externalize slice` as crepLang; `crates/panzk-zkvm/sha-msg.py` wraps it in a vector with the states of
one run; `panzk-emit`, the verified compiler's emitter, checks the vector against
`Crep.evaluate` and writes the descriptor (9,218 gates) with its witness columns, and
`panzk-zkvm-emit gates` prints the same circuit as binary rows. The Rust crate authors no gates;
it computes the program's wires from the rows (`System::wires`) for any message, and a test checks
that they are the emitter's wires on every gate for the embedded run. It does author the wiring,
which is where the hash is bound to the memory and is tested, not proved (link 12).

The table (`2^18` bits for 32 bytes): the program's wires (`2^16`), one SHA-256 round table
(`2^17`) per block, the `Ram` trace. Coprocessors, in order: the program's gate rows over
`GF(2)`, one SHA-256 descriptor per block, Twist, wiring. Every block's `H_out` is deferred to
the table, and after the first block its `H_in` too, wired to the previous block's `H_out`. The wiring ties a response variable to the read value of its cycle;
a request variable to its cycle's address bits and its remaining bits to those of `base`; the
message schedule to the bytes the call reads, followed by the padding of a 32-byte message;
the last block's `H_out` to the bytes the call writes; every `pub` bit to its constant.

Tests (`crates/panzk-zkvm/tests/slice.rs`): the honest run verifies; random 32-, 64- and
128-byte payloads at another base verify; another digest or base is rejected; and five teeth,
each a table in which exactly one thing is wrong and a checker with exactly that check removed
accepts:

| Forgery | Rejected by | Accepted without |
| --- | --- | --- |
| the memory holds another magic than the program loaded | wiring | the 64 copies of that response |
| the program's result wires claim `0` on a run that computes otherwise | the gate rows | the gate rows |
| the payload hashes to something else and the loads return `D` anyway | Twist | the memory argument |
| the call hashes a block other than the one in memory | wiring | the 256 copies of the message schedule |
| the second block of a 64-byte payload starts from the initial value | wiring | the 256 chaining copies |

**Limits of the legacy `System` slice (superseded by §6.4).** In the original hardcoded `sliceK`
demo (`System` in `crates/panzk-zkvm/src/{lib,program}.rs`), the variable numbering and wiring were
restated in Rust and checked by tests rather than derived from Lean. Section 6.4 below replaces that
prototype seam with general Lean-emitted `ProgramBundle` / `WiringSpec` emission and proofs for
arbitrary `.sexp` Pancake programs.

### 6.1 Native `< 1 ms` witness generation (replacing `.wit` files)

* **`crates/panzk-zkvm`:** The static decimal ASCII `artifacts/sha_msg.wit` file and `.wit`
  column parser (`parse_columns` / `embedded_columns`) have been removed. `System::trace`,
  `System::input_words`, and `System::wires` compute the full program witness natively from binary
  inputs for any payload and base address:
  - `k = 4` (32 B, 9,218 gates): **0.017 ms/run** (Apple Silicon) / **0.031 ms/run** (x86-64 Linux)
  - `k = 8` (64 B, 11,010 gates): **0.021 ms/run** (Apple Silicon) / **0.042 ms/run** (x86-64 Linux)
  - `k = 16` (128 B, 14,594 gates): **0.027 ms/run** (Apple Silicon) / **0.039 ms/run** (x86-64 Linux)
  (release build; `crates/panzk-zkvm/tests/slice.rs::native_wire_generation_is_sub_millisecond`).
* **`crates/panzk-prove/src/native_witness.rs`:** `NativeCircuit::from_descriptor` extracts the
  compiled word-gate table directly from any `PiopDescriptor`'s preprocessed columns (`xi..zi`,
  `ip`, `klo`, `khi`, `qadd..qconst`), and `NativeCircuit::execute` evaluates arbitrary runtime
  64-bit input words `&[u64]` to produce the complete `Witness` and `PublicInputs` directly in
  memory with zero Python, zero interpreted Lean, and zero `.wit` text:
  - Verified bit-for-bit identical on every table, column, and row across all 8 checked-in
    descriptor artifacts (`while`, `sum_to_n`, `mem_swap`, `max_shift`, `mul`, `pan_sum`,
    `pan_break`, `pan_swap`), plus fresh arbitrary 64-bit runtime inputs and public-output
    tampering rejection.
  - Measured latency on `pan_sum` (256 gate rows + 44 × 65,536-row dense `Fp` range table ≈ 22 MiB):
    circuit evaluation (`eval_outputs`) `< 0.01 ms`, full dense `Witness` materialization
    **0.52–0.57 ms/witness** on idle Apple Silicon (unified memory / 48 MB SLC) and **2.9–5.9 ms/witness**
    on idle x86-64 Linux DDR4 (`300×–3,000×` faster than the prior 1.8 s Python+Lean `.wit` pipeline).

### 6.2 Dual-target compilation: CakeML `Target A` (x86-64) ↔ `Target B` (succinct ZK)

`crates/panzk-zkvm/src/target_a.rs`, `crates/panzk-zkvm/examples/dual_target.rs`. **New.**

The same `sha_msg` Pancake source (`target_a::pancake_source(k)`, matching `PanZk.Zkvm.sliceK k`)
is compiled along two independent backends and verified bit-for-bit on identical inputs:

* **Target A (native x86-64):** compiled via CakeML's verified Pancake backend
  (`cake --pancake --target=x64`) to x86-64 assembly (`241–243` lines), linked with a minimal C99
  FFI shim implementing `ffisha256` (FIPS 180-4 SHA-256) into a standalone ~34 KB ELF executable,
  and run natively on x86-64 Linux.
* **Target B (succinct ZK):** proved and verified via `panzk-zkvm`'s zero-knowledge hiding spine
  (`System::embedded_zk(k)`).

Measured dual-target verification on 32-core x86-64 Linux (`DSIG_THREADS=32`, `--release`, `target-cpu=native`), updated onto the unified `GF(2^64)` `ZK-Ligero` + Frigo–shelat Trace Bit-Packing `ZkSpine` (`dsig-v2 @ ba20799`):

| Payload (`k`) | Profile / Backend | Target B `zk_prove` / `zk_verify` | ZK proof size | Peak RSS |
| --- | --- | --- | ---: | ---: |
| 32 B (`k=4`) | Legacy two-tree `ZkSpine` (`0e813d5`) | 1,179 ms / 716 ms | 1,048,690 B | — |
| **32 B (`k=4`)** | **Unified `GF(2^64)` `ZkSpine` (`Everyday80`, default)** | **341.3 ms / 81.5 ms** | **130,282 B** (`127.2 KiB`) | **146 MiB** |
| **32 B (`k=4`)** | **Unified `GF(2^64)` `ZkSpine` (`Standard128`, `QROM-128`)** | **324.4 ms / 78.9 ms** | **214,964 B** (`209.9 KiB`) | **146 MiB** |
| 64 B (`k=8`) | Legacy two-tree `ZkSpine` (`0e813d5`) | 2,075 ms / 1,456 ms | 1,136,390 B | — |
| 128 B (`k=16`) | Legacy two-tree `ZkSpine` (`0e813d5`) | 2,349 ms / 1,737 ms | 1,145,200 B | — |

On valid messages both targets return `0` and agree on all 32 digest bytes while Target B's ZK
proof verifies; on tampered magic or tampered payload both targets compute the identical nonzero
64-bit mismatch mask and Target B refuses proving with `SliceError::WitnessMismatch`.

### 6.3 Post-quantum `zkTLS` 1.3 oracle price receipt prover (`crates/panzk-zktls`)

`crates/panzk-zktls/src/lib.rs` (`1,757 LOC`), `crates/panzk-zktls/tests/zktls.rs`,
`crates/panzk-zktls/examples/zktls_oracle_bench.rs`. **New.**

Demonstrates a full real-world application on top of `panzk-xorand` (`ChaCha20-Poly1305` RFC 8439
+ `BLAKE3`, with Round-0 length-framed statement absorption) and `panzk-zkvm::app_glue`
(`GlueBuilder` zero-copy HTTP/1.1 & JSON parsing): proving that a TLS 1.3 `ChaCha20-Poly1305`
session under committed session keys (`session_commitment = BLAKE3(K_server || K_client || req_tag || blind)`
for bidirectional sessions, or `BLAKE3(K_server || blind)` for single-record receipts) queried a
pinned `endpoint_prefix` (keeping `Authorization: Bearer`, `Cookie`, and `X-Api-Key` headers
hidden) and received an authentic HTTP `200 OK` JSON response encoding `(mint, price_e6, timestamp)`
at `PRICE_SCALE = 1_000_000`.

* **Security invariants enforced in circuit:** RFC 8446 §5.2 5-byte AAD and trailing `0x17`
  `ApplicationData` content-type byte, `\r\n\r\n` header-boundary separation against HTTP header
  smuggling, unaligned sub-word barrel shifting, bijective 64-hex `mint` decoding, and canonical
  delimiter-bounded decimal parsing for `price_e6` and `timestamp`.
* **Three zero-knowledge proving engines (`dsig-v2 @ ba20799`):**
  1. Unified `GF(2^64)` `ZkSpine` (`XorAndZkCo` + `WiringZk`, `PZKTLS01` receipts) shipping
     `BinZkProfile::Everyday80` (default) and `BinZkProfile::Standard128` (`QROM-128`, strictly at
     UDR `rho = 1/8`).
  2. `Word-Spine` (`dsig_spine::word_ops::WordAndZkCo` 64-bit word ChaCha20 + `dsig_spine::intmul::IntMulZkCo`
     `GF(2^320)^*` `IntMul130` Poly1305 + `WiringZk`): reduces each 16-byte Poly1305 block from
     `28,788` bit-AND rows to `1` `IntMul130` slot (`979` word rows + `13` `IntMul130`s for a
     `176 B` TLS 1.3 record, fitting inside a `2^18`-bit table).
  3. `panzk-voleith` Quicksilver (`Params::everyday_80()` at `tau = 16`, `Params::qrom_s()` reverted
     to `tau = 22` with `61,440` GGM leaves, and `Params::faest_128s()`).
* **Tests (`crates/panzk-zktls/tests/zktls.rs`, 8/8 passing):** full roundtrip with unaligned HTTP
  headers, algebraic hiding distinguisher check (`0` hits on both `ZkSpine` and `panzk-voleith` vs
  `NoQsMask` positive control `1`), `Everyday80`/`Standard128` wire codec & profile-downgrade
  rejection, `Word-Spine` TLS 1.3 `176 B` record roundtrip & falsifiers, plus adversarial falsifiers
  `rejects_tampered_price_field`, `rejects_forged_poly1305_tag`, `rejects_leaked_auth_header`, and
  `rejects_wrong_tls13_inner_content_type`.

Measured on 32-core Linux AMD EPYC-Milan (`DSIG_THREADS=32`, `--release`, `target-cpu=native`,
`DSIG_THREADS=32 target/release/examples/zktls_oracle_bench`):

| `panzk-zktls` profile & engine | Rows / Constraints | Warm prove | Warm verify | Proof size | Hiding hits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Single-record `176 B` · `ZkSpine` `Everyday80` (default) | 485,469 XOR-AND rows | **564.6 ms** | **120.8 ms** | **142,134 B** (`138.8 KiB`) | 0 |
| Single-record `176 B` · `ZkSpine` `Standard128` (`QROM-128`) | 485,469 XOR-AND rows | **560.1 ms** | **121.2 ms** | **205,746 B** (`200.9 KiB`) | 0 |
| Single-record `176 B` · `Word-Spine` `Everyday80` (default) | 979 word rows + 13 `IntMul130` | **304.1 ms** | **101.7 ms** | **142,683 B** (`139.3 KiB`) | 0 |
| Single-record `176 B` · `Word-Spine` `Standard128` (`QROM-128`) | 979 word rows + 13 `IntMul130` | **306.6 ms** | **118.1 ms** | **192,525 B** (`188.0 KiB`) | 0 |
| Single-record `176 B` · `voleith everyday-80` (`tau=16`) | 484,509 XOR-AND rows | 262.9 ms | 243.4 ms | 990,396 B | 0 |
| Single-record `176 B` · `voleith qrom-s` (`tau=22`, `QROM-128`) | 484,509 XOR-AND rows | **310.4 ms** | **296.5 ms** | 1,363,576 B | 0 |
| Single-record `176 B` · `voleith faest-128s` (`tau=11`) | 484,509 XOR-AND rows | 255.0 ms | 247.7 ms | 678,922 B | 0 |
| Bidirectional `128 B` + `192 B` · `ZkSpine` `Everyday80` (default) | 853,545 XOR-AND rows | **869.6 ms** | **206.1 ms** | **189,994 B** (`185.5 KiB`) | 0 |
| Bidirectional `128 B` + `192 B` · `ZkSpine` `Standard128` (`QROM-128`) | 853,545 XOR-AND rows | **874.5 ms** | **201.4 ms** | **261,838 B** (`255.7 KiB`) | 0 |
| Bidirectional resp `192 B` · `Word-Spine` `Everyday80` / `Standard128` | 1,005 word rows + 14 `IntMul130` | **308.1 / 309.6 ms** | **117.2 / 131.7 ms** | **142,939 / 193,275 B** | 0 |
| Bidirectional `128 B` + `192 B` · `voleith qrom-s` (`tau=22`, `QROM-128`) | 852,553 XOR-AND rows | **498.5 ms** | **498.4 ms** | 2,390,511 B | 0 |
| Bidirectional `128 B` + `192 B` · `voleith faest-128s` (`tau=11`) | 852,553 XOR-AND rows | 417.8 ms | 435.1 ms | 1,192,377 B | 0 |

*(Compared with `0e813d5`: `ZkSpine` single-record drops from `1,119,778 B` to `142,134 B` (`Everyday80`) / `205,746 B` (`Standard128`); bidirectional drops from `1,203,594 B` to `189,994 B` / `261,838 B`; `voleith qrom-s` drops from `4,322–7,038 ms` to `310–499 ms` via `tau = 22`.)*

**Scope note:** While `panzk-zkvm` emits general `.sexp` `ProgramBundle` /
`WiringSpec` artifacts directly from Lean with mechanized soundness (§6.4), the standalone
`panzk-zktls` HTTP/JSON circuit construction and `spine_wiring_for` remain authored and
tested in Rust.

### 6.4 General Lean-emitted `ProgramBundle` / `WiringSpec` & Dual-Target Execution

`lean/PanZk/Zkvm/ProgramBundle.lean`, `lean/PanZk/Zkvm/ProgramSexp.lean`, `lean/ZkvmEmit.lean`,
`crates/panzk-zkvm/src/bundle.rs`, `crates/panzk-zkvm/src/target_a.rs`,
`crates/panzk-zkvm/tests/bundles.rs`, `crates/panzk-zkvm/programs/*.sexp`,
`crates/panzk-zkvm/artifacts/bundles/*`. **New.**

Eliminates hardcoded per-program register numbering (`program.rs`) and hand-authored Rust wiring
(`System::wiring`) for `panzk-zkvm`:

* **General `.sexp` → verified bundle emitter (`panzk-zkvm-emit bundle` / `check-bundle`):**
  Takes any externalized `ZkvmProgram` S-expression with `pub`/`sec` interface declarations,
  arbitrary `FStmt` logic (including `FStmt.ite` conditionals), dynamic Twist RAM loads/stores, and
  `@sha256` / `@blake3` coprocessor calls, and emits four byte-checked artifacts directly from Lean:
  1. `<name>.wiring`: exact port layout, `pub`/`sec` pins, Twist RAM cycle wiring (request/response
     wires + address alignment), and hash coprocessor block wiring (`WiringSpec`).
  2. `<name>.gates`: binary gate rows compiled by `regionGatesBitFast` (strict-`Array` lowering
     proved identical to `regionGatesBit` via `regionGatesBitFast_eq`, eliminating `O(2^m)`
     `Fin.cases` closure blowup).
  3. `<name>.xorand`: XOR-AND circuit rows lowered via `GatesXorAnd`.
  4. `<name>.pnk`: matching CakeML Pancake source for live `Target A` native x86-64 compilation.
* **Lean soundness (`ProgramBundle.lean`, `0 sorry`, `0 native_decide`, standard axioms only):**
  - `program_run_eq_runF`: closes Link 7 (two-ended handler equivalence) for **every** well-formed
    `ZkvmProgram` (`P.wfB = true`).
  - `aligned_bits_eq_cellAddr`: bit-level proof that aligned base + cell-index bit wiring equals
    `TwistRam.cellAddr base k`.
  - `wiringSpec_sound` and `wiringSpec_xorand_sound`: prove that satisfied binary gate rows (or
    XOR-AND rows) + Twist memory consistency + hash coprocessor relations + the Lean-emitted
    `WiringSpec` imply `run H (P.layout base) P.lower ...` (`run_sound`).
* **General Rust loader & dual-target parity (`CompiledZkvmProgram`, `tests/bundles.rs`):**
  `CompiledZkvmProgram` loads any emitted bundle without a single hardcoded register ID, executes
  native witness generation, proves/verifies in both plain and hiding zero-knowledge spine modes
  (`prove_zk` / `verify_zk`), and cross-checks live against CakeML `cake --pancake --target=x64`
  `Target A` (`ffisha256` + `ffiblake3` C99 shim).

Measured end-to-end dual-target bundles on x86-64 Linux (`--release`, live `cake --pancake --target=x64`
↔ hiding `ZkSpine` `Target B`, `cargo test --release -p panzk-zkvm --test bundles`):

| `.sexp` Program Bundle | `nvars` / Gates / RAM / Calls | Lean emit | Target A asm / ELF (`cake` / exec) | Target B ZK table / prove / verify / proof | Parity & tamper checks |
| --- | ---: | ---: | --- | --- | --- |
| `slice_k4` (32 B `@sha256`) | 32 / 5,890 / 20 / 1 (`@sha256`) | 0.13 s | — (plain + ZK bundle verified) | general loader plain + ZK pass | bit-exact + tamper rejected |
| `kv_commit_blake3` (4-slot KV Twist RAM + `ite` + dual `@blake3`) | 70 / 27,652 / 42 / 2 (`@blake3`) | 2.16 s | 273 lines / 33,928 B (`10.3 ms` / `2.16 ms`) | `2^21` / `671.4 ms` / `114.8 ms` / `1,137,766 B` | `result_word` + all 16 RAM cells + tamper rejected |
| `merkle_update_sha256` (branchless swap + 18 RAM stores + overflow guard + dual 2-block `@sha256`) | 130 / 25,859 / 66 / 2 (`@sha256`) | 1.73 s | 326 lines / 34,024 B (`40.3 ms` / `4.60–5.06 ms`) | `2^21` / `768.9–771.3 ms` / `102.3–104.5 ms` / `1,142,534–1,149,874 B` | `result_word` + all 24 RAM cells (`dir ∈ {0,1}`) + tamper rejected |

## 7. The end-to-end theorem

For a program `P` (a list of steps), public inputs `x` and public outputs `y`:

> If the verifier accepts a proof for `(P, x, y)`, then except with probability at most
> `ε_pcs + ε_batch + Σ_c ε_c` over the verifier's challenges there are secret inputs `s` and an
> initial memory `M` such that the crepLang semantics of `P` from `(x, s, M)`, with `@sha256`
> answered by FIPS 180-4 SHA-256, terminates normally with outputs `y`.

and conversely every such execution within the loop bounds has an accepting proof. This is not
a theorem today. Section 9 lists its links and the state of each.

## 8. Measurements

`cargo run --release -p panzk-zkvm --example slice`, at the commit that adds this section.
Apple M2 Max, median of 5, on a machine shared with other builds (load average near 57).

| | 1 thread | 4 threads |
| --- | --- | --- |
| prove | 1.22 s | 0.79 s |
| verify | 39 ms | 28 ms |
| proof | 477,812 bytes | |
| committed | 2^18 bits (32,768 bytes) | |

Prover by phase at 4 threads: commit 1 ms; the program's gate rows 8 ms; the SHA-256 descriptor
with its two bridges 0.72 s; Twist 1 ms; wiring 7 ms; the opening 12 ms. Witness generation in
Rust (the program's wires, the compression trace, the memory trace) is 0.5 ms and is included.
Proof by part: opening 185,394; program 2,360; SHA-256 284,538; Twist 4,040; wiring 1,480.

Before section 3.4 the same slice took 2.4 s at 4 threads, of which the program's `F_p`
descriptor and its two bridges were 2.03 s, with a 1,121,300-byte proof over a `2^21`-bit table.

**x86 builds.** `clmul_u64` used `PCLMULQDQ` only when the build enabled it, which the default
`x86_64` target does not, so a plain `cargo build` on x86 ran a 64-step software product for
every binary-field multiplication: the slice at one thread on an EPYC did not finish in 23
minutes. It now finds the instruction at run time (dsig-v2 `407b9c2`; `434efdd` fixes the build
when the feature is enabled at compile time, which `407b9c2` broke); the example prints the
backend it used. A timing run of the fixed build on that EPYC is queued and not yet back.

**Across payload sizes** (timings on the shared machine were too noisy to quote, so only the
deterministic sizes are given; an idle-box run is queued):

| payload | blocks | gates | committed | proof | of which SHA-256 |
| --- | --- | --- | --- | --- | --- |
| 32 bytes | 1 | 9,218 | 2^18 bits | 475,538 bytes | 283,742 |
| 64 bytes | 2 | 11,010 | 2^19 bits | 849,300 bytes | 588,608 |
| 128 bytes | 3 | 14,594 | 2^19 bits | 1,181,106 bytes | 897,630 |

Each block adds about 300 kB, nearly all of it the `F_p` descriptor's PIOP proof and its two
BitZ bridges; the program's gate check stays at 2,360 bytes. The cost per block is the SHA-256
coprocessor's (section 3.3), which is where the next work is.

**The XOR-AND backend** (section 3.5; i9-12900 workstation shared at load 18–44, native build,
median of 5, `fb614d0`; `notes/explore-zkvm.md` has the full table). One thread:

| payload | `F_p` + BitZ: prove / proof | XOR-AND: prove / proof | committed |
| --- | --- | --- | --- |
| 32 bytes | 3.10 s / 478,696 bytes | 65.8 ms / 108,538 bytes | `2^18` → `2^16` bits |
| 128 bytes | 9.25 s / 1,176,388 bytes | 151 ms / 158,902 bytes | `2^19` → `2^17` bits |

A compression's proof falls from about 284 kB to 3,160 bytes; what remains of the proof is the
`BinPcs` opening (90% of it).

**Where the design fits hardware, and where it stalls.** Committing (an additive FFT over
`GF(2^64)` and a TurboSHAKE Merkle tree), the gate rows, Twist, wiring and the opening are
carry-less multiplications and XORs over packed bit tables driven by 256-entry byte tables;
together they are 30 ms of 0.79 s. That is SIMD- and GPU-friendly bit-slicing, but it is not the
`int8` GEMM shape a matrix unit wants. The other nine tenths is the SHA-256 `F_p` PIOP and its
BitZ bridges: 61-bit field sumchecks and a grand product in the exponent of `GF(2^320)^*`,
scalar-heavy and the worst fit of all. The stall is exactly the remaining non-native part.

## 9. The chain

Each link, where it lives, and its state. *Proved* means a Lean theorem with no `sorry` and no
new axiom; *tested* means Rust tests with teeth and no Lean proof.

| # | Link | Where | State |
| --- | --- | --- | --- |
| 1 | HOL4 `panSem` is what the Lean port computes, linked from `articles/pancake/ORDER` (101 articles, empty `MISSING`) and composed with every compiled construct | `lean/PanZk/HolMeta/PanSemArticleBridge.lean` (`checkPanSemEvaluateExact`, `panEvaluateEquations_of_article_export`, `linked_article_pan_evaluate_port`), `CompilerBridge.lean` (`hol_linked_article_panSem_*`, `hol_panSem_*`), `LinkFastSem.lean` (`tmTyMatchF_sound`, `linkFastSem_residual_sound`), `articles/pancake/{min,bool}.ot.art.xz` | **proved** directly from exact AST+type match on `panSem.ot.art.xz` export `[139]` (live-checked by `panzk-art --check-port`; `min`+`bool`+`marker`+`normalForms`+`sat` `BASE`/exit `0`; full 101-article `VLINK` open axioms `-95.9%`), eliminating abstract `PanEvaluateEquations`; **remaining boundary:** structural `PanSemArticleModel` carrier mapping in `linkModel` + `Sat` of 148 distinct upstream `.otd` residual axioms |
| 2 | panLang → crepLang | `lean/PanZk/Pancake/CompileProof` (`pc_compile_correct`, `compile_prog_correct`) | proved for the compiled fragment |
| 3 | crepLang `Crep.evaluate` ↔ unrolled `mexec` (including per-loop tight bounds & `Region.theta`) | `mexec_sound`, `mexec_complete_tight`, `recognized_sound_with`, `lowerPanToRegion_while_is_theta` | proved |
| 3a | Parameterized entries, acyclic internal calls, subword loads/stores (`LoadByte`/`StoreByte`/`Load32`/`Store32`) | `pan_params_sound_strong`, `pan_inline_sound`, `subword_sound`, `subword_twist_sound` | proved |
| 3b | `PanSafe`-discharged emitted artifact soundness + kernel-checked non-vacuity | `emitted_pan_sound`, `emitted_pan_params_sound`, `emitted_*_inhabited` (`Artifact.lean`) | proved |
| 3c | Compiler Twist-RAM `O(1)` event ports (eliminating `O(ncells^2)` mux trees) | `TwistRam.twistRam_sound`, `twistRam_binary_sound`, `twistRam_complete` | proved |
| 3d | Verified angelic `@witness` certificates (`u256`, `@farkas_cert`, `@merkle_verify`) | `lean/PanZk/Compile/AngelicCert.lean` (`u256RecordAdd_twistRam_binary_sound`, `u256ModReduce_sound`, `farkas_twistRam_binary_sound`, `merkle_verify_angelic_sound`), `crates/panzk-zkvm/src/angelic_cert.rs` | proved in Lean + tested with falsifiers in Rust (`zk_angelic_certs`) |
| 4 | a program without calls, as steps, is `mexec` of one statement | `execAll_eq_mexec` | proved |
| 5 | a `call` step is a Pancake/crepLang `ExtCall` | `PanSemPort.evalWithOracle`, `pan_evaluate_port_oracle_extCall`, `hol_panSem_appGlue_witness_sound` | proved for `Pan.evaluate` (`evalWithOracle`); **open** for `Crep.evaluate` (whose port FFI oracle remains fixed) |
| 6 | externalized run + handlers ⟹ source run | `run_sound`, `slice_sound`, `AppGlue.angelic_witness_sound`, `CodecGlue.cose_slice_glue_sound`, `CodecGlue.jwt_claims_slice_glue_sound` | proved |
| 6a | VOLEitH Quicksilver RBR soundness on concrete `BinExt320` (`hemb`, `hadd`, `hsmul`, `huniv` discharged via `voleHashExt`) | `BinExtVole`, `VoleQsRbr.delta_round_binExt320`, `chi_round_binExt320`, `kos_line_voleHash`, `kos_round_voleHash_qromS` | proved |
| 6b | Sub-500 KB WebAuthn passkey hybrid WHIR Round-0 (400-bit Merkle) + `Ring71`/OuterLab tail + VOLE/MAC-link RBR soundness (`444 KB` `faest-128s`, `492 KB` `qrom-s`) | `PanZk.Passkey.JointWhirP256` (`p256LinkedRing71TailSchedule_ok`, `whirR0Ring71TailCheck_sound`), `ZkPasskeySound.zk_passkey_ring71_tail_rbr_sound` | proved (`≤ 2^-128` QROM at `2^64` queries, `0 sorry`, `0 native_decide`); **open:** Rust `verify_zk` / `Ring71` tail refinement to `Sat` |
| 7 | handlers read responses and requests from the initial and final state | `PanZk.Zkvm.ProgramBundle.program_run_eq_runF`, `PanZk.Passkey.passkey_run_eq_runF` | **proved** for every well-formed `ZkvmProgram` (`P.wfB = true`) and for the passkey program (`docs/PASSKEY.md`), by `run_eq_runF` |
| 8 | load with ghost variables = plain load | — | open (section 5) |
| 9 | `mexec` of the externalized statement ⟸ the binary gate table is satisfied | `binary_compile_sound`, `binary_region_sound` | proved; for the `F_p` descriptor `compile_sound`, fully public column |
| 10 | the same with only some port bits pinned | `binary_compile_sound` (every port is a committed wire) | proved for the binary path; for the `F_p` path planned |
| 11 | the SHA-256 descriptor computes the compression | `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound` | proved |
| 11x | (XOR-AND backend) `shaCircuit` satisfied ⟹ its outputs are `sha256Compress` of its inputs | `PanZk.Zkvm.Sha256XorAnd.sha256_xorand_sound` | proved; no link 16 on this backend |
| 9x | (XOR-AND backend) the lowered gate table satisfied ⟹ the gate table's rows and copies hold | `PanZk.Zkvm.GatesXorAnd.lowerSat`, `binary_compile_sound_xorand` | proved |
| 16x | (XOR-AND backend + `panzk-zktls`) the rows hold ⟸ `XorAndCo`/`XorAndZkCo`'s claim (with Round-0 statement absorption) | `crates/panzk-xorand/src/{lib,blake3,chacha20}.rs`, `crates/panzk-zktls/src/lib.rs` | tested with falsifiers and hiding checks; open in Lean |
| 12 | the wiring's byte order, padding, and application wiring (`WiringSpec` / legacy `System::wiring` / `spine_wiring_for`) | `lean/PanZk/Zkvm/ProgramBundle.lean` (`wiringSpec_sound`, `wiringSpec_xorand_sound`, `aligned_bits_eq_cellAddr`), `crates/panzk-zkvm/src/bundle.rs`, `crates/panzk-zktls/src/lib.rs` | **proved** in Lean and emitted directly by `panzk-zkvm-emit` for general `.sexp` `ZkvmProgram`s (`slice_k4`, `kv_commit_blake3`, `merkle_update_sha256`); standalone `panzk-zktls` (`spine_wiring_for`) and legacy `System::wiring` remain tested with falsifiers |
| 13 | Twist identities ⟺ memory consistency, and their zero-check error | `Dsig.Piop.Twist.twist_identities_iff`, `twist_read_write_zero_check` | proved; its sumcheck composition as in `notes/twist.md` |
| 14 | descriptor satisfiable ⟸ `dsig-piop` accepts and its claims hold | `crates/dsig-piop` | not proved in Lean |
| 15 | deferred public columns | `prove_deferring` | tested |
| 16 | `F_p` claims ⟸ one `E`-claim per table point (SHA-256 only) | `crates/dsig-spine/src/piop.rs`, BitZ bridge | tested; open in Lean |
| 16b | the gate rows hold ⟸ the zero-check's claims | `crates/dsig-spine/src/circuit.rs` | tested; open in Lean |
| 17 | wiring holds ⟸ its claim | `crates/dsig-spine/src/wiring.rs`, `Dsig.Spine.Wiring.wiring_zero_test` | the random weighting proved; its sumcheck tested, open in Lean |
| 18 | a segment claim is a table claim | `Dsig.Spine.mle_lift` | proved |
| 19 | all claims ⟸ the batched statement | `Dsig.Spine.batch_bad_challenges_le`, `spine_sound` | proved |
| 20 | the batched statement ⟸ `BinPcs` accepts | `crates/dsig-binfield/src/pcs.rs` | not proved in Lean |
| 21 | Fiat–Shamir | all of the above are stated for interactive challenges | open |

Reading the table from the top: links 1–8 take HOL4's `panSem.ot.art.xz` export `[139]`
semantics of the source program to the externalized statement with handlers (with structural
`PanSemArticleModel` carrier mapping in `linkModel`, `Sat` of 148 upstream `.otd` residual axioms,
and `Crep.evaluate` FFI parameterization explicitly noted); 9–13 take that to satisfiability of
relations on bit columns (with Lean-emitted `WiringSpec` + `wiringSpec_sound` closed for general
`.sexp` `panzk-zkvm` programs, and standalone `panzk-zktls` wiring tested with falsifiers); 14–21
take those to an accepted proof.
