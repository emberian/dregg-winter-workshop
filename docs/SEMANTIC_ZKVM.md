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

What exists: the compiler produces `u64` only (`Word` is `BitVec 64`, one wire per bit). `u32`
and `bytes` appear in the slice as views of the same bit columns: the 32-bit words of SHA-256
and the byte order of a `Ram` cell are index arithmetic in the wiring (section 3.2), not new
proof machinery. `u8` and `u256` are not exercised. `Lut` (`Region.lut`, proved by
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

**`sec` is not hidden.** The proof is not zero-knowledge: a `BinPcs` opening is a deterministic
function of the table, and the BitZ bridge is HVZK only in its integer round
(`crates/dsig-ring-switch/src/bitz_bridge.rs`, "Zero knowledge"). `sec` means "not part of the
statement". Hiding it needs a hiding `BinPcs` and masked sumchecks. **Open.**

**What Lean says about it.** `compile_sound` is stated for a fully public column. The statement
needed here, "a public column that agrees with the statement on the pinned bits only, hence
`∃` the rest", is not yet a theorem; the compiler lane has it as a requested extension.
**Open** (owner: `panzk-vcompiler`).

### 1.4 `@witness` hints

`@witness x := f(...)` asks the prover for a value the circuit does not compute. In the IR it
is a `sec` input together with a *proof obligation*, a predicate the program must check; the
hint function is prover-side only and has no semantics. There is no surface syntax for it yet.
What exists is its one systematic use: a response variable of section 5 is a hint whose
obligation ("this is what the memory holds at that address") is discharged by a coprocessor
instead of by the program, and `run_sound` is the theorem that this is enough. A hint with no
obligation would be an unconstrained `sec` input, and `tooth_weak_handler_accepts_a_wrong_load`
is what goes wrong.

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
Lean**. **Open.** It is now nine tenths of the slice's prover (section 8): a compression is a
circuit of 32-bit additions and bitwise functions, and proving it over `F_p` and bridging back
costs what the compiled program cost before section 3.4. Moving it to `GF(2)` needs the adders
as carry chains (or a lookup); **open**, and owned with `dsig-realcrypto-zk`.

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

**In the slice.** The initial memory is all zero and public. The secret message enters as six
*input cycles* that write it, with `pub` addresses and `sec` values; a read-only cycle is one
whose write address and written value are wired to its read address and read value. 16 cells,
32 cycles, 6,400 committed bits, a 4,040-byte proof, 0.2 ms of proving.

**Soundness.** `Dsig.Piop.Twist.twist_identities_iff` (the pointwise identities are memory
consistency) and `twist_read_write_zero_check` (the error of the batched zero-check), by the
Twist lane; see `notes/twist.md` for what is open there. Teeth on the spine
(`crates/dsig-spine/tests/spine.rs`): a wrong read value, a stale read, a read of an unwritten
cell that claims a value (accepted only by a verifier told that initial image), and a flipped
address bit, each rejected by the Twist verifier.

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

* Events sit at fixed positions of the step list, not inside an `ite` arm or a `while` body.
  Predicated events need an enable bit per event. **Open.**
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

## 6. The vertical slice

`lean/PanZk/Zkvm/Slice.lean`, `crates/panzk-zkvm/sha-msg.sexp`, `crates/panzk-zkvm`. **New.**

    cell 0      magic            u64, "panzkv01"
    cell 1      payload length   u64, must be 32
    cells 2..6  payload          32 bytes
    cells 6..10 digest buffer    32 bytes, written by the call

    x6 := Load base;  x7 := Load (base + 8)
    call sha256 [base+16 .. base+40] -> [base+48 .. base+72]
    x8..x11 := Load (base + 48 ..)
    x5 := (x6 ^ MAGIC) | (x7 ^ 32) | (x8 ^ D0) | (x9 ^ D1) | (x10 ^ D2) | (x11 ^ D3)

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

The table (`2^18` bits, 32 kB): the program's wires (`2^16`), the SHA-256 round table (`2^17`),
the `Ram` trace. Coprocessors, in order: the program's gate rows over `GF(2)`, the SHA-256
descriptor, Twist, wiring. The wiring ties a response variable to the read value of its cycle;
a request variable to its cycle's address bits and its remaining bits to those of `base`; the
message schedule to the bytes the call reads, followed by the padding of a 32-byte message;
`H_out` to the bytes the call writes; every `pub` bit to its constant.

Tests (`crates/panzk-zkvm/tests/slice.rs`): the honest run verifies; a random payload at another
base verifies; another digest or base is rejected; and four teeth, each a table in which exactly
one thing is wrong and a checker with exactly that check removed accepts:

| Forgery | Rejected by | Accepted without |
| --- | --- | --- |
| the memory holds another magic than the program loaded | wiring | the 64 copies of that response |
| the program's result wires claim `0` on a run that computes otherwise | the gate rows | the gate rows |
| the payload hashes to something else and the loads return `D` anyway | Twist | the memory argument |
| the call hashes a block other than the one in memory | wiring | the 256 copies of the message schedule |

**Limits of the slice.** The variable numbering of the program is restated in
`crates/panzk-zkvm/src/program.rs` and checked against the emitted columns by a test, not
derived from Lean. The payload is exactly 32 bytes: the length is checked by the program and the
padding of a 32-byte message is a constant of the wiring, so no other length can be proved.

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
minutes. It now finds the instruction at run time (dsig-v2 `407b9c2`); the example prints the
backend it used. A timing run of the fixed build on that EPYC is queued and not yet back.

**Against published numbers.** The zksecurity `zkvm-benchmarks` report in the S-two book
(<https://docs.starknet.io/learn/S-two-book/benchmarks>, commit `f27856ec`, 3 July 2025; 48-vCPU
AMD EPYC-Rome, 184 GB, CPU only, SP1 and RISC Zero in their compressed/succinct modes) gives, for
SHA-256 of 256 bytes, its smallest size:

| System | Prove | Verify | Proof |
| --- | --- | --- | --- |
| Jolt | 1.66 s | 50 ms | 172 kB |
| RISC Zero | 11.2 s | 10 ms | 223 kB |
| RISC Zero, SHA precompile | 8.3 s | 22 ms | 223 kB |
| SP1 | 12.7 s | 108 ms | 1,316 kB |
| SP1, SHA precompile | 34.0 s | 83 ms | 1,316 kB |
| this slice (32 bytes and the parse) | 0.79 s | 28 ms | 478 kB |

What this comparison does and does not show:

* It is not like for like. Their input is 256 bytes (five compressions); the slice hashes 32
  bytes (one) and parses two words. Their machine has 48 threads; the slice ran on 4 on a busy
  laptop. Their SP1 and RISC Zero figures include recursion into one succinct proof; the slice
  has no recursion.
* It is one point. No size sweep was run, so nothing here separates this prover's fixed cost
  from its cost per compression or per gate. The published systems are flat at small sizes
  (SP1 takes 12.7 s at 256 bytes and 15.0 s at 2,048), so their rows are mostly fixed cost; the
  slice's 0.79 s is the cost of this one instance and should not be read as either.
* The cost per compression is worse. The SHA-256 phase of this run, one compression in its own
  `2^17`-bit segment with an `F_p` descriptor and two bridges, took 0.72 s. From the same
  report SP1 goes from 12.7 s at 256 bytes to 52.6 s at 32,768 bytes, about 0.08 s per
  compression. Several compressions in one table would share the bridges; that is not built and not
  measured.
* The proof is two to three times the size of Jolt's or RISC Zero's. 185 kB is one `BinPcs`
  opening at the 128-bit QROM target; 285 kB is the SHA-256 descriptor's PIOP proof and its two
  BitZ bridges, each bridge with its own mask commitment and opening.
* Verification is in the same range.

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
| 1 | HOL4 `panSem` is what the Lean port computes | `lean/PanZk/HolMeta`, `lean/PanZk/OpenTheory` (`checkText_sound`) | in progress, `panzk-kernel3`; today the port is checked against HOL4 `EVAL` vectors |
| 2 | panLang → crepLang | `lean/PanZk/Pancake/CompileProof` (`pc_compile_correct`) | in progress, `panzk-pan2crep` |
| 3 | crepLang `Crep.evaluate` ↔ unrolled `mexec` | `mexec_sound`, `mexec_complete` | proved (`panzk-vcompiler`) |
| 4 | a program without calls, as steps, is `mexec` of one statement | `execAll_eq_mexec` | proved (this lane) |
| 5 | a `call` step is a crepLang `ExtCall` | — | open: the port's FFI oracle is fixed, not a parameter |
| 6 | externalized run + handlers ⟹ source run | `run_sound`, `slice_sound` | proved (this lane) |
| 7 | handlers read responses and requests from the initial and final state | — | open (section 5) |
| 8 | load with ghost variables = plain load | — | open (section 5) |
| 9 | `mexec` of the externalized statement ⟸ the binary gate table is satisfied | `binary_compile_sound`, `binary_region_sound` | proved (this lane); for the `F_p` descriptor `compile_sound`, fully public column |
| 10 | the same with only some port bits pinned | `binary_compile_sound` (every port is a committed wire) | proved (this lane) for the binary path; for the `F_p` path planned by `panzk-vcompiler` |
| 11 | the SHA-256 descriptor computes the compression | `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound` | proved (`dsig-realcrypto-zk`) |
| 12 | the wiring's byte order and padding are FIPS 180-4 for a 32-byte message | `crates/panzk-zkvm/src/lib.rs` | tested |
| 13 | Twist identities ⟺ memory consistency, and their zero-check error | `Dsig.Piop.Twist.twist_identities_iff`, `twist_read_write_zero_check` | proved (`dsig-twist`); its sumcheck composition as in `notes/twist.md` |
| 14 | descriptor satisfiable ⟸ `dsig-piop` accepts and its claims hold | `crates/dsig-piop` | not proved in Lean |
| 15 | deferred public columns | `prove_deferring` | tested |
| 16 | `F_p` claims ⟸ one `E`-claim per table point (SHA-256 only) | `crates/dsig-spine/src/piop.rs`, BitZ bridge | tested; open in Lean |
| 16b | the gate rows hold ⟸ the zero-check's claims | `crates/dsig-spine/src/circuit.rs` | tested; open in Lean |
| 17 | wiring holds ⟸ its claim | `crates/dsig-spine/src/wiring.rs`, `Dsig.Spine.Wiring.wiring_zero_test` | the random weighting proved (this lane); its sumcheck tested, open in Lean |
| 18 | a segment claim is a table claim | `Dsig.Spine.mle_lift` | proved (this lane) |
| 19 | all claims ⟸ the batched statement | `Dsig.Spine.batch_bad_challenges_le`, `spine_sound` | proved (this lane) |
| 20 | the batched statement ⟸ `BinPcs` accepts | `crates/dsig-binfield/src/pcs.rs` | not proved in Lean |
| 21 | Fiat–Shamir | all of the above are stated for interactive challenges | open |

Reading the table from the top: links 1–8 take HOL4's semantics of the source program to the
externalized statement with handlers; 9–13 take that to satisfiability of three relations on
bit columns; 14–21 take those to an accepted proof. This lane proved 4, 6, 9 and 10 (binary
path), 18, 19 and the first half of 17, built and tested 12, 15, 16, 16b and 17, and found 5, 7
and 8 to be the gaps of its own design.
