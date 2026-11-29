# The semantic zkVM

A zkVM usually proves a CPU: a program counter, a fetch/decode table, a register file, and a
memory argument, with the source program reduced to an instruction trace. The machine described
here has none of the first three. Its instruction set is the *semantics of the source language*:
a Pancake/crepLang function is lowered to a region (single-entry, single-exit, RVSDG `γ` for a
conditional and `θ` for a loop), every operation of the region is proved in the algebra where
it is cheapest, and all of those proofs speak about columns of **one committed bit table**.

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

### 1.2 Exact machine types

A value of the IR has one of the following types. The third column is how many bits of the
committed table one value occupies; nothing else is ever committed for it.

| Type | Values | Committed bits |
| --- | --- | --- |
| `u8`, `u32`, `u64`, `u256` | machine integers | 8, 32, 64, 256 |
| `bytes n` | `n` bytes | `8 n` |
| `bool` | one bit | 1 |
| `Ram K w` | `K` cells of `w` bits, read and written over time | see section 4 |
| `Lut` | a public table | 0 (public) |
| `tensor` | `F_p` tensors of a `Box` | 61 per entry |

The compiler of this repository (`lean/PanZk/Compile/`) produces `u64` only: `Word` is
`BitVec 64` and a compiled circuit has one wire per bit. `u8`/`u32`/`u256`/`bytes` are widths of
the same bit columns and need no new proof machinery; they appear in the slice as the byte view
of `Ram` cells and as the 32-bit words of SHA-256. `Lut` (`Region.lut`, proved by
`crates/dsig-hypergraph/src/shout_lookup.rs`) and `tensor` (`Node::Box`, proved by the optic
prover in `crates/dsig-hypergraph`) are **reused** as they stand and are not yet coprocessors of
the bit table: they commit in WHIR over `F_p`. Moving them onto the spine is the adapter of
section 3.3 applied to their columns. **Open.**

### 1.3 Qualifiers: `pub` and `sec`

Every interface bit of a region (a bit of an input, of an output, of an initial `Ram` cell) is
`pub` or `sec`.

* `pub`: the verifier knows the bit. It is enforced by a constant constraint of the wiring
  coprocessor (section 3.2) on the bit's position in the table.
* `sec`: the bit is existentially quantified. It is committed and constrained only by the
  coprocessors that read it.

There is no third kind and no separate "public input column" in the proof: the public column
`pub` of a compiled descriptor (`lean/Dsig/Compiler/RegionDescriptor/Descriptor.lean`) becomes a
committed bit column `io`, and the qualifier decides whether a row of `io` is pinned to a
constant. The statement proved is therefore `∃ sec. program(pub, sec) = pub'`.

### 1.4 `@witness` hints

`@witness x := f(...)` asks the prover for a value that the circuit does not compute. In the IR
it is a `sec` input of the region together with a *proof obligation*: a predicate `ok(x, ...)`
that the region must check. The obligation is part of the source program, so the compiler
proves it like any other code; the hint function `f` is prover-side only and has no semantics.

A hint with no obligation is unsound and is rejected at the source level: the event
externalization of section 5 is exactly a family of hints (a read's response, a call's result)
whose obligations are discharged by coprocessors instead of by the region.

## 2. The commitment spine

**One table.** A proof commits a single bit table `m : {0,1}^n → F_2` with `BinPcs`
(`crates/dsig-binfield/src/pcs.rs`, **reused**): one committed bit per bit, a 50-byte Merkle
root, and one opening that proves any number of claims `m~(z_i) = v_i` over
`E = GF(2^320)` together. The opening batches its claims by powers of a challenge `η`
(`pcs::open`, step 3).

**Layout.** `crates/dsig-spine/src/layout.rs` (**new**). The table is cut into *segments*, each
an aligned sub-cube `{0,1}^k` at an offset that is a multiple of `2^k`. A claim `(z, v)` on a
segment is the claim `(z ‖ sel, v)` on the table, where `sel` is the segment's offset bits as
constants of `E`. Lean: `Dsig.Spine.Layout.mle_segment` (**new**).

**Protocol.** `crates/dsig-spine/src/spine.rs` (**new**), generalizing
`crates/dsig-ring-switch/src/seam.rs::prove_keccak_bitz` (which hard-codes two provers, a
Keccak-GKR and one BitZ bridge, on a table owned by the Keccak crate):

1. The prover fills every segment and commits the table once. The root, the layout and the
   public statement are absorbed.
2. The coprocessors run in a fixed order on the same Fiat–Shamir transcript. Each one writes its
   own messages and returns claims on its segments.
3. One `pcs::open` proves all returned claims.

The verifier replays step 2, collecting the same claims from each coprocessor's verifier, and
checks the one opening. Nothing but the root is committed, with one exception that is stated
where it occurs (the BitZ mask table, section 3.3).

**Soundness of the batching.** `lean/Dsig/Spine/Batch.lean` (**new**): if `K` claims are
combined as `Σ η^i (v_i - t_i)` and at least one is false, at most `K - 1` values of `η` in any
set of distinct challenges make the combination vanish (`batch_bad_challenges_le`), so the
batching error is `(K - 1) / |E|`. Composed with the per-coprocessor bounds this gives
`spine_sound`: if the opening is correct for the batched claim and no challenge was bad, every
coprocessor's claim is true of the committed table.

## 3. Coprocessors

A coprocessor is a proof system for one relation on some segments. Its interface
(`crates/dsig-spine/src/spine.rs`, trait `Coprocessor`):

    prove(table, transcript)  → (messages, claims)
    verify(messages, transcript) → claims          or reject

with the contract: *if every returned claim is true of the committed table, then except with the
coprocessor's stated error the relation holds on its segments.* The spine never looks inside.

### 3.1 Native characteristic 2

* **Keccak** — `crates/dsig-keccak-gkr` (**reused**), adapted in
  `crates/dsig-spine/src/keccak.rs` (**new**, an adapter only). Relation: the `Output` segment
  is `Keccak-p` of the `Input` segment. Two claims.
* **Twist RAM** — section 4. **New.**
* **Wiring** — section 3.2. **New.**

### 3.2 Wiring: copy and constant constraints

`crates/dsig-spine/src/wiring.rs` (**new**). The public statement contains a list of pairs
`(p_i, q_i)` of table positions ("these two bits are equal") and a list `(p_i, c_i)` ("this bit
is `c_i`"). With `r` drawn after the commitment, all of them hold iff

    Σ_x  W_r(x) · m(x)  =  Σ_i eq(r, i) c_i,      W_r(x) = Σ_i eq(r, i) ([x = p_i] + [x = q_i])

except with probability `log(#constraints) / |E|`. One degree-2 sumcheck over the table reduces
this to one claim `m~(ρ)`; the verifier evaluates `W_r~(ρ)` from the public list in time linear
in the list.

Wiring is how coprocessors are composed: a `Ram` read value is the same bits as a region input,
a hash input is the same bits as some `Ram` reads, a `pub` bit is a constant. It replaces the
copy constraints, the public-input argument and the precompile I/O tables of a CPU-style zkVM
with one sumcheck and one claim.

### 3.3 Prime-field coprocessors: any Law #1 descriptor

`crates/dsig-spine/src/piop.rs` (**new**). `crates/dsig-piop` (**reused**) proves a Lean-emitted
descriptor over `F_p`, `p = 2^61 - 2^54 + 1`, and ends in evaluation claims
`column~(r) = v` over `Ext5` for the commitment scheme to discharge. The adapter makes the spine
that commitment scheme:

* Each committed column of the descriptor is a list of bit columns of a segment with integer
  weights: a bit column is itself; a column holding a `w`-bit integer is `w` bit columns with
  weights `2^b`. An honest integer column has small entries, and a column whose every entry is a
  `w`-bit integer is a legal assignment of the descriptor, so restricting the prover to it loses
  no completeness and only removes assignments from a cheating prover.
* A descriptor's *public* columns can be declared **deferred**: the PIOP treats them as
  committed (`dsig_piop::prove_deferring`, **new**, a small extension of
  `crates/dsig-piop/src/{prover,verifier,protocol}.rs`), and their bits live on the spine. This is
  how the `pub` column of a compiled program becomes the `io` column of section 1.3, and how the
  `H_out` of a SHA-256 compression becomes bits that wiring can route into `Ram`.
* All claims of a table at one point `r` are combined along a random column point `r_c` into a
  single `Ext5` claim `seg~(r, r_c) = Σ_s eq(r_c, s) u_s` on the segment, and
  `crates/dsig-ring-switch/src/bitz_bridge.rs` (**reused**; BitZ, integers in the exponent of a
  generator of `GF(2^320)^*`) turns that into one `E`-claim on the same bits. Each bridge also
  commits a small mask table of its own and opens it; that is the only commitment outside the
  spine.

Instances: the SHA-256 compression of `crates/dsig-realcrypto/src/sha256_circuit.rs` with its
pinned descriptor (**reused**), and every program compiled by `lean/PanZk/Compile/` (**reused**).
AES, P-256 and ML-DSA descriptors of `dsig-realcrypto` plug in the same way once they exist as
descriptors; that is another lane's work.

## 4. Memory: Twist over committed bits

`crates/dsig-spine/src/twist.rs`, `lean/Dsig/Spine/Twist.lean` (**new**).

**Choice.** The candidates were offline memory checking with timestamps (Blum et al.; Spice) and
Twist (Setty–Thaler, ePrint 2025/105: one-hot addresses and increments, no grand product).
Timestamp checking needs an order on integers (a range check per access) and a grand product
over a large field; neither is native to characteristic 2. Twist needs three things of its
committed data: Booleanity, Hamming weight one of each address chunk, and increments. Over a
one-bit-per-bit commitment Booleanity is free, and at chunk size 2 (Twist's parameter
`d = log K`) a one-hot chunk `(1 + a, a)` is determined by a single committed bit `a`, so Hamming
weight one is free as well. That matters here for soundness and not only cost: in characteristic
2 the usual check `Σ_k ra(k, j) = 1` only says the weight is *odd*, and a three-hot address
would read the XOR of three cells. Chunk size 2 is the instantiation with no such check.

**Committed.** For `T` accesses of a memory of `K = 2^κ` cells of `w` bits: the address bits
`a_i(j)`, the read value `rv_b(j)` and the write value `wv_b(j)`: `T (κ + 2w)` bits. A public
(or, for predicated stores, committed) write-enable `we(j)`. The initial memory `init_b(k)` is a
segment of the table (`sec`) or a public table (`pub`), bit by bit.

**Relation.** `Val(k, 0) = init(k)`; `Val(k, j+1) = Val(k, j) + [a(j) = k] · we(j) · (wv(j) + rv(j))`;
and `rv(j) = Val(a(j), j)` for every access. In characteristic 2 the increment is an XOR, and the
relation is linear in the value bits, so the `w` bit planes are checked together at one random
`r_b`.

**Protocol.** With `A(k, j) = Π_i (1 + a_i(j) + k_i)` (the virtual one-hot address):

1. *Read check.* `rv~(r_b, r_j) = Σ_{k,j} eq(r_j, j) · A(k, j) · Val(k, j)`. Sumcheck over
   `κ + log T` variables, the address variables first (degree 2), then the time variables
   (degree `κ + 2`). Ends in `a_i~(ρ_j)`, and a claimed `Val~(ρ_k, ρ_j)`.
2. *Val evaluation.* `Val~(ρ_k, ρ_j) = init~(ρ_k) + Σ_j LT~(j, ρ_j) · A~(ρ_k, j) · we(j) · (wv + rv)(j)`.
   Sumcheck over `log T` variables (degree `κ + 3`). Ends in `a_i~(σ)`, `rv~(r_b, σ)`,
   `wv~(r_b, σ)` and `init~(r_b, ρ_k)`.

The claims on the address columns at one point are folded along a random column point, so a
proof contributes five claims to the opening regardless of `κ` and `w`.

**Soundness.** `Dsig.Spine.Twist.twist_sound` (**new**): if the two cube identities hold, the
trace is a correct execution of the memory (every read returns the last value written to its
address, or the initial value), stated against an operational replay `Twist.replay`; the
sumcheck error is inherited from `Dsig.Category.sumcheck_false_claim_accept_bound` (**reused**).
Teeth (`crates/dsig-spine/tests/twist_teeth.rs`, `lean/Dsig/Spine/TwistTeeth.lean`): a wrong
read value, a stale read (the value before the last write), and a forged initial memory are each
rejected, and each is accepted by a named weakening of the checker.

**Cost, honestly.** The prover materializes `Val` as `K · T` elements of `E` (40 bytes each)
and folds it over the address variables. That is fine for the slice (`K T ≤ 2^17`) and is the
part of Twist that needs its sparse-`Val` prover algorithm for large memories. **Open.**

## 5. Effects: memory and coprocessor calls as events

Pancake's semantics (`panSem`, and the Lean port in `lean/PanZk/Pancake/`) threads a memory and
an FFI oracle through evaluation, and HOL4 also gives Pancake an interaction-tree semantics in
which an `ExtCall` is a visible event answered by the environment. The zkVM takes the second
view for *both* effects:

* a `Load`/`Store` is an event answered by the `Ram` coprocessor;
* `@sha256(ptr, len, out)` is an `ExtCall` event answered by the SHA-256 coprocessor, which
  itself issues `Ram` reads of its input and `Ram` writes of its output.

**Externalization.** `lean/PanZk/Zkvm/Events.lean` (**new**). A program is a sequence of *steps*:
a pure statement of the compiled fragment (`FStmt`, with its `ite` and bounded `while`), a load,
a store, or a call. `externalize` turns it into one memory-free `FStmt` over more variables: each
event gets *request* variables that the program assigns (an address, a value to store) and
*response* variables that it only reads (a loaded value). The pure program is compiled by the
existing verified compiler; its requests and responses are rows of the `io` column; wiring routes
them to the `Ram` trace and to the coprocessors.

`externalize_sound` (**new**): if the externalized program runs from an initial state carrying
responses `ρ` to a final state carrying requests `q`, and the event trace `(q, ρ)` is accepted by
the handlers (the `Ram` replay of section 4 and the specification `sha256` for calls), then the
source program runs on the initial memory to the same variables and the handlers' final memory.

**What is restricted.** Events occur at statically known positions: not inside an `ite` arm or a
`while` body. Predicated events (an enable bit per event, a committed `we`) are the extension;
the Lean RVSDG already has the shape of it (`predicatedGammaWriteBus` in
`lean/Dsig/Compiler/Rvsdg.lean`). **Open.**

## 6. The vertical slice

`programs/sha-msg.zk` and `crates/panzk-zkvm` (**new**). A message in `Ram`:

    cell 0      magic            (u64)
    cell 1      payload length   (u64, must be 32)
    cells 2..5  payload          (bytes 32)
    cells 6..9  digest buffer    (bytes 32, written by the call)

The function checks the magic and the length, calls `@sha256` on the payload with the digest
buffer as output, loads the four digest words and compares them with a `pub` digest. The
message is `sec`. The statement is: *there is a message with this magic and length whose payload
hashes to the public digest.*

Segments of the one table: the compiled circuit (`o, x, y, io` and the bits of `mx, my`), the
SHA-256 round table, the `Ram` trace and the initial `Ram`. Coprocessors: two PIOP adapters, Twist,
wiring. Measurements and the comparison with published SP1, RISC Zero and Jolt numbers are in
section 8.

## 7. The end-to-end theorem

For a source program `P` (a sequence of steps), public inputs `x`, and public outputs `y`:

> If the verifier accepts a proof for `(P, x, y)`, then except with probability at most
> `ε_pcs + ε_batch + Σ_c ε_c` over the verifier's challenges there are secret inputs `s` and an
> initial memory `M` agreeing with the `pub` bits of the statement such that the crepLang
> semantics of `P` from `(x, s, M)`, with `@sha256` answered by FIPS 180-4 SHA-256, terminates
> normally with outputs `y`.

and conversely every such execution within the loop bounds has an accepting proof. Section 9
lists the links of this statement and which of them are theorems today.

## 8. Measurements

Filled in by `crates/panzk-zkvm/examples/slice.rs`; see the end of this document.

## 9. The chain

See the end of this document.
