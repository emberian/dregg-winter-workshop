# Exploring the semantic zkVM's architecture

Lane `explore-zkvm`, 2026-11-29. The question: given the 2024–2026 literature, is the spine of
`docs/SEMANTIC_ZKVM.md` (one committed `GF(2)` bit table, coprocessors returning claims on it,
one batched opening) the right architecture, and what would we build fresh? This note records
what was read, what was considered, the numbers, what was built, and what is still open.

## 1. What was read

Prior repos (inventory by a read-only sweep; nothing there implements a binary-field adder or
SHA-256: every SHA-256 in the tree is over `F_p`, with integer carries):

* `dsig-v2/crates/dsig-realcrypto/src/sha256_circuit.rs`: today's SHA-256, a 128-row `F_p`
  descriptor, proved by `dsig-piop` and bridged to bits by `dsig-ring-switch/src/bitz_bridge.rs`.
* `dsig-v2/crates/dsig-spine/src/circuit.rs`: 2-input gate rows over `GF(2)`, operand copies by
  wiring. The cheapest existing native route, but XOR costs a row and every operand is copied.
* `obend/lean/Obend/Crypto/BinarySpartanAndShout.lean`: a Lean spec of Spartan over
  `GF(2^128)` with a char-2 Shout (exact Hamming weight one, not the unsound unit-sum check); no
  prover.
* `zkml-research/docs/LEAF-PROVER-DECISION.md`: certificate leaves moved to characteristic 2
  (Keccak: 1.96M committed bits per permutation over BabyBear against ~38.4k in char 2).
* `breadstuffs/.docs-history-noclaude/research-binius.md`: Binius64 rejected as a *backend* in
  2026-05 (no ZK, no recursion, unstable); its arithmetization was not the objection.

Papers (`~/paperbin`, read in full or as summary cards):

* `2026-1656-binaryspartan-setty.txt`: Spartan over binary fields; SHA-256 as 30,376 bit-R1CS
  constraints per compression, one 128-byte hash in 3.3 ms (M4 Max, 12 threads).
* `binius64-blueprint-spec.txt`: AND constraints on 64-bit words whose operands are XORs of
  shifted words; addition by a committed carry word and `(x + cin)(y + cin) = cin + cout`
  (App. A); a shift-reduction sumcheck (§4.7) instead of copies.
* `2026-flock-fast-proving-batch-boolean-computations-2607.27491.txt`: the same shape with more
  sumcheck engineering; ~31,400 witness bits per compression.
* `2024-frigo-shelat-anonymous-credentials-from-ecdsa-ligero-sumcheck-2024-2010.txt`
  (Longfellow): SHA-256 in `GF(2^128)`, ECDSA natively in `F_p256`, glued by a MAC `a x + b`
  computed in both circuits, not by a ring-switch bridge. Its char-2 adder is the "sum in the
  exponent of `GF(2^k)^*`" trick, the same grand product our BitZ bridge pays for.
* `2026-frigo-shelat-sumcheck-bit-packing-2026-2770.txt`: trace-based bit packing; zero
  knowledge for packed bits with only linear constraints.
* `eprint-2026-2141-bitz-...txt` (BitZ): SHA-256 as an integer "CM" relation in 7,144 bits.
* `twist-and-shout-2025-105.txt`, `2026-jolt-atlas-...txt`: lookups for irregular operations.
* `bchks-proximity-gaps-BINARY-COUNTEREXAMPLES-2025-2055.txt`: refutes proximity-gap conjectures
  over characteristic 2 at or beyond the Johnson radius, at low rates. `BinPcs` stays in the
  unique-decoding radius with challenges in `GF(2^320)`, so it is outside the refuted regime.

## 2. Where the spine is right

* **One committed bit table.** Every 2026 binary-field system (BinarySpartan, Flock, Binius64)
  commits the witness once as bits through ring switching. That is our `BinPcs` + spine.
* **Coprocessors returning claims, one opening.** BinarySpartan's outer/inner sumcheck pair is
  exactly a coprocessor in this sense, and it composes with the spine unchanged (section 4).
* **Twist over committed bits at chunk size 2**, wiring for `pub` and composition, regions
  without a program counter: nothing in the literature argues against them.

## 3. Where it is wrong

1. **SHA-256 over `F_p` with BitZ bridges.** It was nine tenths of the slice's prover. Measured
   below: 68x slower and 89x more coprocessor proof than the same compression as `GF(2)` AND
   constraints. BitZ's own paper says pure binary systems win for bulk hashing.
2. **2-input gate rows with copied operands.** `CircuitCo` commits `o, x, y` per gate and copies
   every operand through wiring; an XOR costs a row. An AND-constraint row with XOR operands
   dominates it: XOR, NOT, rotation and copying are free. The program's gate table should be
   lowered to the same rows (open; section 6).
3. **Prime-field work through the bit table.** For the passkey, five sixths of the P-256 proof
   is the adapter that evaluates an `F_p` descriptor's committed columns as bits and bridges them
   (`docs/PASSKEY.md`, "Where P-256's cost is"). Longfellow keeps ECDSA in its own field and
   glues fields with a MAC. This is the next change that matters (section 6), and it is not
   built here.

## 4. Alternatives for SHA-256, and why each lost

Costs per compression. Committed bits are what the table pays for; "rows" is the zero-check size.

| design | rows / constraints | committed bits | extra machinery | verdict |
| --- | --- | --- | --- | --- |
| today: `F_p` descriptor + 2 BitZ bridges | 128 rows x 310 columns over `F_p` | 2^17 table | PIOP over `Ext5`, LogUp, two GKR grand products in `GF(2^320)^*` | measured: 3.24 s, 282,574 bytes |
| **A. XOR-AND rows (built)** | 23,296 | 24,064 (2^15) | outer zero-check + inner sumcheck | measured: 48 ms, 3,160 bytes |
| B. `CircuitCo` gates, ripple carry | ~150k gates (inference: ~5 per adder bit plus XOR gates) | ~3 x 2^18 + ~300k wiring copies | none new | loses to A by ~20x in committed bits; no reason to build |
| C. Binius64 word rows + shift reduction | ~728 word constraints (inference) | ~31.7k | a 21-variable shift-reduction sumcheck | same committed bits as A; would cut the verifier's `W~` evaluation (A: 12 ms) by working on 64-bit words; worth it only once the verifier matters |
| D. BitZ CM relation | — | 7,144 | the BitZ grand product, which is what costs today | lost: the bridge is the cost |
| E. Shout adders (char 2) | one lookup per addition | 256 address bits + 32 per addition | one-hot with exact Hamming weight (the char-2 unit-sum trap) | lost for SHA-256 (~10x A's bits); right for irregular tables |
| F. GKR + Ligero (Longfellow) | 66,747 quads, depth 13 | the VC transcript only | a second commitment (Ligero) | breaks the one-table spine; its idea for *cross-field glue* is the one to take (section 6) |

Not a prover change but noted: trace-based packing (2026/2770) is a cheaper zero-knowledge
packing than the lane masking of `zk_bitpcs` (section 2.1 of the design doc).

## 5. What was built

### 5.1 Lean (`lean/PanZk/Zkvm/XorAnd.lean`, `lean/PanZk/Zkvm/Sha256XorAnd.lean`)

* Rows `w(out) = A(w) B(w) + C(w)` over XOR forms; `Sat C w` = every row holds.
* A builder `B` (wire counter in, rows appended out: a later action cannot drop a row) and a
  program logic `Sound` with `Sound.bind`.
* Gadgets with soundness: `xorW`, `rotrW`, `shrW`, `constW` (no rows), `andW` (32 rows), `addW`
  (32 rows; the carries are the forms `x_i + y_i + z_i`, never committed; bit `i + 1` is pinned
  by `maj(x, y, c) = c + (x + c)(y + c)`; `Denotes.add` from `BitVec.carry_succ`).
* `compressW`: FIPS 180-4 §6.2.2 on words of forms, with `Ch = g + e(f + g)` and
  `Maj = b + (a + b)(b + c)`. 23,296 rows on 24,064 wires.
* **`sha256_xorand_sound`**: an assignment satisfying `shaCircuit` whose input wires hold `hin`
  and `m` has output forms holding `Dsig.Emit.RealCrypto.sha256Compress hin m`. Axioms:
  `propext`, `Classical.choice`, `Quot.sound`. It is about the same specification, the same
  object (`H_in`, block) and the same relation (`H_out` of the compression) as
  `sha256Compress_sound` for the `F_p` descriptor, so it closes link 11 of the design doc's
  chain for the new backend, and the new backend has no link 16 (no bridge).
* `panzk-xorand-emit sha256` prints `shaCircuit`; the artifact is
  `crates/panzk-xorand/artifacts/sha256.xorand`.

### 5.2 Rust (`crates/panzk-xorand`)

`XorAndCo`, a spine coprocessor on one segment (wire `i` at index `i`):

1. outer zero-check `sum_k eq(tau, k) (a_k b_k + c_k) = 0` (degree 3, `mu` row variables), ending
   in claims `a~(rho), b~(rho), c~(rho)`;
2. inner sumcheck `a + gamma b + gamma^2 c + K = sum_x W(x) m(x)` (degree 2, segment variables),
   ending in one claim `m~(rho')`; the verifier computes `W~(rho')` from the rows.

Soundness error `(4 mu + 2 s + 2) / |E|` with `|E| = 2^320`. Not proved in Lean: the two
sumchecks (the same gap as links 16b and 17 of the design doc).

Tests: the emitted circuit matches FIPS `compress` on eight chained random blocks; a row reading
ahead is refused; a tooth for the carry rows (a circuit with one carry row's `A` set to `0` has
its own satisfying assignment with a wrong hash, which the real circuit rejects at exactly that
row); on the spine, an honest proof verifies and another digest is refused; a tooth per verifier
check (a committed output bit flipped: rejected by the outer check, accepted without it; the
same lie with the outer vectors repaired: rejected by the inner check, accepted without it).

### 5.3 The slice (`crates/panzk-zkvm`)

`System::embedded_with(k, Backend::XorAnd)` proves each block's compression with `XorAndCo`
instead of the `F_p` descriptor. The statement is the same: the wiring of the schedule bytes,
the chaining and the digest goes through the same three position helpers for both backends.
Every slice test, including the five teeth, runs with both.

Under the same backend the program's gate table is checked as XOR-AND rows too
(`lean/PanZk/Zkvm/GatesXorAnd.lean`, `fb614d0`): `lower` writes each live gate as one row whose
forms read the operand wires, and `lowerSat` gives the hypothesis of `binary_compile_sound`
(`binary_compile_sound_xorand`). The program segment shrinks from 2^16 bits (`o, x, y`) to
2^14, and the wiring loses its 18,436 operand copies. A test checks that the lowered table's
wires are the gate table's for every embedded size.

### 5.4 The passkey (`crates/panzk-passkey`, `76c9961`)

`ShaCall::new(name, len, ShaBackend::XorAnd)` proves the passkey's three calls (seven blocks)
the same way; `tests/passkey.rs` runs its whole suite against the backend `PANZK_SHA_BACKEND`
names.

## 6. Measurements

Linux i9-12900 (24 threads, shared, load average 22–24), `RUSTFLAGS='-C target-cpu=native'`, median of 5.

One compression, digest pinned by wiring (`crates/panzk-xorand/examples/sha256.rs`, `8e28f45`):

| | threads | prove | of which coprocessor | verify | proof | of which coprocessor | table |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `F_p` + BitZ | 1 | 3.24 s | 3.23 s | 47 ms | 370,606 | 282,574 | 2^17 |
| XOR-AND | 1 | 47.8 ms | 42.3 ms | 11.9 ms | 28,502 | 3,160 | 2^15 |
| `F_p` + BitZ | 4 | 1.57 s | 1.56 s | 31 ms | 370,606 | 282,574 | 2^17 |
| XOR-AND | 4 | 30.0 ms | 24.6 ms | 11.8 ms | 28,502 | 3,160 | 2^15 |

The vertical slice (`examples/slice.rs`, `6eab855`: SHA-256 on XOR-AND, the program still on
the gate rows), prove / verify / proof bytes:

| payload | blocks | threads | `F_p` + BitZ | XOR-AND |
| --- | --- | --- | --- | --- |
| 32 B | 1 | 1 | 3.17 s / 70 ms / 478,696 | 75 ms / 22 ms / 142,050 |
| 32 B | 1 | 4 | 1.74 s / 58 ms | 83 ms / 31 ms |
| 64 B | 2 | 1 | 6.14 s / 124 ms / 849,044 | 180 ms / 42 ms / 198,970 |
| 64 B | 2 | 4 | 3.04 s / 92 ms | 131 ms / 40 ms |
| 128 B | 3 | 1 | 9.25 s / 186 ms / 1,176,388 | 201 ms / 52 ms / 214,256 |
| 128 B | 3 | 4 | 5.50 s / 151 ms | 171 ms / 53 ms |

With the program's gates lowered too (`fb614d0`, i9-12900, same conditions), XOR-AND only:

| payload | threads | prove | verify | proof (opening) | table | wiring copies |
| --- | --- | --- | --- | --- | --- | --- |
| 32 B | 1 | 65.8 ms | 24 ms | 108,538 (97,178) | 2^16 | 2,448 (was 20,884) |
| 32 B | 4 | 42.7 ms | 17 ms | | | |
| 64 B | 1 | 114 ms | 33 ms | 144,828 (130,108) | 2^17 | 2,704 |
| 128 B | 1 | 151 ms | 44 ms | 158,902 (139,862) | 2^17 | 5,204 |
| 128 B | 4 | 99 ms | 32 ms | | | |

Against `F_p` + BitZ on the same run (32 B, one thread: 3.10 s, 70 ms, 478,696 bytes, 2^18; 128 B:
9.25 s, 186 ms, 1,176,388 bytes) that is 47x and 61x in prover time, 4.4x and 7.4x in proof size.

For the SHA-only step, the table halves (2^18 to 2^17 bits for 32 bytes, 2^19 to 2^18 for 64 and 128) because a
compression is 2^15 bits instead of a 2^17-bit `F_p` round table. SHA-256's share of the proof
falls from 283,742 to 3,160 bytes per block. What is left of a 142 kB proof is the `BinPcs`
opening (131,090 bytes): the next thing to cut is the opening, not a coprocessor. At four threads
the XOR-AND prover does not speed up on this shared box (load 20 to 44): its sumchecks are 2^15
rows, too small to amortize the thread pool.

The passkey (`examples/passkey.rs valid 3`, EPYC-Milan, 32 threads, load 5 to 15, `76c9961`,
median of 3):

| SHA-256 backend | prove | of which SHA-256 (7 blocks) | P-256 | verify | proof | of which SHA-256 |
| --- | --- | --- | --- | --- | --- | --- |
| `F_p` + BitZ | 33.3 s | 8.71 s | 18.8 s | 573 ms | 5,969,674 | 2,070,174 |
| XOR-AND | 24.8 s | 0.26 s | 18.9 s | 366 ms | 3,894,124 | 22,120 |

SHA-256 goes from a quarter of the passkey prover to 1%; P-256 is now 76% of the prover and 70%
of the proof (2,734,416 bytes), which is section 3's third point.

## 7. Open

* The two sumchecks of `XorAndCo` in Lean (as links 16b and 17).
* Completeness of `shaCircuit` in Lean (every input has a satisfying assignment): tested by
  evaluating it on random blocks, not proved.
* That each artifact is the emitter's output is checked on a box (`panzk-xorand-emit check`,
  `panzk-zkvm-emit xorand` compared byte for byte), not by a Rust test: the Rust tests cannot
  run Lean.
* Folding the wiring's sumcheck into `XorAndCo`'s inner sumcheck (both are `sum_x W(x) m(x)`),
  and inlining the lowered program's linear rows (XOR, NOT, constants) as forms instead of
  committing them.
* The `BinPcs` opening is now 92% of the slice's proof.
* The verifier's `W~(rho')` costs 12 ms (a lookup per wire occurrence, 229,384 of them):
  design C (word rows) or a committed sparse matrix would cut it.
* Zero knowledge: `XorAndCo` has no masked mode.
* P-256: the change that matters most after this one, designed here and not built. Today
  (`docs/PASSKEY.md`) its 2,738,856-byte proof is the descriptor's PIOP (445,162), the
  evaluations of all its committed columns as bits of the spine table (1,427,040) and the BitZ
  bridges of those evaluations (865,626). Only about 768 of those bits are read by anything else
  (the 256-bit digest `e` and the two 256-bit key coordinates, through the wiring). The design:
  commit the descriptor's internal columns in its own `F_p` commitment (WHIR, as `dsig-piop`
  already does for a standalone proof), and put only the interface columns on the bit table,
  bridged once. Cost model, every figure an estimate to be measured: the bit evaluations and
  bridges scale with the bridged columns, so dropping from all columns to the interface removes
  most of the 2.29 MB; the WHIR openings of the internal columns are added back (the standalone
  `sha256_circuit` proof, 1.70 MB for 310 columns, is the nearest measured comparison and says
  this is not free). The alternative with the cheapest glue is Longfellow's: a MAC `a x + b` over
  `GF(2^k)` computed in both circuits after both commitments (Protocol 3.8 of 2024/2010), which
  costs a few gates per shared word instead of a grand product per bridged column. Which wins
  depends on that WHIR cost, which is the first thing to measure; owned with `passkey-zk` and
  `dsig-realcrypto-zk`.
