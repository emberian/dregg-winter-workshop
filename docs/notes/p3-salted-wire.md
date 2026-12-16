# DWWP3S02 salted Pool5 transfer fixture

The [native experiment](../../dreggference/scripts/p3_salted_wire.rs) runs the
direct gate and wiring sumchecks on the deterministic Pool5 transfer, commits
the shared bit table with the [salted MMCS](p3-salted-bridge.md), and opens
one weighted claim. A fresh process verifies the packet from the public
statement and compiled plan alone. It uses the same Rust arithmetic and
Plonky3 library as the prover. This tests wire interoperability between
processes, with no second implementation of the cryptography.

Run from the workshop root on the warm host.

```sh
DSIG_THREADS=2 RAYON_NUM_THREADS=1 python3 -B dreggference/scripts/p3_salted_wire.py \
  --deps /tmp/dww-p3.xaBHIh/target/release/deps \
  --transfer /tmp/dww-direct-v2/transfer
```

The [driver](../../dreggference/scripts/p3_salted_wire.py) requires matching
nightly release libraries from Plonky3
`0d803737b681774186cd283b1fd2d8e493655c82`. It checks the local revision
marker and trusts the existing build. It regenerates the plan, pins its
SHA-256 and the exact `public.bin` and `words.bin` from the
`p3_native_trace.py` transfer fixture, and compares the packet digest after
verification. Only the prover receives the 6,176 witness words. Both
processes receive the 352-byte statement independently of the packet.

## Setup and binding

Use one cap root per tree, 23 bit variables, log inverse rate 5, first
folding 4, first reduction 2, folding 4, commitment OOD enabled, grinding 0
and a PCS target of 104 bits. All Keccak-256 inputs to the tagged hashers
start with ASCII `DWWP3S02` and one role byte. The roles are 0 for serialized
leaves, 1 for pairs of digests, 2 for the PCS challenger, 3 for the program
identifier, 4 for the initial outer state, 5 for subsequent outer draws,
6 for the mask seed and 7 for the salt seed.

The verifier computes the program identifier from the fixed `SETUP` bytes
followed by the complete plan. The initial gate state binds that identifier,
the statement and the first root in order. The PCS challenger starts with
the identifier and statement and observes the root through Plonky3. The
outer sumchecks determine the MSB-first point and constrain its value via
the native wiring evaluator. Neither verifier input comes from a prover
choice of point or setup.

## Codec

All integers and Poly64 values are little-endian. A Poly192 is three
Poly64 coefficients in library order. Digests are raw 32-byte strings.

1. Send the magic, program identifier, first root, 1,632 gate bytes, 72
   terminal ABC bytes, 1,080 wiring bytes and the 24-byte value.
2. Send 192 Poly64 tensor rows, one Poly192 OOD answer and four pairs
   of Poly192 sumcheck evaluations.
3. Twice send the next root, one OOD answer, four evaluation pairs, and
   the batch opening against the preceding root.
4. Send the 32-element Poly192 final polynomial, five evaluation pairs
   and the last batch. There are no grinding messages or trailing bytes.

Each batch contains all rows in query order, all salts in that same order,
a little-endian u16 sibling count and that many pruned frontier digests in
Plonky3 order. Every query contributes 16 field elements and exactly four
Poly64 salt words for one matrix. Repeated positions retain their rows and
salts. The MMCS checks the combined row and salt at each position and
shares the pruned paths. The count is bounded by queries times tree depth
before allocation. The full packet is bounded by 86,270 bytes.

| Tree | Queries | Depth | Row bytes | Total salt bytes | Fixture sibling hashes |
|---|---:|---:|---:|---:|---:|
| Base | 43 | 18 | 128 | 1,376 | 529 |
| Extension 1 | 31 | 16 | 384 | 992 | 328 |
| Extension 2 | 22 | 15 | 384 | 704 | 217 |

On 2026-12-15 the 72,956-byte canonical postcard opening round-tripped
through 66,558 wire bytes to the identical postcard encoding. The full
transfer packet was 69,438 bytes. The receiver reconstructs the typed proof
directly from bounded fields. Postcard is used only on the prover side.
Checks cover a changed profile in just the PCS challenger, changed
statement, rewritten header and outer profile, altered
root, gate and wiring messages, value, row, first and last salt bytes and
sibling in every tree, excess frontier digest within the bound, oversize
frontier counts, truncation and trailing data.

The public test seed is 32 copies of byte 19. The salt factory advances a
seeded stream for each constructor invocation. The verifier uses a dummy
seed and never commits. These deterministic fixtures offer no privacy.
Do not supply wallet material. No mask rank screen, adaptive privacy proof,
wallet entropy integration, folded advice or chain verifier is included.
The live DWWP3N01 profile and its acceptance rules are unchanged.
