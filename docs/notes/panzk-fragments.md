# Reuse an approved deployment across bank observations

15 December 2026 · [implementation](../../panzk/research/bank/src/fragments.rs)
· [cold experiment](../../panzk/research/bank/fragment_demo.py)

A reader can now check the two Run10 banks without retaining the ELF.
It enrolls the independently approved 2,382,344-byte executable once,
then retains a 3,118-byte registration and its independently stored
SHA256 pin. Both proof verification and public replay reuse it.

The enrollment constructs the exact ProgramData encoding for the pinned
program, loader, PDA and genesis deployment header. It retains the
1,016 bytes after the lamports word in chunk zero and twelve right-subtree
BLAKE3 chaining values computed at their original offsets. Each later
observation computes the varying first chunk and its path to the root.
It checks all 32 output counters and all 1,024 signed wrapping coordinates.
The same registration served the paid credit at slot 10 and both
refund records at slot 12. This fixes the local deployment header to
slot zero with Some(zero pubkey) authority. Other deployments need a
separately approved registration.

## Two explicit receipt modes

The public frontier mode carries other changed payloads and recomputes
the bank locally. The fragment proof mode carries their lengths,
metadata and one disclosed payload coordinate. The prover supplies the
rest as witness bits. Compression equations, links and signed sums remain
checked. The current transparent proof makes no confidentiality claim.

| Run10 package | Credit | Two expiries | Both banks |
|---|---:|---:|---:|
| Proof bytes | 341308 | 348020 | 689328 |
| Proof manifest bytes | 12410 | 13157 | 25567 |
| Proof plus manifest | 353718 | 361177 | 714895 |
| Public frontier, gzip | 8460 | 8786 | 17246 |

Add the one shared 3,118-byte registration, 459-byte trusted anchor
(including its enrollment pin) and 3,299 bytes of independently approved
orders. These figures exclude executables. The proof contains its raw
child vector and all framing and opening bytes. The manifests include
certificates, footer shreds and the raw parent vector.

Two-thread release runs on hbox produced the proofs in 1.84 and 2.20 s,
peaking at 250096 and 250592 KiB. Initial cold certified verification
was 70–80 ms per bank. A later isolated-directory replay under concurrent
host load had five-run medians of 227 and 257 ms, versus 9.24 and 9.79 ms
for public frontier replay. Enrollment took 4–7 ms in measured commands.
Treat these as measurements of the fixture, not a latency guarantee.

The isolated reader directory contained only the binaries, Python reader,
trusted pins, registration and packets. It contained neither ELF nor
capture files. Every reader produced the same three singleton roots and
197-byte records as the actual funded EVM results. Both modes also
produced the same two-record root. Comparison against the EVM results
runs separately from acceptance.

## Why the omitted images cannot cancel unnoticed

Rows have unique sorted keys. Every live encoding includes its key,
positive lamports, data length, executable flag and owner. For two omitted
sides the reader requires the same disclosed payload coordinate. If their
actual images were equal, their representatives would be equal too.
Rejecting equal representatives therefore rejects an unchanged row.
Different lengths or metadata also distinguish images. It may reject a
legitimate change when the sender selects an unhelpful coordinate. The
sender can disclose a coordinate that differs.

An optional same_middle flag permits old and new images to use one set
of witness wires for complete interior chunks. This is a constraint,
never a supplied CV. Each free chunk has a symbolic identity derived
from its image and byte offset. Only the verified flag assigns both uses
the same identity. Parent calls merge only with matching dependency
identities. The first chunk and partial final chunk remain separate.
This reduced the credit schedule from 6,132 to 3,565 calls, eliminating
one proof slab. The receiver chooses all addresses and masks.

[Fragment.lean](../../panzk/research/bank/Fragment.lean) proves that unique
keys and unequal observations imply unique sides and no cancellation of
full images. It composes with Consensus's false_positive theorem to
produce a bounded signed relation for a false positive. Axioms are
propext, Classical.choice and Quot.sound. Extraction of full images,
correct circuit semantics and bank linkage remain premises. Computational
hardness of those signed relations remains the LtHash assumption.

## Replay

From panzk/research/bank in a private hbox source lane, using the existing
cached dependencies and the E certificate checker. Choose fresh output
directories. The input fixtures are public workshop accounts.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=1G
swarm-build cargo build --release --locked --offline -j2
swarm-build cargo test --release --locked --offline -j2
swarm-build python3 -B fragment_demo.py build /tmp/f-proof
swarm-build python3 -B fragment_demo.py consume /tmp/f-proof --controls
swarm-build python3 -B fragment_demo.py compare /tmp/f-proof
swarm-build python3 -B fragment_demo.py build /tmp/f-public --public
swarm-build python3 -B fragment_demo.py consume /tmp/f-public --public --controls
```

The default certificate binary is consensus/agave/target/debug/frozen-cert.
Override with --cert if needed. Only build and compare read the original
capture. consume opens the supplied packet directory and trusted inputs.
Never adopt a sender's trusted directory as policy.

For the Lean check, copy consensus/research/difference/Difference.lean and
panzk/research/bank/Fragment.lean into a private directory on hbox.

```sh
SWARM_MEM_MAX=2G swarm-build lean +leanprover/lean4:v4.37.0-rc2 -j2 -o Difference.olean Difference.lean
LEAN_PATH=. SWARM_MEM_MAX=2G swarm-build lean +leanprover/lean4:v4.37.0-rc2 -j2 Fragment.lean
```

## Controls and limits

Eight Rust tests include variable first-chunk balances at multiple tree
boundaries and omitted body masks at data lengths 129, 951, 952, 1024
and 2048. They verify with redacted placeholders and reject a changed
pivot while retaining the same transcript header. Existing 27 refusal
controls passed. Fresh actual receipts matched the first generated
archives byte for byte after refactoring.

Cold controls reject altered enrollment prefix or CV, a foreign bank
proof, wrong requested kind, mismatched pivot coordinates, identity rows,
removed images, changed aliasing, Program pointer and lamports. GLM and
Kimi reviews prompted explicit enrollment pinning, metadata checks,
canonical JSON object order, nonempty requests, frontier-inclusive budgets
and boundary tests. The interface still uses assertions for some malformed
inputs. It is a bounded research process, not a public network decoder.

The receiver needs independently trusted finality and funding policy.
The certificate profile is a local epoch-zero validator. Enrollment pins
approved code, and the bank observation checks it at that historical
point. It provides neither general upgrade history nor current-installation
semantics. Publication and settlement replay protection remain external.
The reader still learns all keys and metadata and selected short payloads.
No native membership, fully hidden bank, general recursive proof, or
on-chain verification claim is added.

Prefer public frontier replay when disclosure is acceptable. The proof
mode removes the need for unrelated payloads at the consumer and gives a
concrete target for recursive consumption. General subtree proof reuse
between independent producers remains open; this implementation reuses
receiver-approved public computation across observations.
