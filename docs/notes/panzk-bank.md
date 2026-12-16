# F · Signed account XOF through a frozen bank

15 December 2026 · [compiler and receiver](../../panzk/research/bank) · 866f1a536 and 200764952

**Use native replay for public CPU readers.** For a consumer that must
check PanZK evidence, use the packed schedule with 6 GiB of headroom,
or the shared schedule under tighter memory. The packed two-slab archive was
543,584 B. The same complete changes and footer compressed to 8,808 B.
The proof still needs the changes. It becomes interesting for a recursive
consumer only if we can replace replay inside that consumer and bind a
smaller public interface. This experiment does not demonstrate that step.

## What the proof covers

[plan.rs](../../panzk/research/bank/src/plan.rs) compiles the canonical
live image (LE64 lamports, data, executable byte, owner, key) into a
BLAKE3 tree. The verifier derives topology, chunk counters, padding,
lengths and flags. Each root uses the same final block and incoming CV,
with ROOT and its own 64-bit output counter 0 through 31. No digest
truncation. For long inputs the root is the final parent. Structural
interning compares the entire bit template and the identities of its
dependencies, including chunk positions. It never merges by a claimed CV.

Every compression lane also has a signed accumulator. A negative term
complements each XOF bit and starts each u16 carry at one. Carry out is
discarded independently on all 1,024 coordinates. The majority bit is
`c XOR ((x XOR c) AND (y XOR c))`. A pinned sum bit and 15 carries
per 16-bit addition add 992 rows to 11,264 compression rows. Including
that hardware on internal lanes simplifies the repeated circuit. Their
sums are unused. Thus 34 × 11,264 = 382,976 bare compression rows is an
**estimate for the hash alone**, versus 416,704 emitted rows including
addition. Padding is by lane and row separately.

[proof.rs](../../panzk/research/bank/src/proof.rs) proves each SIMD group
and its wiring against one slab opening. Dependencies inside a slab are
bit equalities. A crossing value is transmitted once and fixed on both
sides. Segment index and a digest of the schedule, ordered signed images
and both raw vectors bind the segment statements. The last 16,384 sum
bits are fixed to the child vector. The native Rust blake3 crate supplies
the prover's expected result independently. The proof receiver derives
the plan without evaluating a compression. Input parsing, canonical
changes, SHA256 parent and child bank hashes, footer, policy, PDAs and
record checks execute in the local verifier outside the arithmetic proof.

## Measured costs

hbox, two threads, release, transparent BinTarget::Qrom128. This backend
has no Everyday80 target. These are individual runs, with cold separate
verification processes. Time columns measure compiler/prover and
verification including linkage. RSS in KiB is GNU time peak for each
process. Archive bytes include the 2,048-byte raw child, all cuts, proof
frames, wiring, batch and PCS. Add the input witness and trusted policy.

| Input and schedule | Compressions | Raw / padded rows | Archive B | Prove ms | Check ms | Peak KiB prove / check |
|---|---:|---:|---:|---:|---:|---:|
| Marker, repeat prefix per counter | 96 | 1176576 / 2097152 | 138492 | 301 | 33 | 244424 / 15976 |
| Marker, shared | 34 | 416704 / 1048576 | 109508 | 213 | 19 | 127684 / 14100 |
| Prefunded marker, old and new | 67 | 821152 / 2097152 | 138988 | 293 | 41 | 243892 / 15424 |
| Slot 5, prefix per image | 6041 | 74038496 / 100663296 | 4287072 | 13123 | 406 | 517516 / 48260 |
| Slot 5, shared, 256 lanes | 2999 | 36755744 / 50331648 | 2140320 | 6615 | 245 | 500012 / 42100 |
| Slot 5, wide, 1024 | 2999 | 36755744 / 50331648 | 751876 | 7046 | 278 | 1913380 / 75032 |
| Slot 5, joined, 2048 | 2999 | 36755744 / 50331648 | 551816 | 7175 | 242 | 3720704 / 98460 |
| Slot 5, packed, 2048 | 2999 | 36755744 / 50331648 | 543584 | 7286 | 207 | 3692116 / 50308 |
| Slot 5, single, 4096 | 2999 | 36755744 / 67108864 | 346724 | 9565 | 245 | 7403940 / 135564 |

The marker controls isolate the real Agave 4.5 run2 fill with 1,593,840
lamports and a synthetic all-ones parent. The old system account held
1,500,000. Only the full bank rows use the actual parent. Slot 5 covers
11 keys and 20 live images (326,111 encoded bytes), including both
131,097-byte SlotHistory images. A joined proof has 8,504 B of SIMD
proofs, 4,112 B wiring, 534,664 B openings, 2,464 B cuts, 24 B framing
and 2,048 B child. It checks 1,132,800 internal linked bits. The joined
archive plus the retained compressed export and 1,183 B policy is
561,807 B. No intermediate wire assignments are needed after proving.
Packed reduces that total to 553,575 B. It transposes constants into
words of 64 lanes, retaining individual pins where a word has holes.
CVs use one strided link and each u16 sum gets a separate strided
link since the last bit has no outgoing carry. The verifier checks
the stride from the circuit. The proof schedule is distinct. Existing
joined archives still verify. In six alternating rounds of receive()
on the pinned export the medians were 4.74 ms native, 246.31 ms joined
and 196.75 ms packed, including process launch and JSON handoff.
Hash and vector update alone took 0.33 ms in the initial trace.
The checked-in fixture is a test pin, not independent finality.

## From the footer to the actual consumer

[receive.py](../../panzk/research/bank/receive.py) takes the caller's
slot, version and block ID. It extracts the bank and tick from the
shreds, discarding the sender's bank, tick and record assertions.
The bank check binds the parent inner digest and raw vector, signature
count and final vector under the ordinary SHA256 formula. The route
fixes program, genesis, tier, 376-byte terms and pin. Derive pool and
outcome PDAs, read the live positive image and check owner, flag,
intent, kind, timestamp, payer and payee. The resulting 197 bytes
feed the existing Origin.bank_proof convention. A proof can serve
multiple orders in one bank. Its public statement is independent of
the selected subset. Pin the requested routes separately.

[certified.py](../../panzk/research/bank/certified.py) adds Consensus's
single-validator fast certificate, party pins and creation or later
credit checks. Run4 exposed an important distinction. The fill used
1797379921 from the parent Clock. The footer and new Clock advanced to
1797379922 at freeze. Compare creation with the former. The original
marker time survives a later lamport credit. This local profile requires
consecutive slots. Do not infer the expiry decision from delivery time.

Run5, separate hbox reconstruction from E's anchor and orders, compared
byte-for-byte with the proof files used in E's local settlement run.

| Edge | Archive B | Prove s | Prover peak KiB | Cold certified checks ms |
|---|---:|---:|---:|---:|
| Slot 10, later credit | 547656 | 7.59 | 3718628 | 244 |
| Slot 11, both expiries | 551656 | 7.92 | 3719604 | 243 and 241 separately |

Each archive covers 18 live images and 2,906 compression calls.
[settled.py](../../panzk/research/bank/settled.py) matched all three
actual checkpoints, approved terms and singleton roots in Origin.finish
results, one paid and two refunded. The same expiry archive gave the
two-leaf root `3b47732488cb03348253c8762e622a64f3b9bb30db70a94c74163d4493f618a6`.
That pair was checked offline. The EVM run used singleton roots and its
trusted local publisher. The EVM did not verify these proofs.

**Controls.** The Rust test checks all 512 bits per counter and all
signed coordinates against independent native output, including exact
1024, 1025, 3072 and 4097 byte inputs. A forged last block with counter
30 repeated, and another with a spliced CV, had consistent forged final
sums. The wiring rejected both. Flipping bit 16,383, an altered cut,
repeated keys, cancelled images, zero balances marked present, bad
policy, missing archive and different block failed. A valid proof after
adding one lamport verified for that input, failed on the original and
failed with its own input under the original bank. Run2 rollback had a
valid arithmetic proof but no usable outcome. Substituting the valid
slot 11 proof at slot 10 or damaging its certificate failed.

**Boundary.** The [signed difference assumption](solana-bank-binding.md)
must bind the complete canonical set of changes against adversarial
alternatives, including coefficients ±2. This is not a claim of 128-bit
security for LtHash. No unchecked residual, unchanged membership proof
or evidence of intermediate execution is provided. Assume a valid fork,
ordinary hash formula and trusted deployment history. Comparing ELF
labels cannot prove the absence of upgrades. Trust the genesis validator
key, possession and stake locally. There is no validator-set transition,
hidden account data, general light client or on-chain PanZK verifier.
The CLI caps each file at 32 MiB and bounds the proof schedule at
65,536 calls before structural interning. It returns errors for failed
frame decoding or proof checks. Invalid policy and malformed JSON can
still trip assertions. Run it in a resource-limited process on bounded
workshop files. It needs hardened parsing before serving untrusted traffic.

## Reproduce

From `panzk/research/bank` on hbox in a private checkout, with Python 3.11+
and the cached crates. The nested project has its own Cargo.lock.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=6G
swarm-build cargo build --locked --offline --release -j2
swarm-build cargo test --locked --offline --release -j2
swarm-build python3 -B check.py
swarm-build python3 -B frozen.py joined /tmp/f-slot5.bin
swarm-build python3 -B receive.py fixtures/fill.policy.json fixtures/fill.json.gz \
  --schedule joined --proof /tmp/f-slot5.bin
swarm-build python3 -B receive.py fixtures/fill.policy.json fixtures/fill.json.gz --native
```

Use a fresh output path. Joined archive SHA256
`4fcf4f0e1b927d5909da780f8e16fc0c11bf7bf30c1ee7bd48dfd87256b2e8b0`.
Change joined to prefix, shared, wide, packed or single for the sweep. Single
used a 10 GiB cap. E's [agave fixtures](../../consensus/agave/) are a
second, funded capture. From the bank project, build the separate
certificate checker and reconstruct the published inputs from those files.
Choose a new P. The cold second command reuses only the two archives
and fixtures.

```sh
E=../../../consensus/agave
swarm-build cargo build --manifest-path "$E/Cargo.toml" --locked --offline -j2
P=/tmp/f-funded-replay
swarm-build python3 -B settled.py "$E" "$P" --generate
swarm-build python3 -B settled.py "$E" "$P"
```

With run7 changes.json.gz SHA256
`14f8af03768804317f30f2b72bf36488f99c43db5369af883010e761b01e425b`,
the regenerated 547,144 B credit archive and 554,016 B expiry archive
matched E's respective slot 10 and 11 files byte for byte. The three
singleton checks and paired projection used no creation proof. Wrong
proof and damaged certificate controls print deliberate errors. Check
the overall command exit status. No validator, RPC endpoint or private
key is required for either replay.

## Independent checks and limits

Kimi's review prompted malformed frame, deletion, cut, interning and
consumer checks. The tests cover an explicit deletion (absence on the
new side), while a present zero balance remains noncanonical. Truncation,
oversized frame length, surplus bytes, two cut corruptions and reversed
slabs all fail. The GLM wiring review prompted explicit checks of
topological ordering, link widths, dimensions and the preflight count.
A synthetic forward dependency and mismatched cut length fail. Lane
aliasing was already prevented by SimdXorAndCo::position, and the
schedule derives indices locally. Consecutive CV wires and alternating
sum/carry wires are different ranges. The 64-lane differential tests
the packed counter pin under a matching forged sum.

Two distinctions matter for interpreting the review. A post-expiry
lamport credit cannot create a timely payment. It can reveal a fill
that already happened before expiry. Applying today's deadline to
delivery would defeat that recovery path. Keep the recorded timestamp
and require unchanged outcome bytes. Also, the arithmetic proof can be
verified repeatedly. The local EVM controls recorded duplicate checkpoint,
replayed outcome and duplicate collection refusals for each order.
Those checks belong at publication and settlement. They do not establish
exactly-once effects across arbitrary crashes or replace a real bridge's
authorization policy.
