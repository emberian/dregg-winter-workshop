# F · Signed account XOF through a frozen bank

15 December 2026 · [compiler and receiver](../../panzk/research/bank) · 866f1a536 and 200764952

**17 December 2026: the whole bank is now authored and proved in Lean.**
The BLAKE3 compression ([Blake3Slab](../../panzk/lean/PanZk/Solana/Blake3Slab.lean),
800 word rows), one image's lattice term of any length up to 2^32 bytes
through BLAKE3's chunk tree ([LatticeSlab](../../panzk/lean/PanZk/Solana/LatticeSlab.lean),
`termRows_sound`; `nodeEmit_sound` per subtree, so a chunk range is a
leaf and a parent compression the join), the bank hash
([BankSlab](../../panzk/lean/PanZk/Solana/BankSlab.lean)) and the whole
bank with the change table's shape checks
([BankStep](../../panzk/lean/PanZk/Solana/BankStep.lean)) are proved
against a Lean specification ([Blake3](../../panzk/lean/PanZk/Solana/Blake3.lean)).
[SolanaStep](../../dreggference/lean/Dreggference/Finality/SolanaStep.lean)
`stepCircuit_step`: every satisfying trace of a bank's circuit is a
`SolanaChain.Step`. Measured on the slot 5 fill bank below (Mac,
four threads, `panzk-zkvm/tests/solana_lattice_term.rs`): a 174-byte
image is 29,337 rows (prove 91 ms); the 131,170-byte SlotHistory image
1,769,386 rows (prove 5.4 s, verify 0.79 s, 317,200 B); the whole bank,
11 changes and 20 images with the shape checks and the bank hash,
4,911,108 rows (prove 28.2 s, verify 7.1 s, 385,128 B, 7.5 GB peak),
whose output is the bank hash Agave froze. The hand-written Rust below is
superseded by these circuits.

**Use native replay for public CPU readers.** For a consumer that must
check PanZK evidence, choose columns for fast verification, single
for the smallest measured archive, or shared for a low-memory prover.
The single archive was 346,724 B. The same complete changes and footer compressed to 8,808 B.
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

## Where the cold verifier spent its time

The old packed verifier spent 846 ms on wiring in the run10 profile,
473 ms building and deduplicating the schedule, 31 ms checking the
compression rows and 41 ms opening commitments. The compiler was hashing
1,409 separate booleans per compression. It now retains block bytes and
scalar fields. It transposes the bit masks and values in 64-lane tiles.
For copies with address lane + 2^b × (base + i), equality weights factor
into the lane weight and a shared sum over high bits. The slab verifier
caches that sum by b, count and base for one point only. The cache is
bounded. All five previously measured schedules regenerated identical
archives and old packed proofs passed the new verifier.

The extra **columns** schedule changes the transcript. Within each
4096-lane slab, physically group calls with the same local copy ranges.
A partial word of pins becomes one descriptor per contiguous run of
public bits. A copied zero is still a copy. Evaluation remains in DAG
order, with every source, destination, export and final output mapped
to its physical lane. The receiver chooses the schedule independently.

Medians of alternating fresh hbox processes, two threads. Each time
includes startup, parsing, bank hash, policy and record checks at the
Rust accept boundary. Certificate and Python footer costs are separate.
The baseline binary preceded both verifier optimizations. RSS in KiB.

| Capture | Schedule | Archive B | Check ms | Peak KiB |
|---|---|---:|---:|---:|
| Slot 5, six runs | old packed | 543584 | 184.81 | 51558 |
| same proof | current packed | 543584 | 103.15 | 45502 |
| same changes | columns | 349020 | 48.69 | 23396 |
| Run10 program + credit, three runs | old packed | 6183484 | 1799.20 | 290296 |
| same proof | current packed | 6183484 | 1077.25 | 105476 |
| same changes | columns | 3724492 | 232.52 | 83420 |

The comparison had no concurrent build in this lane. With concurrent
jobs, the slot 5 medians were 408, 321 and 129 ms. Run10 columns took
22.46 s to prove at 284,908 KiB. Its certified result matched the paid
record. The same schedule re-proved run7 credit and both expiries, with
350,652 and 344,108 byte archives.

The independent GLM review led to scattering tests across bases,
strides, counts and fresh points. The Kimi review questioned producer
binding of exports. A new test forges one accumulator bit between slabs,
recomputes the downstream witness and matching false endpoint, and
checks rejection at the producer wiring. The widths and dependencies
come from the verifier, and cut bytes are fixed at both ends.

**Remaining cost.** Even the faster verifier needs every changed image.
For independent readers the strongest next experiment is a public
statement binding the accepted bank and requested records while the
prover alone holds the rest of the changes. It would need canonical
ordering, unique keys, absence, account encoding, signs and membership
proved together, plus the endpoint binding. A free residual or unchecked
digest would lose the signed-difference argument.

## Streaming the first six rounds

The shared prover change starts at `bde22d507`.

Two different sumchecks independently materialized far too much state.
A 4096-lane slab has 2^26 padded row bits per column. Expanding half
of those positions into 40-byte field elements costs 1.25 GiB per
column. Equality, its scaled copy and three operands thus account for
6.25 GiB before temporary folds. On a 1024-lane slab Linux VmHWM
rose from 84,224 KiB at commitment to 1,880,500 KiB doing rows.
With only the row fix those peaks became 83,688 and 98,004 KiB, then
wiring took the process to 1,408,596 KiB.

* [SIMD XOR/AND](../../panzk/crates/panzk-xorand/src/simd.rs) now uses
  the slab's mixed zerocheck on one packed region. It streams equality
  weights, keeps 729 ternary sums for the six low variables, and expands
  only after binding them. One field element then represents 64 bits.
* [Wiring](../../dsig-v2/crates/dsig-slab/src/wiring.rs) streams weights
  into a 160 KiB table T[i,j] = Σ_word W(word,i) m(word,j). For each
  adjacent pair, c0 takes the top-left entry of the corresponding
  diagonal 2×2 block. c2 takes all four entries. Sum over pairs and
  send through the usual padded or transparent transcript. Fold both
  axes at the same challenge. After six rounds, regenerate the public
  weights directly at the six challenges and evaluate each witness word
  there. Finish with the ordinary quadratic sumcheck. The optimization
  selects the four largest eligible blocks (at least 2^16 bits each),
  bounding rescans by four. Remaining blocks keep the dense representation. This is not constant-space.

Release on hbox, two threads, fresh processes. Each complete archive
matched the corresponding earlier file byte for byte and verified cold.

| Slot 5 schedule | Before peak KiB | After peak KiB | After prove s | Archive B |
|---|---:|---:|---:|---:|
| shared | 500012 | 49276 | 1.35 | 2140320 |
| wide | 1913380 | 126720 | 1.36 | 751876 |
| joined | 3720704 | 167344 | 1.58 | 551816 |
| packed | 3692116 | 140640 | 1.47 | 543584 |
| single | 7403940 | 301380 | 1.70 | 346724 |

The single archive SHA256 remained
`7236119cc55312194731ee3cba4bff74b2943b2a4590cfdef6e8f68d1c545648`.
Three repeat runs under a 512 MiB cap gave medians of 2.00 s and
301,196 KiB single, 1.51 s and 140,032 KiB packed. Run7's two funded
archives also matched. Run10's 5,089,464-byte encoded credit change set
includes Program and ProgramData. It took 42,614 calls, 23.24 s and
372,896 KiB to prove under a 1 GiB cap. The 6,183,484-byte packed archive
verified in 1.97 s of Rust verification and produced the same certified
record and published root as the paid local result. This comparison did
not make the arithmetic proof a verifier of loader policy.

Replay the sweep by decompressing fixtures/fill.json.gz into a private
file and timing bank-xof prove with the corresponding mode. In the root
workspace, run the two library test filters below. The narrow SIMD
differential uses independent scalar columns and compares every message
and final value across 1 to 128 lanes. Wiring compares against dense
rounds with repeated positions, a nonzero offset and transcript pads.

```sh
DSIG_THREADS=2 swarm-build cargo test --offline --locked --release -j2 \
  -p dsig-slab -p panzk-xorand --lib -- wiring:: simd::tests:: whole_uniform_proof_view --test-threads=1
```

The independent GLM review identified a selection cliff. A fractional
threshold originally dropped four equally sized blocks from the streamed
path when even one small segment was added. A regression now checks
both that case and priority for a larger fifth eligible block. There is
still a cost to layouts with many large balanced segments. The Kimi
review led to scalar transcript comparisons for narrow packed rows,
including the switch at 64 bits and corrupted lanes. The padded wiring
test compares all rounds, points, terminal values and the next challenge
against the dense prover. Neither optimization changes the verifier,
the number of masks or the lifetime of the witness. As before, bit scans
depend on witness contents. No constant-time property is claimed.

## Original measured costs before streaming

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
joined archives still verify. In six alternating rounds of the receiver
on the pinned export the medians were 4.74 ms native, 246.31 ms joined
and 196.75 ms packed, including process launch and JSON handoff.
Hash and vector update alone took 0.33 ms in the initial trace.
The checked-in fixture is a test pin, not independent finality.

## From the footer to the actual consumer

The receiver opens the [footer](../../consensus/src/footer.rs) at the caller's
slot, version and block ID and then runs `bank-xof accept`. It extracts the bank and tick from the
shreds, discarding the sender's bank, tick and record assertions.
The bank check binds the parent inner digest and raw vector, signature
count and final vector under the ordinary SHA256 formula. The route
fixes program, genesis, tier, 376-byte terms and pin. Derive pool and
outcome PDAs, read the live positive image and check owner, flag,
intent, kind, timestamp, payer and payee. The resulting 197 bytes
feed the existing Origin.bank_proof convention. A proof can serve
multiple orders in one bank. Its public statement is independent of
the selected subset. Pin the requested routes separately.

[Consensus's bank reader](../../consensus/src/bank.rs) adds the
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
The [bank replay](../../consensus/src/bin/bank-replay.rs) matched all three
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
65,536 proved calls. Schedules that intern repeated subtrees admit up to
131,072 calls before interning. It returns errors for failed
frame decoding or proof checks. Invalid policy and malformed JSON can
still trip assertions. Run it in a resource-limited process on bounded
workshop files. It needs hardened parsing before serving untrusted traffic.

## Reproduce

From `panzk/research/bank` on hbox in a private checkout with the cached
crates. The nested project has its own Cargo.lock.

```sh
export DSIG_THREADS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=6G
swarm-build cargo build --locked --offline --release -j2
swarm-build cargo test --locked --offline --release -j2
```

The receiver checks are [Consensus's bank reader](../../consensus/src/bank.rs)
and the [bank replay](../../consensus/src/bin/bank-replay.rs).

The joined slot 5 archive had SHA256
`4fcf4f0e1b927d5909da780f8e16fc0c11bf7bf30c1ee7bd48dfd87256b2e8b0`.
The original single run used a 10 GiB cap. E's [agave fixtures](../../consensus/agave/)
are a second, funded capture; the [bank replay](frozen-bank.md) checks them.
With run7 changes.json.gz SHA256
`14f8af03768804317f30f2b72bf36488f99c43db5369af883010e761b01e425b`,
the regenerated 547,144 B credit archive and 554,016 B expiry archive
matched E's respective slot 10 and 11 files byte for byte. The three
singleton checks and paired projection used no creation proof.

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
