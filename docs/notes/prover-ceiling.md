# How far the provers are from the processor's limit

Asked on 2026-12-23: is our prover at the physical ceiling? **It was not.** On one core the last proof took 41.5 s and takes 26.2 s; on three cores 37.7 s and
11.0 s; its memory fell from 33.1 to 11.4 GB. The opening of a `large` batch for L1 took 13.8 s and takes 4.4 s. The proofs are the same bytes.

**Now, on one core**, the last proof's transforms and hashing run within 1.3 times of what their kernels do alone in cache, and the kernels
within 1.1 to 1.3 times of what the core's vector units allow. The binary commitment is about 1.6 times from that second limit. More comes from other
hardware or from another plan, not from much more of this work.

## The machine

An isolated Zen 5 core of a Ryzen AI 9 HX 370 at 4.0 GHz, while the machine's other cores were busy (load 25 to 45). One run each unless said. This Zen 5 splits a
vector of 512 bits in two. Measured, vectors of 512 bits a cycle: two additions, minima, shuffles or three-way logic; one product of 32 bits, rotation or shift; half a
carry-less product. A SHA-256 round instruction every two cycles.

| Kernel, in cache | Alone | Limit of the vector units |
|---|---|---|
| Butterfly of the 31-bit field, a residue | 0.141 ns | 0.109 ns: 14 operations for sixteen, two a cycle |
| SHA-256, a block, 32 messages at a time | 12.8 to 15.2 ns (four at a time: 17 to 18) | 11.7 ns, both hashing units and all lanes busy |
| Butterfly of `GF(2^64)` | not measured alone | 0.37 ns (*estimate* from its instructions) |
| Keccak-f, 24 rounds, eight states | not measured alone | 36 ns: 95 operations a round |
| Memory, one core | 41 GB/s read, 57 GB/s written past the caches | |

`cargo test --release --lib peaks -- --ignored --nocapture` in `dsig-lastproof` prints the first two and the last.

## The last proof

A real batch: `2^17` rows, `2^28` cells, rates `2^-4` and `2^-6`, 194,641 bytes. Seconds of one core. The work is what the protocol asks for at this plan; the floor
is the work at the kernels' own rate.

| Phase | Work | Before | Now | Floor | Now / floor |
|---|---|---|---|---|---|
| First code: words to coefficients | | 1.18 | 0.50 | | |
| First code: transforms | 39.9 G butterflies | 13.05 | 6.9 | 5.6 | 1.2 |
| First code: rows hashed | 268 M blocks | 5.74 | 4.1 | 4.1 | 1.0 |
| First code: tree | 134 M blocks | 3.23 | 2.10 | 1.7 | 1.2 |
| Second code: transforms | 14.5 G butterflies | 4.23 | 2.6 | 2.0 | 1.3 |
| Second code: rows hashed, tree | 151 M blocks | 3.62 | 2.1 | 2.0 | 1.0 |
| Cells' check | `2^25` pairs of elements | 2.61 | 2.10 | 0.7 (*estimate*: products only) | 3 |
| First rows read | 55 rows, and the weights | 0.61 | 1.28 | not counted | |
| Later rounds | 3.4 G butterflies, 49 M blocks, folds | 2.58 | 1.74 | 1.2 | 1.5 |
| Rows', reads' and wires' checks, weights, folds, the rest | | 4.6 | 2.8 | not counted | |
| **All** | | **41.5** | **26.2** | | |
| Instructions, cycles (user) | | 525 G, 167 G | 356 G, 121 G | | |
| Memory | | 33.1 GB | 11.4 GB | | |

The transforms' second half and the hashing of rows are one pass now: the split between them is by the hashing kernel's own rate. The counts include the circuit's
own code, made once a circuit (7.6 s before, 5.3 s now), which the times above do not.

**Threads.** Pinned one a core, on three cores:

| | One core | Three | Ratio |
|---|---|---|---|
| Before | 41.5 s | 37.7 s; the first code's transforms 13.1 s on one and **15.7 s on three** | 1.1 |
| Now | 26.2 s | 11.0 s; once 12.8 s | 2.4 |

That was why eight threads gave 2.2 times one. A transform of `2^22` read 33 MB of factors for 32 MB of data, through a third-level cache of 16 MB that all cores share. Eight
threads were not measured again: three cores are what this machine has isolated. A proof moves some 75 GB to and from memory (*count*, by the tables' sizes), about a second
at 80 GB/s, which is the floor however many threads there are.

What changed:

* **Words side by side.** A vector is sixteen words at one place. A transform's factors are constants of a vector, nothing is turned from rows to columns, and a row is a message as it lies.
* **The coset's shift is in the factors**: 11 products an element for 13, and no table of factors in memory.
* **The code is not kept.** Rows are hashed while in the second cache. The 55 rows read are evaluated from the coefficients: 0.7 s more there, for 21 GB of memory.
* **SHA-256 on both units.** The SHA instructions keep one unit busy; sixteen more messages run in vector lanes on the others.
* Four levels of a tree a block in cache, no buffer zeroed before it is written, folds by products of bytes, the wires' check in vectors.

## The binary opening, as L1 checks it

`large`: a table of `2^28` bits, Common128, GF(2^192), Keccak-256 trees. Milliseconds of one core.

| | `2^-4` before | now | `2^-6` before | now |
|---|---|---|---|---|
| Commitment | 2,822 | 972 | 12,757 | 3,690 |
| Opening | 335 | 295 | 1,083 | 680 |
| The rest of the proof (its sum-checks) | 850 | not run again | 856 | not run again |
| **All** | 4,008 | 2,120 (*sum*) | 14,696 | 5,230 (*sum*) |

"Before" is a proof of the room; "now" is the commitment and the opening of a random table under the same parameters. On three cores, before the last change below, the last
column's first two rows took 1,485 and 306 ms where one core took 3,829 and 700: 2.5 times faster.

At `2^-6` the work is 2.95 G butterflies and 33.5 M permutations: 1.1 s and 1.2 s at the vector units' limits, 2.3 s (*estimate*) for the 3.7 s measured.

* **The Keccak trees were hashed one permutation at a time**, 8,200 instructions each, where the TurboSHAKE trees had batches of eight. Only L1's proofs use them.
* **A code past `2^26` words went in parts of the table's own size**, whose first layers are shorter than a vector. Parts are eight cosets now.
* A product's reduction takes two shifts for six: 4% of the commitment, less than the count of operations promised.

**`claims` at `2^-6` against `2^-4`** (19.4 s and 3.3 s on a loaded machine): for its `2^27` bits, commitment and opening are 2.28 s and 0.64 s on a quiet core, 3.6 times for a
code four times as long. Before, 6.4 s and 1.7 s with the parts already mended. The rest of the 19.4 s was other lanes' load.

## Huge pages

A page advised as huge and not free is looked for by compacting memory, which on a fragmented machine stalls and nine times in ten fails. The last proof on one
core, the same binary: 26.2 s with huge pages while the system had them free, 27.3 s without, and 29.3 s with them at another moment, 15.6 G cycles in the kernel for
2.4 G. The user's cycles were the same 121 to 123 G. With 33 GB to touch it had been 54.3 s for 39.2.
Advising no more than `/proc/buddyinfo` says is free was tried and is not in: in the runs taken beside it pages were free, and it made no difference.

## What is left

**On this processor**, by size:

1. The binary commitment: 1.4 s over the units' limit in a `large` room's 5.2, in the transform and in Keccak alike.
2. The last proof's cells' check and the rows read: perhaps 2 s of 26 (*estimate*).
3. Lazy products with 52-bit integers in the 31-bit transform: the same number of operations by count, so not tried.

**Other processors.** A Zen 5 with whole vectors of 512 bits does each kernel at up to twice the rate but the SHA instructions. Without AVX-512 the transform runs in AVX2 and the hashing four
messages at a time; it gives the same bytes, and was not timed.

**A GPU** should own the last proof's transforms and trees, once somebody needs seconds. The binary prover's are there already: 21 actions for L1 in 0.58 s on an RX 6750 XT against 0.98 s on all threads
of a 12900, before the changes above. For the last proof it would be 41 G butterflies and 400 M blocks of SHA-256, some half a second on that card (*estimate*; nothing is
built), and 1 GB a coset fits its memory.

**The plan.** These are not a prover's to change alone:

* Rates `2^-2` and `2^-4` took 47% of the time for 41% more units on the earlier run (`last-proof.md`).
* `2^16` rows in place of `2^17` halve everything; the emitted steps are 98,000 rows, and the hashing of the binary proof, which is to join them, is 114,000 more.
  So it is likelier that the table doubles.
