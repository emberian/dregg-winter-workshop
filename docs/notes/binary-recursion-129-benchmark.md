# 129 hash-work proofs folded into one receipt

The [recursive cycle](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/cycle.rs)
folds 129 hash-work proofs into one receipt in **324 s of one CPU core**, after
180 s for the 129 proofs themselves. The top receipt is **352,328 bytes** and a
receiver decides it in **30 ms** on the same core. The run is
`dsig-sheetpan`'s example
[`fold129`](../../dsig-v2/crates/dsig-sheetpan/examples/fold129.rs), measured
on 2026-12-24.

The figures are set beside a public run of the same shape
([ethresear.ch/t/26429](https://ethresear.ch/t/26429), 2026-12-14): 129
hash-work proofs folded 4:1 and then 2:1 in 58 minutes on one desktop CPU, a
2.09 MB top proof verified in 0.85 s, with soundness counted from proven
list decoding only. Its numbers are quoted as posted and were not reproduced.

## What is proved

**A hash-work proof** is a Step of a tree registration. Its program is the
journal append `PanZk.Zkvm.CycleJournal.journalStep` over 512 lanes
(`CycleLanes.step_iff`): a chain of 512 one-block TurboSHAKE12 hashes from the
registered head, each over the head so far and a four-word request, with the
number of appends in the state. With the rolling digest of the published
words that is 1,024 `Keccak-p[1600, 12]` rows a Step, on a table of 2^28 bits.

**The Join** is `PanZk.Zkvm.CycleHashWork.workJoin`: the joined head is the
hash of the two heads and the joined count is the sum of the two counts
(`workJoin_sound`). So the top receipt states one head for the whole tree and
the count 66,048 = 129 x 512 (`run_work`, `Work.count`; `hash_work_tree` is the
instance of `CycleSound.reaches`, under that theorem's `Residual` premise,
which is not discharged). The example computes the heads and the count without
the proof system and compares them with what the receiver accepted; a receipt
with the count word changed is refused.

**The tree** is 129 -> 33 -> 17 -> 9 -> 5 -> 3 -> 2 -> 1. Four Steps are joined
by the fourth key of the registration under one opening of their four tables
(`Cycle::join_shared`); from there two receipts are joined by the Join key
(`Cycle::join`). A node without a sibling goes up as it is, so the tree has 64
fold nodes, 32 of each kind. Every key verifies in circuit, for each child, the
child's statement with its key digest, parameter and layout descriptors and
table root as its transcript absorbs them, its Keccak, lookup and unified
arguments, and its opening with every Merkle path
([`standard.rs`](../../dsig-v2/crates/dsig-sheetpan/src/transition/prefix/standard.rs)).

**The opening** of every table is at rate 1/16 over `GF(2^320)`, folded
[6, 4, 3] to a nine-variable final word, 87 queries, 22 grinding bits and
48-byte TurboSHAKE256 digests: 192 bits round by round, 128 bits against 2^64
classical queries, at the Johnson radius with the `[CWYZ26]` affine fold and
no proximity conjecture. `Dsig.ConcreteSecurity.BinPcsPlan.cycleRows_meet`
and `cycleRows_tight` check by kernel reduction that this shape meets the
tier and misses it with 86 queries, and `cycleRows_opening_sound` gives its
verifier statement.

## One core

One Zen 5 core of a Ryzen AI 9 HX PRO 370, isolated and pinned at 4.0 GHz,
`DSIG_THREADS=1 RAYON_NUM_THREADS=1`, `--profile measure`. Instructions and
cycles are user mode. The rest of the machine was busy (load average 32 to 37),
which a pinned core feels only through memory.

| Level | Nodes | Wall, s | Mean, s | Longest, s | Instructions, 10^9 | Cycles, 10^9 | Receipt bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Base leaf (one, shared by every Step) | 1 | 1.49 | 1.49 | 1.49 | 13.1 | 5.3 | 351,320 |
| Hash-work Steps | 129 | 180.37 | 1.40 | 1.80 | 1,593.6 | 631.9 | (held) |
| 1: 129 -> 33, four under one opening | 32 | 171.46 | 5.36 | 9.09 | 1,409.8 | 488.4 | 346,248 to 355,352 |
| 2: 33 -> 17 | 16 | 78.24 | 4.89 | 5.20 | 903.9 | 302.1 | 348,352 to 356,072 |
| 3: 17 -> 9 | 8 | 37.96 | 4.75 | 5.64 | 448.4 | 141.9 | 351,608 to 355,064 |
| 4: 9 -> 5 | 4 | 18.73 | 4.68 | 4.90 | 230.3 | 72.7 | 350,888 to 354,488 |
| 5: 5 -> 3 | 2 | 9.55 | 4.77 | 4.80 | 113.2 | 35.5 | 352,328 to 353,480 |
| 6: 3 -> 2 | 1 | 4.49 | 4.49 | 4.49 | 55.5 | 17.1 | 349,592 |
| 7: 2 -> 1 | 1 | 3.77 | 3.77 | 3.77 | 44.9 | 14.4 | 352,328 |
| **Fold, levels 1 to 7** | **64** | **324.19** | 5.07 | | 3,205.9 | 1,072.2 | |
| **Steps and fold** | 194 | **506.05** | | | 4,812.6 | 1,709.4 | |

The whole process, registration and the receiver included: 508.8 s elapsed,
436.1 s user, 46.3 s system, 4,847.7 x 10^9 instructions and 1,719.0 x 10^9
cycles (`perf stat -e instructions:u,cycles:u`), 4.14 GB peak resident. Four
Steps held for one opening are 128 of the 129; the last is closed alone
(348,808 bytes) and joins at level 2.

**The top receipt** is 352,328 bytes. A receiver that registered from the same
emitted programs (0.88 s, once) decides it in 29.6 ms at best and 30.5 ms in
the median of 25, 484.5 x 10^6 instructions and 119.4 x 10^6 cycles each. A
receipt has the same length at every depth.

Beside the posted run:

| | Posted run | This run | Ratio |
|---|---:|---:|---:|
| Fold of 129 into 1, one core | 58 min (3,480 s) | 324 s | 10.7 |
| The same with our 129 Steps and base leaf counted | | 506 s | 6.9 |
| A fold node | 46 s (4:1), 54 s (2:1) | 5.4 s (4:1), 4.8 s (2:1) | 8.6, 11.3 |
| A leaf, a 4:1 node and six 2:1 nodes in sequence | 376 s (the post's estimate) | 34.1 s | 11.0 |
| Top proof | 2.09 MB | 352,328 B | 5.9 |
| Top verification | 850 ms | 30.5 ms | 28 |

The post's 58 minutes is its 70 fold nodes at its stated node times (33 x 46 s
+ 37 x 54 s = 3,516 s); it does not say what a leaf hashes, which CPU it ran
on, or whether its leaves (6 s each) are inside the total. Its tree proves a
node for a lone child at every level and ours carries it up, 70 nodes against
64. Its hash is SHA-256 with Keccak-256 and ours here is TurboSHAKE12 alone
(next section), and its challenge field is `GF(2^256)`. So the table compares
two systems at their own settings on one task shape; it is not one system
under two configurations.

## Several threads

No figure for several threads on a quiet machine was obtained. The same
machine's other cores were shared and oversubscribed during these runs, so the
two below say what the load allowed and not what the prover does with more
cores: each used about 2.5 times the CPU time of the one-core run for the same
work.

| Threads | Load average | Steps, s | Fold, s | Steps and fold, s | CPU time, s (user + system) | Receiver, ms (best, median) |
|---:|---|---:|---:|---:|---:|---|
| 1, isolated core | 32 to 37 elsewhere | 180.4 | 324.2 | 506.0 | 436 + 46 | 29.6, 30.5 |
| 8, shared cores | 26 to 43 | 186.0 | 325.0 | 512.1 | 1,052 + 179 | 45.8, 75.4 |
| 16, shared cores | 44 to 80 | 650.2 | 674.5 | 1,331.9 | 1,113 + 204 | 61.9, 118.3 |

In the eight-thread run a four-way node took 3.36 s in the mean against 5.36 s
on the isolated core, and a Join 6.8 s against 4.8 s. The top receipt is 352,328
bytes in all three runs.

Added 2026-12-25: what the extra CPU time is, from `fold129 5 512` on the same machine
under a load of 50 to 60. The threads do no extra work: 190.7 x 10^9 user
instructions with one and 195.9 x 10^9 with eight. The time in the kernel is page
faults, 1.40 and 1.63 million, wherever the kernel had no huge pages to give. Many
came again with every Step, which mapped 512 MiB and unmapped 480: the pool's free
range had lost 32 MiB to a smaller table. The pool now moves its resident pages
under the longer block. Same receipts, same peak:

| Threads | Faults | System time, s |
|---:|---:|---:|
| 1 | 1.40 -> 0.58 million | 15.4 -> 6.5 |
| 8 | 1.63 -> 1.07 million | 37.7 -> 22.5 |

An hour later the kernel gave huge pages, and `fold129 9 512` with eight threads took
some 135,000 faults either way, 3.0 s of system time before and 2.0 s now (two
runs each), with no difference in elapsed time beyond the runs' own.

## Two hash families

`Dsig.Crypto.DualHashCombiner` proves what a two-family hash keeps. Under the
pair `(H1 x, H2 x)`, a 64-byte digest of SHA-256 beside Keccak-256, two inputs
collide exactly when they collide under both families
(`isCollision_concat_iff`, and among named inputs `collisionIn_concat_iff`), so
a finder collides the pair in exactly the runs in which it collides both at
once (`wins_concat_eq_both`) and one family without a collision is enough
(`not_collisionIn_concat_of_left`, `_of_right`). Under the exclusive or
`H1 x ^^^ H2 x` two inputs collide when the two families have the same
difference at them (`isCollision_xor_iff`): a family that differs from the
other by a constant makes every pair of inputs collide while neither family
has a collision, where the pair of the same two families has none
(`xor_related_collides_concat_does_not`). The related family is needed: an
invertible family and an injective one chosen apart can have an injective
exclusive or (`xor_invertible_injective_can_be_injective`).

**The fold above does not run in a two-family mode, and none is measured
here.** Every commitment and transcript of the cycle is TurboSHAKE12. A fold
under SHA-256 beside Keccak-256 needs keys that verify their children's Merkle
paths and transcripts under both hashes in circuit, which the cycle does not
have: its path rows, its transcript tape and the key weight the receiver
evaluates are built on one `Keccak-p[1600, 12]` call a node. What exists
toward it: the opening runs natively under Keccak-256 trees and transcript
(`BinMerkleHash::keccak`, `BinTranscript::new_evm`), the Keccak coprocessor
has a 24-round variant (`Variant::Keccak24`), and SHA-256 compression rows
with their soundness are in `Dsig.Emit.Sha256CompressSound`. A path
node of 64-byte digests under both hashes is two 24-round permutations and
three SHA-256 compressions where there is one 12-round permutation now: four
times the Keccak rounds on this registration's 11,571 path rows, more than the
16,384 rows the Keccak segment of a 2^28-bit table holds, before any SHA-256
row and before the transcript.

## Where the time goes

By user instructions, in a fold of five Steps on one thread
(`DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1`): committing the table (its code at rate
1/16 and the tree over it) 31%, the line quotients (the registered key weight
at the 82 nodes of each fold's line) 29%, the unified argument 19%, the Keccak
argument 7%, the openings 7%, of which grinding is more than half.

The example installs the pooled huge-page allocator
(`dsig_field::huge_pages_allocator!`), so a node's tables take the pages of
the node before. On the same core, for a fold of nine Steps: 3,137,685 minor
faults and 9.03 s of system time with the system allocator, 1,550,175 and
5.74 s with the pool, 40.5 s against 37.3 s elapsed at equal instructions. A
Step went from 1.90 s to 1.55 s; a four-way node from 4.25 s to 5.10 s, where
the pool gives pages back to stay under the process's peak while four tables
are held.

Of a receiver's 484 x 10^6 instructions, 156 x 10^6 are the Slab verification
of the top proof. The remainder was not separated here; it holds the checks of
the Keccak and unified arguments and the evaluation of the four keys' weights
at the carried point (compiled tapes of 7,939, 251,604, 425,327 and 653,837
steps).

## Reproduce

```sh
scripts/emit-all panzk/cycle-hashwork panzk/cycle-journal
DSIG_THREADS=1 RAYON_NUM_THREADS=1 \
  cargo run --locked --profile measure -p dsig-sheetpan --example fold129 -- 129 512 25
```

The arguments are the number of Steps, the hashes a Step chains and the number
of times the receiver decides the top receipt. Each level prints one line with
its nodes, wall time, user instructions and cycles of the calling thread (the
whole count with one thread) and the shortest and longest receipt.
