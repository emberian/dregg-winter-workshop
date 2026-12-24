# Keeping up with Solana: a budget for one real slot

2026-12-17 to 19. The question: can proofs be issued at the rate
blocks arrive, so that the lag behind the chain is finite?

**Short answer.** Not today, because execution is not proved, and neither are the
signatures' challenge hashes, the joins, the proof-of-history roots, the link of
the signatures to the rest and the BlockId's opening: 31.6 core-seconds a slot by
estimate, and code that no template covers has no price at all. What is proved of a slot (its certificate, its signatures and the bank step) went
at 0.487 slots a second on one machine with a Radeon RX 6750 XT, the best of the runs [below](#every-witness-in-the-process-on-the-gpu-and-on-hboxs-cpu). That is 5.2 such machines for a chain of one slot in 400 ms.

**Mainnet makes a slot in 200 ms now** (read on 2026-12-23), with half the units in each. All counts of cores and
machines here are for the 400 ms of the slots that were captured. At the same traffic the parts that grow with
transactions cost a second of chain what they did. Those that a slot has once, the certificate first, cost twice that. No slot of 200 ms was captured or proved.

## The first count, on processors alone

As it was written on 17 December. Blocks can be proved in
parallel, so the lag is finite exactly when (core-seconds per slot) / 0.4 s
cores are available. At the prices measured then one captured mainnet slot
costs about 135 core-seconds for the parts that have a price (range 129 to
220), which is about 340 cores (320 to 550) for a slot that is below the
chain's average size, and two of the parts have no price at all yet. Execution
is not the largest part: the transaction signatures and the accounts lattice
hash are. `panzk-zkvm/tests/solana_block.rs` (`one_slot_every_part`) is the
measured form of this table: it proves every part that has a prover on one
captured slot, receives each, and prints the same rows.

## The slot

Mainnet slot 482,658,242 (solcap's capture; Svm replays it to the footer's bank
hash). Counted from the capture files:

| | |
|---|---|
| transactions | 533 (225 succeed) |
| transaction signatures | 554 over 673,275 message bytes |
| sBPF instructions executed | 7,650,624 in 1,297 program runs, 111 programs |
| syscalls | 23,305 (651 cross-program calls, 704 address derivations) |
| accounts changed | 1,337 (2,655 images before and after, 19.1 MB) |
| PoH entries | 489, one hash each |
| certificates in the footer | 2 markers |

The 200 captured slots average 685 transactions (353 to 1,376, median 659), so
the mean slot is about 1.3 times this one and the largest 2.6 times.

## Core-seconds by part

One core, today's provers. M = measured on this workload or scaled from a
measured unit price by a count taken from the slot; E = estimated.

| part | count | unit price | core-s | |
|---|---|---|---|---|
| Signatures, Ed25519 in the native-field prover | 554 | 154 ms each: the slot's own 554 in one batch, 85.3 s, 12.6 GB peak, one thread (`solana_block.rs`, hbox at load 12-31, not a bench core) | 85.3 | M |
| SHA-512 of each signed message (the challenge `k`) | about 6,100 compressions | about 0.8 ms (E, from 0.93 µs per committed word) | 4.9 | E |
| Link from the signature batch to the binary side | | not measured for Ed25519 batches; the secp256k1 link is 34.0 s against 13.5 s standalone at 320 copies | ? | none |
| Execution, function-path templates | 7.65M instructions | 1.03 µs (model from measured unit prices and the slot's counts) | 7.9 | E |
| ... as whole-run templates / as segments | | 0.67 / 2.3 µs | 5.1 / 17.6 | E |
| Cold tier (code no template covers) | unknown share | does not exist | ? | none |
| Read/write table | 0.108 accesses per instruction | 2 µs assumed (1.8 µs + two channel leaves, leaf not yet measured) | in execution: 1.7 | E |
| Accounts lattice hash and bank hash, changed chunks opened | about 165,000 BLAKE3 compressions | 183 µs (bank step: 1.10 s for 6,041) | 30 | M unit, E count |
| ... hashing whole images | 404,790 compressions | 183 µs | 74 | M unit, M count |
| PoH entries and signature Merkle roots | about 2,300 SHA-256 compressions | about 0.36 ms | 0.8 | E |
| Alpenglow certificate | 1 (to 3 with reward certificates) | 0.76 to 1.30 s (sidecar, real certificate, bench core) | 1.3 (to 3.9) | M |
| Epoch key table | once per 432,000 slots | 69 s | 0.0002 | M |
| Joins, four children each | 1/3 join per block | 5.4 s wall on 4 threads | 1.8 to 7.2 | M |
| A block's proofs as one leaf of the join tree | 1 | not built; the slot as one receipt without recursion is measured below ("One receipt per slot") | ? | none |

Sum of the priced parts: **about 135 core-seconds** (129 with whole-run
templates and one fast certificate; 220 with segment templates, whole-image
hashing, three certificates and a signature link at the secp256k1 ratio).

What the root's figures become on a real slot:

* The bank step's 1.1 s was for a bank of 20 account images. This slot has
  2,655, most of them 3,762-byte vote accounts (that size is both the median
  and the 90th percentile image), rewritten in every slot. Each image costs 32 compressions for its 2,048-byte
  lattice term whatever its size, so 85,000 compressions (15.5 s) are fixed.
* Ed25519 through the multiplier circuit (2.3 s each) would be 1,274 s. The
  batch form already exists and is 15 times cheaper; it is the largest part.
  (An earlier 32 ms a signature here was a multi-threaded wall time.)
* PoH is no longer a hash chain to grind through: after Alpenglow an entry is
  one hash.
* Execution at the measured mix is 5 to 18 core-seconds. The best measured
  lane figure (20.5 µs per 105-instruction TransferChecked, 0.20 µs per
  instruction) is a floor; the slot's mix has 0.021 multiplies per instruction
  at 23 µs each, which is half the modelled cost.

## Measured: slot 482,658,308 on one bench core

`panzk-zkvm/tests/solana_block.rs` (`one_slot_every_part`, `SOLANA_BLOCK_SLOT=482658308`) on
persvati CPU 2 under `bench-mode exec` (4.0 GHz pinned, box load 2-3), one prover thread, the
integrator's binary of 20261217-232218; 254.8 s wall, 4.17 T instructions, 909 G cycles. The slot
has 804 transactions, 1,110 signatures and 1,654 changed accounts (3,258 images). Every PROVED part
is the slot's own data, checked by a receiver built afresh from the slot's footer, transactions
and the epoch's stakes.

| part | status | prove s | verify ms | proof bytes | peak GB | core-s |
|---|---|---|---|---|---|---|
| fast certificate (432 of 644 voters) | proved | 1.32 | 76 | 582,158 | 3.4 | 1.3 |
| epoch key table (644 keys, once per epoch) | proved | 65.2 | 53 | 538,570 | 6.3 | 0.0002 |
| Ed25519, all 1,110 signatures, one batch | proved | 76.5 (69 ms each) | 28 | 339,824 | 13.6 | 76.5 |
| bank step, tree-opened, transparent (6.35 M words, 195,367 compressions) | proved | 30.9 | 2,859 | 877,672 | 13.0 | 30.9 |
| bank witness (generic row solver; a run order removes it) | proved | 76.4 | | | | 76.4 |
| signature witnesses (sidecar-emit, Mac) | measured elsewhere | | | | | 57.1 |
| certificate witnesses (alpenglow-cert-emit, Mac, at most) | measured elsewhere | | | | | 27.9 |
| execution, k, PoH and Merkle roots, BlockId opening, join | estimated (rows above) | | | | | 30.5 |
| cold tier, Ed25519 link to the binary side | no price | | | | | ? |

**300.6 core-seconds a slot, 752 cores at 400 ms** (185 proved, 85 measured elsewhere, 31
estimated); 2.34 MB of proofs and 3.0 s of receiver work a slot. Half of it is witness generation
(the bank's row solver, the Lean witness emitters), which no proof needs to be slower for. One
slot's latency on one core is its largest part, 76.5 s. The same run on hbox at load 11-21 took
566.7 core-seconds (integrator batch 20261217-232218): timings on the shared boxes are not
prices.

### The same slot with hbox's GPU

gpu-sidecar-2's run of `one_slot_every_part` with `SOLANA_BLOCK_GPU=1` and one host thread on hbox
(RX 6750 XT, HEAD 01877cdfa plus the working tree of 07:00, load 8; log
`hbox:/tank/lanes/gpuprover/run/gpu-sidecar-2/sb2.log`; the compare run `sb1.log` found every part
equal to the CPU's). The bank witness is the step's run order here.

| part | GPU prove ms | one bench core (above) |
|---|---|---|
| fast certificate | 752 | 1,320 |
| epoch key table (once per epoch) | 2,130 | 65,217 |
| Ed25519, 1,110 signatures | 1,806 | 76,526 |
| bank step (transparent) | 5,812 | 30,900 |
| bank witness (run order, CPU) | 693 | 76,397 (generic solver) |

The proofs now take **9.1 s a slot** of one host thread and the GPU, so the keep-up count is set
by what still runs on the CPU: the Lean witness emitters (Ed25519 vectors 39 ms a signature, 43 s
for this slot; the certificate's copies at most 28 s) and the estimated parts (30.5 core-s). With
those, 124.6 core-seconds a slot: 311 cores and about 23 GPUs at 400 ms. Since this run, 7a64a2f7c
brings Ed25519 to 0.60 s warm and 4b46dc63d the bank step to 1.9 s at 16 threads.

### Every witness in the process, on the GPU and on hbox's CPU

The same slot with no input read from a file except the epoch's key copies: the certificate's
copies (32b0071a5), the Ed25519 vectors (ddc3344d7) and the bank witness (688c8b1cc) are
computed for the slot by the run, and the sidecar proofs open at rate 1/4 off chain
(894605644). gpu-stream's runs on hbox, HEAD 32e3bf446 with dsig-slab and dsig-vulkan at HEAD
(another lane's uncommitted edits there made the bank step's GPU proof fail its receiver),
RX 6750 XT on AMDVLK in the COMPUTE power profile, 2026-12-18 13:20-13:40. The box was not
otherwise loaded; the load beside each run is mostly the run itself. Logs in
`hbox:/tank/lanes/gpuprover/run/gpu-stream/`: `q1.log` (GPU, 16 threads, load 19-24),
`q3.log` (GPU, one thread, load 17-24), `c1.log` (CPU, 16 threads, load 4), `q4.log`, `q2.log`,
`c2.log` (streams).

| part | GPU + 16 threads, ms | GPU + 1 thread, ms | CPU, 16 threads, ms | proof bytes |
|---|---|---|---|---|
| fast certificate | 187 | 186 | 126 | 893,422 |
| certificate witnesses (cert_copies, pairing_copy, one thread) | 180 | 180 | 177 | |
| Ed25519, 1,110 signatures | 582 | 605 | 15,337 | 521,712 |
| Ed25519 witnesses (ed25519::witness, one thread) | 181 | 181 | 178 | |
| bank step (transparent) | 1,865 | 3,898 | 14,337 | 885,336 |
| bank witness (run order) | 551 | 532 | 501 | |
| **proved parts of one slot** | **3,546** | **5,582** | **30,656** | 3,167,840 with the epoch's |
| epoch key table (once per epoch) | 758 | 660 | 5,093 | 867,370 |

Beside them, NOT PROVED YET and not in the sums above (core-seconds a slot, the test's
estimates): execution 11.9, the challenge hash `k` 9.8, join leaf and joins 7.2, PoH and
signature Merkle roots 1.6, the Ed25519 link 1.05, BlockId opening 0.05: **31.6 core-s**.

**A slot's latency** for the proved parts is 3.5 s on the GPU with 16 threads and 5.6 s with
one host thread (30.7 s on the CPU alone). **Throughput**, from
`consecutive_slots_in_parallel_keep_a_finite_lag` (each slot's work computed again, then its
proofs received; the throughput is over the second half of the finishes with every slot queued
at once), measured at ba727c739 on 2026-12-19, 14:57 to 16:13: a `measure`-profile binary built
on hbox from an export of that commit (its tracked files under `dsig-v2/crates` and
`panzk/crates` compared blob by blob with the commit's), the 2^32-bit bank step of
`/tank/lanes/solblock`, the RX 6750 XT in the COMPUTE power profile, hbox's load 0.1 to 4.1 at
the starts and ends of the runs. One worker proves 6 slots a stream (the rate is over the last 3
finishes), two and four prove 8 (the last 4). Each setup ran twice on RADV and three times on
AMDVLK, each run a new process, and a cell holds every run's figure. The threads are the
process's pool, which the workers share.

| GPU driver, workers, pool threads | slots/s proved and received | slots/s proved only | a slot under load, received | phases' wait for room, received stream | boxes for 400 ms slots (proved and received) | logs in `gpu-lin/` |
|---|---|---|---|---|---|---|
| RADV, 1, 16 | 0.259, 0.255 | 0.311, 0.308 | 3.9 s | none | 9.7 | `s1-radv-w1-t16-r{1,2}.log` |
| RADV, 2, 8 | 0.399, 0.389 | 0.414, 0.441 | 4.9 to 5.0 s | 7.1, 7.3 s | 6.3 | `s1-radv-w2-t8-r{1,2}.log` |
| RADV, 4, 4 | 0.487, 0.483 | 0.481, 0.503 | 7.6 to 7.7 s | 27.1, 26.6 s | 5.2 | `s1-radv-w4-t4-r{1,2}.log` |
| RADV, 1, 1 | 0.242, 0.249 | 0.289, 0.303 | 4.0 to 4.1 s | none | 10.2 | `s1-radv-w1-t1-r{1,2}.log` |
| RADV, 2, 1 | 0.397, 0.379 | 0.357, 0.371 | 5.1 to 5.2 s | 9.0, 8.4 s | 6.4 | `s1-radv-w2-t1-r{1,2}.log` |
| RADV, 4, 1 | 0.457, 0.462 | 0.412, 0.432 | 8.1 to 8.3 s | 31.8, 30.8 s | 5.4 | `s1-radv-w4-t1-r{1,2}.log` |
| AMDVLK, 1, 16 | 0.256, 0.244, 0.249 | 0.262, 0.242, 0.266 | 3.9 s | none | 10.0 | `s1-amdvlk-w1-t16-r{1,2,3}.log` |
| AMDVLK, 2, 8 | 0.311, 0.328, 0.365 | 0.272, 0.263, 0.245 | 5.4 to 6.4 s | 12.9, 11.1, 8.2 s | 6.8 to 8.0 | `s1-amdvlk-w2-t8-r{1,2,3}.log` |
| AMDVLK, 4, 4 | 0.408, 0.451, 0.348 | 0.312, 0.438, 0.375 | 8.5 to 9.1 s | 34.2, 32.1, 33.5 s | 5.5 to 7.2 | `s1-amdvlk-w4-t4-r{1,2,3}.log` |
| AMDVLK, 1, 1 | 0.239, 0.252, 0.236 | 0.232, 0.276, 0.219 | 4.0 to 4.2 s | none | 10.3 | `s1-amdvlk-w1-t1-r{1,2,3}.log` |
| AMDVLK, 2, 1 | 0.333, 0.291, 0.319 | 0.274, 0.252, 0.281 | 6.1 to 6.5 s | 11.7, 12.4, 11.9 s | 7.5 to 8.6 | `s1-amdvlk-w2-t1-r{1,2,3}.log` |
| AMDVLK, 4, 1 | 0.343, 0.312, 0.316 | 0.289, 0.353, 0.304 | 9.9 to 10.7 s | 41.4, 42.7, 38.9 s | 7.3 to 8.0 | `s1-amdvlk-w4-t1-r{1,2,3}.log` |
| CPU, 2 workers, 16 threads, 32e3bf446 on 12-18, profile not recorded | 0.034 | | 56.5 s | | 73 | `gpu-stream/c2.log` |

On RADV the two runs of a setup differ by at most 5% received and 7% proved only, so its steps
from one worker to two (0.257 to 0.394) and to four (0.485) are measured. The pool's size is
not: one thread instead of 16 costs 1 to 5% received, no more than the runs differ, and 4 to
15% proved only. Leaving the receiver out gains RADV 20% at one worker and nothing measurable at two
or four. On AMDVLK the three runs spread by up to 30% received and 40% proved only (4 workers, 4
threads: 0.348 to 0.451 and 0.312 to 0.438), and its bank proof alone takes 1.84 to 3.01 s where
RADV's takes 1.48 to 1.52 s with 4 to 16 threads and 1.62 to 1.81 s with one: AMDVLK equals
RADV at one worker and its figures do not separate two workers from four. A slot alone on RADV
with 16 threads takes 3.64 to 3.67 s with the receiver (certificate 225 to 242 ms, Ed25519
inputs 161 to 164, Ed25519 proof 624 to 669, bank witness 483, bank proof 1,477 to 1,504,
receive 639 to 643). With arrivals every 1.25 / throughput the lag stays flat: 3.5 to 4.1 s at
one worker (arrivals every 4.8 to 4.9 s), 3.7 to 6.2 s at four (every 2.6 s). A `cargo test`
binary's times are not these: since 3b3f468d9 the test profile runs the whole compiled witness
check before each bank proof (`prover_check` under debug assertions), 6.8 s on this step.

With one worker the GPU service's queue holds work 38 to 41% of the received stream (3,741 jobs
in 23 to 25 s, its thread busy 46 to 50%): the card waits on the host parts. Since 7954b04b1
every device buffer is
charged to the account of the proof phase that allocated it, and each phase reserves its bytes
before its device work starts: a sidecar proof (Ed25519 batch, epoch table, certificate, pairing)
its peak from exact formulas (on slot 482,658,308 the Ed25519 batch reserves 4.62 GB and peaks at
4.62 GB with its domain resident), granted by the GPU service in arrival order when the card has
room; an allocation past a phase's estimate is `OverEstimate`, a phase that can never fit is
`NoRoom`. Since 09ec38149 a slab proof (the bank step) has no formula and reserves the whole card:
it waits until no other phase holds memory and then takes all the room there is, so slab proofs
run one at a time and a sidecar phase that arrives after a waiting slab proof queues behind it.
Outside every account sit the idle buffer pool (uncapped; evicted oldest first when an
allocation would pass the capacity, the device-local heap less a 64th), the sidecar's resident
twiddle domains (evicted least recently used unless an open phase holds them), and buffers a
closed phase left behind, which count as fixed until freed. A thread with no reservation gets
only the room the accounts leave, and an allocation past it is `OverEstimate` at once (phase "no
phase"), not a wait. At ba727c739 the stream passes at 1, 2 and 4 workers on RADV and AMDVLK
with no `OverEstimate`, `NoRoom` or `DeviceFull` in the 30 runs above (8 workers not run). The
whole-card reservation bounds the throughput: on RADV at 4 workers and 4 threads the slab proofs
hold the card 1.4 s each and wait 33 s in all for it over 18 reservations, a slot's bank proof
takes 3.6 to 3.8 s under load against 1.5 s alone, and the queue holds work 67 to 68% of the
stream. 09ec38149's commit message gives 0.254 / 0.284 slots/s at 2 workers and 8 threads and a
re-run of that commit 0.122 to 0.140 / 0.152 to 0.213, and neither is that commit on a quiet
box: the message's binary was built from a working tree with 53 files modified by other lanes
and ran 4 slots (a rate over 2 finishes) at load 27 to 37, and the re-run was the committed tree
at load 45 to 70. A refused job cannot wait for memory on the
service thread, since two provers each holding sessions would wait on each
other. Were every phase to fit beside the others, the queue would still bound one card: a slot
keeps it holding work 1.4 to 1.5 s (40% of 3.86 s at one worker, 67% of 2.05 s at four), so
2.5 slots/s need the device time of 3.4 to 3.9 cards, and the host parts of the provers and
witnesses set the box count. The workers x threads sweep on the CPU (1, 2, 4 workers) was not run.

Before and after each change, on the rows it moves (the earlier figures are the table above
and sb2's run of 01877cdfa at load 8; today's are `q3.log`, one host thread):

* rate 1/4 off chain (894605644): certificate 752 to 186 ms, epoch table 2,130 to 660 ms,
  Ed25519 1,806 to 605 ms (with 7a64a2f7c's kernels); proof bytes 582,158 to 893,422,
  538,570 to 867,370 and 339,824 to 521,712.
* parity link up to 8,192 copies (efba139a0): the slot's 1,110 signatures link in one batch;
  the link's estimate is 0.95 ms a signature, 1.05 core-s (a2309eac5), where it had no price.
* bank run order (688c8b1cc): bank witness 76,397 ms by the generic solver on a bench core to
  532 ms.
* witnesses in the process (ddc3344d7, 32b0071a5): Ed25519 vectors 57.1 core-s (the Lean
  emitter, Mac) to 0.18 s; certificate copies at most 27.9 core-s to 0.18 s.
* the GPU: the proved parts of a slot 30.7 s at 16 threads on the CPU to 3.5 s with the GPU,
  and 5.6 s with one host thread; core-seconds a slot (proved, one thread) 124.6 with the
  emitters and estimates to 5.6 proved plus 31.6 estimated.

The bench-core CPU re-time of this slot with all changes (persvati, `bench-mode exec`) and the
integrator's one-thread CPU run were queued for solblock and had not returned when this was
written.

### One receipt per slot (the bundle, no recursion)

`panzk_zkvm::solana_slot` holds the slot as one object with one byte form: the shared fields (the
certificate, the BlockId opening, the block's 802 entries with their 804 transactions) and the four
proofs, each in its own wire form after its length (`SlotReceipt::to_bytes`, `SLOTRCP1`; aab6d28ed).
One receiver reads the bytes, runs the Lean receiver `Solana.SlotReceipt.receive` compiled and linked
into the process (feature `lean-native`; no child process) and checks every proof on the public inputs
it returns. Those inputs are the certificate's message, bits and signature; the epoch's ranked keys;
the bank step's words `parent ‖ LE64 1,110 ‖ last blockhash` and the certified bank hash; and the
signer, signature and message of each of the block's 1,110 signatures. So the bank step ends at the
certified bank hash, and the signatures verified are the ones the block's proof of history mixes in,
from the parent's last blockhash to the opened one. The theorems are `receive_sound`,
`receive_signatures` and `SolanaLift.Consensus.Finality.slot_is_execution` (the premises `received`,
`o`, `hc` and `ends` of `received_roots_are_execution`). No theorem covers the byte forms (the Rust
decoding of the receipt and its proofs, the Lean receiver's `input`).

The file: `slot-receipt prove` wrote 4,066,128 B (persvati `/home/ember/mdpool/sf-wire/slot-482658308.receipt`;
`slot-receipt prove --root <repo> --slot 482658308 --carrier 482658310 --bank-dir <solblock dir> -o <file>`,
36 s wall at 8 threads, 8.4 GB peak). `slot-receipt receive` on persvati's bench CPU 1 (bench mode,
4,000 MHz, load 4.3, one thread), the third of three receives in one process, with the user-mode
instructions of each part (ef5e42127):

| part | bytes | receive ms | instructions |
|---|---|---|---|
| frame: tag, signature count, length words | 64 | | |
| reading the parts and decoding the proofs | | 2.6 | 45 M |
| certificate and BlockId opening (shared fields) | 2,965 | | |
| entries and transactions (shared fields) | 901,491 | | |
| Lean receiver, linked: Votor, the opening, the entries' proof of history | | 192.5 | 3,112 M |
| epoch key table proof (once per epoch) | 863,594 | 51.3 | 599 M |
| certificate proofs, with the receiver's own `H` | 893,262 | 67.1 | 787 M |
| Ed25519 batch (one batch of 1,110), with each `k` | 518,992 | 23.7 | 369 M |
| bank step, off-chain rows | 885,760 | 2,315.1 | 27,304 M |
| **whole receipt** | **4,066,128** (3,202,534 without the epoch's) | **2,652** | **32,216 M** |

* The first receive in the process is 2,714 ms: the Lean receiver's first call initializes its
  modules (239 ms). The signature batches' layouts for the receipt's count take 9.5 ms more per
  receive (not in the total); the receiver's own layouts 168 ms once. Peak memory of the process
  with the bank key and three receives: 2.88 GB. `perf stat` of the whole process (99.8 G
  instructions, 24.6 G cycles) agrees with the parts' sum and the setup.
* Against the process receiver (sf-bundle, persvati CPU 0, not a bench core): the Lean part was
  1,953 ms, almost all module initialization (2.1 s, 1.66 GB) of circuits it never ran. Its
  definitions now sit in modules that import no circuit (`Solana.AlpenglowRun`,
  `Solana.SlotReceive`; e4b695f2c), and it is linked. What remains, 192.5 ms, is parsing the 804
  transactions and recomputing the proof of history over lists; a `csimp` `ByteArray` SHA-256 proved
  equal to `Dsig.Sha256.sha256` would cut it.
* The 4,073,136 B of the earlier table was a sum of `byte_len`s from another proving run. Sidecar
  proof lengths vary between runs (the openings' deduplicated siblings), and the bank step's old
  `byte_len` left out its members' count words; the encoding's length is now `byte_len` for every
  proof and the file is the sum of its parts.
* The bank step's receive time is the per-slot key's weights. sf-leaf counted 50.6 M
  extension-field products on slot 308 (7ec5897cb), and 49.7 M of them are the key's weights:
  wiring 45.1 M and word rows 4.5 M; at 2,315 ms that is about 46 ns a product on this core.
  `bankstep`'s slot-independent key removes it. At the chain rows the bank proof is 412,576 B
  (sf-leaf), 385,000 B with the claim batch; `Destination::Chain` is one argument away in
  `Prover::prove`, the claim batch is not exposed by `prove_slab_circuit_transparent`.
* What the receiver holds beside the receipt: 78,040 B of schedule and checkpoint (644 stake rows
  of 121 B, the parent bank hash and last blockhash) and the slot's bank key, 20,103,950 B of
  SLCL. The block's transactions and entries are inside the receipt (901,491 B).
* Prove at 8 threads on persvati (not a timing): epoch 5.5 s, certificate 0.4 s, Ed25519 15.8 s,
  bank 13.7 s. For prove time cite the GPU row above (3.5 s for the proved parts on hbox's GPU at
  16 threads).
* The receiver refuses the receipt when one field changes: another slot's certificate (482,658,395),
  one signature byte, one entry dropped with its transactions, another parent last blockhash
  (the Lean receiver refuses each of these). It also refuses another parent bank hash (the bank
  step's word check refuses) and another bank hash word (the bank step does not verify). Bytes
  that are not one receipt are refused while the parts are read, before the Lean receiver or any
  proof runs: run on the file, a byte appended ("bytes after the bank proof"), the last byte
  dropped ("the bank proof's length passes the end"), the shared fields' length word plus one
  ("the epoch proof's length passes the end"); one inclusion bit of the certificate flipped is
  refused by the certificate proof. `slot_receipt_binds_its_parts` checks these on every length
  word.

## Cores, and what moves them

| assumption | core-s per slot | cores at 400 ms |
|---|---|---|
| today, this slot | 135 (129 to 220) | 340 (320 to 550) |
| today, mean slot (1.3× the transactions and signatures, 1.7× the instructions) | 179 | 450 |
| hiding mode (measured 1.78× on lanes; the bank step's hiding form is within 10% of its transparent one) | 141 | 350 |
| binary-field commitment on a GPU, 2.4× to 7.7× (commitment and opening are about 55% of the hash and lane provers) | 121 to 114 | 300 to 285 plus the GPUs |
| hash prover at Flock's measured rate here (19.3 µs per BLAKE3 against 183) | 103 | 257 |
| ... and signatures at half today's price | 60 | 150 |

The GPU factor applies to the binary-field commitment only; the native-field
prover (signatures, certificates) spent 84% of its time in its own
commitment. That was before it had a GPU path, whose times are in the tables above.

## Are the chain proofs serial?

No, with one correction to "parallel". Each block's proof needs only its
pre-state, which native execution supplies at validator speed, so blocks are
proved independently. Joining them is a tree, also parallel. The one serial
piece is the spine that extends the running chain proof: one join of four
takes 5.4 s, so the spine can absorb a new subtree only every 5.4 s, that is
every 14 slots. It keeps up as long as it joins subtrees of at least 16
blocks, which a 4-ary tree gives at depth 2.

Three things the parallel picture leaves out:

* **Latency is not core-seconds divided by cores.** The provers gain about
  1.7× from three threads and nothing more (measured on the lane prover; the
  native-field prover gains 1.4× from eight). Throughput comes from proving
  many blocks at once; one block's proof takes its largest part's
  single-process time, today 18 to 30 s for the lattice hash unless that
  proof is split by account group.
* **Memory.** At 20 to 40 s per block, 50 to 100 blocks are in flight; the
  measured peaks are 0.6 to 1.1 GB per 65,536 lanes, 3.4 to 6.4 GB per
  native-field proof and 4.7 GB per join.
* **New templates.** A path not seen before must be lifted and lowered before
  it can be proved. Measured over the first 24 captured slots replayed as a
  chain (13.1M instructions per slot on average, so this slot is 0.58 of the
  mean by instructions): after twelve slots, 93.6% of a slot's instructions
  run in function paths already seen in an earlier slot and 98.3% in
  straight-line segments already seen, against 20 to 55% for whole-run
  paths. The 24 slots hold 45,701 distinct function paths and 434,891
  segments.

**Steady-state lag**, given the cores: one block's proof latency (20 to 40 s
today) plus the join tree (5.4 s per level: 4 levels for a 256-slot window)
plus the spine, about one to one and a half minutes behind the tip for an
aggregate that covers everything up to a 100 s window. Estimated from the
rows above, not run.

## Not in the table

The cold tier, the leaf that wraps a block's several proofs for the join
tree, the link between execution's account words and the hashed images, and
the signature link have no measured price. No transaction of this slot is
covered by a lifted path yet (531 of 533 replay exactly on the reference
machine, which is a check, not a proof), so the execution rows are a model.
