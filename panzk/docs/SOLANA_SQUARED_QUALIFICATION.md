# SolanaSquared: who orders, who pays, and what it costs

Three modules of `panzk/crates/panzk-zkvm/src/solana_squared/`, their Lean, and the measurements of 2026-12-22.

| Rust | Lean | What |
|---|---|---|
| `blind_seq` | `PanZk/Zkvm/BlindSequencing.lean` | orders sealed to a round of the committee, ordered as ciphertexts, opened by the batch the committee locks |
| `economics` | `PanZk/Zkvm/SequencerEconomics.lean` | what an action pays, and how much a bonded sequencer may promise |
| `simulator` | | an instance over several epochs with people in it who cheat |

`examples/qualify_solana_squared.rs` makes the tables below; its head lists the parts.

## What stands in for consensus

L1 does. It holds the state root, takes batches in one order, and a second history cannot settle. Three roles stand in front of it.

* **The sequencer** is one seated operator with a `$DREGG` bond. It orders, and it promises outcomes before L1 has them. Two different
  promises for one sequence number, a lapsed lease or a bad strip of published data burn nine tenths of the bond. It cannot make an
  invalid state: that is the proof's and the committee's to say.
* **The committee** (`n` members, `f` corrupt, quorum `q` with `n + f + 1 ≤ 2q`) certifies batches, keeps the published data and hands off to
  its successor. With `blind_seq` it also holds the keys of the orders. It votes twice on a batch, by Tendermint's rule, so one sequence
  number locks one batch over all its rounds (`one_lock_per_seq`). That vote is needed because opening cannot be undone: two locked batches
  would open two sets of orders and settle one.
* **Anyone** settles a batch whose lease lapsed, and anyone brings evidence for the tenth of the bond that is not burnt.

Staking backs *promises*, not validity. A bond is needed for what the sequencer says before L1 settles and for nothing after.

## What threshold release adds

The sequencer and the committee order ciphertexts. They read an order only after the batch that holds it is locked, so nobody can trade
against its contents, and nobody can leave it out for its contents.

* **No ceremony.** A member commits to an epoch's ML-KEM-768 keys by one Merkle root, from its own 32-byte secret, and signs the root. A new
  roster's members exchange nothing.
* **A key for each ticket, not one for each round.** The first design released one seed for `(instance, seq, round)`. That seed also opens
  every order sealed to the round that the sequencer *left out*: it could censor an order, read it after the release and trade on it in the
  next batch (`tooth_key_without_ticket_opens_an_excluded_order`). So each order has a ticket reserved in the batch before, and a member
  releases the least set of seed nodes above the locked batch's tickets: 256 bytes for a full batch of 32, paths included. What was left out has `f` shares at most
  (`excluded_order_stays_sealed`).
* **Rounds do not add up.** What a failed round held stays shut when the next one locks (`no_cross_round_share_leak`,
  `tooth_key_without_round_opens_a_failed_proposal`).
* **Garbage costs its sender the fee.** Whoever opens a ciphertext makes it again and compares, so everyone reads the same bytes or the same
  nothing (`opening_is_everyones`). Fees run before the vote, on the public state. An order that opens to nothing leaves the state alone
  (`garbage_changes_nothing`), and what settles is an ordinary batch of the kernel (`blind_batch_is_a_kernel_batch`).
* **A copy is refused unread.** The ciphertext is bound to its payer.

What it does not hide: who pays, the size, the trace bits asked for, and that there is an order. A sequencer can still leave out a *payer*.
More than `f` colluding members (`q - f` of them) read orders early, and no evidence shows it unless they publish a seed.

## Fees

An action pays for its published bytes, its trace bits, a tenth over the two and a tip, in lamports, by System transfers of its own message to
four accounts: whoever settles, the prover, the seat, the committee. The kernel's conservation covers them and the shares add up to the
fee (`shares_add_up`). Fees in other registered assets would be the same message with token transfers; that is not built.

`$DREGG` is the bond, not the fee.

## Capacity

A desk promises only while `at risk ≤ p · 9/10 · bond`, the bond taken at a price less a haircut. It holds after every event
(`book_stays_covered`), and a broken promise is a loss in expectation until the price has fallen by the haircut (`covered_is_deterred`). A full desk
goes on sequencing and stops promising. Three inputs are policy, and the law is as good as they are: the audit probability, the price of
`$DREGG`, and what an order is worth. The price needs an oracle that nobody has chosen.

## Under people who cheat

A script of six epochs of seven batches, over 1,100 actions, from one seed. A transaction in it is run again where a real one is proved, and L1 is
the vault's own functions without the program; everything else is the protocol's code. The fast tests run 52 seeds with token moves by
the conservation rule. 20 more seeds ran mainnet's token program as bytecode (23,443 actions, 840 batches):

| | count | |
|---|---|---|
| orders filled | 8,357 | |
| garbled, without a transaction, of another instance, overdrawn, or over their bits | 2,726 | each paid its fee and changed nothing |
| tries to open an order that no lock asks for | 1,252 | none opened; each leaked share convicted its member |
| copied ciphertexts | 1,036 | all refused before the vote |
| double votes | 1,059 | all convicted |
| equivocations, lapses, bad strips | 67, 61, 71 | all convicted; 90% burnt, 10% to the finder |
| made-up evidence against honest operators | 5,040 | none convicted |
| hand-offs, and forged ones | 100, 800 | a light client follows the first and none of the others |
| deposits, and those made to be in the way | 1,250, 410 | the second kind went back by themselves |
| children that asked for more than their port | 158 | all refused |
| orders the full desk sequenced without a promise | 227 | |

After every batch each asset's supply was its vault's and L1 held to the lamport what it owed.

What the script does not have: message delays beyond a round that fails, more than `f` corrupt members, a real language-model gate (its payments
are counted at the desk; `solana_squared_qwen24l_gate` settles real receipts), and sealed wallet legs, exits or child batches, which are public.

## Costs

One Zen 5 core of a shared machine at its default clock; the least of three runs for all that takes under a second, one run for the rest. Bytes, bits and L1 units do not depend on the machine.

**Blind orders**, 32 of them, 465 bytes of transaction each:

| members, corrupt | order sealed | ciphertext | batch checked by a member | certificate | batch to lock | release | lock to plaintexts |
|---|---|---|---|---|---|---|---|
| 4, 1 | 0.14 ms | 5.1 KB | 31 ms | 10 KB | 32 ms | 1.2 ms, 256 B | 15 ms |
| 16, 5 | 0.48 ms | 18.6 KB | 49 ms | 37 KB | 53 ms | 5.8 ms, 256 B | 66 ms |
| 64, 21 | 2.0 ms | 72 KB | 120 ms | 144 KB | 144 ms | 18 ms, 256 B | 237 ms |

These are computing times. A pre-confirmation also takes the batch and two votes on the wire, and the plaintexts one message more: about a
round trip and a half and two. The ciphertext grows by 1,120 bytes a member and is most of what an order publishes.

**Votes and wallets, ML-DSA-65.** One proof is shorter than the signatures from about 50 of them on. For the quorum of a small committee it is
longer, and slower to make than a round lasts:

| signatures | as they are | proved | made | checked |
|---|---|---|---|---|
| 4 | 13 KB | 147 KB | 0.68 s | 39 ms |
| 16 | 53 KB | 162 KB | 2.1 s | 76 ms |
| 64 | 212 KB | 178 KB | 5.6 s | 131 ms |
| 256 | 847 KB | 209 KB | 19 s | 256 ms |

So a certificate carries its signatures, and a proof is for wallets' legs in large batches. L1 sees neither: it takes the roster's Ed25519
signatures.

**Published data.** 64 KiB go under the 144-byte header in 13 ms, 1 MiB in 173 ms. A sample takes 7.6 ms to check at 64 KiB (513 KB) and
26 ms at 1 MiB (2.5 MB). The 2 ms figure is of a 4.5 KB batch (65 KB of samples, the certificate and an account's path with it).

**Transactions**, each proved by itself, on Zen 5 cores held at 4 GHz:

| | trace bits | made and checked, one core | three | checked |
|---|---|---|---|---|
| a transfer of lamports or tokens by conservation steps | 32,768 | 0.04 s | 0.02 to 0.03 s | 3 ms |
| the same by the token program's bytecode, 105 units | 2^23 + 16,384 | 0.31 s | 0.21 s | 21 ms |
| a swap with a maker by bytecode | 2^23 + 32,768 | 0.26 s | 0.16 s | 21 ms |

The first run by bytecode also hashes the program into its tree, once for the life of a node.

**Runs of bytecode**, the proof alone (`proofs`), at Everyday80. A run commits to its program by a Merkle tree and opens the leaves it
executes (`PanZk/Zkvm/SbpfSparse.lean`), so the 106 KB of the token program cost a transfer 61 opened nodes. The routers are test
programs of 256 slots with their reserves in one account; the token transfer they invoke is a conservation step's proof, made with the run's.

| | units | table | one core | three | proof | checked |
|---|---|---|---|---|---|---|
| the token program, `TransferChecked` | 105 | 2^23 | 212 ms | 122 ms | 242 KB | 17 ms |
| a router over one pool | 46 | 2^22 | 204 ms | 123 ms | 291 KB | 22 ms |
| a router over 4 pools | 109 | 2^23 | 212 ms | 128 ms | 301 KB | 35 ms |
| the same, and a token transfer invoked | 1,210 | 2^24 | 259 ms | 164 ms | 452 KB | 45 ms |
| 32 pools, and a token transfer invoked | 1,798 | 2^25 | 343 ms | 213 ms | 651 KB | 51 ms |

The table is what the proof commits, a power of two. The first row's was 2^30 bits by the measure of that time, and 7.0 s made and checked,
while a run hashed and decoded its whole program. An invocation is a thousand units and the records of what it read and wrote. A run still costs five to
ten times a transfer by conservation steps in time and 256 times in bits. Below 2^23 the time hardly follows the table. The price's rule charges a
run by its units, doubling from the first row's, so it asks 2^27 bits for the 1,210 units that commit 2^24: it is an upper estimate, and a loose one for runs that invoke.
The numbers of slots, leaves and touched words show in a proof's shape.

**A batch of the step ledger**, one core:

| | 21 actions | 101 actions |
|---|---|---|
| hiding, Everyday80 | 25.5 s, 919 KB, checked in 87 ms | 41 s, 1.1 MB, 51 ms |
| for L1 over GF(2^192), Everyday80 | 10.5 s, 329 KB, 10 ms | 20.5 s, 374 KB, 7 ms |
| for L1 over GF(2^192), Common128 | 12.0 s, 274 KB, 12 ms | 23.5 s, 313 KB, 7 ms |

**The same on a graphics card**, an AMD RX 6750 XT (12 GB, AMDVLK) beside the CPU of its machine, an i9-12900 on all its threads
(`batch <room> gpu`, a build with `--features vulkan`; `solana_squared --gpu`). The less of two runs, each started below a load of 4; the
card's pipelines were compiled before.

| | 21 actions, CPU | 21, card | 101 actions, CPU | 101, card |
|---|---|---|---|---|
| for L1 over GF(2^192), Everyday80 | 0.96 s | 0.57 s | 3.5 s | 1.3 s |
| for L1 over GF(2^192), Common128 | 0.98 s | 0.58 s | 3.9 s | 1.3 s |
| for L1 over GF(2^320), Everyday80 | 1.1 s | 0.70 s | 4.3 s | 1.6 s |
| for L1 over GF(2^320), Common128 | 1.2 s | 0.70 s | 4.2 s | 1.6 s |
| hiding, Everyday80 | 2.4 s | 1.2 s | 9.7 s | 6.0 s |

A proof for L1 made on the card is the CPU's, byte for byte (`tests/vulkan_solana_squared.rs`), so L1 takes it as it takes the other.
Of the 1.3 s of 101 actions over GF(2^192): the table's commitment 0.27 s, the pointer links 0.22 s, the hash permutations 0.14 s, the
claim batch 0.12 s, the word rows 0.10 s, the opening 0.04 s, and the rest the run and its table on the CPU. The kernels themselves take
about 0.3 s. The hiding proof of 101 actions has two tables that no buffer of the card holds (its limit is 4 GiB), a zerocheck of 2^26 rows
and the claim batch's 2^27 entries; the CPU does their sum-checks, and the card gains less there.

**L1**, in LiteSVM. A batch settled on the committee's word is one transaction of 12,430 units (18,464 for the step ledger), and an exit's claim
9,464. Settled by its proof, at the Common128 target, everything a settlement sends counted:

| room (most actions) | field | rate | units | transactions | units an action, full |
|---|---|---|---|---|---|
| small (3) | GF(2^192) | 2^-6 | 50.3M | 60 | 16.8M |
| large (21) | GF(2^192) | 2^-6 | 58.2M | 74 | 2.77M |
| huge (100) | GF(2^192) | 2^-5 | 64.5M | 88 | 645,000 |
| **span (1,000), ten batches of a hundred** | **GF(2^192)** | **2^-4** | **75.3M** | **114** | **75,300** |
| large (21) | GF(2^320) | 2^-6 | 118.0M | 108 | 5.62M |
| huge (100) | GF(2^320) | 2^-5 | 130.0M | 124 | 1.30M |
| span (1,000) | GF(2^320) | 2^-4 | 149.7M | 158 | 149,700 |

**Many batches, one proof** (`step::span`, Lean `SolanaSquaredBook/BatchSpan`). Consecutive batches are one run of the step book, so a span is
proved and checked as a batch is, by the same L1 program. A room costs the same however full it is. The span's proof took 61 s
and 13.5 GB on eight threads of a loaded machine, and has 380 KB. A settlement records 256 exits at most. No rate below 2^-4 was measured for the span; at
2^-5 it should save some transactions for twice the prover's memory.

**The mix** (50% transfers, 25% swaps by bytecode, 15% wallets, 5% deposits and exits, 5% children and gated withdrawals), at a lamport a byte, a
millionth of one a bit, and 150 USD a SOL, all three assumed:

| | lamports an action | USD |
|---|---|---|
| mean fee | 4,485 | 0.00067 |
| L1's fee on the committee's word, 21 actions | 238 | 0.00004 |
| L1's fee by the proof over GF(2^192), 21 actions | 17,619 | 0.0026 |
| the same, 100 actions | 4,400 | 0.00066 |
| the same, a span of 1,000 | 570 | 0.000086 |
| L1's fee by the proof over GF(2^320), a span of 1,000 | 790 | 0.00012 |

**When the fees cover a settlement by proof** (`qualify_solana_squared spans`), all of the fee counted and L1 paid nothing for priority: over
GF(2^192) from 99 actions on in the huge room, and from 128 in the span's; over GF(2^320) the huge room, at 139, never pays for itself, and the span's
does from 177. At 1,000 micro-lamports a unit the span's become 144 and 210. Swaps by bytecode pay a hundredth of what they did for proving, which is
why the mean fee fell and these rose. A full span pays L1 an eighth of its fees over GF(2^192).

A treasury's upgrade is dearer. L1 checks its `.zolean` certificate, 98.1M units in 110 transactions, once for a circuit; a span's proof
shares nothing with it.
