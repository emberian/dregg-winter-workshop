# Where a batch's proof goes: bytes, cells, and what is far from its floor

An account of the proof Solana checks for a SolanaSquared batch, and of the last proof's thin thread. Measured on 2026-12-23 with the proof's own
writer: `L1Proof::account` (`panzk-zkvm`, `solana_squared::step::l1`) splits the words L1 is given by the part of the verifier that reads them and
the table by segment, and the test `what_a_proof_is_made_of` prints both for a room filled to its counts (`Room::full`) and proved at the rate the
node uses. The words it prints sum to `L1Proof::words`. *Estimate* marks a figure computed from those and not run.

## A batch's proof, byte by byte

The `large` room: 20 transactions, 31 signed legs, 28 actions. Common128, rate `2^-6`, 38 queries, a table of `2^28` bits. **242,424 bytes**, 68
pieces of 3,600.

| What | Bytes | Share | What sets it |
|---|---|---|---|
| Sum-check rounds, 1,107 of them | 76,728 | 31.7% | how many sum-checks run one after another, and their degrees |
| Values the prover states between them | 59,536 | 24.6% | one a column, a host, a lane of a Keccak state |
| The header | 4,304 | 1.8% | 538 words, of which the statement and the root are 36 |
| The opening's lane values, final polynomial and roots | 3,536 | 1.5% | 64 values, 65 coefficients, three roots |
| Opened fibers, four trees | 43,472 | 17.9% | 38 queries; 32 words in the first tree, then 15, 15 and 7 values of `GF(2^192)` |
| Paths, four trees | 54,848 | 22.6% | 38 queries, trees of `2^23`, `2^19`, `2^15`, `2^12` leaves, 32-byte digests, paths merged |

The transcript is 59% of the proof and the trees 41%. By the part of the verifier that reads it:

| Part | Bytes | Rounds | The rounds' bytes | Other values |
|---|---|---|---|---|
| Header | 4,304 | | | 4,304 |
| The regions' rows (`A B = C` on every lane) | 10,096 | 175 | 9,264 | 832 |
| Arena lookups, 11 hosts | 21,208 | 116 | 14,736 | 6,472 |
| Keccak, a GKR of 12 rounds | 32,368 | 317 | 18,672 | 13,696 |
| Hash lookups, 9 hosts | 17,872 | 104 | 10,968 | 6,904 |
| Call lookups, three record widths, 12 hosts | 42,960 | 247 | 14,712 | 28,248 |
| Adjacent calls | 4,496 | 78 | 4,368 | 128 |
| Wiring | 2,168 | 24 | 1,176 | 992 |
| The claim batch, 93 claims | 3,608 | 28 | 1,344 | 2,264 |
| The opening | 5,024 | 18 | 1,488 | 3,536 |

Every room is the same sum-checks over more or fewer variables, so the transcript hardly follows the batch:

| Room | Actions | Table | Rate, queries | Proof | Transcript | Trees | Pieces | Proved in |
|---|---|---|---|---|---|---|---|---|
| `small` | 4 | `2^25` | `2^-6`, 38 | 195,120 B | 121,648 | 73,472 | 55 | 1.1 s |
| `large` | 28 | `2^28` | `2^-6`, 38 | 242,424 B | 144,104 | 98,320 | 68 | 7.8 s |
| `open` | 40 | `2^28` | `2^-6`, 38 | 277,752 B | 179,688 | 98,064 | 78 | 8.2 s |
| `huge` | 108 | `2^30` | `2^-4`, 58 | 306,584 B | 158,688 | 147,896 | 86 | 9.5 s |
| `claims` | 34 | `2^27` | `2^-4`, 58 | 307,296 B | 193,456 | 113,840 | 86 | 1.5 s |
| `span` | 1,032 | `2^33` | `2^-4`, 58 | 379,592 B | 183,064 | 196,528 | 106 | 79 s |

The times are of a test binary on eight threads of a machine other builds were using; another run of the same day had `large` in 1.9 s on five. Take
them as upper figures.

## The opening is near its floor

`Dsig.Cost.Opening` predicts 97,591 bytes of fibers and paths for the `large` row; the proof has 98,320. The same model at the same target, under the
same proved accounting (the affine combiner inside the Johnson radius: `Dsig.ConcreteSecurity.BinPcsPlan`, `BinPcsLevels`):

| Opening of `2^28` bits | Queries | Fibers and paths |
|---|---|---|
| Rate `2^-4` | 58 | 129,355 B |
| Rate `2^-6`, today | 38 | 97,591 B |
| Rate `2^-8` | 29 | 83,385 B |
| Rate `2^-6` for the first fold, then a code of rate `2^-9` (`Dsig.Cost.LevelRates`) | 37, then 25 | 83,092 B |
| Rate `2^-6`, then `2^-10` or lower | | the accounting does not meet the target |

14 KB, four transactions, is what the opening has left without a new bound: by a codeword four times as long, or by the opening with a rate a
level that was priced on 2026-12-17 and set aside when time counted as much as bytes. Paths are merged already, the digests are as short as the
target allows, and the fold schedule is the cost model's choice.

Proved at other rates (`SSQ_L1_RATE`), same machine, eight threads:

| Room | Rate, queries | Proof | Pieces | Proved in | Peak memory |
|---|---|---|---|---|---|
| `small` | `2^-6`, 38, today | 195,120 B | 55 | 0.8 to 1.1 s | |
| | `2^-7`, 33 | 189,568 B | 53 | 1.4 s | 1.4 GB |
| | `2^-8`, 29 | 184,512 B | 52 | 3.6 s | 1.7 GB |
| `large` | `2^-6`, 38, today | 242,424 B | 68 | 7.7 s | |
| | `2^-7`, 33 | 234,240 B | 66 | 15.7 s | 6.8 GB |
| | `2^-8`, 29 | 228,000 B | 64 | 26.6 s | 4.9 GB |
| `open` | `2^-6`, 38, today | 277,752 B | 78 | 8.1 s | |
| | `2^-8`, 29 | 263,712 B | 74 | 16.0 s | 4.9 GB |
| `claims` | `2^-4`, 58 | 307,296 B | 86 | 1.5 s | |
| | `2^-6`, 38, today | 282,816 B | 79 | 2.8 s | 1.8 GB |
| `huge` | `2^-4`, 58, today | 306,584 B | 86 | 8.1 to 9.5 s | |
| | `2^-5`, 46 | 287,744 B | 80 | 11.1 s | 7.3 GB |
| | `2^-6`, 38 | 275,104 B | 77 | 22.8 s | 5.4 GB |

`claims` at `2^-6` is seven transactions for 1.3 s, and is proved there since. Measured again on the step book of that day, with more kinds of
action in the room, it is 308,288 bytes where `2^-4` is 333,728, still seven transactions (86 pieces, not 93); one run of each, on a shared build
machine, took 19.4 s and 3.3 s. `huge` at `2^-5` is six for
two or three seconds. Below `2^-6` each transaction costs seconds of proving.

## What is far from its floor

The three wastes found here are cut since, later the same day; [what the cuts took](#what-the-cuts-took) has the proofs measured
again. The paragraphs below are the finding as it was made, on the proof of that morning.

**1. One value a column, where the check reads one combination: 26,952 bytes.** A lookup ends its index side by receiving the value of every
column of every part of its target at the point, and each host's row check by receiving the value of every coordinate of a port. The verifier
uses them once, as `Σ_c γ_c T_c` and `Σ_c γ_c v_c` with the coins `γ` it drew before (`PointerLinkCo::entry_eval`, `row_summand`), and then batches
them with a fresh coin a segment. The widest call record has 63 columns in 7 parts and 7 hosts: 441 values and 441 more. Over the five lookups of
this room it is 494 values for 11 parts and 672 for 32 hosts. Sending the combination, and giving the segment's batch the weights `γ` itself, sends
43 values in place of 1,166. The batch's reduction is already proved for any list of weights (`PointerLinkOneSound.batchRed_sound`); the new
message is that statement at the weight `Σ_c γ_c L_c`. `open` and `claims` have more parts: 41,376 and 48,720 bytes.

**2. Sum-checks in sequence that could share their rounds: 33,048 bytes.** The regions' row check is one sum-check for all eleven regions (36
rounds). What follows is not: each region reduces its three values to its segment by a sum-check of its own (149 rounds, the longest 15), each
lookup runs one row check a host (86, 70, 25, 5 and 23 rounds, at seven to four values a round) and one batch a part (97 rounds for the seven
parts of the widest, the longest 15), and the claim batch then runs once more over all 93 claims. Checks of one degree over disjoint segments can
run as one, a shorter one entering at the round where as many variables are left as it has. A model of the size priced that for
a lookup's hosts on the proof it was given: 22,680 bytes of rows here, the parts' batches 3,936 more and the regions' reductions 6,432, counted
the same way. The model is gone: the protocol that shares the rounds replaced it (`SemVmHiddenPointer.pointer_bound` over the new verifier, a
host smaller than the longest placed on a zero suffix as the regions' inner check places a region), and what it took is measured below.

**3. Words L1 already has: 6.3 KB.** The header's 538 words are in the key, and the check compares them one by one (`semvm::machine`, `turn`); the
statement and the root, 36 words, are all the proof adds. The claim batch absorbs the 93 claims' values a second time (280 words), each of which
the transcript took a few messages earlier.

| Room | Proof | 1: one value a column | 2: shared rounds | 3: words L1 has | Left | Pieces, from and to |
|---|---|---|---|---|---|---|
| `small` | 195,120 | 26,952 | 20,400 | 5,960 | 141,808 | 55, 40 |
| `large` | 242,424 | 26,952 | 33,048 | 6,256 | 176,168 | 68, 49 |
| `huge` | 306,584 | 26,952 | 41,064 | 6,264 | 232,304 | 86, 65 |
| `open` | 277,752 | 41,376 | 46,512 | 7,760 | 182,104 | 78, 51 |
| `claims` | 307,296 | 48,720 | 51,216 | 8,592 | 198,768 | 86, 56 |

A quarter to a third of every proof. With the opening's 14 KB as well, a `large` settlement would upload 45 pieces where it uploads 68.

### What the cuts took

Measured after all three were on main, with the same survey, every room filled to its counts and proved at the rate the node uses. Item 1 is
one combined value a part and a host. Item 2 is one row sum-check for all hosts of a lookup and one claim batch for all its segments, no host
sending shares, beside the one reduction for all regions. Item 3 is in two halves: a check takes the header's words from its key and nobody
writes them, and it lays the claim batch's count and claim values itself, one word and three a claim, which are no words of a proof any more
(`TransparentClosingLaid.accepts_iff_laid`: a check that lays those words and one that compares them accept the same proofs; the transcript
is the one it was).

| Room | Actions | With item 1 | Item 2 | Words L1 lays | Now | Written by the payer | Pieces, from and to |
|---|---|---|---|---|---|---|---|
| `small` | 4 | 138,112 B | 18,504 | 2,144 | 117,464 B | 114,088 | 38, 32 |
| `large` | 28 | 190,944 B | 29,064 | 2,144 | 159,736 B | 156,064 | 53, 44 |
| `open` | 48 | 216,680 B | 45,920 | 3,488 | 167,272 B | 161,376 | 59, 45 |
| `claims` | 50 | 224,144 B | 57,744 | 4,208 | 162,192 B | 155,072 | 61, 44 |
| `huge` | 108 | 252,064 B | 37,680 | 2,144 | 212,240 B | 208,560 | 69, 58 |
| `queue` | 38 | 200,040 B | 29,464 | 2,792 | 167,784 B | 163,032 | 55, 46 |
| `span` | 1,032 | 316,320 B | 45,416 | 2,144 | 268,760 B | 265,072 | 87, 74 |

"With item 1" is main as it was before item 2 landed, signatures of chains and item 1 in it. "Written by the payer" is the proof less the
header's words that the key has (all but the last 72), and the pieces are of that, before item 2 and now. Item 1 by itself is not measured
on this book: the proofs of the book before it are the tables further down, where `large` went from 238,176 to 206,224 bytes with it and the
trap of one word together.

`large` is now 71,400 bytes of transcript and 88,336 of trees, where it was 144,104 and 98,320 that morning: the trees are 55% of the proof, and
the opening is what is left to make smaller. By part, in words absorbed and in messages (the words between two draws), before item 2 and now:

| Part of `large` | Words | Messages |
|---|---|---|
| Header | 531 | 1 |
| The regions' rows | 440 | 42 |
| Arena lookups | 2,192 to 860 | 125 to 49 |
| Keccak | 3,968 | 319 |
| Hash lookups | 1,898 to 764 | 116 to 47 |
| Call lookups | 1,912 to 793 | 227 to 70 |
| Adjacent calls | 517 | 75 |
| Wiring | 271 | 27 |
| The claim batch | 433 | 29 |
| The opening | 616 | 23 |
| **The transcript** | **12,778 to 9,193** | **984 to 682** |

The claim batch still absorbs its 268 words of count and values: a proof does not carry them, and whatever proves the binary verifier's
transcript, the last proof's table among them, hashes them as before. Dropping them from the transcript is another change, to every
verifier of a slab proof, and is not made.

Looked for and not found: an opening sent twice (there is one table and one opening), paths that share nodes sent whole (they are merged), a
query set a tree (one set walks every tree, and it is a count a tree that would be cheaper, above), digests wider than the target needs. A rate
chosen for the prover where bytes are paid for: `huge` and `span` are proved at `2^-4`, as `claims` was, and the table above has what `2^-6` and `2^-5`
give the first two. The Keccak GKR's 13.7 KB of lane values buy the verifier a linear layer it evaluates lane by lane; one value a round
would cost it products of public polynomials, which is the other thing L1 is short of.

## A batch's table, cell by cell

The `large` room commits `2^28 = 268.4M` bits. 189.2M hold the segments (70.5%) and the rest is the round-up to a power of two (the other rooms are
56% to 84% full). The round-up costs half a level of the trees and nothing else. Segments are cut to the room's counts, so there is no padding inside
one; a batch smaller than its room pays for the room.

| Segment | Bits | Share |
|---|---|---|
| Keccak states: 28,823 permutations, both states of each, 3,200 bits | 92.2M | 48.8% |
| `ssq_sig`: 7,967 lanes of 138 words | 70.4M | 37.2% |
| `ssq_climb`: 2,156 steps up the ledger's tree, 88 words each | 12.1M | 6.4% |
| The arena: 74,976 words, of which the signatures are 63,488 | 4.8M | 2.5% |
| Pointers and companions of the lookups | 8.0M | 4.2% |
| Everything a batch is about: tick, deposit, begin, leg, exit, end, entry, halt | 1.6M | 0.8% |

A lane of a region is about 1.15 words for each of its rows `A & B = C`: 393 words for the 338 rows of a leg, 138 for the 123 of a bit of a
signature, 88 for the 77 of a step up the tree. A word operation is a word, 64 bits; a permutation is 3,200; a step up the ledger's tree with
its hash and pointers 9,400; an action, some eighty such steps and its legs' signatures.

**A transaction's signature is 96% of the table.** A leg is signed with a one-time key of 512 secrets, two a bit of the message (`step::Keys`). Its
check takes one lane of `ssq_sig` a bit, and in it three permutations: the hash of the secret shown, and two to fold the pair's two hashes into the
key. That is 257 lanes and 771 permutations a signature.

| Of one signature | Bits |
|---|---|
| 257 lanes of 138 words | 2.27M |
| 771 permutations, 3,200 bits each | 2.47M |
| Pointers and companions of those lanes | 0.21M |
| The signature in the arena, 2,048 words | 0.13M |
| **Total** | **5.1M** |

### The lane of a bit is 92 words

Later the same day. The table above has it at 138, of which 46 were not about the bit. Every lane held what only the last one needs: a call that
climbs from the one-time key to the account's key, the read of its answer, and the words carried for it. The leg makes that climb now, once, from a
one-time key its tape names, and the signature's region checks that the pairs open to that key. And a comparison of two digests was four tests of a
word with a trap each, 20 words; it is one test of the four differences together, 8 words, in every region that compares digests. Keys, signatures
and the public words are as they were, and so are the three permutations of a lane: the climb was a call and never a part of it.

Both columns are of one tree and one machine, eight threads, the times the middle of three runs taken in turn:

| Room | Words of `ssq_sig` in the table | All segments | Table | Proof | Prover's instructions | Proved in |
|---|---|---|---|---|---|---|
| `small` | 6.8M to 4.5M bits | 18.7M to 16.2M | `2^25` to `2^24` | 194,424 B to 182,880 B | 42.4G to 26.6G | 0.49 s to 0.32 s, 0.73 GB to 0.40 GB |
| `large` | 70.4M to 46.9M | 189.4M to 162.9M | `2^28` | 240,368 B to 238,176 B | 305.8G to 305.1G | 4.05 s to 3.82 s |
| `open` | 70.4M to 46.9M | 198.0M to 171.4M | `2^28` | 293,952 B to 292,328 B | 306.3G to 305.2G | |
| `claims` | 34.1M to 22.7M | 114.9M to 102.0M | `2^27` | 325,656 B to 322,000 B | 60.4G to 59.2G | |
| `huge` | 288.3M to 192.2M | 777.7M to 669.0M | `2^30` | 312,280 B to 310,752 B | 371.7G to 368.3G | |

A room gains when its table passes under a power of two, and `small` did. `large` would have to lose 28.6M bits more, and 92.4M of what it has are
Keccak states: what follows is where they go.

The lane of the leg it signs was 393 words and is 421, 26,944 bits. Three things multiply:

* **Both whole states of a permutation.** A call has eight words in and four out, 768 bits; the table holds 3,200. The other 17 words of the input
  state are constants a verifier evaluates itself, and a GKR whose first claim is on the four digest words needs no more of the output. That takes
  the Keccak segment from 92.2M to 22.1M bits and this room from `2^28` to `2^27` (*estimate*).
* **Three permutations a bit.** The book's sponge takes 64 bytes a call, so folding two digests into a running one is two calls. The block is 136
  bytes: three digests are one permutation, and a key hashed as one long message is 121 permutations for its 512 digests, 377 a signature where it is
  771 (*estimate*).
* **The scheme.** `dsig-agg`'s leanXMSS walks 68 chain steps a layer (`CHAIN_HASHES`), about 92 permutations with its leaf and a path of 16
  (*estimate*, from its constants), against 771. It hashes to 16 bytes where the ledger's digests are 32, so the comparison is of shape, not of level.

The first two leave the lanes as they are: a signature is about 2M bits and this room `2^27`. A signature of chains has a third of the lanes as well, under a
million bits, and the room is `2^26` (*estimate*): the prover's time and memory fall with the table, a room of today's size holds four times the
transactions, and the proof loses two levels of every path and two rounds of every sum-check, about 10 KB. The Keccak run also loses the sum-check
that today shows the 17 constant words are the constants.

**A batch of posted entries has no signatures in it.** Solana checked who sent them. The `queue` room (30 entries, eight of them messages that run: 38 actions) has no lane of `ssq_sig`
or of a leg: 31.9M bits in a table of `2^25`, which is what `small` has for four actions. Steps up the ledger's tree are 11.5M of them and the hashing 16.7M, so there the tree is
what is left to make cheaper. Its proof is 243,840 bytes at rate `2^-4`, and is made in 0.4 to 0.5 s. The verifier's work on L1 hardly moves: 60M units.

### A signature is chains: 32 lanes and 279 permutations

Later again that day. The signature of a leg was one of pairs: a lane and three permutations a bit of the digest. It is now one of hash chains
(`Program`, "One-time signatures"). A one-time key is the digest of the ends of 128 chains, each three steps long. The digest to sign is hashed
with a salt, which the signer looks for until the 128 base-four digits of the result add up to 234. The signature is the salt and one value of each
chain, as many steps from the chain's start as the chain's digit; to check it is to walk each value to its chain's end and to hash the ends
together. A lane of `ssq_sig` does that for four chains, a byte of the message, and the lane of the last byte checks the sum and returns the key.

Both columns here and below are of one tree and one machine: the tree with the pairs is the tree with the chains less that change, so both have
the trap of one word and the pointer link's combined values, which landed the same afternoon (the lane of a bit is 77 words there, and a step up
the tree 72).

| Of one signature, in `large` | Pairs | Chains |
|---|---|---|
| Lanes of `ssq_sig`, words each | 257 of 77 | 32 of 190 |
| Their bits | 1.27M | 0.39M |
| Permutations, and their bits | 771, 2.47M | 279, 0.89M: the salted digest, 150 steps, 128 ends |
| Pointers and companions of those lanes | 0.12M | 0.05M |
| The signature in the arena | 2,052 words, 0.13M | 516 words, 0.03M |
| **Bits of the table** | **3.98M** | **1.37M** |
| Its bytes, with the path of its one-time key | 16,712 | 4,432 |

Two things fixed the shape, and neither is the digit of sixteen values the estimate above had.

* **A room's counts are fixed** (`SemTileCounts::fits`), so every signature has to cost one number of lanes and of permutations. A checksum's
  chains, which are what keeps a classical signature of this kind from being walked on, make the steps follow the message. Digits that add up
  to one number do the same work, and the steps are `3 * 128 - 234 = 150` for every message. The signer pays for it: one salt in about 8,100
  has that sum.
* **The book's hash takes two digests and gives one, a permutation a call.** So a signature of `n` digits of base `w` costs `n` permutations to
  hash its ends and about `n (w - 1) / 2` to walk them, less what the sum can be pushed to: 279 at base four, 435 at base sixteen and 358 at base
  two for the same search of a salt. In lanes the order is the same: four chains of base four are 190 words, one chain of base sixteen is 241,
  so 6,080 words a signature against 15,665 (counted with the region compiler before either was proved).

What a second signature under a one-time key shows is in Lean (`Signature`, `sig_once`): two signatures of different messages under one key
have, on some chain, the second's value before the first's, and its steps reach the first's, so the last of them is an input of the hash,
written down, for a digest the first signature gave. The test `a_key_that_signs_twice_shows_what_it_kept` finds those chains on real
signatures, and `the_program_refuses` has the owner's own values at a salt whose digits do not add up: the book and L1's run both refuse them.

Eight threads, one run of each. The instructions are of the whole test, which makes the keys and signs the batch before it proves and verifies
it; `queue` has no signature in it, and its row is what the making of an account's 1,024 one-time keys alone went down by.

| Room | Actions | All segments | Table | Proof | Instructions | Peak memory |
|---|---|---|---|---|---|---|
| `small` | 4 | 15.1M to 7.4M bits | `2^24` to `2^23` | 150,768 B to 137,472 B | 10.5G to 5.8G | 0.39 GB to 0.20 GB |
| `large` | 28 | 152.8M to 72.1M | `2^28` to `2^27` | 206,224 B to 189,792 B | 56.6G to 29.9G | 3.67 GB to 1.86 GB |
| `open` | 48 | 160.8M to 80.2M | `2^28` to `2^27` | 233,408 B to 216,872 B | 56.2G to 30.5G | 3.67 GB to 1.85 GB |
| `claims` | 50 | 100.9M to 61.9M | `2^27` to `2^26` | 235,008 B to 223,440 B | 33.7G to 18.0G | 1.87 GB to 1.41 GB |
| `huge` | 108 | 627.4M to 297.0M | `2^30` to `2^29` | 275,400 B to 253,792 B | 81.7G to 46.7G | 4.11 GB to 2.36 GB |
| `queue` | 38 | 29.6M | `2^25` | 200,264 B to 199,720 B | 10.3G to 8.0G | 0.23 GB |

Every room with signatures lost a power of two. `large` is 5.0M bits over `2^26`.

**What a table holds.** The test `what_a_table_holds` lays out rooms of one tick, one deposit, one exit and `t` transactions with three signed
legs to two of them, the proportions of `small`, and finds the largest whose table is no more than each power of two. No proof is made.

| Table | Pairs: transactions, signed legs, actions | Chains |
|---|---|---|
| `2^24` | 2, 3, 4 | 5, 7, 7 |
| `2^25` | 4, 6, 6 | 9, 13, 11 |
| `2^26` | 9, 13, 11 | 19, 28, 21 |
| `2^27` | 18, 27, 20 | 39, 58, 41 |
| `2^28` | 37, 55, 39 | 79, 118, 81 |

A table holds what one of twice its size held. A signed leg with its share of a transaction is 2.25M bits now, of which the signature is 1.37M;
the `queue` room's 38 actions without a signature are still in the `2^25` that holds 11 with them.

The signatures are 59% of `large`'s segments where they were 81%, and what is far from its floor has moved with them:

* **Whole states of a permutation** are 61% of `large`'s segments, 43.9M bits. A call's eight words in and four out are 768 bits of the 3,200
  committed: with those alone a signature's hashing is 0.21M bits where it is 0.89M, and `large` is under `2^26` (*estimate*).
* **A permutation an end.** 128 of a signature's 279 permutations fold the ends of its chains into the key, one end a call. A call that
  absorbed four digests, which a block of 136 bytes has room for, would make them 43 (*estimate*).
* **The ledger's tree.** In `large` the climbs are 2,156 lanes of `ssq_climb`, and 5,067 permutations are not a signature's: for each leg 70
  lanes and 163 permutations, 0.84M bits. The climb from a one-time key to the account's key hashes one value twice a level (`climbM` of the key
  and the key), because the region that climbs writes a new root beside the old one; a climb that only reads would save ten permutations a leg.

## The last proof

The thin thread at 32,768 products (`dsig-lastproof`, plan `k = 15`): **143,304 bytes**, every one of them placed by the plan.

| What | Bytes | Share |
|---|---|---|
| Opened rows of five trees, at 55, 37, 28, 20 and 20 queries | 46,720 | 32.6% |
| Their paths, to caps of 64 and 32 digests | 82,528 | 57.6% |
| The caps | 6,144 | 4.3% |
| The cells' check: 26 rounds of degree six, one value | 3,768 | 2.6% |
| The rows' check: 15 rounds of degree three, five values | 1,200 | 0.8% |
| The opening's rounds, the final polynomial, answers out of domain, nonces | 2,944 | 2.1% |

Nine tenths are rows and paths, and they are what a WHIR schedule costs at the proved bound: a rate and a count of queries a round, paths that
stop where they would start to share. The first round is 45,760 bytes, 55 queries at rate `2^-4` into a table of `2^26` cells; at `2^-6` it would be
37 queries and about 33 KB (*estimate*) for a first code four times as long, which is where the prover's time is. Nothing else in these bytes moves
by more than a few kilobytes: such a proof is 55 KB for 64 products and 143 KB for 32,768. A figure of 55,815 bytes at 100 bits is published for
another proof of this kind on Solana (`last-proof.md`); its trace and its bound were not read for this note, and no survey of other systems' sizes
was made.

Its cells are where it is far from a floor. A row is 2,048 cells, each a digit below five in a field element of 31 bits: 192 digits of the value, 192
of the quotient, 1,152 for 384 carries, 512 unused. The row says one product, which the value and the quotient determine: 384 bits, in 63,488 bits
of field elements. `last-proof.md` has the levers. And what the table is of is the binary check's products: items 1 and 2 above take rounds and
absorbed words out of that check, which the last proof would otherwise prove one by one (12,778 absorbed words to 9,193 in `large`, 984 draws
to 682); item 3 takes words out of a proof and none out of the transcript.

## What a settlement costs, and what batching buys

Read from mainnet on 2026-12-23 (slot 484,883,481 and two near it): 5,000 lamports a signature; a third of the transactions that were not
votes paid no priority fee, and the ones that did paid a median of 8,000 to 100,000 micro-lamports a unit; blocks held 8 to 14M units of such
transactions; rent 2,575 lamports a byte; SOL at $58.22. "With priority" below is 10,000 micro-lamports a unit. A core-hour is taken at $0.04.
Units of a settlement are other runs' figures for the binary check (55 to 77M). The last proof's are of the one real batch that was settled by one, in
`large` (`last-proof.md`): 66 transactions, 2,609,103 units, 210,209 bytes of proof, 132 core-seconds added to the batch's. That was one run by hand in LiteSVM,
from files that the tree does not hold. No vault on a network has settled by a last proof, and the last proof's rows of the other three rooms are
*estimates*: that run's figures, over their count of actions.

| Room | Actions | Check on L1 | Transactions | Units | Fee | Fee with priority | An action | Prover, core-seconds |
|---|---|---|---|---|---|---|---|---|
| `small` | 4 | binary proof | 43 | 37.3M | $0.013 | $0.034 | $0.0031 to $0.0086 | 9 |
| | | last proof | 66 | 2.6M | $0.019 | $0.021 | $0.0048 to $0.0052 | 141 |
| `large` | 28 | binary proof | 51 | 43.1M | $0.015 | $0.040 | $0.0005 to $0.0014 | 62 |
| | | last proof | 66 | 2.6M | $0.019 | $0.021 | $0.0007 | 194 |
| `huge` | 108 | binary proof | 93 | 65.8M | $0.027 | $0.065 | $0.0003 to $0.0006 | 76 |
| | | last proof | 66 | 2.6M | $0.019 | $0.021 | $0.00018 to $0.00019 | 208 |
| `span` | 1,032 | binary proof | 113 | 75.3M | $0.033 | $0.077 | $0.00003 to $0.00007 | 635 |
| | | last proof | 66 | 2.6M | $0.019 | $0.021 | $0.00002 | 767 |

**A node takes about twice these transactions for a binary proof.** The test behind the table puts a piece of the proof and a call of the check into one
transaction. A node sends every piece and every call by itself, all in one burst, so that a batch settles in seconds. `large` settled by the node's own
code in LiteSVM took 95 transactions and 42,986,369 units (`last-proof.md`), where the table has 51. A batch in `open` on Devnet takes 134 and 59.1M units, and
costs 691,600 lamports: $0.040 where `open` below would be $0.017. So the fee without priority is about twice what the binary rows say, and the
last proof, whose 66 transactions are a node's, is the cheaper check of `large`.

The binary rows of `small` and `large` are of the proofs as they are after the cuts above, settled in LiteSVM by the vault's program
(`l1_checks_the_proof_at_each_rate`: 3 and 21 actions, rate `2^-6`; `open` with 21 actions is 59 transactions and 53.7M units); those of `huge`
and `span` are the morning's. So are the batch prover's seconds throughout.

A settlement costs between one and eight cents whichever room it is and whichever check; the prover's machine is a tenth of a cent, two tenths with the
last proof, or eight tenths for a thousand transactions. The cost of an action is that over the size of the batch, so the count of actions settled together moves it by a
factor of 150, and the choice of check, with priority, by one and a half to four. Without it the last proof is the dearer check in `small` and `large`, by its
transactions. What the proof's size does set, with a last proof taken at the 35 s that three isolated cores needed for a circuit of its size:

| A vault settling every | With | Actions a second | Of Solana's units, binary check | With the last proof | Settled on L1 after, on average |
|---|---|---|---|---|---|
| 2 s | `small` | 2 | 7.5% | 0.5% | 4 s; 39 s with the last proof, which does not keep up |
| 10 s | `large` | 2.8 | 1.7% | 0.10% | 15 s; 50 s, on four such machines |
| 10 s | `huge` | 10.8 | 2.6% | 0.10% | 17 s; 52 s, on four such machines |
| 60 s | `huge` | 1.8 | 0.44% | 0.02% | 42 s; 77 s |
| 600 s | `span` | 1.7 | 0.05% | 0.002% | 382 s; 417 s |

* **How often.** A binary check is 37 to 54M units for the rooms settled again, and was 55 to 77M. A block has 50M and one account 20M of it, every 200 ms (100M and 40M while blocks took 400 ms): two to four
  blocks of one account's room, in 43 to 113 transactions. Settling every few seconds takes a tenth of the chain. The last proof's check is
  three transactions of under 900,000 units each.
* **How soon.** Half the interval, the proving, and the landing. At 35 s the last proof is most of the delay of a vault that settles every ten
  seconds, and a tenth of it for one that settles every ten minutes.
* **Capital.** The proof's account holds its rent while it is checked: 242 KB is 0.62 SOL, $36, returned.
* **Small batches.** A settlement of two transactions costs as much as one of a hundred. An action costs a cent in `small` and a hundredth of a
  cent in `span`; a vault with little traffic pays the floor of the check for each of its batches, and there the last proof's 66 transactions
  are more than the 43 the binary check now takes.
