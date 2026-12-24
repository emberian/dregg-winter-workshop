# Finality for Samasika by a certificate of the stake

*23 December 2026. Sizes and times are quoted from the measurements named beside them; what is marked estimate was not run.*

The slot lottery alone settles a block in hours ([Parameters](../../panzk/lean/PanZk/Zkvm/Samasika/Parameters.lean): 32,652 slots to 2^-40 with two
thirds of the stake honest). With more than two thirds of the stake awake and on the rules, the stakers can sign instead, and a block is final when more
than two thirds of the epoch's stake has signed it. This note says what they sign, when, what it costs in each of the forms the workshop has, and
which form is taken.

## The rule

[Finality.lean](../../panzk/lean/PanZk/Zkvm/Samasika/Finality.lean) and, for what happens between two certificates,
[CertifiedGrowth.lean](../../panzk/lean/PanZk/Zkvm/Samasika/CertifiedGrowth.lean); wire format [finality.rs](../../dsig-v2/crates/dsig-solana-wire/src/finality.rs).

* **A statement** says that a block is the `number`-th certified, after the statement it names. It is 120 bytes and names its whole history.
* **Its signers** are the stakers of the table that the lottery uses at the block certified before it. It is certified when
  `2 * total < 3 * signed`, in stake.
* **A staker signs one statement a number**, for a block that has the last certified one, and only once it holds the lock of that block: the two
  votes with a lock that the committee has today, weighted by stake (`one_lock`). Signing what one merely voted for convicts a staker that
  followed every rule of the votes (`tooth_signing_a_vote_convicts`): the lock may go to another block in a later round. This is the decision
  rule of *When May a Committee Sign?*. The statement's history is the blocks locked before, and not what the staker has seen
  certified, so stakers on the rules sign the same statement (`stakers_sign_one_statement`). A block that is locked is kept as a certified one is:
  no other block can take its number (`locked_takes_the_number`).
* **The votes are for a block at any height above the last lock**, and a lock there locks every block up to it. Statements stay one a block, in
  order: statement `k` is of a chain of `k` blocks (`lockedAhead_height`), so L1 takes them as before, one after another. The votes follow a
  lock and never a certificate alone: a statement inside a locked span is certified before the span's last, and votes after it could lock
  another block with nobody off the rules (`tooth_votes_follow_a_lock_not_a_certificate`).
* **Two chains of certificates that part** have two statements after one statement, so one table certified both, and stakers with more than a
  third of its total signed two statements of one number (`conflict_convicts`). Nothing is assumed about how many are on the rules, and a staker on
  the rules is never among them. L1 takes their bonds as it does for two blocks in one slot.
* **A reader** keeps the longest chain of certificates it has checked, never a shorter one, and takes its chain among those that have the last
  block of it. A block certified once is then on every chain it takes (`certified_stays`), while at most a third of each table is off the rules.
* **Without a quorum** no statement is certified and the chain goes on. A producer builds in every slot it wins, on what the lottery's rule
  prefers among the chains that have the last block it knows certified or locked (`tipHaving`); it never leaves that block (`CertifiedRun.has`).
  The blocks above it are then a run of the lottery as from the genesis block, under the same rule, and common prefix, growth and quality hold
  in it for every rule that Theorem 2's conditions hold of (`CertifiedRun.after`, `CertifiedRun.sound`). The producers who were on another fork
  when the certificate came are counted as if their slots had been won off the rules.
* **When the quorum is back** a staker prevotes only a block of the chain it holds. So what locks is on a chain that a staker on the rules held,
  and it has, or is within, every block that the lottery had settled by then (`lock_keeps_what_settled`); such a block is on every staker's
  chain, so stakers with more than two thirds of the stake lock it in one round (`a_returning_quorum_locks`). They then sign the statements of
  the blocks in between, in order.
* **A staker that was away has the chain of these days before it votes.** Some of those that stayed may have prevoted the last block it knew
  and then gone on, also on another chain. With its vote those old prevotes would be a quorum's, and since somebody may then be locked on that
  block everybody goes back to it. When those that are back vote only for what they hold by then, a lock keeps what grew while they were away
  (`lock_keeps_what_grew`). In the node a member asked for a vote in a round of more than 32 slots ago first asks the others for their chain,
  waits for a round's time in which its own did not change, and votes for the last block of it alone. Only the prevotes of a quorum from
  before the outage still bring back the block they are for.
* **A block whose parent is not locked carries no orders and no actions.** The lock is what opens a batch's orders, so the state after an
  unlocked batch is not known to whoever builds on it. Blocks made ahead of a lock keep the chain's length and density and promise nothing.

The node does this (`solana-squared-node`, `core/{producers,committee,sequencer}.rs`; a round of votes is the slot of the block voted on, so
rounds do not run out). Run with the vault's program in LiteSVM, five stakers of 400, 250, 200, 100 and 50
(`samasika_consensus::the_chain_grows_for_an_epoch_without_a_quorum`): the staker of 400 was away for two epochs, 2,064,871 slots of which the
test ran about 2,100 and jumped over the rest. 39 blocks grew, nothing was certified or settled, nobody lost anything, and a block with
orders put on the tip was taken by no node. After the return one lock covered all 39 blocks at 0.7 s, the statements of all were certified at
0.75 s, and all were on L1 at 11.6 s, each by a certificate and a settlement of its own; over four runs the lock came after 0.7 to 4.7 s and
the last block was on L1 after 11.6 to 16.6 s. Two halves of the network that grew apart while the quorum was away end on the chain that the
lock takes (`a_fork_without_a_quorum_ends_with_the_lock`).

Not run: an outage at the real rate, where an epoch is some 15,000 blocks and L1 takes each with two transactions. Not built: a way on for
the votes when a third of the table's stake never returns. L1 then measures the next statement by a later table (above); the votes are still
measured by the table of the last lock, and nothing locks again.

Safety rests on the one signature a number, not on the votes. The votes are what lets honest stakers put that one signature on the same block.
They cannot be traded for a signature a round: a staker that signs block X of a number in one round and block Y of it in the next, as a rule
without locks would let it, helps both to a quorum and is convicted of nothing.

## How long a table certifies

The statement after a block is signed with the table of the block's epoch, whenever the signatures are made. A stake that left that table is paid
back some time later, and from then on its signature costs nothing. So L1 takes a certificate by a table only until the second epoch after the
block's begins, and keeps every stake of that table at risk for the vault's whole window after that, which is the time evidence of two
statements has to land (`Certify.slashable_while_certifying`, `evidence_takes_it`). Past that no signature moves L1's chain of statements: anybody
has the same next statement measured by the table of the epoch before the present one. A reader that was away for longer starts from L1's last
statement, as it starts from L1's checkpoint for the lottery's chain.

**After a conviction** the convicted stake signs nothing more, and it leaves the total that a quorum is two thirds of. Two quorums of what was
left of one table at two times still show that the stake convicted by then and the stake that signed both are more than a third of the whole
table (`Table.quorums_share_without`), so a table that lost a third to convictions certifies again by the rest, and conflicting statements cost
what they did.

## Stake and signers

A certificate that names every signer is as long as its signers are many. So the table lists seat holders, and every other staker stands behind
one of them. `quorum_of_seats_is_of_stakers`: a quorum of the holders' table is more than two thirds of *all* stake, by the stakers behind those who
signed. Stake behind nobody on the table is in the total and signs nothing, so it can only keep a certificate from forming. No stake is rounded.

Where signers must have equal weight (the shares of a threshold key, a round's ticket keys), a stake `w` gets `w * S / total` of `S` seats, rounded
down. More than two thirds of the seats is then more than two thirds of the stake, exactly (`seat_quorum_is_stake_quorum`). The rounding costs
liveness only: stake surely holds `T` seats when its share of the seats is `T` and one more for each of its holders (`stake_reaches_seats`). With
`S = 1,000` and 32 holders, 667 seats are a quorum and 69.9% of the stake surely holds them. A third of the stake holds at most a third of the
seats.

**Stake behind a holder shares its conviction.** The stakers whom `conflict_convicts` names are holders, and most of their weight is other
stakers'. If only a holder's own bond were taken, signing twice would cost little. So what stood behind a holder in the table it signed with is
taken with it. This is the first rule here by which one staker's signature costs another, and whoever stands behind a holder chooses that.

## The forms a certificate can have

"Signers" is the number that sign: two thirds of the stakers, or of the seat holders. Bytes are of the signatures or the proof alone; the statement
adds 120 and the list of signers a bit each.

| Form | Each epoch | 67 of 100 | 1,334 of 2,000 | 66,667 of 100,000 | Made in | Convicts | Assumes |
|---|---|---|---|---|---|---|---|
| Threshold signature (pqtr Regime A) | A key ceremony, and a dealt pool for every certificate | 9,256 B | 9,256 B | 9,256 B | 4.7 ms; 2.2 ms for 667 shares | nobody | Module-LWE, Module-SIS, Hint-MLWE; seats |
| One-time hash signatures, WOTS+C `w = 256` (Regime B) | One 56-byte root a staker | 57,582 B | 1.15 MB | 57 MB | nothing to make | by name | SHAKE256 |
| The same, `w = 16` | the same | 96,174 B | 1.91 MB | 96 MB | nothing | by name | SHAKE256 |
| ML-DSA-44 signatures | A key a staker | 162 KB | 3.2 MB | 161 MB | nothing | by name | Module-LWE, Module-SIS |
| ML-DSA-65, as the committee votes today | the same | 222 KB | 4.4 MB | 221 MB | nothing | by name | the same |
| QUASI shares of one-time keys | A one-time key a statement | 31 KB (85 of 127, `d = 5`) | 244 KB (2,545 of 3,817, `d = 1`, semi-adaptive) | not in the paper's table | nothing | only those whose symbols differ | Keccak-256; equal seats; the assignment covers |
| A seal of each signer's forward-secure key, as a block has one now | The key a staker has | 388 KB | 7.7 MB | 386 MB | nothing | by name | the ledger's hash |
| Those seals in one proof, as a span of blocks is proved | the same | 535 kB for 16 signers, more for 67 | not measured | not measured | 1.2 s for 16 | by name, with the list | the same, the proof's random oracle |
| leanXMSS signatures in one proof | A key a staker | under 706 KB | about 0.75 MB (estimate) | about 1 MB (estimate) | 3.0 s for 700 on 8 threads, 17 s on one | by name, with the list | Keccak, the proof's random oracle |
| ML-DSA signatures in one proof (Dovetail) | A key a staker | not measured here | not measured | the paper: 114 KB for 32,768 of ML-DSA-44 | not measured | by name, with 48 bytes a signer | the lattice opening's |

Where the numbers are from:

* Threshold and WOTS+C: `pqtr/crates/pqtr-sign/research/bench.out`, one Zen 5 core. The threshold signature is 9,256 bytes at every size and checks in
  0.27 ms. A partial signature is 17,706 bytes with the commitment that hides the share, so a combiner takes in 1.2 MB at 100 seats and 23.6 MB at 2,000.
* A pool is used for one signature. Dealt by `2f + 1` dealers it costs each seat holder 23.97 MiB at 2,000 seats (the paper) and about 1.2 MiB at 100 (scaled).
  A cohort of about 390 dealers drawn in secret brings that to 4.7 MiB at any size, and needs a verifiable shuffle that is not built. In
  `pqtr-sign` the key and the pools are dealt from one seed in one process; there is no ceremony over a network, and a dealer that deals badly is
  not found. The commitment's binding is 116 bits at 100 seats and 91 at 2,000 by today's estimate (`docs/threshold-signing-checks` in pqtr).
* The 100,000 column for signatures is the 2,000 column times fifty.
* QUASI: `dsig-agg::quasi`, the chains of a share at 16 bytes each, for the rows of the paper's table nearest each size. Its key is used once.
* Forward-secure seals: the span lane's first timings on a loaded Mac, test profile, 2026-12-23. A block's seal is 5,784 bytes and checks in
  0.19 ms; one proof of a span is 219 kB and 0.26 s for one block, 314 kB and 0.8 s for four, 535 kB and 1.2 s for sixteen, at about 400 hashes a
  block. A signer's seal in a certificate is the same work as a block's in a span.
* leanXMSS: `dsig-v2/notes/keccak-gkr.md`, 700 signatures, 130,200 permutations: 705,680 bytes at `Classical128`, 912,740 at `Qrom128`. A signature is
  2,404 bytes, so the proof is shorter than the signatures from about 300 signers on. The two larger sizes are that row grown by its 36 KiB a
  doubling, and the lattice wrap (`dsig-v2/notes/compress.md`) is measured only up to `2^10` permutations.

## What Solana pays to check one

A packet carries about 3,600 bytes of proof (4,096-byte transactions); a transaction has 1.4M units.

| Form | Units | Transactions | From |
|---|---|---|---|
| Threshold signature, as `pqtr-sign` checks it | about 2M | 3 to carry it, 2 to compute | estimate: ML-DSA-44's 351,244 scaled to a 6 by 6 module; 41 SHAKE256 blocks in software at 13,200; the challenge's norm cap, three products of 256 by 256 |
| The same with its hash by the Keccak call and the cap left to signers | about 0.4M | 3 | estimate; whether a verifier may leave the cap out is not established |
| ML-DSA-44, a prepared key | 351,244 a signature: 23.5M for 67, 469M for 1,334 | one a signature; two more a key, once | measured, `solana-mldsa.md` |
| WOTS+C `w = 16`, hashed by the Keccak call | about 85,000 a signature: 5.7M for 67, 113M for 1,334 | 27 for 67; 532 for 1,334 | estimate: 365 calls at 124 units and their loop |
| QUASI, 85 shares | about 0.7M | 9 | estimate: 3,272 calls; its hash is Keccak-256 already |
| Any proof of signatures | 55 to 77M today; 3 to 5M with the last proof | 61 to 84; 55 and more | `last-proof.md`, its rows for a batch's proof: the bytes set the count |
| Any form, checked inside the proof that settles the batch | nothing more on L1 | none | the span's book checks it |
| The staker's key of today (Ed25519), as built: `CERTIFY` | 9,127 for 3 signers; 84,610 for 24, the most one transaction holds | one, of 957 and 3,960 bytes; then `SETTLE` of the certified batch, 2,219 units | measured on LiteSVM, the program of `f9fbda7e0` |

## The choice

**The certificate names its signers.** A threshold signature is the only form that is short at every size, and it is the one form that cannot
convict. With a threshold above two thirds of the seats, two of them for conflicting blocks show that more than a third of the seats signed
twice, and not which. At the paper's threshold of `f + 1` seats they show nothing: two disjoint sets of seats can each sign, and the seats off
the rules can sign anything alone once they are more than a third. It also has costs the others
lack: a dealt pool for every certificate, megabytes to each seat holder, and a key ceremony that does not exist over a network. So it is not what
finality rests on.

**Short by few signers.** With stake behind seat holders the signers are as few as the table is short. At 16 holders a quorum of WOTS+C
signatures is 9,478 bytes, where it crosses the threshold signature's 9,256; at 32 it is 19 kB, at 100 it is 58 kB. Who holds a seat is decided by
the stake behind it each epoch, with no ceremony and one 56-byte root a holder. Signed with the seals that blocks have, which are made to be cheap
inside a proof and not to be short, the same quorums are 64 kB, 127 kB and 388 kB: a key for statements alone is worth its 56 bytes.

**A proof of signatures pays from hundreds of signers.** Below that the signatures themselves are shorter than any proof here: sixteen seals are
93 kB and their proof 535 kB; 700 leanXMSS signatures are 1.7 MB and their proof 0.7 MB. With 100,000 stakers signing for themselves the proof
would be about a megabyte and minutes to make: seats are the better answer to that size too.

**On Solana**, a vault that settles by a proof has the certificate checked in that proof and pays nothing more. A vault that settles on a quorum
takes the stakers' signatures in place of the committee's: one transaction of 84,610 units for 24 signers of the staker keys of today, and more
signers need the certificate in parts, which is not built. The threshold
signature would be the cheapest check there for a table of hundreds, at about 2M units as it stands. It can be added beside the certificate once a
ceremony exists, for a vault that accepts that it convicts nobody.

Which signature the stakers use follows their key. Today L1 knows a staker by an Ed25519 key, which signs its promises and convicts it of two
blocks in a slot, and the statement is signed with the same key. The key that wins slots is becoming a tree of one-time keys with a leaf a slot.
A statement cannot use a slot's leaf, which signs the slot's block and nothing else: it needs a leaf of its own by its number, or the
statements' own key of the paragraph above.

## Orders that a batch leaves out

One key opens every order of a round, so a producer can leave an order out of its batch and read it once the batch locks. Should a certifier
refuse a batch that omits an order it has seen? Not by what it alone has seen: an order sent to some members and not to others would then split
the honest votes and fail the round, at the sender's will. A rule of this kind has to be on a public list that comes with the orders
themselves, or members that list what they do not serve stall every round. The ledger has such a list: the vault's queue on Solana
(`sealed_queue.rs`, Lean `SolanaSquaredBook/Mempool`). In a vault that takes its entries from it, Solana's order is the order, a sealed entry is
opened once its place is final, and one that never landed stays shut. An order that must not be skipped goes there. An order sent to a producer directly has no such promise, and for it a ticket's own key, which
reserved orders have, keeps a skipped order shut. So the certifiers' rule needs no new clause; what is missing is a ticket key for orders that
are sent without a reservation.
