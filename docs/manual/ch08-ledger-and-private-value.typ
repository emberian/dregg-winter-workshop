#import "_style.typ": *

= The Solana² ledger and private value <ch-dreggfi>

Mara has 40 SOL in a ledger that settles on Solana. She pays Jo 3 of them and closes her laptop. That night the operator's machines burn down, with the committee's. In the morning Mara wants her 37 SOL and Jo wants 3. Neither has heard of the other's keys, and nobody is left to sign anything.

Follow the value through that day. First a batch has to be shown to Solana. Then somebody has to be able to finish alone. After that we come to value whose owner nobody can see, and to trades between people who do not show their offers.

== One batch, two roots

The ledger's state is a tree of accounts. A batch takes the tree from one root to the next. It is a run of one program, `solanaSquaredStepBook`, that Lean emits as a book of the SemVM (#link(<ch-semvm>)[Chapter 6]). The proof's public words are few:

#manual-table(
  (112pt, 1fr),
  [*Words*], [*What they say*],
  [`pre_root`, `settled_root`], [The state before and after, four words each.],
  [`args[0..4]`], [The name of this ledger, made of its vault and the digest of its program. A proof for another ledger does not fit.],
  [`outs[0]`], [How many actions were run.],
  [`outs[1..5]`], [The digest of the claims: statements that the program leaves to be checked beside it. Zero with none.],
  [`outs[5..9]`, `outs[9..13]`], [The deposits taken in and the exits to be paid, each a chain of hashes.],
)

An accepted run of the book is a run of the ledger's rules between the two roots (`SolanaSquaredBook/Sound.settles`). Below that sentence are the usual premises. The proof system is sound in the random-oracle model. Two different blocks that the run hashed do not have one digest, and if they do, the theorem hands you the two.

A claim is something the program does not read itself. An account may belong to an Ed25519 key, to a circuit, or to a quorum of devices. The run says "this account moved, and here is the digest of what must be true of that". Whoever checks the batch has to see a proof of each claim. None can be left out, since the digests would differ.

#example-box("What a proof does not say")[
  A committee member gets a batch with a good proof and one claim: that a treasury's new circuit is admitted for its floor. The certificate beside it is genuine, for a floor one lamport higher. The batch's proof is valid. The claim is of another statement, so the member does not sign. In `self-upgrade`, the demonstration that ships with the engine, each of six refused batches has a proof that verifies.
]

=== What Solana takes a batch on

The vault is an account of a program on Solana. Whoever opened it chose what it asks for, and it cannot be told otherwise later.

#manual-table(
  (112pt, 1fr, 1fr),
  [], [*A quorum's word*], [*A proof*],
  [Solana checks], [Signatures of the committee or of the stakers, the order of batches, and that no more leaves than came in.], [The same, and a proof of the whole batch, piece by piece in some 134 transactions.],
  [A dishonest quorum], [Can settle a false state.], [Can stop, or hold back data. It cannot settle a false state.],
  [Units a batch], [4,936 to 15,482], [59.1 million on Devnet, for one payment or for twenty],
  [Accounts], [Any key, notes, programs of Solana.], [One-time hash keys, whose signatures the proof checks.],
)

The proof is dear on Solana for one reason. It is over a binary field, and a product there takes 1,241 units, because the machine has no instruction for it. The *last proof* says over a prime field that the first proof was checked. A product then takes 138 units in the program that Lean writes. A real batch of 28 actions was checked with 2.53 million units in three calls. One batch has been settled by one, on a Solana on a test machine; no vault of a network takes them yet. Making it takes over a minute and about 23 GB of memory (`docs/notes/last-proof.md`).

== Leaving without the operator

Mara's morning needs two guarantees and one copy. None of the three may rest on anybody who burned down.

*Entries.* Anybody can put an entry in the vault's queue on Solana: a deposit, a message, an account. No batch settles that leaves behind an entry older than the vault's window. So an entry counted from slot $t$ is taken in, or can be had back, from slot
$ t + "window" + "lease" + "wind" $
on (`Boundary.taken_or_returned`). A crowd of entries does not stop the batches, since each is counted from a gap after the one before (`many_entries_stop_nobody`).

*The end.* When no batch has settled for the lease and the wind time after it, anybody may freeze the vault, for good. From then on nothing is taken in. The vault holds at least the deposits that no batch took, the settled exits that nobody claimed, and what every account of the last settled ledger still has, all together (`WindOut.windout_solvent`). The root alone is not enough. To show the path from it to her account Mara needs the ledger under it, which was published with every batch. The vault does not keep it. Here it burned with the operator and the committee, so she has it from whoever followed the network elsewhere: a light client of a friend, or her own, or the batches that a stranger saved. That somebody has it is no theorem of ours. `windout_solvent` begins with the settled ledger in hand. With the path she signs where the lamports go. Jo does the same. If the batch with the payment never settled, Mara leaves with 40 and Jo with nothing, because that is what the last settled state says.

#counterexample-box(
  "A frozen vault that paid twice",
  [A ledger can be an account of another: its state is a root in the parent's account, and its lamports are held there. A program's account can live two ledgers down. After a freeze the parent's account could be paid out by its key, and the accounts inside by their own paths. Each way kept a count of its own of what it had paid. So the same lamports left twice. It was found when the vault's model would not refine: the program had a move that the model had no name for. Now what comes out of a child ledger is charged to the child's account in the parent, by whatever way it leaves (`Moves.home`).],
  src: "commit 750ea41d2 · PanZk/Zkvm/SolanaSquaredBook/WindOut.lean",
)

Some things stay behind. A public pool's lamports have no holder that the vault knows. An account under ML-DSA device keys has none that it can check. Do not put into a vault that may have to end what cannot leave it.

=== A vault proved from its bytes

A theorem about a model of a program leaves the program. `SolanaLift/Vault` goes the other way. Twenty-four instructions are written in a small language of words and pointers in Lean, and a Lean assembler writes them as an sBPF file. The proofs start at that file:

+ When the file's run ends with success, the first byte of the data names a handler, and that handler went through (`vault_ran`).
+ A handler that went through is a move of the model, for whatever accounts and data it was given, and leaves every record of its vault true. Twenty handlers, twenty proofs (`every_handler`). The twenty-first with a vault opens one (`open_port`).
+ What a run did to each account that it was given leaves the records of every other vault true (`did_spares`).
+ So from the day the program is deployed, after any runs by anybody, each vault is one that the model reaches and all its records say so, or two inputs hashed in that time have one digest (`the_closed_world`).

A handler is run on symbols to its end, through its loops and for every way in which the accounts it was given can coincide. That last clause has teeth: whoever sends an instruction may name one account twice.

*The deployed vault is the Rust one.* The two agree on every transaction of `tests/lean_vault`, which is a test. The Lean file lacks the piecewise check of a proof, the stakers' certificates, reads and calls by other programs, and tokens. What Solana's runtime does with the file follows from a specification of that runtime: a transaction that the specification runs with success is a step of the life that the proofs are about (`SolanaLift.Ran.life_of_history`), where the program's account holds the file and nobody signs for a vault's address. The proofs have all accounts in one copied buffer, and since `virtual_address_space_adjustments` Solana gives each a region of its own. A transaction whose instructions succeed in that layout has the same run in the older one (`SolanaLift.Layout.instructions_today_are_the_older_ones`), but for a list of programs and calls that the theorem names.

== Value whose owner nobody sees

An account can hold notes. Its balance is public and moves as any account's does. Whose the notes are is in the notes. A `DRGPOOL5` note commits to an asset, an amount, an owner, a tag and a salt. A spend shows a *nullifier*, a value made of the owner's key and the note, and proves the rest without showing it. #link(<ch-pool5>)[Chapter 23] has the bytes.

Along any run the account's balance covers its unspent notes (`NoteLedger.live_covered`). When the vault freezes, the notes, the roots they may be spent under and the nullifiers stay as they were, and an owner leaves by one more spend. All exits together are never more than the notes were worth (`ShieldedFrozenExit.exits_pay_no_more_than_the_notes`), and no earlier leaver can use up what the next one is owed (`the_port_refuses_no_exit`).

=== A history of nullifiers that a phone can check <sec-routed>

A receiver refuses a nullifier it has seen. After ten years it has seen a great many. Must every receiver keep them all, and every wallet follow them all?

Give a note a different nullifier for each block of time, on a ladder. A block of level $ell$ covers $2^ell$ epochs. A spend in epoch $e$ shows the note's value in the block that $e$ falls in, at every level. When a block's last epoch ends, its values are sorted into a tree and only the root is kept.

To show that a note was not spent between its birth and a horizon, cover that stretch by blocks and open one gap in each: two neighbours in the sorted tree with the note's value between them.

#example-box("Fourteen epochs in five openings")[
  A note is born in epoch 13 and is spent at horizon 27. The cover climbs to the largest blocks that fit and comes down again:
  $ [13,14) quad [14,16) quad [16,24) quad [24,26) quad [26,27) $
  at levels 0, 1, 3, 1, 0. Five openings show fourteen epochs. A note younger than $2^m$ epochs never needs more than $2m$ (`cover_length_le`), as long as the ladder has $m$ levels. With twenty levels a note a million epochs old needs at most forty. The ledger's shielded account has eight levels, and past 256 epochs each further 256 cost one opening more (`cover_length_any`).
]

The receiver holds the values of the two latest epochs in full and one root for each closed block. Every epoch of the stretch is in exactly one block (`meeting_block_unique`), so no spend can hide between two. A spend that names a *later* birth than its note's would skip the block that convicts it. The receiver therefore binds the birth to the note, and `late_born_double_spend` is the run that is accepted when it does not.

=== One secret, many addresses

If Mara gives everybody one address, two people who paid her can find that out. If she gives each a new key, she has to scan with every key she ever made. `LatticeDiversifiedKey` has one Module-LWE secret $hat(s)$ and an address for each 16-byte index $d$:
$ hat(t)_d = hat(A)_d compose hat(s) + hat(e)_d, $
where the matrix $hat(A)_d$ is expanded from the owner root of the notes paid to that address, and the error is fresh. An address has 1,584 bytes. She decrypts with $hat(s)$ alone, finds the index in the ciphertext, rebuilds that one address and encrypts again to compare. An accepted ciphertext is an honest payment to an address that she issued (`decaps_sound`). Anything else is refused (`decaps_rejects_foreign`).

That two of her addresses cannot be told to be hers is Module-LWE and an argument on paper. No theorem here says it.

== Trades without a virtual machine

A swap against a pool looks like a job for a program. Its effect is a few numbers. A venue can state the effect as an account's rule and prove a whole batch of orders at once.

`ProofFission.Venue` is such a rule. An accepted proof of a batch says that the pool under the root after is the one that these orders leave, one after another, and that each owner was paid what the pool pays (`cpmmFissionBook_sound`, `batch_fills`). The ledger then sees one leg. It would have come to the same state with a transaction an order (`orders_settle_as_transactions`). Three venues have this proof: a constant-product pool, a pool with concentrated liquidity, and a book of limit orders in which a better price goes first and, at one price, the earlier quote (`orderbook_price_time_priority`).

The liquidity of the concentrated pool is made of _ranges_, each of which has an owner. An order's fee is divided among the ranges that were in force where the order went. A receiver has the pool and the orders, so it walks them itself, and the pool's proof says where that walk ends. What was earned above each tick is in the account's commitment beside the pool, and nobody can show another (`shown_is`, `leg_is_trades`). Every amount is rounded for the pool. So after any run of orders, ranges made and ranges taken out, the account covers all ranges at once, and each owner can leave with its liquidity at the price, its fees and what it was owed, by two acts that need nobody else (`every_range_leaves`).

=== Shielded offers and a public pool

Ada offers 5 SOL for dollars and Ben offers dollars for 3 SOL, neither to be seen. Each proves with its own key that a note of theirs becomes an *intent* note, for a price limit and up to a last slot. Whoever clears pairs what can be paired and sends the remaining 2 SOL to the public pool, as one order in the same transaction.

#manual-table(
  (96pt, 1fr, 1fr),
  [*Who*], [*Learns*], [*Cannot*],
  [Everybody], [The net 2 SOL, the rate, nullifiers and new commitments, that two offers were filled, and how many wait.], [Tell whose they are, or how much each gave.],
  [Who clears], [The offers.], [Pay an owner less than the rate gives, or name a rate of their own (`every_owner_is_paid`, `Shown.priced`).],
  [Ada, if passed over], [That the rate did not reach her limit, to within the statement's bound (`whoever_is_passed_over`).], [Lose the note: nothing of an unfilled intent is spent.],
)

With one offer in the batch the net order *is* the offer. Hiding needs company.

=== Baskets, at one price a good <sec-baskets>

An order can be for a bundle: one good, a run of consecutive goods, or one of each. Does a price for each good exist at which everybody gets the bundle they would choose? For arbitrary bundles it may not.

#example-box("Ann and Bo")[
  Bo wants both goods together or neither. Ann wants one of the two and does not care which. The directions in which their demands change are $(1, 1)$ and $(1, -1)$. The determinant of these two is 2, and a determinant other than $-1$, 0 or 1 means that a fair price can ask for half a unit (`ann_bo_not_tu`).

  For runs of consecutive goods and complete sets every determinant is $-1$, 0 or 1, for any number of goods (`interval_complete_set_tu`). So whole-unit prices and fills exist. The proof takes differences of neighbouring rows, which turns each run into an edge of a network.
]

The account checks a certificate and trusts nobody for it: prices, a fill for each order, and what a venue mints or merges in complete sets. If the check passes, no owner would have preferred another quantity at these prices, and no other allocation is worth more in total (`walrasian_certificate_sound`, `walrasian_welfare_optimal`). The check takes one pass over orders and goods. Finding the certificate is the solver's problem.

A deposit belongs to its owner until the certificate is there. Whoever was not listed takes it back, and past the batch's deadline everybody does (`BasketMarket.every_deposit_has_an_exit`). A deposit that is listed without covering its order would leave the account owing more than it has: `tooth_dust_listed` is that run, and `Market.collateral` is the check against it.

Sellers have bundles too. Whoever sells two goods together sells both or neither, so a batch can clear with one of them left over: somebody wanted the first, and nobody the second. What is left over has the price zero. Its sellers have it back beside the bundle's price, and there are always enough of them, because more is never left than was sold (`leftovers_find_their_sellers`). So a batch that clears is resolved (`a_cleared_batch_resolves`), and without a venue that moves nothing out of the account (`open_resolve_is_still`).

A batch over `DRGPOOL5` notes has a second danger. A committee that lists the deposits could settle a false allocation. The vault is solvent along every run exactly when fewer members are corrupt than a certificate has signers (`UnimodularCommittee.solvent_iff`). A receiver that checks each allocation itself needs no committee for that.

#spec-card(
  "Solana² vault",
  tag: "solana-squared-sbf / SolanaSquaredBook",
  purpose: [Hold the funds of a ledger on Solana, settle its batches in order, and pay everybody out when nobody else is left.],
  inputs: [Entries of the queue; a batch's header with a certificate or a checked proof; paths under the settled root.],
  outputs: [A new root, exits to claim, and return data that any program can ask for.],
  law: [What the ledger holds changes by what the vault took in less what it paid. An entry is taken or returnable by a slot known when it is sent. A frozen vault has everybody's lamports.],
  refusals: [A batch out of order, a proof under another key, a claim that Solana has not established, a second payment of one exit, any new batch after the freeze.],
  proof: [PanZk/Zkvm/SolanaSquaredBook/{Sound,Boundary,WindOut,Mempool}.lean · SolanaLift/Vault/ProgramWorld.lean · panzk/docs/SOLANA\_SQUARED.md],
)
