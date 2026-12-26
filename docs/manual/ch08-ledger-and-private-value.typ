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

Suppose the account belongs to a circuit. The book can record that the account moved and commit to the statement its circuit must prove. Somebody still has to check that proof. In `SolanaSquaredBook/Sound.lean`, `settles` covers the empty bundle, with a zero claim digest. For Mara's batch with claims use `settles_with_claims`. Each discharge must pass the ledger's verifier and its claim must be hashed for this instance, in order.

Both theorems start with a run of the book, a compatible configuration and signature verifier, and a good ledger under the first root. The deposits must be next in its inbox. The hash queries must cover the state and the chains of claims, deposits and exits, and the public words must match. Then either two queried inputs collide or one hashes to zero (`Broken`), or the kernel takes a sequence of actions from that state to a good state under the second root, with the stated count and native exit amounts. With claims we also get equality of the two ordered claim lists. Getting the run from a proof is a separate soundness step.

Here is how a member checks a proposed batch.

+ The member rebuilds the batch from its previous ledger and the opened orders, compares headers and passes `pre.ledger.commitment()` to `Settled::verify`. A good starting ledger has to come from genesis and the preceding checked batches.
+ `StepChain::verify` calls `verify_batch_zk` on the public statement, including the claim digest, and `claims::discharge` on the bundle. The latter matches a proof to each claim in order and checks the aggregate for the signatures set aside. `Settled::verify` also checks the header and published data. The member waits for deferred checks before signing.
+ When building a proof vault's public statement, `root_public_frame` reads the consumed cursor on Solana and compares each deposit with the next posted inbox record. A chain of hashes alone would let the sender choose the records.

When a batch is folded, `SolanaSquaredFold.foldBook` includes the regions of the transparent verifier. The inner fold carries the digest of its descriptor keys. The root fixes the keys and exposes the batch words above. #link(<ch-recursion>)[Chapter 18] distinguishes this construction from the fixed-point verifier.

#example-box("What a proof does not say")[
  A committee member gets a batch with a good proof and one claim: that a treasury's new circuit is admitted for its floor. The certificate beside it is genuine, for a floor one lamport higher. The batch's proof is valid. The claim is of another statement, so the member does not sign. In `self-upgrade`, the demonstration that ships with the engine, each of six refused batches has a proof that verifies.
]

=== What Solana takes a batch on

Look up the network manifest and the program bytes first. The node's `keygen` defaults to `CommitteeFastPath`. The Alpenglow localnet profile chooses `L1Proof`, recorded as `L1ZkProof`. A named program file takes precedence in `vault_program::of`. Otherwise the node uses its embedded `vault_node.so` if it has the instructions the manifest needs.

#manual-table(
  (90pt, 1fr, 1fr),
  [*Path*], [*Who supplies what*], [*The check on Solana*],
  [Committee], [A quorum signs the batch. The legacy instructions require a named program such as `solana_squared_sbf.so`.], [The certificate, sequence and flow limits. A dishonest quorum can certify a false state.],
  [Direct proof, historical], [The Rust vault checked the binary proof in pieces, in some 134 transactions per batch.], [59.1 million on Devnet, in compute units per batch. Both medians cover the first 158 public vault batches measured on 2026-12-23.],
  [Clean custody], [A prover supplies a proof to the external verifier for the registered circuit. The verifier writes a receipt.], [The vault checks the receipt against the batch and vault. The circuit and verifier determine what that receipt establishes.],
)

For Clean, the configuration names the verifier and distinct roles for the batch and escape circuits. Stake and calls out have their own programs. `SOLANA_SQUARED_LAST_PROOF_SO` names the external verifier here. The node refuses the four-row example `decider.so` for this job.

What if the node has just checked a step proof? For one batch, `Work::Check` goes to `settle_prepared`. It looks for a completed receipt owned by that verifier for the batch circuit, matching the 256-byte public frame, including the vault, roots, consumed prefix and exits, with an allowed reference slot. Without one it waits. Producing the external proof is a separate job. With the `last-proof` feature, `Work::Last` can submit a supplied proof through `verify_and_settle`.

The *last proof* says over a prime field that the binary proof was checked. The node can run the verifier in segments, saving state between calls. `LastProof/Machine.lean`'s `verifier_accepts` assumes `OneCall p cap = true`. A segmented run has a separate argument. `EmittedCalls.chain` connects the selected calls through the bytes saved at each cut. Given that chain, correct steps and layout, enough bytes at every cut, the initial representation and facts, and success of the uninterrupted run, `CallChain.simulates` establishes the final facts of that run.

In a LiteSVM comparison at `29f6887a9`, both paths left the same ledger. Direct checking used 42,986,369 compute units in 95 transactions. The last proof used 2,609,103 in 66 transactions, including three verifier calls. Bytes on the wire rose from 183,980 to 228,377. Proving took 131.8 seconds on a shared core and the whole test used 22.9 GB (`docs/notes/last-proof.md`). The Devnet measurements above are a different workload (`docs/guide/monitoring.md`).

== Leaving without the operator

Mara's morning needs two guarantees and one copy. None of the three may rest on anybody who burned down.

*Entries.* In the `Boundary` model the first entry counts from its submission slot. Each later entry counts from the later of its submission and the preceding entry's counted slot plus the gap. Call that slot $t$. The lease counts from `settledAt`, the last settlement or, before the first, the vault's starting slot. That slot may still be in the future. The strict test in `taken_or_returned` is
$ "now" > max(t + "window", "settledAt") + "lease" + "wind". $
Then the entry has been taken or returned, or anybody can freeze the vault if necessary and return it. While the entry waits, the bound cannot move later (`lease_counts_from`). With a positive gap, a live settler that has kept up can stay abreast by taking up to $n$ entries every $n$ gaps (`many_entries_stop_nobody`). Clean has its own timing checks against the reference slot of the proved prefix.

*The end.* A freeze is final. From then on nothing is taken in. Given a reachable vault and a good, backed ledger under its root, `WindOut.windout_solvent` gives either `Broken` or enough lamports for the unreturned deposits that no batch took, the settled exits that nobody claimed, and what remains to pay the ledger's accounts, all together.

*The copy.* To show the path to her account Mara needs the ledger under the root. The vault does not keep it. Here it burned with the operator and the committee, so she needs a copy from somebody who followed the network elsewhere or saved the published batches. That somebody has it is no theorem of ours. With the path she signs where the lamports go. Jo does the same. If the batch with the payment never settled, Mara leaves with 40 and Jo with nothing, because that is what the last settled state says.

#counterexample-box(
  "A frozen vault that paid twice",
  [A ledger can be an account of another: its state is a root in the parent's account, and its lamports are held there. A program's account can live two ledgers down. After a freeze the parent's account could be paid out by its key, and the accounts inside by their own paths. Each way kept a count of its own of what it had paid. So the same lamports left twice. It was found when the vault's model would not refine: the program had a move that the model had no name for. Now what comes out of a child ledger is charged to the child's account in the parent, by whatever way it leaves (`Moves.home`).],
  src: "commit 750ea41d2 · PanZk/Zkvm/SolanaSquaredBook/WindOut.lean",
)

Some things stay behind. A public pool's lamports have no holder that the vault knows. An account under ML-DSA device keys has none that it can check. Do not put into a vault that may have to end what cannot leave it.

=== A vault proved from its bytes

Two programs in `SolanaLift/Vault` are written in a language of words and pointers and assembled to sBPF in Lean. Each proof starts with the build of a particular program.

*The older Lean program.* Its table has 51 handlers, 34 in `Vault/Program.lean` and 17 from `Shown/Program.lean`. A successful run names a handler that went through (`vault_ran`). The proofs for handlers that touch a vault account for aliases too. Whoever sends an instruction may name one account twice.

For this build, with the naming and runtime assumptions of `Names` and `Life`, fewer than $2^36$ runs and a clock below $2^62$, `ProgramWorld.lean`'s `the_closed_world` gives three alternatives. A queried ledger hash collides or is zero (`Broken`), an exit claim encounters a hash clash (`Met`), or each vault has a reachable port and the records describing it (`Since` and `BooksOf`). The port model allows a settlement to name a new root. Justifying the ledger under that root still takes the batch evidence above.

*Clean.* `SolanaLiftVaultNode.lean` emits `Clean.build` as `vault_node.so`. Its seven instructions open a vault, enqueue, settle, claim an exit, close a consumed entry, reclaim an unconsumed entry and escape a frozen vault. Given the runtime's syscall answers and the entry conditions, a successful machine run evaluates `Clean.main` to the same final memory (`clean_accepted`). For a modeled life with each call framed, `CleanHistory.lean`'s `history_of_life` gives slot order, dispatch, custody checks and final writes. Settlement also binds roots and checks the receipt key. These conclusions apply to the emitted program. Applying them to a network requires identifying its deployed bytes and runtime, and checking what its external verifier proves.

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

`ProofFission.Venue` is such a rule. The constant-product proof checks the final pool and fills against the walk through the orders (`cpmmFissionBook_sound`, `batch_fills`). The ledger takes one transaction with the owners' legs followed by one aggregate venue leg, `legs ++ [hot]`.

Consider two orders against a pool whose nonce is 7. The aggregate takes it to 8 and records one transaction. Executing one transaction per order takes it to 9 and records both, newest first. The resulting pool, other accounts, fees and vault agree. In general the nonce advances by one or by the number of orders, and the completed transaction histories differ.

This comparison assumes an accepted venue proof and aggregate transaction, valid terms, no hash break, a solvent vault, successful processing of the owners' legs, matching effects and the per-order conditions in `Contends`. The three theorems are `orders_settle_as_transactions` for the constant-product pool, `clmm_orders_settle_as_transactions` for concentrated liquidity and `lob_orders_settle_as_transactions` for the limit book. A better price goes first and, at one price, the earlier quote (`orderbook_price_time_priority`).

Order matters to the transaction digest. The node's net trade from notes in `book.rs` puts the pool last. Direct trades there and the concentrated pool and limit book in `markets.rs` put the venue first. Those transactions need a separate argument for that order before applying the comparison.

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

The account checks prices, a fill for each order, and what a venue mints or merges in complete sets. If the certificate passes, each owner gets an optimal quantity at these prices (`walrasian_certificate_sound`). Hold the venue's complete sets fixed. Among feasible integer allocations using at most the resulting supply of each good, none is worth more in total (`walrasian_welfare_optimal`). The check takes one pass over orders and goods. Finding the certificate is the solver's problem.

A deposit belongs to its owner until the certificate is there. Whoever was not listed takes it back, and past the batch's deadline everybody does (`BasketMarket.every_deposit_has_an_exit`). A deposit that is listed without covering its order would leave the account owing more than it has: `tooth_dust_listed` is that run, and `Market.collateral` is the check against it.

Sellers have bundles too. Whoever sells two goods together sells both or neither, so a batch can clear with one of them left over: somebody wanted the first, and nobody the second. What is left over has the price zero. Its sellers have it back beside the bundle's price, and there are always enough of them, because more is never left than was sold (`leftovers_find_their_sellers`). So a batch that clears is resolved (`a_cleared_batch_resolves`), and without a venue that moves nothing out of the account (`open_resolve_is_still`).

A batch over `DRGPOOL5` notes has a second danger. A committee that lists the deposits could settle a false allocation. The vault is solvent along every run exactly when fewer members are corrupt than a certificate has signers (`UnimodularCommittee.solvent_iff`). A receiver that checks each allocation itself needs no committee for that.

#spec-card(
  "Solana² vault",
  tag: "SolanaSquaredBook / SolanaLift",
  purpose: [Hold a ledger's funds, settle batches in order and allow supported exits when settlement stops.],
  inputs: [Queue entries, a batch with the evidence the selected program requires, and paths for exits.],
  outputs: [A new root and exits to claim.],
  law: [In the port model an entry is taken or returnable after the bound above. With the backed ledger under its root and no hash break, the reachable vault covers the outstanding amounts.],
  refusals: [An out-of-order batch, a second claim of one exit, a new batch after freeze and, in Clean, a receipt for another circuit.],
  proof: [PanZk/Zkvm/SolanaSquaredBook/{Sound,Boundary,WindOut}.lean · SolanaLift/Vault/{ProgramWorld,CleanClosedWorld,CleanHistory}.lean],
)
