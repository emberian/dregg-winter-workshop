#import "_style.typ": *

= The Solana² ledger and private value <ch-dreggfi>

Mara has 40 SOL in a ledger that settles on Solana. She pays Jo 3 of them and closes her laptop. That night the operator's machines burn down, with the committee's. In the morning Mara wants her 37 SOL and Jo wants 3. Each has a signing key for a supported account. Nobody is left to sign for the committee. Suppose the payment costs them no fee.

Follow the value through that day. First a batch has to be shown to Solana. Then somebody has to be able to finish alone. After that we come to value whose owner nobody can see, and to trades between people who do not show their offers.

== One batch, two roots

The ledger commits to its accounts, registered keys, completed transactions and counters under one root. A place in the account tree is the hash of the whole key. Where two places share their low 32 bits, a tree under that leaf takes the next 32, and so on through 256 (`placeOf` and `digit` in `Places.lean`). Here are the batch words for `solanaSquaredStepBook`, the step book Lean emits for the SemVM (#link(<ch-semvm>)[Chapter 6]).

#manual-table(
  (112pt, 1fr),
  [*Words*], [*What they say*],
  [`pre_root`, `settled_root`], [The state before and after, four words each.],
  [`args[0..4]`], [The instance name. At the top it binds the vault, the step book and any configured Solana chain and floor checker.],
  [`outs[0]`], [How many actions were run.],
  [`outs[1..5]`], [The digest of the claims: statements that the program leaves to be checked beside it. Zero with none.],
  [`outs[5..9]`, `outs[9..13]`], [The deposits taken in and the exits to be paid, each a chain of hashes.],
)

Suppose the account belongs to a circuit. The book can record that the account moved and commit to the statement its circuit must prove. Somebody still has to check that proof. In `SolanaSquaredBook/Sound.lean`, `settles` covers the empty bundle, with a zero claim digest. For a batch with claims use `settles_with_claims`. Each discharge must pass the ledger's verifier and its claim must be hashed for this instance, in order.

Both theorems start with a run of the book, a compatible configuration and signature verifier, and a good ledger under the first root. The deposits must be next in its inbox. The hash queries must cover the state and the chains of claims, deposits and exits, and the public words must match. Then either two queried inputs collide or one hashes to zero (`Broken`), or the kernel takes a sequence of actions from that state to a good state under the second root, with the count as a 64-bit word and the exits' native payments in order. With claims we also get equality of the two ordered claim lists. Getting the run from a proof is a separate soundness step.

Here is how a member checks a batch proved with claims beside it.

+ The member checks the lock, rebuilds from its previous ledger and what the lock opened, compares headers and passes `pre.ledger.commitment()` to `Settled::verify`. A good starting ledger has to come from genesis and the preceding checked batches.
+ `StepChain::verify` calls `verify_batch_zk` on the public statement, including the claim digest, and `claims::discharge` on the bundle. The latter matches a proof to each claim in order and checks the aggregate for the signatures set aside. `Settled::verify` also checks the header and published data. The member waits for deferred checks before signing.
+ When building a proof vault's public statement, `root_public_frame` reads the consumed cursor on Solana and compares each deposit with the next posted inbox record. A chain of hashes alone would let the sender choose the records.

When a batch is folded, `foldBook` in `SolanaSquaredFold.lean` includes the regions of the transparent verifier. The inner fold carries the digest of its descriptor keys. The root fixes the keys and exposes the batch words above. #link(<ch-recursion>)[Chapter 18] distinguishes this construction from the fixed-point verifier.

#example-box("What a proof does not say")[
  A treasury changes keys. The batch leaves two claims, the old key's consent and admission of the new circuit for the treasury's floor. The certificate beside it is genuine, for a floor one lamport higher. The batch proof checks. The second claim fails, so the member does not sign. In `self-upgrade` six upgrade submissions fail on the evidence beside the proof. The last three use the same batch.
]

=== What Solana takes a batch on

Look up the network manifest and the program bytes first. Both `keygen` and all localnet profiles default to `l1-proof`, recorded as `L1ZkProof` in the `venues` room. A named program file takes precedence in `vault_program::of`. Otherwise the node uses its embedded `vault_node.so` if it has the instructions the manifest needs.

#manual-table(
  (90pt, 1fr, 1fr),
  [*Path*], [*Who supplies what*], [*The check on Solana*],
  [Committee, historical], [A quorum signed the batch.], [The certificate, sequence and flow limits. A dishonest quorum can certify a false state.],
  [Direct proof, historical], [The Rust vault checked the binary proof in pieces, in some 134 transactions per batch.], [59.1 million on Devnet, in compute units per batch. Both medians cover the first 158 public vault batches measured on 2026-12-23.],
  [Clean custody], [A prover supplies a proof to the external verifier for the registered circuit. The verifier writes a receipt.], [The vault checks the receipt against the batch and vault. The circuit and verifier determine what that receipt establishes.],
)

For Clean, the configuration names distinct, nonzero batch and escape circuits. The two can have different verifiers. Stake and calls out have their own programs. `SOLANA_SQUARED_LAST_PROOF_SO` can name the external batch verifier. The node refuses the four-row example `decider.so` for this job.

Clean takes a receipt for a different statement. The custody book runs a closed batch and gives the vault's 32 words, four for the vault, eight for the roots and twenty outputs (`SettleV3Sound.lean`). In `SettleV3Kernel.lean`, `custody_settles` allows `Broken` as above. Otherwise it gives the crossings and, if the queue entries match, a run of the kernel. For one current batch, `Work::Check` goes to `settle_prepared`. It looks for a completed receipt owned by that verifier for the batch circuit, matching the 256-byte public frame, including the vault, roots, consumed prefix and exits, with an allowed reference slot. Without one it reports that it is waiting. Producing the external proof is a separate job. With the `last-proof` feature, `Work::Last` can submit a supplied proof through `verify_and_settle`.

The *last proof* uses a prime field to attest to the result of the binary check. The node can run the verifier in segments, saving state between calls. `LastProof/Machine.lean`'s `verifier_accepts` assumes `OneCall p cap = true`, the machine and layout conditions and success of `runV`. A segmented run has a separate argument. Given a four-word name and the specified split of the parts, `EmittedCalls.chain` connects the selected calls through the bytes saved at each cut. Given that chain, correct steps and layout, enough bytes at every cut, the initial representation and facts, and success of the uninterrupted run, `CallChain.simulates` establishes the final facts of that run.

In a LiteSVM comparison at `29f6887a9`, both paths left the same ledger. Direct checking used 42,986,369 compute units in 95 transactions. The last proof used 2,609,103 in 66 transactions, including three verifier calls. Bytes on the wire rose from 183,980 to 228,377. Proving took 131.8 seconds on a shared core and the whole test used 22.9 GB (`docs/notes/last-proof.md`). The Devnet measurements above are a different workload (`docs/guide/monitoring.md`).

== Leaving without the operator

Mara's morning needs two guarantees and one copy. None of the three may rest on anybody who burned down.

*Entries.* In the `Boundary` model the first entry counts from its submission slot. Each later entry counts from the later of its submission and the preceding entry's counted slot plus the gap. Call that slot $t$. The lease counts from `settledAt`, the last settlement or, before the first, the vault's starting slot. That slot may still be in the future. The strict test in `taken_or_returned` is
$ "now" > max(t + "window", "settledAt") + "lease" + "wind". $
Then the entry has been taken or returned, or anybody can freeze the vault if necessary and return it. While the entry waits, the bound cannot move later (`lease_counts_from`). With a positive gap, a live settler that has kept up can stay abreast by taking up to $n$ entries every $n$ gaps (`many_entries_stop_nobody`). Clean checks the reference slot of the proved prefix. There a reclaim or escape can freeze the vault strictly past the last settlement slot plus `wind_slots`.

*The end.* A freeze is final. From then on nothing is taken in. Given a reachable vault and a good, backed ledger under its root, `windout_solvent` in `WindOut.lean` gives either `Broken` or enough lamports for the unreturned deposits that no batch took, the settled exits that nobody claimed, and what remains to pay the ledger's accounts, all together.

*The copy.* To show the path to her account Mara needs the ledger under the root. The vault does not keep it. Here it burned with the operator and the committee, so she needs a copy from somebody who followed the network elsewhere or saved the published batches. That somebody has it is no theorem of ours. With the path she signs where the lamports go and supplies the evidence her vault requires. Jo does the same. If the batch with the payment never settled, Mara leaves with 40 and Jo with nothing, because that is what the last settled state says.

#counterexample-box(
  "A frozen vault that paid twice",
  [A ledger can be an account of another: its state is a root in the parent's account, and its lamports are held there. A program's account can live two ledgers down. After a freeze the parent's account could be paid out by its key, and the accounts inside by their own paths. Each way kept a count of its own of what it had paid. So the same lamports left twice. Now what comes out of a child ledger is charged to the child's account in the parent, by whatever way it leaves (`Moves.home`).],
  src: "commit 750ea41d2 · PanZk/Zkvm/SolanaSquaredBook/WindOut.lean",
)

Some things stay behind. A public pool's lamports have no holder that the vault knows. No escape command takes an ordinary ML-DSA device wallet out. The exit proved for `WalletBook` needs the account under that key while batches still settle. Do not put into a vault that may have to end what cannot leave it.

=== A vault proved from its bytes

Two programs in `SolanaLift/Vault` are written in a language of words and pointers and assembled to sBPF in Lean. Each proof starts with the build of a particular program.

*The older Lean program.* Its table has 51 handlers, 34 in `Vault/Program.lean` and 17 from `Shown/Program.lean`. Given entry, flat memory and the runtime answers, `vault_ran` shows that the handler selected by the input byte went through. The proofs for handlers that touch a vault account for aliases too. Whoever sends an instruction may name one account twice.

For this build, with the naming and runtime assumptions of `Names` and `Life`, fewer than $2^36$ runs and a clock below $2^62$, `ProgramWorld.lean`'s `the_closed_world` gives three alternatives. A queried ledger hash collides or is zero (`Broken`), an exit claim encounters a hash clash (`Met`), or each vault has a reachable port and the records describing it (`Since` and `BooksOf`). The port model allows a settlement to name a new root. Justifying the ledger under that root still takes the batch evidence above.

*Clean.* `SolanaLiftVaultNode.lean` emits `Clean.build` as `vault_node.so`. Its seven instructions open a vault, enqueue, settle, claim an exit, close a consumed entry, reclaim an unconsumed entry and escape a frozen vault. Given the runtime's syscall answers and the entry conditions, a successful machine run evaluates `Clean.main` to the same final memory (`clean_accepted`). For a modeled life with each call framed, `CleanHistory.lean`'s `history_of_life` gives slot order, dispatch, custody checks and final writes. Settlement also binds roots and checks the receipt key. These conclusions apply to the emitted program. Applying them to a network requires identifying its deployed bytes and runtime, and checking what its external verifier proves.

== Value whose owner nobody sees

An account can hold notes. Its balance is public and moves as any account's does. Whose the notes are is in the notes. A `DRGPOOL5` note commits to an asset, an amount, an owner, a tag and a salt. A spend shows a *nullifier*, a value made of the spend key, note commitment, leaf index and pool scope, and proves the rest without showing it. #link(<ch-pool5>)[Chapter 23] has the bytes.

Start with a good ledger whose account covers its notes. For balanced legs with their hashes accounted for, coverage persists barring a hash break (`NoteLedger.live_covered`). In `ShieldedFrozenExit` the roots and spent list freeze. Each exit by a proved spend adds marks of its own. Given the openings and hash queries and no break, exits together pay at most the live lamport value (`exits_pay_no_more_than_the_notes`). The covered port can still pay a valid spend under a known root with fresh nullifiers (`the_port_refuses_no_exit`).

=== A history of nullifiers that a phone can check <sec-routed>

A receiver refuses a nullifier it has seen. After ten years it has seen a great many. Must every receiver keep them all, and every wallet follow them all?

Give a note a different nullifier for each block of time, on a ladder. A block of level $ell$ covers $2^ell$ epochs. A spend in epoch $e$ shows the note's value in the block that $e$ falls in, at every level. When a block ends the receiver can check later openings against the root of a sorted tree of its values.

To show that a note was not spent between its birth and a horizon, cover that stretch by blocks and open one gap in each: two neighbours in the sorted tree with the note's value between them.

#example-box("Fourteen epochs in five openings")[
  Take a history that starts in epoch 13 with horizon 27. The cover climbs to the largest blocks that fit and comes down again:
  $ [13,14) quad [14,16) quad [16,24) quad [24,26) quad [26,27) $
  at levels 0, 1, 3, 1, 0. Five openings show fourteen epochs. A history shorter than $2^m$ epochs never needs more than $2m$ (`cover_length_le`), if the ladder reaches level $m$. With level twenty a history of a million epochs needs at most forty (`cover_length_any`).
]

In the model the receiver holds the level-zero values of the two latest epochs and a root for each closed block. Every epoch of the stretch is in exactly one block (`meeting_block_unique`), so no spend can hide between two. A spend that names a *later* birth than its note's would skip the block that convicts it. `late_born_double_spend` shows what happens without a birth check. `RoutedVerifier::accept` counts from the account's first epoch for every note; a shorter history needs evidence of birth.

The ledger's shielded account (`shielded_amm`, `PanZk.Pool.GlobalNullifiers`) replaces the fixed-level epoch ladder with a single global dynamic-depth sorted-gap tree: it starts at depth 16 ($2^16$ leaves) and doubles in $O(1)$ (`growTree_preserves_honest`, `inv_grow`) up to depth 40 ($2^40$ leaves). A validator holds only `(depth, root, next)` (66 bytes), every spend carries one sorted-gap insertion witness against the current global root regardless of note age or quiet periods (`stepBatch_sound_or_collision`, `trace_unique_spends`), and a frozen-vault exit opens the same tree (`frozen_accepts_fresh_or_collision`).

=== One secret, many addresses

If Mara gives everybody one address, two people who paid her can find that out. If she gives each a new key, she has to scan with every key she ever made. `LatticeDiversifiedKey` has one Module-LWE secret $hat(s)$ and an address for each 16-byte index $d$:
$ hat(t)_d = hat(A)_d compose hat(s) + hat(e)_d, $
where the matrix $hat(A)_d$ is expanded from the owner root of the notes paid to that address, and the error is derived for that index. At ML-KEM-1024 an address has 1,584 bytes. She decrypts with $hat(s)$ alone, finds the index in the ciphertext, rebuilds that one address and encrypts again to compare. An accepted ciphertext is an encapsulation to the address of an index whose tag checks (`decaps_sound`). A ciphertext with no such opening is refused (`decaps_rejects_foreign`). Neither fact establishes a payment.

That two of her addresses cannot be told to be hers is Module-LWE and an argument on paper. No theorem here says it.

== Trades without a virtual machine

A swap against a pool looks like a job for a program. Its effect is a few numbers. A venue can state the effect as an account's rule and prove a whole batch of orders at once.

`ProofFission.Venue` describes such a rule. The constant-product proof checks the final pool and fills against the walk through the orders (`cpmmFissionBook_sound`, `batch_fills`). The comparison below takes one transaction with the owners' legs followed by one aggregate venue leg, `legs ++ [hot]`.

Consider two orders against a pool whose nonce is 7. The aggregate takes it to 8 and records one transaction. Executing one transaction per order takes it to 9 and records both, newest first. The resulting pool, other accounts, fees and vault agree. In general the nonce advances by one or by the number of orders, and the completed transaction histories can differ.

This comparison assumes an accepted venue proof and aggregate transaction, a valid pool or named book, canonical inputs where required, valid terms, the relevant hash queries and no break, a solvent vault, successful processing of the owners' legs, matching effects and the per-order conditions in `Contends`. The three theorems are `orders_settle_as_transactions` for the constant-product pool, `clmm_orders_settle_as_transactions` for concentrated liquidity and `lob_orders_settle_as_transactions` for the limit book. A better price goes first and, at one price, the earlier quote (`orderbook_price_time_priority`).

Order matters to the transaction digest. In `book.rs` the node puts the pool last in `trade_proved` and when `pay_flow` sends a residual to it. Ordinary direct trades there and the concentrated pool and limit book in `markets.rs` put the venue first. Those transactions need a separate argument for that order before applying the comparison.

The liquidity of the concentrated pool is made of _ranges_, each of which has an owner. An order's fee is divided among the ranges that were in force where the order went. A receiver has the pool and the orders, so it walks them itself, and the pool's proof says where that walk ends. What was earned above each tick is in the account's commitment beside the pool, and two sized openings agree given the hash queries and no break (`shown_is`, `leg_is_trades`). Rounding favours the pool. With valid terms and a starting price in bounds, after any run from the empty pool the account covers all ranges at once, and each owner can leave with its liquidity at the price, its fees and what it was owed, by two acts that need nobody else (`every_range_leaves`).

=== Shielded offers and a public pool

In `ShieldedPublicLiquidity` suppose Ada offers 5 SOL for dollars and Ben offers dollars worth 3 SOL at the clearing rate. Each proves with its own key that a note of theirs becomes an *intent* note, for a price limit and up to a last slot. Ignoring fees and rounding, if both fill, one net order sends 2 SOL to the public pool in the same transaction.

#manual-table(
  (96pt, 1fr, 1fr),
  [*Who*], [*Sees*], [*What the check says*],
  [Everybody], [The net trade, rates, nullifiers, commitments and which intents were filled or passed over.], [The public words omit each offer's owner and amount. What can be inferred from them is a separate question.],
  [Who clears], [The offers.], [Barring empty commitments or a collision, the owner gets the rate on the amount taken. `Shown.priced` bounds the rates against the pool trade (`every_owner_is_paid`).],
  [Ada, if passed over], [Her intent among those passed over.], [Under the same conditions the full offer would pay at most her minimum plus `near` (`whoever_is_passed_over`). The intent stays unspent.],
)

With one full offer the net trade can reveal its size. The node's keeperless flow orders follow a different rule. A lock opens a sum, and a cleared escrow waits for its owner's `FlowSelfSettle`.

=== Baskets, at one price a good <sec-baskets>

An order can be for a bundle: one good, a run of consecutive goods, or one of each. Does a price for each good exist at which everybody gets the bundle they would choose? For arbitrary bundles it may not.

#example-box("Ann and Bo")[
  Bo wants both goods together or neither. Ann wants one of the two and does not care which. Take Ann's direction $(1, -1)$ first and Bo's $(1, 1)$ second. The determinant is 2 (`ann_bo_not_tu`). With one unit of the first good and none of the second, the linear equations in those directions have solution $(1\/2, 1\/2)$.

  For runs of consecutive goods and complete sets every determinant is $-1$, 0 or 1, for any number of goods (`interval_complete_set_tu`). Taking differences of neighbouring rows turns each run into an edge of a network. This proves the determinant bound. The clearing theorems below start with a certificate in hand.
]

The account checks prices, a fill for each order, and what a venue mints or merges in complete sets. If the certificate passes, each owner gets an optimal quantity at these prices (`walrasian_certificate_sound`). Hold the venue's complete sets fixed. Among feasible integer allocations using at most the resulting supply of each good, none is worth more in total (`walrasian_welfare_optimal`). The certificate has checks for each order and each good. Finding it is the solver's problem.

A deposit belongs to its owner until the certificate is there. A passed deposit can be taken back at once, a waiting one from the deadline on. A filled one collects what it is owed (`BasketMarket.every_deposit_has_an_exit`). Listing a deposit that fails `Market.collateral` could leave the account owing more than it has. `tooth_dust_listed` gives the amounts for one such order.

Sellers have bundles too. An order sells the two goods of a lot together. A batch can clear with one left over if somebody wanted the first and nobody the second. What is left over has the price zero. Its sellers have it back beside the bundle's price, and there are always enough of them, because more is never left than was sold (`leftovers_find_their_sellers`). From close until the deadline a valid clearing with all the fills can be resolved (`a_cleared_batch_resolves`). Without a venue that step leaves every asset balance unchanged (`open_resolve_is_still`).

A batch over `DRGPOOL5` notes has a second danger. A committee that lists the deposits could settle a false allocation. In the committee model, claims equal the vault for every market and every run exactly when fewer members are corrupt than the quorum (`solvent_iff` in `UnimodularCommittee.lean`). A receiver that checks each allocation itself needs no committee for that.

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
