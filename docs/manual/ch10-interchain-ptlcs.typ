#import "_style.typ": *
#import "_diagrams.typ": *

= Interchain orders and unbounded-hop lattice PTLCs <ch-interchain>

Alice reserves five test SOL to buy at least 99 wei of ETH for Dave. Dave closes his browser. Suppose a solver deposits 100 wei into the agreed vault, publishes the new note root and goes offline. When Dave returns, what lets him spend the hundred? What lets someone else pay the solver? What would let Alice recover her five SOL if the deposit never happened?

Follow the money on each ledger. The *maker* funds an order at the origin. A *solver* uses its own inventory to make the requested deposit at the destination. A *relayer* brings evidence back to the origin. A successful *claim* transfers the reserved principal to the solver's nominated account. The *recipient* has a separate right to spend the deposited note. Whether the recipient can spend it matters even after everyone agrees the solver earned payment.

#manual-table(
  (74pt, 1fr, 1fr),
  [*Question*], [*SOL → ETH*], [*ETH → SOL*],
  [What is held?], [Native lamports in a Solana reservation], [Native wei in an escrow contract],
  [Who delivers?], [A solver funds a vault note and publishes its root.], [A solver deposits native SOL for an account in a vault's ledger.],
  [Who wins?], [The 32-byte Solana account in a verified fill], [The 20-byte EVM address in a committed Solana outcome],
  [How can the maker recover?], [Under the strict policy, prove a storage gap after expiry.], [Have the expiry recorded on Solana, and show the escrow that record.],
)

These are two independently funded purchases. The runs here used private Osaka Anvil and local Solana banks. The original SOL → ETH browser runner has since been retired. A public reservation or deposit can reveal amounts and timing. An observer can correlate the two ledgers even if a later spend hides its input. The lattice routing experiment in #link(<ch10-ptlc>)[the second half of this chapter] explores a different way of linking payments, through signature witnesses. Neither purchase runs that protocol.

== What the payer authorizes

The order names both domains, assets, amounts, recipient commitments, deadline and nonce. A *scope* binds a chain and the selected deployment to a particular pool. A *pin* is a value the reader already expects, such as the hash of approved code. Accepting a relay's choice of both proof and pin would let it answer a different question. The payer fixes the route and refund policy before funding. A signed reply from a scoped contact authenticates what the billing service offered. Only an authenticated read of the funding account establishes what the maker reserved.

The shared terms have a 376-byte packed representation. The intent ID hashes the domain tag `DRGXC/TERMS/v1` and all 376 bytes with Keccak-256. A fill key also binds the target scope. On the forward route, reconstruct the 596-byte order from the signed reservation instruction. Match the terms and the separately signed policy to the reservation. The order contains the 188-byte deployment and scope prefix, a 32-byte salt and the packed terms. The reservation stores the terms, maker, adapter, Spine scope and refund rule. Keep the order to recover the salt and deployment details. Even the Spine scope, which the EVM event cannot attest, must match. The reverse payer's terms name the escrow and the Solana vault by their scopes. A directory change after approval has no authority to redirect either purchase.

#rationale("Why a callback needs its own identity")[
  The 48 bytes at zero-based offsets 296 through 343 can carry a request port. To bind the original Powercall, commit the independent choices first. Allocate the callback, compute all 48 port bytes with the port itself excluded from the input, then derive the completed intent, accounts and approval. Feeding the derived account back into that calculation creates a cycle.

  In the old reverse capture (#link("https://github.com/emberian/dregg-winter-workshop/blob/884506d5e56be08089d8a98cb375561d30f7d623/dreggference/scripts/reverse_origin.py")[`reverse_origin.py`] at revision `884506d5e5`), the fixture built the field from deployment data and part of the invoice pin. Changing the last nonce byte changes the intent and outcome address while leaving all 48 bytes the same. Matching this field alone cannot identify the original invocation. The forward demonstration bound a real request port. #link(<ch-compiler>)[Chapter 17] follows the request across representations.
]

== Buying ETH with SOL <ch10-forward>

The maker signs the terms, adapter, Spine scope and refund rule. The Solana program reserves native lamports in a program-derived address (PDA) keyed by the intent. On restart, read its owner, address and bytes under the expected genesis and deployment. Verify the maker, amount, order and policy. A solver also needs confidence that this funding is final and enough destination time remains to fill. The bank announcement tells the wallet which program to check. An announcement alone gives the solver no assurance of funding.

=== From deposit to claim

In the recorded run (`docs/notes/solana-exit.md`) Dave's wallet checks ownership before closing. Five earlier notes totaling 15 wei already occupy the ETH vault. The solver puts `fillSolanaIntentOnTarget` and `commitRoot` in one EVM transaction. The first call declares 99 wei and supplies 100. The second publishes the tree after the insertion at zero-based index 5. In the atomic form a failed second call reverts the deposit and its logs. The sender still pays gas.

Three commitments answer different questions.

+ The *execution block hash* anchors the headers, receipt proofs and account state. Check the chain ID, vault, runtime hash and stored pool scope against policy.
+ The *note root* authenticates the recipient's position. Verify the successful receipt, ordered insertion, fill and publication events from that vault, actual proceeds commitment, timestamp and full payout key. Rebuild the root from the note and the insertion frontier, the hashes of occupied subtrees to its left. Publication must cover exactly six notes in this example.
+ The *outbox root* authenticates the solver's claim. The native adapter produces a singleton record. The origin recomputes its leaf from the reservation, verified fill time and all 32 payout bytes. Matching it authorizes release of the principal. A relayer may submit this evidence while the winning account is offline.

The vault takes a fill up to and including expiry. The solver helper `funded_call` stops before that instant. Its immediate insertion root can be published later. The separate-call format accepts ordered receipts in one block or a fill in the publication block's direct parent. Unrelated transactions may intervene. Another insertion before publication changes the count and defeats this proof. Packing both calls into one transaction removes that particular risk.

=== Evidence of an empty order

Let $E$ be the expiry in seconds. With `ProvenEmpty`, both the Solana clock and the authenticated destination header time must exceed $E$. At time $E$ the destination still accepts a fill. After $E$ the adapter checks an authenticated storage-trie gap under the selected vault's storage root. For the 32-byte fill key $K$ and a 32-byte encoding of mapping slot 103 the trie path is

$ "Keccak"("Keccak"(K parallel "word"(103))). $

Both destination payout formats occupy the same mapping. Any present entry rules out the gap. This depends on a persistent sentinel and stable code and storage semantics. A missing RPC response, a truncated trie path or a search that finds no receipt leaves the order unresolved.

#counterexample-box("A payment with neither admissible outcome")[
  A solver fills on time in a separate call. Another deposit lands before anyone publishes a root. The fill key is present, so a strict refund fails. The published prefix is too long for this claim. Waiting another day changes neither fact. Losing the insertion frontier can have the same effect even with the right publication. A service promising recovery must arrange publication and preserve the required history until acceptance.
]

For a fixed order and one admitted history, `exclusive_after_restart` in `ResumedSettlement.lean` excludes acceptance of both a timely committed atomic fill and a strict post-expiry gap under the same retained tip. It assumes a binding lookup, ordered clocks and a faithful projection of committed EVM actions, including rollback. This is a safety result. It leaves open whether anyone can obtain and submit either witness.

=== Recovering after the solver leaves

A replacement relay can start from a retained execution tip. The history cursor checks up to 64 parent links, matching each hash, consecutive height and earlier timestamp through the last edge into the evidence. The limit is cumulative across packets. This walk covers the distance *from the tip to publication*. It leaves the tighter fill-to-publication rule intact.

Keep the cursor key and the expected state before and after the pending page. If a reply is lost, read the reservation first. A closed temporary account can mean the terminal packet succeeded. Otherwise match the authenticated cursor's address, owner and full bytes to an independent prediction and regenerate the remaining suffix. The witness upload uses its own key and verified prefix. Neither temporary account alone can release the principal. A missing suffix can stall the relay. Losing the key can strand rent even when a new relay can start over.

In the forward Powercall run the original callback expired at local era 13. At era 15 a controller reattached an observation to the funded approval and checked the bank's actual decision. Repeating the observation at era 16 returned the same decision. A callback timeout changes who is watching. It has no effect on the SOL balance. The Lair holds zero local units of this externally escrowed asset.

#example-box("Finding Dave's hundred wei without replaying vault events")[
  A strict paid reservation keeps the actual amount and the occupied left siblings of the insertion. At a nonzero index $i$, the extra storage is $4 + 32 sum_j d_j$ bytes where $d_j$ are the base-four digits of $i$. At $5 = (11)_4$, two occupied siblings and the index cost 68 bytes. Subtrees to the right were empty at publication. At index zero all siblings are known empty.

  A fresh process reconstructs a 1,588-byte opening from the reservation and order. It contains a 32-byte root, 16-byte amount, four-byte index and 48 sibling hashes for a depth-16 quaternary tree. The wallet derives the note for *100*, checks ownership and membership, and proves the withdrawal on the original vault. Dave receives 100 wei and the earlier 15 remain. The public opening alone gives no spending key. A refund carries no such opening.
]

The local rehearsal trusted its checkpoint provider for history selection, execution validity and finality. The Lair checked a local signature and bank acknowledgement. The Solana adapter requires a finalized head of its own or a cursor descended from one. An independently verified path from a bad tip can still lead to the wrong payment. #link(<ch-foreign>)[Chapter 20] examines the authority behind foreign state.

== Buying SOL with ETH <ch10-reverse>

Now Alice wants Dave to have 50 million lamports. She holds ETH. Dave has an account in the ledger of a SolanaSquared vault. A vault is a Solana program account that holds an instance's lamports and tracks its deposit queue. A batch credits a deposit when it takes in that entry. At the December example's price of 20 million wei per lamport and a solver service charge of $2.5 times 10^14$ wei, Alice locks $1.25 times 10^15$ wei. The fee for sending the funding transaction comes on top. These figures illustrate a test order. They carry no market-price assumption.

=== The order names one deposit

Dave's billing key signs a bill for the scoped contact. The bill holds the invoice, which will be public, and a number, which stays between Dave and Alice. The invoice has 130 bytes: a tag, the scope that names the vault, its program and the cluster, the lamports, Dave's account in the ledger, and an address on Solana that has the lamports back if the vault is frozen before a batch takes them in. The order's terms carry the invoice's hash in both fields that speak of the recipient. Two bills for the same deposit can have the same invoice and different numbers. Alice's payment book distinguishes them and reserves each bill only once.

The address for a refund of the deposit is Dave's to name, and the solver cannot change it. If the solver could name itself, it would be paid by the escrow and have its lamports back when the vault froze.

=== The first solver disappears

Alice's book reserves the bill before dispatch and retains the approved terms and invoice. The maker process can disappear before receiving the funding receipt. A new process opens the book with the wallet unlock. Its caller must authenticate a final EVM block, the escrow code and one word of storage at the order's id. Zero is an unknown order, one a funded order, two a closed order. A lost reply gives no authority to fund again.

The original solver leaves *before making a deposit*. A standby obtains the same order and invoice. It checks on its own node that the escrow is the one the terms name and that the order is funded and final. It checks the price, the fees, the rent and its balance, and that the order has no record on Solana. Then it signs one transaction.

A standby supplies its own EVM payout address. Alice's earlier quote fixes the authorized economics. The winner is determined by the committed record. After a successful fill the original solver and the standby can both leave without changing who earned the claim. Someone still has to deliver the evidence.

=== Expiry is a record too

The Solana program keeps one permanent account for each order, at an address derived from the order's id. Two instructions can create it. The time is the Solana Clock's Unix timestamp, measured here against the order's expiry $E$.

#manual-table(
  (60pt, 65pt, 1fr, 100pt),
  [*Instruction*], [*Clock*], [*Effect on Solana*], [*EVM payee*],
  [`FILL`], [$t <= E$], [Check the invoice against the terms, queue exactly that deposit in the vault, and write the record.], [Nonzero 20-byte address],
  [`EXPIRE`], [$t > E$], [Pay rent for a record that the order expired. Nothing is deposited.], [Twenty zero bytes],
)

The packed minimum in the terms is a big-endian 128-bit integer. This route requires an exact native amount that fits in 64 bits and agrees with the little-endian amount of the invoice. The program creates the record, makes the deposit and writes both in one transaction, so a deposit that fails leaves no record. In Lean, `OrderFill` starts from an opened desk and follows its transitions. Records of one order agree along that history (`records_agree`). A filled record implies a matching deposit in the queue (`filled_is_delivered`). After an expired record there can be no filled record of that order (`expired_is_not_delivered`).

#example-box("Reading the right 101 bytes")[
  The record concatenates an eight-byte tag, 32-byte order id, one-byte kind, eight-byte big-endian time, 32-byte payer and 20-byte payee. Prefix it with the program, genesis and the account's address, each 32 bytes, to form the 197 bytes that the evidence path carries. The gate looks up the hash of `JSP2REV1/ACCOUNT/v1` followed by those 197 bytes. The payee comes from the record. A later credit to the account cannot nominate a new winner.
]

The committed expiry is positive evidence that the destination closed this order without a fill. An empty read at one instant only tells the standby it may try to act. An omitted key in a table of changed accounts says even less. A previous fill can persist unchanged for many blocks.

=== One contract pays by the record

The escrow is one contract, whose EVM bytecode is compiled from Lean. It has two calls. `fund` takes the terms and their exact amount from the maker, once, before the expiry, and checks the fields against the configured scopes and native amounts. The invoice itself is checked at fill. `settle` takes the same tagged terms and the tagged record, 610 bytes in all with the selector. It asks a gate contract whether it knows that leaf, and sends the whole amount to the payee of a fill or to the maker of an expired order.

There is no refund by the clock of this chain, no waiting period and no separate collection. Once the gate knows the record of an expiry, the refund is due at once. For the compiled bytes under Jaune's `Runs` conditions, `escrow_outcome` describes a successful call. It funded a new order with its amount, or it closed a funded order before making the payment call to the address selected by a record the gate knows.

#manual-table(
  (150pt, 1fr),
  [*What the payer's wallet reads*], [*What its book answers*],
  [Funded, no record, in time], [`AwaitFill` restores the approved invoice, for a solver.],
  [Funded, no record, too late], [`Expire`. Anybody can have the program write the expiry.],
  [Funded, and a record], [`Settle` supplies the exact call to the escrow, with no value. Anyone may submit it.],
  [Closed, no record read or result retained], [`ReadRecord`. The escrow's word does not say whom it paid, and the record does.],
  [Closed, and the record], [`Paid` or `Refunded`, kept for this order. An identical read can safely repeat.],
)

The escrow is as live as Solana and its gate. While no record is known, the ETH stays where it is. If the maker is a contract that rejects ETH, `settle` reverts and can be sent again. A terminal reply lost after recording the result can be recovered from the book. The encrypted guard shares the machine with the working copy in our tests. Rolling both back can erase that protection.

=== From the deposit to Dave's account

When a batch of the instance takes in the deposit it credits Dave's account, which he spends with its key like any other. A separate `DEPOSIT_CLOSE` can then return the rent of the deposit account to its payer. The order's record stays.

If the committee that settles batches disappears, anybody may freeze the vault after its lease and wind-out periods. A deposit that no batch took in can then be reclaimed for the address in the invoice, which Dave chose. A frozen vault takes no fill. It still lets orders expire, so Alice's refund does not depend on the vault being alive.

=== Who says that Solana holds the record?

The member gate `vouch` counts positions in the deployed list whose holders have sent the leaf. With distinct members and a threshold between one and the size of the list, that many members can have a false record settle. If fewer answer, the order waits. The escrow asks only `known(leaf)`. The proved-root gate answers the same question from a path under an admitted root. Its answer depends on the verifier and the authority that registered the anchor. #link(<ch-foreign>)[Chapter 20] examines what authenticating a foreign ledger requires.

=== What ran in December

A first version of this order ran on private chains in the week of 15 December 2026. It deposited into a pool of private notes whose checker and vault have since been retired, and an adapter contract in Solidity connected it to the EVM vault. For a refund, the adapter asked the vault, waited through a challenge period and then needed a separate collection call.

In the Agave run (#link("https://github.com/emberian/dregg-winter-workshop/blob/884506d5e56be08089d8a98cb375561d30f7d623/docs/notes/solana-agave-wallet.md")[`solana-agave-wallet.md`] at revision `884506d5e5`), Chrome recovered a 13.7-million-lamport deposit on a fresh page with the same virtual authenticator. After a 2.7-million fee the wallet withdrew 11 million and signed a one-million-lamport onward transfer. The local adapter paid the solver before Chrome made its withdrawal proof. A paid solver and a recipient able to exit are two independently testable outcomes.

A trusted local publisher read the bank and submitted the root to the EVM. The separate `BankGate` replay put a contract in that role for three historical orders on a new private chain. It restricted validation to one enrolled genesis validator, a fixed deployment profile and a checked set of account changes.

#rationale("Price publication separately")[
  On the first 50-million-lamport fill in the separate LiteSVM run (`docs/notes/solana/HANDOFF.md`) the solver paid 61,328,320 lamports including account rent and a signature. At the test rate that cost 1,226,566,400,000,000 wei, leaving 23,433,600,000,000 wei from the quoted principal. Adding the actual checkpoint and relay bills turned the combined result into a loss of 337,304,274,633,577 wei. Those bills belonged to different actors. The example excludes deployment, off-chain work, capital costs, retries and the separately priced exit. The caller of an expiry also needs someone willing to pay rent.
]

In `solana_squared_e2e.rs`, `an_order_is_filled_once_or_expires` fills one order and expires another on the compiled Solana program. It can export their records. The separate test `the_escrow_settles_by_the_records`, ignored by default, runs the Lean executable `evm-order-escrow` on such records and also needs `evm-order-gate`. The SDK's `vault_order.rs` tests cover solver admission and the payer's book with supplied ledger observations.

== What a challenge window buys <ch10-challenge>

The strict forward policy and the recorded reverse expiry both demand destination evidence. The alternative Solana `Challenge` reservation lets the maker recover on origin time alone. This shifts the cost of unavailable evidence to the solver. In `InterchainRefund.lean` start with an open, unfilled order. Bound how far the origin clock can lead at a fill and how much further it can advance before relay. If the two bounds sum to at most grace plus challenge window plus one second, no schedule refunds a filled order (`refund_meets_no_fill`). One second more admits a losing schedule (`a_late_relay_loses`).

Take expiry 1000 and grace 600. A solver fills at destination time 900. At origin time 1601 the relay has yet to arrive. Paying the maker on that timer alone would refund a delivered order. The challenge rule splits the action in two (@fig-ch10-refund-sm). A request at 1601 with a challenge window of 600 bars a refund through 2201. A successful claim for a timely fill preempts the request. Otherwise the maker can finalize at 2202. On the native reservation both intervals use the same grace. The delay bound there must cover successful inclusion of the claim. Merely publishing an adapter record leaves the refund available.

#figure(
  diagram(
    spacing: (44pt, 30pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 106pt)[
      #set par(justify: false, leading: 0.42em)
      *`open`*\
      #text(size: 7.2pt)[origin escrow locked\ maker funds held]
    ],
    node((1, 0), fill: rgb("#fdf8f2"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`refundRequested(dl)`*\
      #text(size: 7.2pt)[challenge window open\ nothing released]
    ],
    node((2, 0), fill: rgb("#f6f2fa"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *`refundedToMaker`*\
      #text(size: 7.2pt)[terminal]
    ],
    node((0, 1), fill: rgb("#f5f8fc"), inset: 6pt, corner-radius: 4pt, width: 112pt, stroke: (paint: luma(90), thickness: 0.7pt, dash: "dashed"))[
      #set par(justify: false, leading: 0.42em)
      *Target-chain fill*\
      #text(size: 7.2pt)[target clock $<=$ `expiry`\ no earlier fill]
    ],
    node((1, 1), fill: rgb("#f3f7ee"), inset: 6pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *`settledToSolver`*\
      #text(size: 7.2pt)[solver paid\ on origin chain]
    ],
    node((2, 1), fill: rgb("#fcf6f6"), inset: 6pt, corner-radius: 4pt, width: 108pt)[
      #set par(justify: false, leading: 0.42em)
      *Refused (`none`)*\
      #text(size: 7.2pt)[too early or\ already settled]
    ],
    edge((0, 0), (1, 0), "->", label: text(size: 6.8pt)[request], label-side: left),
    edge((1, 0), (2, 0), "->", label: text(size: 6.8pt)[finalize], label-side: left),
    edge((0, 1), (1, 1), "->", stroke: (paint: rgb("#2f6b3c"), thickness: 0.8pt, dash: "dashed"), label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[relay then settle], label-side: right),
    edge((0, 0), (1, 1), "->", stroke: 0.8pt + rgb("#2f6b3c"), label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[settle], label-pos: 0.35, label-side: right),
    edge((1, 0), (1, 1), "->", stroke: 0.8pt + rgb("#2f6b3c"), label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[preempt], label-side: left),
    edge((1, 0), (2, 1), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 6.8pt, fill: rgb("#8a2424"))[early], label-pos: 0.6, label-side: left),
    edge((1, 1), (2, 1), "->", stroke: 0.75pt + rgb("#8a2424"), label: text(size: 6.8pt, fill: rgb("#8a2424"))[later], label-side: right),
  ),
  kind: image,
  supplement: [Figure],
  caption: [The asynchronous challenge model. Relaying a fill records it on the origin and blocks the refund. Settlement pays the solver. Without a recorded fill, finalization still has to wait until after the deadline.],
) <fig-ch10-refund-sm>

`async_2phase_refund_challenge_blocks_inflight_race` proves that early finalization fails, the delayed fill can settle during the window and finalization then fails at every later clock. The theorem supplies a successful sequence of steps. The network must still deliver it. Accounting for clock skew, target finality, publication, relay and inclusion is essential. Delay beyond the actual refund can leave a solver unpaid.

=== Conservation in the synchronous model

`stepInterchain` models all chains in one state. For a finite list of distinct chains and each asset separately, `multichain_value_conserved` gives

$ "chain reserves" + "Spine treasury" + "withdrawals" = "deposits". $

Each chain's note liability plus locked escrows equals its reserve. The Spine treasury covers its outbox. In this model target fill and origin refund exclude one another for the same intent. The shared state is a strong premise. The asynchronous example shows exactly which observation is missing on independent chains.

#example-box("A limit on a shared treasury")[
  Domain 2 deposits 1,000 units and domain 1 deposits 100. The treasury can afford a payment of 101, yet the domain 1 book rejects it. Its outflow is bounded by its own net deposits. The modeled verified-tip rule also rejects a zero tip root, a zero statements root or a false proof flag. With the backing and domain checks met, it can settle a passing tip immediately. Correct interpretation of the proof at a foreign boundary remains a separate obligation.
]

== Research in multi-hop lattice payments <ch10-ptlc>

Suppose Alice wants to route a payment to Dave through three liquidity providers. Each provider can pay on one network and recover on another. In this experiment the networks are labels on local escrows. A router needs a way to learn how to claim upstream as soon as its downstream payment completes. Publishing the same evidence at every hop would reveal the path.

A hash time-locked contract gives Dave a secret $r$ and locks each hop under $h = H(r)$. Dave reveals $r$ to claim and each router repeats it upstream. Given staggered timeouts and timely inclusion this works mechanically. The common hash lets an observer join every hop (@fig-ch10-three-designs).

A point time-locked contract (PTLC) uses a different statement at each hop. With an elliptic-curve adaptor a pre-signature becomes a signature when the holder adds $t_k$ for the point $T_k = t_k G$. A router with both signatures recovers $t_k$ by subtraction. Private offsets $t_k = t_(k+1) + delta_k$ link the claims. This hides the common hash, but a quantum adversary running Shor's algorithm could recover the scalars from the public points. #link(<appC-adaptors-ptlc>)[Appendix C.5] develops the adaptor abstraction.

=== Three pitfalls in moving to lattices

Use the syndrome $Y = A y mod q$ of a short vector $y$ (#link(<appC-mlwe-msis>)[Appendix C.2]). The following counterexamples in `PqPtlcUnboundedHops.lean` motivate the embedding.

+ *Additive offsets accumulate.* If $y_k = y_(k+1) + r_k$ with steps bounded by $B$, choosing every step $+B$ in one coordinate reaches $H B$. At $B=2^17$ and ceiling $2^20$, nine steps suffice to exceed the bound.
+ *Two values give a binary instance.* With all coordinates equal to $plus.minus B$, adding $B A bold(1)$ to $Y$ and multiplying by $(2B)^(-1) mod q$ yields $A b mod q$ for binary $b$. The original wide-witness hardness estimate no longer applies.
+ *Changing signs preserves magnitudes.* If only signs change, adjacent witnesses agree in absolute value at every position. For one independent pair of magnitudes uniform from 1 through $B$, agreement has probability $1 slash B$. This leak matters even after settlement.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let red = rgb("#8a2424")
    let blue = rgb("#1f4e78")
    let green = rgb("#2f6b3c")
    let chains = ("Solana", "Spine", "EVM", "Peer")

    // Panel A: HTLC
    content((2.35, 5.55), text(size: 8pt, weight: "bold")[HTLC with one hash everywhere])
    for (i, c) in chains.enumerate() {
      let y = 4.55 - i * 1.12
      rect((0.1, y - 0.38), (4.6, y + 0.38), radius: 0.08, fill: rgb("#fcf6f6"), stroke: 0.6pt + luma(90))
      content((0.85, y), text(size: 7.2pt, weight: "bold")[#c])
      content((3.05, y), text(font: "DejaVu Sans Mono", size: 6.9pt, fill: red)[h = 0x7c3e..a1])
    }
    line((4.75, 4.55), (4.75, 1.19), stroke: (paint: red, thickness: 0.9pt, dash: "dashed"))
    content((2.35, 0.45), box(width: 4.5cm, align(center, text(size: 6.9pt, fill: red)[equal $h$ (and later $r$) joins all four hops])))

    // Panel B: additive lattice PTLC
    let bx = 5.45
    content((bx + 2.3, 5.55), text(size: 8pt, weight: "bold")[Additive $y_k = y_(k+1) + r_k$])
    line((bx, 0.95), (bx + 4.7, 0.95), stroke: 0.6pt + luma(60))
    line((bx, 0.95), (bx, 5.1), stroke: 0.6pt + luma(60))
    for h in range(1, 10) {
      let x0 = bx + 0.18 + (h - 1) * 0.5
      let top = 0.95 + h * 0.43
      let col = if h > 8 { rgb("#e8b4b4") } else { rgb("#f3dede") }
      rect((x0, 0.95), (x0 + 0.36, top), fill: col, stroke: 0.5pt + red)
      content((x0 + 0.18, 0.72), text(size: 6.4pt)[#h])
    }
    line((bx, 0.95 + 8 * 0.43), (bx + 4.7, 0.95 + 8 * 0.43), stroke: (paint: red, thickness: 0.8pt, dash: "dashed"))
    content((bx + 1.25, 0.95 + 8 * 0.43 + 0.22), text(size: 6.6pt, fill: red)[$B_"max" = 2^(20)$])
    content((bx + 2.35, 0.3), text(size: 6.8pt)[hop count $H$, bar $= H dot 2^(17)$])

    // Panel C: Ring71 telescoping
    let cx = 10.9
    content((cx + 2.4, 5.55), text(size: 8pt, weight: "bold")[`Ring71` $s_k = s_(k+1) xor delta_k$])
    line((cx, 0.95), (cx + 4.8, 0.95), stroke: 0.6pt + luma(60))
    line((cx, 0.95), (cx, 5.1), stroke: 0.6pt + luma(60))
    for h in range(1, 10) {
      let x0 = cx + 0.18 + (h - 1) * 0.5
      rect((x0, 0.95), (x0 + 0.36, 0.95 + 0.43), fill: rgb("#e3f0e6"), stroke: 0.5pt + green)
      content((x0 + 0.18, 0.72), text(size: 6.4pt)[#if h == 9 [$H$] else [#h]])
    }
    line((cx, 0.95 + 0.43), (cx + 4.8, 0.95 + 0.43), stroke: (paint: green, thickness: 0.8pt, dash: "dashed"))
    content((cx + 2.4, 2.05), text(size: 6.8pt, fill: green)[$norm(y_k)_infinity <= 2^(17)$ for every $H$])
    content((cx + 2.4, 3.15), box(width: 4.5cm, align(center, text(size: 6.7pt)[fresh magnitudes $m_k (rho_k)$ and tail $u_k (rho_k)$ at every hop])))
    content((cx + 2.4, 0.3), text(size: 6.8pt)[norm independent of path length])
  }),
  kind: image,
  supplement: [Figure],
  caption: [The hashlock repeats one public value across four networks. In the middle, aligned additive steps of $2^17$ first exceed $2^20$ at step nine. On the right, only a sign key telescopes. Fresh magnitudes keep the same upper bound at every hop.],
) <fig-ch10-three-designs>

== How a lattice adaptor releases a witness

The experiment uses a two-party adaptor signature over $R_q = ZZ_(p_(61)) [X] slash Phi_(71)(X)$, the degree-70 prime-cyclotomic ring with $q = p_(61) = 2^(61) - 2^(54) + 1$ (#link(<appC-cyclotomics>)[Appendix C.1]). The public matrix is $A_"full" = [A_"left" | I_k] in R_q^(k times m)$ with $m = 2k + 4$. At `Standard128` the module rank is $k = 23$, so a witness is $m = 50$ ring elements, or $70 dot 50 = 3500$ integer coordinates. At `Everyday80` it is $k = 17$ and `2660` coordinates. The hard relation is $Y = A_"full" y$ with $norm(y)_infinity <= B_y = 2^(17)$.

For the rest of the example take `Standard128`. The signer's key is a short $s$ with $norm(s)_infinity <= eta_"sk" = 2^(17)$ and $"pk" = A_"full" s$. To pre-sign message $mu$ against statement $Y$, the signer samples a mask $r in [-gamma_1, gamma_1]^(3500)$ with $gamma_1 = 2^(36)$, forms the shifted commitment $w = A_"full" r + Y$, derives the Fiat–Shamir challenge $c$ from $("pk", mu, w)$, and sets $tilde(z) = r + c s$. The pre-signature is kept only if $tilde(z)$ obeys the tightened bound
$ norm(tilde(z))_infinity <= gamma_"pre" = gamma_1 - beta - B_y, quad beta = 2 norm(c)_1 eta_"sk". $
Anyone can pre-verify by recomputing $A_"full" tilde(z) - c dot "pk" + Y$ and checking the challenge. The holder of $y$ *adapts* with $z = tilde(z) + y$, which always satisfies $norm(z)_infinity <= gamma_"sig" = gamma_1 - beta$ and therefore verifies as an ordinary signature with no reference to $Y$. Once $z$ is public, anyone holding $tilde(z)$ *extracts* $y = z - tilde(z)$.

#example-box("Standard128 adaptor radii")[
  A `Standard128` challenge has $norm(c)_1 = 30 + 2 dot 11 = 52$ (thirty $plus.minus 1$ and eleven $plus.minus 2$ coefficients). Then
  $ beta = 2 dot 52 dot 2^(17) = "13,631,488", quad gamma_"sig" = 2^(36) - beta = "68,705,845,248", $
  $ gamma_"pre" = gamma_"sig" - 2^(17) = "68,705,714,176". $
  Adding any valid witness coordinate in $[-"131,072", "131,072"]$ to a coordinate of $tilde(z)$ inside $plus.minus gamma_"pre"$ lands inside $plus.minus gamma_"sig"$, so adaptation of a verified pre-signature with its matching witness stays in bounds. In the model, extraction with a shared commitment yields a difference of norm at most $gamma_"sig" + gamma_"pre"$. Equality to the intended witness relies on hardness of finding a short kernel vector at the corresponding difference bound.
]

The subtraction of $B_y$ prevents an observable failure. Imagine admitting a pre-signature coordinate equal to $gamma_1 - beta$. Adding a positive witness coordinate pushes it beyond the verification bound. Adding a small negative one keeps it inside. An observer who sees whether adaptation succeeds learns something about the witness. The tightened box reserves room for either sign.

#invariant-box(
  "Adaptor completeness, extraction and witness uniqueness",
  [In the integer matrix model with $q >= 4$, `pq_adaptor_adapt_completeness` uses a verified pre-signature, $gamma_"pre" + B_y <= gamma_"sig"$ and a valid short witness. `pq_adaptor_extract_sound` requires both verifications and a shared commitment. The Rust path's `extract_witness` checks the statement and the tighter $B_y$ bound. `pq_adaptor_sis_witness_uniqueness` turns two distinct short solutions into a nonzero short kernel vector. `pq_adaptor_presig_witness_independent` compares two bounded shifts in one scalar rejection trial. Its witness values do not enter the sampled expressions.],
  src: "Dsig/Crypto/RlweIpfeAndPqAdaptor.lean",
)

== A fixed witness bound at any path length

A 256-bit key carries the dependency between adjacent locks. Each hop independently draws the randomness that determines its magnitudes and remaining coordinates.

Number $H$ hops from 0 through $H-1$. The setup samples a final key $s_(H-1) in {0, 1}^(256)$, an independent seed $rho_k$ for each hop and a private uniform XOR mask $delta_k$ for each adjacent pair. Working backward gives
$ s_k = s_(k+1) xor delta_k, $
and each hop's witness is an embedding $y_k = "Embed"(s_k, rho_k)$. The seed $rho_k$ expands through `TurboSHAKE256` into 256 magnitudes $m_k [i] in [1, 2^(17)]$ and $3500 - 256 = 3244$ tail coordinates $u_k [t] in [-2^(17), 2^(17)]$. Coordinate $i < 256$ of $y_k$ is $+m_k [i]$ if bit $i$ of $s_k$ is set and $-m_k [i]$ otherwise. Every coordinate $t >= 256$ is $u_k [t]$. The design sends $(delta_k, rho_k)$ to router $B_k$ inside its onion layer. The local session holds a `PtlcOnionHopPayload` that redacts both fields in debug output and zeroizes them on drop.

Given those coordinate bounds, `ptlc_unbounded_hop_norm_const` proves $norm(y_k)_infinity <= 2^17$ and exact sign recovery at every hop, for arbitrary path length. Each payload magnitude is nonzero. The proof never sums the witnesses. Total proof size, work, collateral and elapsed time can all grow with path length.

#example-box("Byte-level telescoping on a four-hop route")[
  Follow the first key byte and the first witness coordinate. Bits are read least-significant first, so bit 0 of the first byte governs coordinate 0.

  #manual-table(
    (46pt, 108pt, 46pt, 62pt, 1fr),
    [*Hop $k$*], [*Key byte $s_k [0]$*], [*Mask $delta_k [0]$*], [*Magnitude $m_k [0]$*], [*Coordinate $y_k [0]$*],
    [3 (Dave)], [`0xB4` = `1011 0100`], [none], [`90,211`], [bit 0 is `0`, so $-"90,211"$],
    [2], [`0xEE` = `1110 1110`], [`0x5A`], [`3,874`], [bit 0 is `0`, so $-"3,874"$],
    [1], [`0xE1` = `1110 0001`], [`0x0F`], [`17,406`], [bit 0 is `1`, so $+"17,406"$],
    [0 (Alice)], [`0xD2` = `1101 0010`], [`0x33`], [`121,005`], [bit 0 is `0`, so $-"121,005"$],
  )

  Start with Dave's byte. XOR with `0x5A` to obtain `0xEE`, then with `0x0F` to obtain `0xE1`, then with `0x33` to obtain `0xD2`. The magnitudes are separate draws, all at most 131,072. Two fresh draws may coincide by chance.
]

For fixed $s_(k+1)$, XOR with a uniform secret mask gives a uniform $s_k$. The mask-to-key map is a bijection. With independent per-hop coins, `ptlc_post_settlement_prhl_zero_loss_256` pairs the modeled adjacent witnesses with two independent ones at zero loss. The observation consists of that witness pair. A router holding the mask, an observer comparing deadlines and amounts, or an operator retaining the entire session sees more. Independence of the model's coins is also a premise when interpreting a concrete generator.

=== Proving the hop link before forwarding

Before locking its outbound funds, router $B_k$ checks that the statement $Y_(k+1)$ it is about to lock against hides a short witness whose sign bits, XORed with $delta_k$ and embedded with $rho_k$, give a preimage of $Y_k$.

Because $B_k$ knows $(delta_k, rho_k)$, the magnitudes $m_k$ and the tail $u_k$ are public constants from its point of view, and $y_k$ becomes an *affine* function of the 256 unknown bits $s_(k+1)$. Coordinate $i$ equals $2 tilde(m)_i s_(k+1,i) - tilde(m)_i$ where $tilde(m)_i = plus.minus m_k [i]$ depending on $delta_k [i]$ (`ptlc_affine_hop_link_eq`). The downstream witness itself also decomposes affinely into bits. A sign coordinate $y_(k+1)[i] in [-2^(17), -1] union [1, 2^(17)]$ is written with one sign bit and 17 offset bits,
$ y_(k+1)[i] = (2^(17) + 1) s_i + sum_(j=0)^(16) 2^j e_(i,j) - 2^(17), $
which is nonzero, bounded by $2^(17)$, and has sign $s_i$ for every choice of bits (`ptlc_signed_bit_decomp_exact`). A tail coordinate uses 19 bits, $sum_(j=0)^(17) 2^j b_(t,j) + b_(t,18) - 2^(17)$, which always lies in $[-2^(17), 2^(17)]$ (`ptlc_tail_bit_decomp_exact`). No quadratic sign-times-magnitude gate is needed anywhere.

At `Standard128` this gives $N = 256 dot 18 + 3244 dot 19 = "66,244"$ witness bits, packed into $ceil(66244 slash 70) = 947$ ring elements. The verifier checks a `PtlcHopLinkProof` for a commitment to bits satisfying both linear relations. The Rust protocol uses a Module-LWE hiding commitment, masked ternary projections, trace checks and a Fiat–Shamir challenge. The transcript absorbs the hop context in @fig-ch10-hop-context so that a router can check the proof against its own session.

#figure(
  bitfield-ruler(
    (
      (22, [Domain tag], [ASCII label], rgb("#eef4fa")),
      (32, [Escrow identifier], [session, hop and statement], rgb("#fdf8f2")),
      (11, [Scope, hop], [3 fields], rgb("#f3f7ee")),
      (8, [Expiry], [u64 LE], rgb("#fcf6f6")),
    ),
    unit-name: "B",
  ),
  kind: image,
  supplement: [Figure],
  caption: [The 22-byte tag `DRG/PQ-PTLC/HOP-CTX/v1` precedes the escrow identifier. For the network label `evm`, a four-byte length, three label bytes and a four-byte hop index occupy 11 bytes. The eight-byte expiry field carries the hop's UTC deadline in seconds. The integers are little-endian. The transcript absorbs the 32-byte digest under `ptlc/hop-ctx`.],
) <fig-ch10-hop-context>

#invariant-box(
  "What a router can extract",
  [Assume $q >= 4$, both pre-signatures verify, the downstream signature verifies with the same commitment as its pre-signature, the link relation holds and the radii and coordinate bounds hold. Then `ptlc_atomic_extract_or_msis` gives an upstream adaptation with the correct extracted witness, or a nonzero kernel vector $v$ with $A v equiv 0$ and $norm(v)_infinity <= gamma_"sig" + gamma_"pre" + B_y$.

  The companion theorem takes a `VerifiedPtlcHopLink` containing bits and the two equations. Its context is a parameter. The equations do not check the transcript. Knowledge extraction from an accepted Rust proof and hardness of the associated Module-SIS problem remain assumptions at this boundary.],
  src: "Dsig/Crypto/PqPtlcUnboundedHops.lean",
)

== Forward locking and backward extraction

In the proposed route Alice's first lock allows router $B_0$ to verify its inbound pre-signature and hop link before committing outbound liquidity. Each router repeats the check. Dave adapts the last pre-signature. Each router then reads the published downstream signature, extracts the witness, recovers its sign key, applies the private XOR mask and rebuilds its own witness (@fig-ch10-ladder).

#figure(
  sequence-ladder(
    (
      ("Alice", "Solana", rgb("#eef4fa")),
      ([Router $B_0$], "Solana / Spine", rgb("#fdf8f2")),
      ([Router $B_1$], "Spine / EVM", rgb("#f6f2fa")),
      ([Router $B_2$], "EVM / peer", rgb("#fdf8f2")),
      ("Dave", "peer cohort", rgb("#f3f7ee")),
    ),
    (
      ("msg", 0, 1, [lock $Y_0$ on Solana], [$T_0 = T + 4 Delta$]),
      ("msg", 1, 2, [lock $Y_1$ on Spine], [after hop-link check]),
      ("msg", 2, 3, [lock $Y_2$ on EVM], [after hop-link check]),
      ("msg", 3, 4, [lock $Y_3$ on peer], [$T_3 = T + Delta$]),
      ("note", 4, [adapt $z_3 = tilde(z)_3 + y_3$]),
      ("msg", 4, 3, [publish $z_3$], [claims $B_2$'s lock]),
      ("note", 3, [$s_2 = s_3 xor delta_2$, rebuild $y_2$]),
      ("msg", 3, 2, [publish $z_2$ on EVM], [claims $B_1$'s lock]),
      ("msg", 2, 1, [publish $z_1$ on Spine], [claims $B_0$'s lock]),
      ("msg", 1, 0, [publish $z_0$ on Solana], [claims Alice's lock]),
    ),
    col-spacing: 3.2,
    row-step: 0.9,
  ),
  kind: image,
  supplement: [Figure],
  caption: [The four-hop protocol in the model. Each router needs its retained pre-signature and private payload to turn the downstream publication into an upstream claim. Timeouts decrease by $Delta$ per hop toward Dave.],
) <fig-ch10-ladder>

=== Timelocks and griefing bonds

A router needs time to observe a downstream claim and submit the upstream one. `PtlcEscrowTerms` compares UTC seconds. Each inbound expiry must be at least the outbound expiry plus the inbound `min_delta_sec`. Settlement requires a time strictly before every expiry. A hop can time out at equality. `PtlcNetworkClockSpec` converts a deadline to the first nominal slot starting at or after it. The deployment must allow for clock skew, observation and inclusion when choosing the delta.

A sender could tie up liquidity while watching the exchange rate and walk away if it moves adversely. Symmetric bonds put a price on that choice. At settlement each bond returns to its owner. At timeout principal and fee go upstream, and both bonds go downstream. A counterparty default sends all collateral upstream. These payout rules require an external way to establish default. `verify_conservation` checks the sum with overflow-checked 128-bit arithmetic. A caller computing default payouts must invoke that check separately.

#example-box("Four local escrows with staggered deadlines")[
  Assume three pool steps, zero explicit fee on each lock, base expiry $T = "10,000"$ UTC seconds, $Delta = 600$ seconds and two bonds per lock, each rounded up from 50 basis points of its principal.

  #manual-table(
    (28pt, 66pt, 70pt, 60pt, 44pt, 1fr),
    [*Hop*], [*Network*], [*Payer*], [*Principal*], [*Each bond*], [*Expiry (s)*],
    [0], [`solana`], [Alice], [`1,000,000`], [`5,000`], [$"10,000" + 4 dot 600 = "12,400"$],
    [1], [`spine`], [$B_0$ (pool 0)], [`999,400`], [`4,997`], [$"11,800"$],
    [2], [`evm`], [$B_1$ (pool 1)], [`998,100`], [`4,991`], [$"11,200"$],
    [3], [`local-peer`], [$B_2$ (pool 2)], [`997,300`], [`4,987`], [$"10,600"$],
  )

  The first pair satisfies $"12,400" = "11,800" + 600$. On settlement of hop 0, router $B_0$ receives 1,005,000 units including its returned bond and Alice recovers 5,000. On a timeout at hop 3, $B_2$ recovers 997,300 and Dave's side receives 9,974. These total 1,007,274, exactly the last hop's locked collateral. Conservation is checked in each lock's own units.
]

=== The coordinator's local commit

`setup_unbounded_ptlc_path_with_rng` receives every payer secret key in one process. Its output session contains the final witness and hop material. `execute_ptlc_path_backward` works on that session in three phases.

+ Check each lock, its terms, the current time and deadline ordering, the pre-signature and every required hop proof against its stored context.
+ Adapt and verify the final signature. Work backward, checking each rebuilt statement and recovered key. Stage the signatures, keys and conserving payouts in a buffer.
+ After all checks pass, install the staged results in the local hop states.

An error during the first two phases leaves the input hop states unchanged. Distributed execution still needs independent key custody, durable recovery after publication, enforceable locks on each host and delivery before the deadlines. The local commit cannot roll back a signature already accepted by a remote chain.

=== Clearing cycles

Three makers might respectively sell $a$ for $b$, $b$ for $c$ and $c$ for $a$. `detect_and_clear_conservation_cycles` searches the intent graph for directed simple cycles. A necessary condition for positive flows is that the product of minimum buys does not exceed the product of sells. Multiply the per-leg inequalities
$ f_(j+1) dot "sell"_j >= f_j dot "minBuy"_j $
around the ring and cancel the positive flows to see why. Integer rounding and capacity still matter. The coordinator checks the chosen flows and can exercise a closed PTLC ring with `settle_conservation_cycle_with_ptlc_ring`. Finding a cycle alone transfers no funds.

=== Releasing an inner product

A related Ring71 experiment asks what a payment may reveal. With inner-product functional encryption, a functional key for $w$ lets its holder recover $chevron.l w, x chevron.r$ from an encrypted $x$ by rounding on a grid of step $Delta = floor(q slash (2 d B_x B_w + 2))$. Here $d$ is the dimension and $B_x, B_w$ bound the two vectors' coordinates. `shipped_ipfe_profiles_noise_valid` checks the modeled recovery bounds. Issuing $d$ independent queries permits recovery of the entire vector by solving a linear system. The `QuerySubspaceGuard` tracks the rational span of issued queries and refuses to exceed a rank ceiling below $d$ or to admit a direction protected by the current query policy into the global or local span.

#spec-card(
  "Ring71 PTLC research interface",
  tag: "pq_ptlc / Standard128",
  purpose: [Exercise multi-hop adaptation with a path-independent witness bound.],
  inputs: [One descriptor and payer key per hop, adaptor parameters, hop-link proof parameters and fresh randomness.],
  outputs: [A local path session and a settlement report with adapted signatures, extracted keys and conserving payouts. Treat this material as private.],
  law: [Each embedded witness has infinity norm at most $2^17$. Extraction is conditional on the link equations and signature checks. The zero-loss comparison concerns the modeled pair of witnesses.],
  refusals: [Mismatched keys, invalid terms, expired or misordered deadlines, absent proof at an intermediate hop, proof inconsistent with its context, failed reconstruction or nonconserving payout.],
  proof: [`PqPtlcUnboundedHops.lean`, `RlweIpfeAndPqAdaptor.lean`, `dsig-dark-coord/src/pq_ptlc.rs`],
)

Return to Alice and Dave. Before releasing the maker's funds, identify the exact order and the authority for the winning fact. Before reporting a refund, find the account that actually received it. Before telling Dave he can spend, recover the note and check his remaining right. Each question can have a different answer after a process disappears.
