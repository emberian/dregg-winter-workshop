#import "_style.typ": *
#import "_diagrams.typ": *

#let dm(s) = text(font: "DejaVu Sans Mono", size: 6.5pt, s)

// Byte ruler with hand-set display widths, for frames whose small fields would vanish at true scale.
#let fixed-ruler(fields) = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let x = 0.0
  let h = 1.15
  content((0, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[0])
  for f in fields {
    let (w, lbl, sub, col, endu) = f
    rect((x, 0), (x + w, h), fill: col, stroke: 0.6pt + luma(60))
    content((x + w / 2, h * 0.63), text(size: 7.7pt, weight: "bold")[#lbl])
    content((x + w / 2, h * 0.24), text(size: 6.9pt, fill: luma(65))[#sub])
    x = x + w
    line((x, h), (x, h + 0.1), stroke: 0.45pt + luma(90))
    content((x, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[#endu])
  }
})

#show figure.caption: set par(justify: false)

= Shielded value and exchange <ch-dreggfi>

A buyer arrives with 250 units of quote currency and bids for two lots. Only one lot trades. The auction assigns 110 to the seller and returns 140 to the buyer. Now turn off the auction service. Can the seller still collect? Can the buyer spend 12 of the 140 on an inference worker? If the worker submits a claim at the very slot when the buyer may request a refund, what will either of them find after restarting?

DreggFi answers these questions in stages. A *commitment* fixes the contents of a note. A *proof* relates private inputs to proposed public effects. The host that controls the assets has to apply those effects once and keep the resulting claims backed. Finally, a returning wallet has to find its own output and establish that it is still available. We will follow the money through each stage, keeping track of who holds the keys, who sees the amounts and which ledger decides between competing claims.

== What a wallet owns

An encrypted balance in an indexed account table can still reveal which account changes on each payment. A shielded pool instead appends commitments to a Merkle tree. An owner proves knowledge of an opening and a path to an accepted root. A spend publishes a *nullifier*, a repeatable identifier derived from that input. The host records the nullifier, leaving the old commitment in the tree. This division of labor explains how a wallet can prove inclusion of a note that it spent yesterday.

=== The Solana note

The Solana `DRGPOOL5` format in `dreggference-wire/src/pool5.rs` fits each note commitment and each standard nullifier into a single permutation. Write $H$ for the first 32 bytes of TurboSHAKE256 with domain `0x1F`. Its rate is 136 bytes. With 135 bytes of data the domain and final padding bit share the last byte. The wire crate checks both preimage lengths at compile time.

$ "cm" &= H("DRGPN5\x01" || "asset"_32 || "amt"_8 || "owner"_32 || "appTag"_32 || "salt"_24), \
  "nf" &= H("DRGNF5\x01" || "sk"_32 || "cm"_32 || "idx"_8 || "poolScope"_32). $

The subscripts give byte widths, with integers in little-endian order. The second line takes 111 bytes. The leaf index distinguishes two copies of the same commitment. The scope is the Keccak-256 hash of `DRGPOOL5/SCOPE/v1` followed by the program ID, cluster genesis and pool ID. Reusing an opening in another deployment changes the nullifier. Each deployment still has to account for its own deposits.

#figure(
  kind: image,
  supplement: [Figure],
  bitfield-ruler((
    (7, [`tag`], [], rgb("#eaf0f6")),
    (32, [`asset_id`], [`asset`], rgb("#eef4fa")),
    (8, [`amt`], [], rgb("#f3f7ee")),
    (32, [`owner_root`], [`authority`], rgb("#fdf8f2")),
    (32, [`app_tag`], [`instrument`], rgb("#f6f2fa")),
    (24, [`salt`], [`blind`], rgb("#f1f5f9")),
  ), unit-name: "B", total-width-cm: 15.8),
  caption: [The six fields of a Solana Pool5 note fill 135 bytes before padding. The 32-byte commitment goes in the tree. The wallet needs the opening to spend.],
) <fig-pool5-note>

For a standard note the wallet computes
$ "pk_prf" &= H("DRGPOOL5/PK/v1" || "sk_spend"), \
  "owner_root" &= H("DRGOWN/v1" || "pk_prf" || "guardian_policy_root"). $
The standard JoinSplit witness supplies the spending secret and guardian policy root. Committing to a recovery policy leaves the implementation of recovery to the custody protocol. A fresh 24-byte salt blinds the note. A zero application tag selects an ordinary balance. A rolling order, a shielded PayWord channel and a public short lease each define their own tag and owner derivation. The ordinary spend rules require the zero tag on real inputs. This lets the wallet create an order that can subsequently be consumed only through a compatible rule, assuming binding hashes and correct checks on every enabled spend route.

#example-box("A buyer deposits 250 units")[
  Let `asset_id` be the 32-byte quote mint. Encode 250 as `fa 00 00 00 00 00 00 00`, add the buyer's owner root, a zero tag and a fresh salt, and hash the six fields of @fig-pool5-note. Suppose the commitment lands at index 23. The buyer records this position alongside the opening and pool identity. A later deposit with the same commitment at index 24 will have a different nullifier. A wallet scanning by commitment alone can therefore pick the wrong deposit.
]

The tree has four children per node and depth 12, hence $4^12 = 16 thin 777 thin 216$ positions. The 10,096-byte pool account holds a frontier, 208 recent roots and 64 checkpoints spaced 64 leaves apart. A wallet can keep proving against a recent root as new deposits arrive. A frontier suffices to append, while a wallet returning to an old leaf also needs a retained path or enough history to reconstruct one.

=== Asset identity and the EVM variant

On Solana the vault selects the native asset or a token mint. Inside the Cell accounting model in Chapter 3 the asset is the issuing Bushel's identifier. The `Pool5AssetRegistry` bridge registers a one-to-one correspondence between 64-bit identifiers and 32-byte pool assets. Its canonical derivation hashes `DRGPOOL5/BASSET/v1`, the scope and the little-endian identifier. Distinct classes must stay distinct through the mapping even if their proving keys change.

For each registered asset, `Pool5CellValuePort` checks the following equality with checked signed arithmetic. The Cell contributes positively when its balance falls.
$ sum "notes"_"in" + ("cell"_"before" - "cell"_"after") = sum "notes"_"out". $
For instance, a Cell releasing 10 and a note worth 15 can fund an output of 25 of the same asset. A 25-unit output of a different asset violates two separate equations. A salted port commitment binds the accounting statement to the joint turn. The host still controls admission, consumption and real custody.

The EVM vault uses `DRGPN5K`, a 32-byte asset and a big-endian 128-bit amount. The 143-byte preimage takes two Keccak-256 rate blocks. Its four-child `DRGQN5K` parent takes one. The wallet shares the spending-key, owner and standard nullifier derivations with the Solana family and supplies the EVM scope for the chain, vault and pool. A reader must choose its encoding before comparing commitments.

== Transfers, change and withdrawal

The number of outputs is a property of the particular proof statement. It determines which transfers fit in one proof and what a sponsor must check.

#manual-table((1.2fr, 0.82fr, 0.62fr, 2.2fr),
  [*Statement*], [*In / out*], [*Public words*], [*Use*],
  [Pool5 Spend], [2 / 3], [37], [Three commitments plus a possible public withdrawal and binding.],
  [Pool5 JoinSplit], [2 / 2], [42], [Payment or typed first output, standard second output, fee, withdrawal and two association links.],
  [EVM JoinSplit], [2 / 3], [44], [Three commitments in a 352-byte statement. The third slot can carry separate change.],
  [Consolidate], [8 / 1], [48], [Up to eight active same-asset inputs in the Lean circuit.],
)

The Solana JoinSplit uses one input root. Its flat depth-12 witness has 12,992 words, given by $4 thin 712 + 690 d$ at depth $d$. The banked circuit uses 13,410 words at that depth. Both expose the same 42 public words. The verifier, key digest and proof transcript have to agree on the compiled form. #link(<ch-compiler>)[Chapter 17] develops that distinction.

A zero-value dummy makes room for a one-note payment in a two-input statement. It carries a nullifier even though the circuit waives the membership requirement. Its leaf-index word has bit 63 set, an index no tree slot has, so its nullifier is never a live note's. In an ordinary send, fresh randomness avoids a public constant marking every dummy. The bilateral quote protocol below deliberately reuses a dummy across revisions of one order.

#counterexample-box(
  "The same 100 units in both input slots",
  [A proof that checked only paths and balance could open one 100-unit note twice and balance outputs of 150 and 50. Inserting the same key twice into a set records only one spend. JoinSplit requires `nf0 != nf1`. Consolidation examines all $binom(8, 2) = 28$ pairs, gating the comparison on both slots being active so that inactive padding can repeat.],
  src: "pool5_joinsplit.rs · PanZk/Pool/Pool5ConsolidateSlabEmit.lean",
)

=== What the relayer may choose

A fee payer can submit a proof without knowing the input keys. For the relayed JoinSplit the wallet hashes the recipient, relayer and target scope into a route and folds in the fee, public withdrawal and memo hash. Here `LE8` encodes an unsigned 64-bit integer.
$ "route" &= H("DRGJS5/ROUTE/v1" || "recipient" || "relayer" || "targetScope"), \
  "binding" &= H("DRGJS5/BIND/v1" || "route" || "LE8"("fee") || "LE8"("withdraw") || "memoHash"). $
The preimages take 111 and 94 bytes respectively. Each digest takes 32. The recipient and fee the host actually uses must reproduce the binding. An encrypted discovery memo helps the recipient recover an opening. Checking its hash authenticates the bytes if supplied. A missing memo can leave a valid payment undiscoverable.

An Osaka Anvil exercise makes the distinction tangible. Eight senders each funded two 100-wei inputs and assigned 80 and 70 to two recipients and 50 to a separate change wallet. The fixture kept a separate test credential for change. All 24 wallets found one note apiece, withdrew independently and then found no unspent notes. The vault ended empty. At rate 5, shared submission and publication averaged 4,681,552 gas per external payment. Including all three sets of exits raised the figure to 18,785,201. The denominator stays at 16 payments. The change wallet belongs to the sender. This local run omits the optional rank check. #link(<ch-browser>)[Chapter 19] follows the browser proof and delivery protocol.

== Checking spends across two trees

The Devnet daemon mirrors Solana's Pool5 tree and keeps a second tree of outputs settled on the Layerless Spine. `DirectL1` uses opcode 103 and accepts only Pool5 roots. A Spine JoinSplit can select either history. Both real inputs must open against the selected root. If a root belongs to both eligible histories, the request has to name the tree.

#example-box("Eleven held, eight wanted")[
  A wallet holds six units on Pool5 and five on the Spine. A request for eight fails even with zero fee. Neither tree supplies eight units under a single root. Likewise three notes of three under one root exceed the two-input limit for a payment of eight. A wallet can offer a plan using earlier transfers or consolidation where supported. After each step it must rescan the tree that actually received the outputs.
]

The daemon rejects duplicate nullifiers and those already in its local spent records. For a spend of Pool5 inputs on the Spine it also probes each on-chain nullifier account. The serving configuration enables this probe. A positive result returns HTTP 409 and an RPC error returns 502. Tests that disable the probe exercise only the local checks.

#figure(
  kind: image,
  supplement: [Figure],
  diagram(
    spacing: (24pt, 24pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#f1f5f9"), inset: 5.5pt, corner-radius: 4pt, width: 112pt)[
      #set par(justify: false, leading: 0.42em)
      *Join-split request*\
      #text(size: 7.0pt)[#dm("pool_root, nf0, nf1")\ route and PoI proofs]
    ],
    node((1, 0), fill: rgb("#eef4fa"), inset: 5.5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Pick input tree*\
      #text(size: 7.0pt)[which root history holds\ #dm("pool_root")? #dm("Pool5L1") or\ #dm("SpineLeafMirror")]
    ],
    node((2, 0), fill: rgb("#fdf8f2"), inset: 5.5pt, corner-radius: 4pt, width: 124pt)[
      #set par(justify: false, leading: 0.42em)
      *Unspent checks*\
      #text(size: 7.0pt)[(a) #dm("nf0 != nf1")\ (b) not cross-layer spent\ (c) not in #dm("spent_nullifiers")]
    ],
    node((2, 1), fill: rgb("#f6f2fa"), inset: 5.5pt, corner-radius: 4pt, width: 124pt)[
      #set par(justify: false, leading: 0.42em)
      *(d) On-chain probe*\
      #text(size: 7.0pt)[#dm("pool5_nullifier_pda") exists?\ yes $->$ 409, RPC error $->$ 502]
    ],
    node((0, 1), fill: rgb("#f3faf4"), inset: 5.5pt, corner-radius: 4pt, width: 118pt)[
      #set par(justify: false, leading: 0.42em)
      *Update mirror*\
      #text(size: 7.0pt)[append discovery pair\ record both spends\ save local ledger]
    ],
    node((1, 1), fill: rgb("#f3f7ee"), inset: 5.5pt, corner-radius: 4pt, width: 112pt)[
      #set par(justify: false, leading: 0.42em)
      *Two #dm("SpineBlock") lanes*\
      #text(size: 7.0pt)[lane 0 · #dm("nf0"), post-state\ lane 1 · #dm("nf1"), tagged digest]
    ],
    edge((0, 0), (1, 0), "->"),
    edge((1, 0), (2, 0), "->"),
    edge((2, 0), (2, 1), "->", label-side: left, label: text(size: 6.8pt)[L1 in,\ spine out]),
    edge((2, 1), (1, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[absent]),
    edge((1, 1), (0, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label: text(size: 6.8pt, fill: rgb("#2f6b3c"))[confirmed]),
  ),
  caption: [The daemon processing Pool5 inputs on the Spine. After the assertion transaction confirms, the daemon records the spends and outputs. The two records remain separate from the on-chain Pool5 accounts.],
) <fig-dual-tree>

The first lane commits to the outputs and memo hash alongside the first nullifier. The second binds that digest and both nullifiers. On confirmation the daemon saves the spends and output discovery pair. On restart it replays the nullifiers and checks that every cross-layer entry appears in the general spent set.

#counterexample-box(
  "Two writers with different records",
  [Let Alice settle a Pool5 input on the Spine. Imagine that she now presents a second spend directly to an independent Pool5 consumer. Which account would tell that consumer about the first spend? The daemon's ledger lives outside Pool5. A probe in the other direction can observe a prior spend on Solana, yet it acquires no lock against a later one. A system allowing both writers needs a common authority for spending or an exclusive handoff between them.],
  src: "dreggfi-devnetd.rs (revision 30062aeaf) · check_inputs_unspent · apply_joinsplit_outputs",
)

The Spine has a further interval between asserting a tip and finalizing it. The daemon tries an earlier finalization when it asserts again. A quiet market needs someone to act after the deadline and deal with open challenges. Claiming an outbox payment adds a proof and a funded submitter. #link(<ch-operations>)[Chapter 22] follows those obligations across restarts.

=== What a proof of innocence establishes

A proof of innocence (PoI) uses a curator's clean set and the gaps between sorted flagged indices. The first commits to pairs of deposit index and commitment under `DRGPOI/CLN/v1`. The second uses `DRGPOI/GAP/v1` for its endpoints. The daemon's `verify_joinsplit_request` requires two `Qrom128` association proofs in mode `Both`, one per input slot, against the current roots of the selected tree.

To prevent a prover from screening one note and spending another, both proofs for an input compute a common digest. Its 134-byte preimage includes the 14-byte tag, the eight-byte schema `0x504F493500000001` and a fresh salt.
$ H("DRGLINK/BUS/v1" || "schema"_8 || "cm"_32 || "idx"_8 || "scope"_32 || "dummy"_8 || "salt"_32). $
The daemon compares the 32-byte result to the corresponding JoinSplit link. The dummy flag binds the zero-value exception across both statements.

#example-box("A gap-exclusion witness for deposit 23")[
  The circuit compares the shifted index $"idx" + 1$, so that a sentinel `lo = 0` can bound a gap that starts below deposit 0. Suppose the flagged deposits are indices `16` and `39`. Their shifted values `17` and `40`, together with sentinels `0` and $2^(64) - 1$, give gap leaves `(0, 17)`, `(17, 40)`, and `(40, 2^64 - 1)`.

  Alice's deposit is at index `23`. She opens the gap leaf `(17, 40)` against the published gap root and the circuit checks $17 < 24 < 40$. She separately opens the clean leaf for `(23, cm)` against the clean root. Neither opening reveals `23` to the verifier. A user whose deposit was index `16` would need a gap with $"lo" < 17 < "hi"$, and no gap in the tree satisfies that, since `17` is itself an endpoint.
]

At depth 12 the association circuit uses 9,297 witness words and 18 public words. This check adds no fixed holding period. Its conclusion is relative to the curator's lists at the checked roots. A later change to a list can require a new proof. The choice of curator, completeness of screening and treatment of earlier transfers remain policy questions.

== Three ways to arrange an exchange <sec-exchange>

A bilateral quote gives two owners a precise pair of payments to approve. In a rolling order the maker sets limits and a solver chooses how much to trade. A batch auction has to choose among competing orders. These protocols differ in what the user commits to before going offline.

=== A quote that can outlive its maker

In the signed LiteSVM exercise `independent_rfq_d12`, Alice deposits 125 units of one Token-2022 asset and Bob deposits 300 of another. They agree to exchange 100 for 250. Each supplies a fresh invoice containing the incoming standard note and an order nullifier. The wallets bind both invoices, pool scope and inclusive deadline into a quote. Each owner approves a complete local review including that owner's real input and change, saves an encrypted backup and releases a separate JoinSplit proof.

The sponsor can stage the two proofs independently. Opcode 115 checks the pair against one pre-state, consumes both verified receipts, marks four nullifiers and appends four commitments atomically. Using the winning backup, an authenticated append position and the tree, Alice later withdraws 250 and 25 change. Bob withdraws 100 and 50 change. Both vault liabilities fall to zero.

Each issuer derives its order nullifier from the dummy slot. Revising the real funding leaves that order nullifier fixed. In a second run 208 deposits evicted the earlier root. Public prefix evidence restored the older proof's eligibility. After Alice's first revision traded with Bob's second, the other pairing failed even though both of its real inputs remained unused. Releasing a revised proof leaves earlier compatible revisions eligible until consumption or expiry. Staging alone reserves neither asset.

=== Rolling orders and atomic flash fills

A solver filling a `CoReceipt` can borrow the asset for sale from the pool and trade it for the asset owed. A 280-byte terms record binds the mints, quantity, floor schedule, expiry, minimum lot, receiving commitment, owner, optional predicate and context digests, and nonce. The application tag is their Keccak-256 digest under `DRGCOREC/v1`. For a declining floor over a positive interval $[t_0,t_1]$ with endpoints $a$ and $b$, the minimum delivery for selling $q$ of the original quantity $Q$ is

$ F(t) = a - floor(((a-b)(t-t_0))/(t_1-t_0)), quad m(q,t) = ceil((q F(t))/Q). $

The schedule uses the endpoint values outside that interval and the starting value for a zero-length interval. Rounding the partial price up protects the maker when a solver splits the sale. Each fill must take the entire remainder or meet `min_lot`.

#example-box("A partial fill at slot 1,060")[
  Maria offers 10,000 S for B. Her floor falls from 5,000 to 4,000 B between slots 1,000 and 1,100. The minimum lot is 1,000 S and expiry is slot 1,200. At slot 1,060 the full-order floor is 4,400 B. For 2,500 S the solver must deliver at least 1,100 B.

  Suppose the solver commits to 1,163 B. The program credits Maria the committed 1,163 and creates a remainder for 7,500 S under the same terms. Even 1,150 would fail settlement for this proof, despite exceeding the floor. The exact delivery is part of the statement. The proof makes no claim about how much the solver obtained elsewhere.
]

Instruction 99 checks the proof and scans the later instructions in the transaction for a matching settle instruction with the right solver, pool and lock. It consumes the input, creates a temporary 304-byte lock and transfers the sale quantity to the solver. Instruction 100 collects the committed buy amount, appends the blinded proceeds and any remainder and closes the lock. A failed settle rolls back the whole transaction. The solver still needs a viable route, fees and temporary rent. Before or at expiry the owner can compete by cancelling. After expiry the owner can reclaim. Opcode 101 uses the same nullifier as a fill of that note.

#figure(
  kind: image,
  supplement: [Figure],
  sequence-ladder(
    (
      ("Maker", "funded order", rgb("#eef4fa")),
      ("Solver", "one transaction", rgb("#f6f2fa")),
      ("Pool5", "asset vaults", rgb("#fdf8f2")),
      ("AMM", "example venue", rgb("#f3f7ee")),
    ),
    (
      ("msg", 0, 1, "1. Offer a partial fill", "terms and opening for the solver"),
      ("msg", 1, 2, "2. Begin · opcode 99", "bind 1,163 B and open lock"),
      ("msg", 2, 1, "3. Release 2,500 S", "settle instruction must follow"),
      ("msg", 1, 3, "4. Trade S for B", "solver chooses the route"),
      ("msg", 1, 2, "5. Settle · opcode 100", "collect 1,163 B and close lock"),
      ("msg", 2, 0, "6. Append maker commitments", "1,163 B proceeds and 7,500 S remainder"),
    ),
    col-spacing: 3.9,
    row-step: 0.94,
  ),
  caption: [A possible route for Maria's order. The maker can leave before the solver submits. The wallet also needs the openings and positions of the resulting notes.],
) <fig-flash-coreceipt-cow>

=== When the condition is an external payment

The daemon's `/v1/fiat/escrow` handler checks a funding JoinSplit whose first output matches the recomputed initial order commitment. It permits no public outflow and records both outputs in its Spine mirror. It also pins a committee digest. The configured committee decides which endorsements count. The development default uses two of three seats whose keys the daemon can create locally. That setup places all three keys under one operator.

The claim path checks the endorsed statement against parameters including server, time window, expected payment status, recipient IBAN hash and minimum amount. The claimant cannot appoint a new committee. A successful claim establishes acceptance under that configuration. The bank's handling of the payment and the independence of the endorsers require separate evidence.

== How a batch auction pays two strangers <sec-batch-auction>

The Dark CoW frequent batch auction gathers buyers and sellers into a single book. Orders whose limits permit trade can match each other directly, a coincidence of wants. Even a small batch needs explicit rules for the price, the allocation at a marginal limit and the fate of unused reserves.

=== Two ticks with different jobs

At each tick $t$, let $S(t)$ be the supply with ask at most $t$ and $D(t)$ the demand with bid at least $t$. Executable volume is $min(S(t),D(t))$. For positive volume the Rust `scan_histogram` chooses the first tick attaining the maximum. That is the *price* used to move quote currency. For the *dual* it chooses the first tick where supply covers the demand strictly above the tick. These choices can differ.

#example-box("Why the price is 2 and the dual is 5")[
  A lot contains 10 goods. At tick $t$ it costs $100 + 5t$ quote. The seller offers one lot at tick 2. The buyer bids for two at tick 5 and reserves $2(100 + 5 dot 5) = 250$. Ticks 2 through 5 all allow one trade. The first is 2, so one lot costs 110.

  At ticks 2 through 4, supply is one and demand strictly above the tick is two. At 5 that demand falls to zero. The dual is therefore 5. The seller is strictly inside the winning side of the dual and fills completely. The buyer sits at the margin and receives one of the two requested lots. The buyer gets 10 goods and 140 quote back. The seller gets 110 quote.
]

The certificate checks quantity limits, equal volume on each side and each participant's price limit. Relative to the dual, strictly winning orders fill completely and strictly losing orders receive zero. At the margin, earlier slots on the same side have priority. The verifier recomputes both ticks, the realized surplus, its dual upper bound and the salted book and fill commitments. A proof of optimal surplus alone can allow several dual values. In the teaching book in `dsig-v2/docs`, both 35 and 38 certify a surplus of 298. Only 35 satisfies the certificate's first-crossing rule.

The funded example runs `clear_ext5_fba` in `dsig-dark-coord`. It simulates three custodians in one process, using replicated shares over a 61-bit prime field and authentication in a degree-five extension. Admission, the 64-tick histogram scan and allocation operate on shares. The successful certificate discloses the *entire book*, including unfilled orders. Encrypted delivery to the resulting wallets protects a different part of the exchange. This experiment gives the host all three views and assumes agreement on message order.

=== From a certificate to a backed note

The book root binds the orders. To turn an allocation into spendable value, the host must also tie each slot to its owner, locked assets, deadline and discovery key. The SDK test `funded_pool5.rs` starts with two ordinary deposits in a local depth-12 Pool5 ledger. Each owner proves a spend into a reservation. The binding covers the scoped asset pair, batch, slot, order, market terms, reservation key, owner, directory, amounts and expiry. Changing the second expiry leaves *both* debits unapplied. Replacing a delivery key while retaining the same spending owner also fails.

#manual-table((0.56fr, 2fr, 2fr),
  [*Slot*], [*If clearing wins*], [*If the book disappears*],
  [6], [Move 10 goods and 250 quote into reservations. Consume four nullifiers including the dummies.], [Start from the same deposits, debit proofs and refund openings.],
  [7], [Settle one lot. Publish an encrypted goods and quote pair for each party, including a zero goods note for the seller.], [An early refund fails and appends nothing.],
  [8], [Both refund attempts fail because both reservations have been consumed.], [Clearing has expired. Each owner independently recovers the original reserve.],
  [Exit], [Buyer withdraws 10 goods and 140 quote. Seller reopens after buyer departure and withdraws 110 quote.], [Buyer withdraws 250 quote. Seller independently withdraws 10 goods.],
)

Each branch ends with zero liabilities in both assets. Replaying a withdrawal fails. The `Standard128` control used 1,158,520 proof bytes for the two debits, rising to 2,888,880 through the three withdrawals on the clearing branch. At 4,096 payload bytes per packet with separate uploads that is at least 708 packets. This counts native serialized proofs. A signed execution would also pay for framing, verification and state changes.

How little can the wallet keep for the timeout branch? The refund opening is 120 raw bytes. It holds a 32-byte reservation key, 32-byte owner, two 64-bit holdings, 64-bit expiry and independent 32-byte salt. The host retains a shared clearing digest and a live commitment for each key. Clearing can reconstruct its own opening without the refund salts. Refund can proceed without the limit, book salt, other orders or committee. Either path consumes the same live keys. The first refund prevents a later complete clear and preserves the other owner's individual right.

There are two limits to the funding claim. First, admission reveals the reserved asset and amount. The local host sees the allocations and constructs the notes. A proof of private issuance would have to constrain that conversion. Second, the test uses synthetic wallet credentials, a local clock and an authoritative in-memory ledger. A durable host must couple reserve consumption, issuance and delivery availability in one decision, with capacity for refunds and backing in the actual token vaults.

=== A separate algebra for encrypted curves

The threshold RLWE construction studied in `GaloisRingRlweFba.lean` asks how an auction could reconstruct aggregates using power-of-two arithmetic. Working modulo $2^128$ makes wraparound convenient and interpolation delicate. With evaluation points 1 and 3, Lagrange interpolation needs the inverse of 2, which does not exist in this ring.

Pass to $"GR"(2^128, 5) = ZZ_(2^128)[Y] slash (Y^5 + Y^2 + 1)$ (#link(<appC-galois-rings>)[Appendix C.6]). A ring element is a unit precisely when its image modulo 2 is nonzero in $"GF"(32)$. Choose points reducing to the 31 distinct nonzero elements of that field. Every pairwise difference is then a unit. With enough shares for the polynomial degree, Shamir reconstruction works exactly. Hensel lifting computes the necessary inverses. The update $u <- u(2-a u)$ squares the error $1-a u$ and doubles the number of correct bits at each step.

#example-box([Hensel lifting the inverse of 3 to modulus $2^8$])[
  Start with $u_0 = 1$, since $3 dot 1 equiv 1 mod 2$. One step gives $u_1 = 1 dot (2 - 3) = -1 equiv 3 mod 4$, and indeed $3 dot 3 = 9 equiv 1 mod 4$. The next gives $u_2 = 3 dot (2 - 9) = -21 equiv 11 mod 16$, and $3 dot 11 = 33 equiv 1 mod 16$. The third gives $u_3 = 11 dot (2 - 33) = -341 equiv 171 mod 256$, and $3 dot 171 = 513 = 2 dot 256 + 1$. Three steps reach $2^8$ and four more reach $2^(128)$. In the Galois ring the same iteration runs with $a$ and $u$ as polynomials of degree at most four in $Y$.
]

For $M$ traders, encode each order as a step curve $v_(i,k) = b_(i,k) a_i$ across price buckets $k$. Each $b_(i,k)$ is a bit. A seller willing at one tick must remain willing at higher ticks, so $b_(i,k) <= b_(i,k+1)$. Buyers obey the reverse inequality. With $a_i <= "balance"_i <= B_"max"$ and $M B_"max" < 2^48$, the aggregate is monotone and stays within 48 bits. The bound counts traders, since all of them might contribute in one bucket.

#figure(
  kind: image,
  supplement: [Figure],
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let ox = 0.4
    let oy = 0.6
    let sx = 1.6
    let sy = 0.028
    // axes
    line((ox, oy), (ox + 6 * sx + 0.5, oy), stroke: 0.7pt + luma(40), mark: (end: ">", fill: luma(40)))
    line((ox, oy), (ox, oy + 4.9), stroke: 0.7pt + luma(40), mark: (end: ">", fill: luma(40)))
    content((ox + 6 * sx + 0.3, oy - 0.42), text(size: 7.2pt)[bucket $k$])
    content((ox + 0.1, oy + 5.15), anchor: "west", text(size: 7.2pt)[aggregate quantity])
    for k in range(0, 6) {
      let x = ox + (k + 0.5) * sx
      line((x, oy - 0.08), (x, oy + 0.08), stroke: 0.5pt + luma(60))
      content((x, oy - 0.32), text(size: 7pt)[#k])
    }
    let dem = (150, 130, 100, 60, 40, 20)
    let sup = (10, 30, 70, 110, 130, 150)
    for (curve, col) in ((dem, rgb("#1f4e78")), (sup, rgb("#7a4b1e"))) {
      for k in range(0, 6) {
        let x0 = ox + k * sx
        let x1 = x0 + sx
        line((x0, oy + curve.at(k) * sy), (x1, oy + curve.at(k) * sy), stroke: 1.2pt + col)
        if k < 5 {
          line((x1, oy + curve.at(k) * sy), (x1, oy + curve.at(k + 1) * sy), stroke: 1.2pt + col)
        }
      }
    }
    let xc = ox + 3 * sx
    line((xc, oy), (xc, oy + 4.55), stroke: (paint: rgb("#2f6b3c"), thickness: 0.8pt, dash: "dashed"))
    content((xc, oy + 4.75), text(size: 7.2pt, fill: rgb("#2f6b3c"))[supply overtakes demand])
    content((ox + 0.15, oy + 150 * sy + 0.25), anchor: "west", text(size: 7.0pt, fill: rgb("#1f4e78"))[buy aggregate])
    content((ox + 0.15, oy + 10 * sy + 0.25), anchor: "west", text(size: 7.0pt, fill: rgb("#7a4b1e"))[sell aggregate])
    // annotation panel outside the plot
    rect((10.6, 1.2), (15.6, 4.6), radius: 0.1, fill: rgb("#fdf9f3"), stroke: 0.55pt + rgb("#7a4b1e"))
    content((13.1, 2.9), box(width: 4.7cm, {
      set par(justify: false, leading: 0.5em)
      set text(size: 7.0pt)
      [*One sell order*, #dm("amt = 40")\
       #dm("bits 0 0 1 1 1 1") accepted,\
       contributes #dm("0 0 40 40 40 40").\
       \
       #dm("bits 0 1 0 1 1 1") refused\
       $b_1 and not b_2 = 1$ violates\
       the monotone gate.]
    }))
  }),
  caption: [Six price buckets. At bucket 2, supply of 70 meets demand of 100, allowing 70 trades. At bucket 3 supply reaches 110 while demand falls to 60. The jump past demand need not be the price of maximum volume.],
) <fig-step-curves>

A broader optimization model admits constant-product liquidity pools. For a pool with reserves $R_1,R_2$, fee factors $n,d$ and positive dual prices $nu_1,nu_2$, an integer witness satisfying $n s^2 <= d nu_1 nu_2 R_1 R_2$ can bound a square-root term from below. Because the root is subtracted, this gives an upper bound on the corresponding dual contribution. The proof also checks the trade direction and fee conditions.

After scaling by a common positive denominator $D$, let $U$ be the resulting upper bound and $u$ the utility of a feasible candidate. If $U-D u <= D epsilon$, every feasible competitor improves on $u$ by at most $epsilon$. This is the implication in `farkas_cert_global_gap_sound`. The two-order experiment above uses the discrete certificate and no AMM. A reader can check both its 110-unit consideration and its three-tick surplus using integers alone.

== A worker's last payment

Return to the moment just after clearing, before the buyer withdraws the 140 quote units. To buy a service metered in small increments, the buyer can reserve an amount once and release cumulative vouchers. A worker can check the latest voucher before deciding whether to do more work. For that decision the worker needs the agreed price, the funded capacity and the amount already collected.

=== Counting ticks

A PayWord chain starts at a secret $x_0$ and iterates a domain-specific hash $G$ to obtain $x_n$. The payer commits to $x_n$ and reveals $x_(n-k)$ at tick $k$. A payee at tick $j < k$ hashes the new word $k-j$ times to check it against the previous word. If the payer stops, the payee retains evidence for the latest cumulative amount. If the payee has already collected through tick $j$, an incremental settlement can collect only the difference.

#figure(
  kind: image,
  supplement: [Figure],
  fixed-ruler((
    (2.2, [`magic`], [DTIK0001 · 8 B], rgb("#eaf0f6"), 8),
    (4.3, [`tab_id`], [32 B], rgb("#eef4fa"), 40),
    (4.3, [`allowance_id`], [32 B], rgb("#fdf8f2"), 72),
    (1.4, [`tick`], [u32 LE], rgb("#f3f7ee"), 76),
    (3.6, [`preimage`], [$x_(n-k)$ (32 B)], rgb("#f6f2fa"), 108),
  )),
  caption: [The 108-byte tick frame. The allowance identifies the applicable terms. Settlement can also need a Merkle segment, a note opening or a proof, depending on where the funds are held.],
) <fig-dtik-frame>

The public tab hashes `DTABPW01`, tab ID, chain ID and the word with Keccak-256. The shielded PayWord path uses the 12-round hash $H$ over `DRGPW12\x01`, the channel domain and the word. Its domain commits to maximum ticks, unit price, expiry and the two owner roots. The application tag then commits to that domain and the chain anchor under `DRGPAYW/v1`. Deriving the domain first avoids a circular dependence on the anchor.

A worker recovering from a journal must distinguish the greatest voucher accepted from the greatest voucher already collected. A compacted voucher can span several permitted settlement steps. The worker restores the settled frontier and checks the remaining chain in bounded segments. Compact storage still leaves hashing work proportional to the unclaimed distance.

=== Shielded settlement under opcode 102

The payer generated the chain and knows every preimage. If knowledge of any valid word sufficed to settle, the payer could choose tick one after receiving five ticks of work. The 26-public-word settlement proof therefore requires the payee's owner authorization for any positive claim, mode 0. The payer's refund authorization selects tick zero, mode 1, which the host permits starting at expiry. Both derive the same channel nullifier. A positive claim remains eligible at expiry, so the first successful close wins.

The default proof supports up to 16 ticks. For unit price $p$, capacity $n$ and claimed tick $k$, the payee receives $k p$ and the buyer recovers $(n-k)p$. The proof uses a zero commitment for an absent output. Only positive notes are appended. A buyer with the original channel opening can try each admissible tick to reconstruct a positive refund against an authenticated commitment, even if the encrypted memo is unreadable. The buyer must still check the channel spend, the actual output's inclusion and the output's own spent status.

A sponsor can resume a saved proof package and encrypted deliveries without the note witness. It needs a compatible frozen key, journal and funded fee payer. The depth-12 PayWord key payload is 2,810,064 bytes, beyond the SBF verifier's 2,790,000-byte threshold for hashing two ordered halves separately. A proof built with the ordinary single host digest can verify locally and fail on the program. In the Devnet snapshot at slot 533,534,691, the direct flash-fill key matched a frozen registration. The private spend, PayWord and direct JoinSplit routes lacked matching registrations there. The following purchase and signed bank exercises use local deployments.

#block(breakable: false)[
#example-box("One verified token after the auction")[
  The registered Bonsai purchase in `verified_purchase` uses the same 140-unit buyer allocation. In this run `auction()` takes externally backed holdings on trust. The separate `backed_auction()` regression above tests the two Pool5 debits. The distinction matters because obtaining a certificate and issuing a note on a local ledger can succeed even if no external vault has received the funds.

  At four ticks of three, the buyer reserves 12 and receives 128 change. A spending limit of 20 bounds the reservation. The balance comes from the recovered 140-unit note. After the buyer verifies one token and releases one payment, the worker collects 3 and the buyer recovers 9. The vault falls from 250 to 247 on withdrawal. It still owes 110 to the seller and $128 + 9 = 137$ to the buyer.
]
]

The worker's collector reopened from its journal, channel opening and funded ledger, checking the expected tick and an independently retained ledger digest. It retained the randomized claim once. A separate exit process used the exit directory and a 72-byte authority record. After interruption just past the wallet's acknowledgment, retries reproduced the same terminal digests and bill. A second run exhausted a one-tick lease costing 11 and left 129 change with no refund. The idle control rejected refund at slot 499 and accepted at 500.

The buyer can inspect the resulting ledger after the worker leaves. That test assumes a single writer ordering one directory. Copying an earlier directory can fork its history. Fixture keys and a retained digest suffice to check this local execution. Independent service custody and a current bank observation still require their own arrangements. #link(<ch-purchase>)[Chapter 21] develops the link between verified work, acknowledgment and payment.

=== A public close under opcode 116

For a short lease, the parties can make a different disclosure choice *before funding*. Opcode 116 exposes the asset, funding position, terms, tick, owner roots and output openings. It uses a distinct application tag. An existing private channel cannot switch to this mode. The worker commits to a Merkle tree with one independent authorization for each possible final tick, up to 16. The buyer supplies a separate timeout commitment. Both participants derive the same note and the worker checks the actual deposit and backing.

The worker stops service, persists the final tick and opens just that tick's lock. Anyone holding the resulting packet can submit the close. Releasing two openings would let the first successful submission choose the amount. The buyer can separately open the timeout lock from expiry. Neither operation requires a spending key for the output notes.

#example-box("Two histories at slot 500")[
  Fund a Token-2022 lease at 1,000 units per tick for 12 ticks. At slot 500 the worker holds a valid voucher for five and the buyer is eligible for timeout. Run the two transactions on separate copies of the same funded bank. Let $i$ be the first free position.

  #manual-table((1.3fr, 1.3fr, 1.3fr),
    [*Winning close*], [*Worker*], [*Buyer*],
    [Five ticks], [5,000 at $i$], [7,000 at $i+1$],
    [Timeout], [No output], [12,000 at $i$],
    [Full use, by rule], [12,000 at $i$], [No output],
  )

  In the original experiment the entire 152-byte spent marker matched across the first two histories. Even knowing the first free index could not tell a worker whether it earned 5,000 or zero. The pool roots differed. The ambiguity was in the record available to this reader.
]

The revised program uses the last seven bytes of the same account for a typed receipt. The first 145 bytes still agree across the two histories. Bytes 145 and 146 carry opcode 116 and version 1. Byte 147 holds the tick, with zero denoting timeout. Bytes 148 through 151 give the actual first insertion index as little-endian `u32`. Ordinary nullifiers and shielded closes retain zero padding. An all-zero tail conveys no public outcome. Preserve the original account bytes because the generic packer clears the tail.

Why store the position? A third fork inserted an identical candidate note just before the real close. A search by commitment would find the earlier copy. The program takes the index returned by insertion, writes worker before buyer, suppresses zero amounts and attaches the receipt in the same transaction. Submitting both closes in one transaction caused the second instruction to fail and rolled back the marker, tree and vault together. A single free position still cannot hold a partial close with two positive outputs.

=== What remains after the sponsor disappears

A returning wallet retains its lease and funding index. Given an independently authenticated bank, it checks the live marker's program owner, derived address, deployment and lease binding. `ClosedLease::observe` then identifies the outcome. Using a current tree, `locate` checks the outputs at the indicated positions. If the wallet has the preceding tree and missed only this close, `restore_tree` can reproduce the append and compare its root to the accepted one. Missing unrelated appends require more history.

`ClosedLease::spendable` additionally checks ownership and requires evidence that the new output nullifier is absent at the selected bank. Unknown status leaves the balance unresolved. A subsequent withdrawal leaves the note in the tree. The test reopens each wallet at that point and refuses to count the same credit twice.

#manual-table((2.35fr, 0.8fr, 1fr, 1.1fr),
  [*Signed LiteSVM operation*], [*Packets*], [*Bytes*], [*Compute units*],
  [Collect five ticks], [1], [1,904], [381,370],
  [Worker withdraws 5,000], [75], [287,323], [30,608,950],
  [Buyer withdraws 7,000], [73], [281,326], [30,542,622],
  [Alternative timeout], [1], [1,904], [236,027],
  [Buyer withdraws 12,000], [74], [282,184], [30,519,916],
)

Both branches reached zero liability using fresh wallets and sponsors after the close packets were discarded. The split and both exits took 149 packets and 61,532,942 compute units. The public close alone cost one packet under the local 4 KiB v1 limit, exceeding the legacy packet budget. These figures from `solana-short-close.md` exclude funding and verifier registration. Each branch retained 1,422,400 lamports of marker rent. The largest temporary exit stage locked 1,516,451,120 lamports. Pricing just the close would omit almost the entire cost of getting both parties out.

The recovery criterion in `DurableEffect.lean` explains the progression. Fix the reader, the retained data and the questions it may ask. For any histories that look identical to that reader, each question must have the same answer and at least one witness usable across *all* those histories. For this fixed lease the tick determines the split. The tick and first position determine the output locations. Even their exact encoding cannot determine whether a later withdrawal spent the note.

`ShortReceipt.lean` extends the argument to admitted lease lengths, prices and depth-12 positions. It proves the encoding and admission rules, conservation, position bounds and recovery given the authenticated prefix and lease. The implementation comparison checked 30,464 observations, admitting 9,408, and separately ran 6,912 wallet checks with absent, spent and unknown markers. The proof concerns the Lean definitions. The comparison exercises the Rust writer and SDK reader on those cases. Both rely on the selected bank for the underlying facts.

== Public balances and the last credit

A `DRGTAB01` model tab associates one worker with a public escrow. The claim takes the creator royalty first, then applies the treasury rate to the remainder. For a claim of 1,000,000 units with a 5% royalty and the default 15% treasury fee, the creator receives 50,000, the treasury 142,500 and the worker 807,500. A payment in `$DREGG` waives the treasury fee, leaving the worker 950,000. When an eligible active operator bond has automatic compounding enabled, the worker share goes to the bond vault.

The `UserVault` alternative holds one balance in a 192-byte account. Each payee can have a separate 200-byte `PayChannel` with a Merkle-indexed chain segment and a monotonically allocated channel ID. A signed payee release or settlement at the cap can close it immediately. An owner's request instead starts a 4,320-slot grace period for collection.

A loopback relay exercise bought 100 allowances against one such channel and restarted the registry before settlement. The relay collected 850,000 lamports in one claim and paid a 5,000 fee. Repeating collection credited zero. A 101st connection broke after its header. During close grace the relay recovered another 3,500 net and the vault released 270,000 of unused reserves. The bill was for the allowance. Knowing how much the buyer released tells us little about how much computation finished.

=== When two roles name the same account

A payout can balance on paper and still overflow at its destination. Suppose a wallet has room for ten more units and both the target payment of eight and a callback credit of five name it. Checking each against the starting balance accepts both. Staging the first leaves room for two, so the joint transition must refuse.

In `AtomicPayouts.lean` each key represents a particular owner, asset and accounting role such as escrow or wallet. For every key $k$, staging succeeds with remaining capacity $r'(k)$ exactly when
$ r(k) = r'(k) + sum_(i : k_i = k) a_i. $
This makes reordering and coalescing credits harmless. The final authorization gate can reject the entire candidate without changing the starting state. The comparison in `scripts/check-payouts` matched the Rust portal on 864 cases, including 170 accepts and 694 refusals. The model assumes stable state and exclusive commit. Once a remote host has applied a payout, restoring a local snapshot cannot undo it.

=== Which payment did the record identify?

The same question arises when the intended payee lives on another chain. An EVM target fill records a consumed key. A returning origin reader may need all 32 bytes of the winning Solana payout address. Two possible winners can share the low 160 bits while differing in the high 96. A filled bit plus the shortened address gives one observation for two different entitlements. The reader needs evidence binding the complete payout to the accepted fill.

The reverse direction has its own trap. In the Agave slot-5 example, changing only the last nonce byte of the 376-byte packed order changed the intent and outcome account. The 48-byte bus value stayed identical. That fixture derives it from the deployment, target scope and a prefix of the invoice pin. To identify the original approval the wallet can compare the complete order embedded in `DRGPAY02`. Linking an originating Powercall also requires retaining its actual handle and comparing the request commitment derived from independently approved fields. #link(<ch-foreign>)[Chapter 20] follows that evidence across hosts.

What a reader can reconstruct depends on the history it keeps. In the local Osaka experiment in `placement-effects.md` a fill bundle already authenticated a branch of the vault storage trie. The publication supplied a candidate timestamp. Re-encoding the missing 40-byte leaf and checking its hash against that branch recovered the timestamp with zero additional witness bytes. A one-second change failed even though it still met the age test. A separate absence query needed another 69 bytes. In the Agave control, omitting any one of eleven account changes prevented reconstruction of the selected bank delta.

Whether a participant can safely forget a record depends on the next action. An auction refund can survive the loss of the book, a short lease close can survive the loss of its transaction packet, and an old application receipt can survive the process that produced it. In each case the surviving participant needs a way to authenticate the particular right and ask the current host whether it has already been used.
