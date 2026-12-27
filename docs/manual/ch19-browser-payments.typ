#import "_style.typ": *

= Browser payments and independent exits <ch-browser>

Mira gives Jo her public wallet descriptor and closes her browser. Jo spends two 100-wei notes, paying Kit 80, Mira 70 and Sol 50. Jo closes the wallet before a relay submits the payment. Mira kept no invoice, note opening or proof. With her credential and the vault's public history, how can she recognize the 70 and withdraw it after the relay disappears?

The browser prover this chapter describes, `dreggference-p3`, was removed from the workshop on 2026-12-22 and can be read at revision `818992368`. The Lean verifier and its theorems remain.

In the recorded experiments Chrome ran the wallet and direct Plonky3 prover in WebAssembly. Lean generated the EVM verifier and vault for Osaka Anvil. The `DirectP3Lab` fixtures pinned the delivery router to chain ID 31337. The following walkthrough uses those local runs, with synthetic credentials and test wei.

== The bytes Jo authorizes

The EVM variant of #link(<ch-pool5>)[Pool5] keeps the ownership and nullifier derivations. Its note commitment hashes a 143-byte preimage with Keccak-256. The seven bytes `DRGPN5K` precede a 32-byte asset, a 16-byte big-endian amount, a 32-byte owner root, a 32-byte application tag and a fresh 24-byte note salt. The vault uses Keccak-256 for its four-child tree too. The EVM join-split has two inputs and three output slots.

Jo's wallet checks each 1,728-byte descriptor and matches the output owner to it. Jo must still authenticate the descriptor's source. Anyone can generate their own. For each slot the wallet seals the pool scope, action kind and complete note preimage inside a `DRGDISC2` envelope using ML-KEM-1024 and the SDK's TurboSHAKE encrypt-then-MAC construction. The `DRGUMEM1` header plus three ordered 2,126-byte envelopes gives a 6,386-byte memo. The prepared withdrawals below also use it. A full cash-out has an empty-memo option.

#manual-table((1fr, 2.15fr, 2.45fr),
  [*Bytes*], [*Public statement*], [*Meaning for this transfer*],
  [0–63], [Pool scope and input root], [Chain, vault and pool identity, then a published tree root],
  [64–127], [Two nullifiers], [The inputs Jo will consume],
  [128–223], [Three commitments in slot order], [Kit, Mira and Sol each receive an opening through the memo],
  [224–319], [Public asset, amount and destination], [Zero public withdrawal and zero address],
  [320–351], [Keccak-256 of the memo], [Commits to the exact ciphertext bytes],
)

The proof takes all eleven 32-byte words. The router publishes the 352-byte statement and memo as one 6,738-byte field, occupying 6,816 bytes with ABI framing. To reproduce the vault's spend digest, prefix the fields with `DRGPOOL5/EVM/SPEND/v1`, pack the amount and address into 16 and 20 bytes respectively and hash with Keccak-256. The router rejects nonzero high padding before packing.

#rationale("What a delivery receipt promises")[
  For a transfer both `spendDelivered` and `spendDeliveredViaBook` require the encrypted memo. The router checks its length, header and hash, verifies the proof and calls the vault. Only then does it emit the statement and ciphertext together. A revert undoes the whole operation. A dishonest sender can still commit to unreadable ciphertext. Mira needs a successful opening and an exact match to her slot before acknowledging delivery.
]

#pagebreak(weak: true)

== Recovering a spendable balance

Supply the restored wallet with the intended chain, pinned vault and router addresses, deployment block and complete history. One scan finds historical deliveries, including notes already used. A balance combines four checks at one observed block.

+ *Fix the view.* Read the chain ID, block number, block hash, vault scope, published root and leaf count. Scan through that block even if a new head arrives. Reject a changed chain ID or original block hash before returning.
+ *Reconstruct the public events.* Check the router's ABI framing, both digests and scope. Match each delivery to that transaction's `ShieldedSpend` and `SpendMemo`, including both nullifiers and the public withdrawal terms. Match the preceding `NoteInserted` records in reverse slot order to recover each nonzero commitment's actual insertion index.
+ *Open locally.* The wallet tries the envelopes and keeps positive standard notes for its own owner root and scope. Recompute the commitment and compare it with the exact slot in this statement. An unreadable envelope can be skipped. Broken public framing, a digest mismatch or inconsistent history aborts the scan.
+ *Check membership and consumption.* Retain indices inside the published prefix. Collect both nullifiers from each private spend and the nullifier from each flash co-receipt settlement or origin escrow. Custody derives each index-dependent nullifier and checks it against the entire public list locally. Rebuild the published tree and verify the membership paths, checking the root even when no spendable candidate survives in a nonempty tree.

#example-box("Mira's index")[
  Jo's two deposits occupy leaves 0 and 1. The payments occupy 2, 3 and 4. Mira's envelope occupies slot 1, so her note commitment must equal bytes 160–191 of the statement. Her nullifier uses leaf index 3. Another funded copy at index 9 has a different nullifier. Deduplicating by commitment could make a real balance disappear.
]

Jo's spend consumes both nullifiers immediately. In this deferred-publication run the new leaves await `commitRoot()`, which anyone may call. After publication, Mira can supply the returned path and index as one real input and a zero-value dummy as the other. Her exit creates three zero-value outputs and authorizes a public withdrawal of 70 to her chosen address. The vault pays in the spend transaction. The next root publication can follow later.

The balance scan requests the same public history for an owner and a stranger. Local work can still affect timing. The published root authenticates the commitment prefix. The vault exposes no corresponding digest of the complete burn history. A provider that silently omits an escrow burn can therefore make a spent note look available. The live vault rejects a repeat spend. Consensus finality remains outside this check.

== What the verifier shares

The prover commits to a masked bit table for the payment circuit. A gate sumcheck reduces the claim that the circuit equations hold. A wiring sumcheck connects the gate readings to that same table. Together they leave a root, a 23-coordinate point and a claimed value. The polynomial commitment verifier checks the WHIR opening there. The recursive receipts of #link(<ch-recursion>)[Chapter 18] follow a separate verification path.

The `DWWP3S03` marker selects the salted folded proof. Its program key hashes the profile parameters, log inverse code rate and serialized circuit plan under a dedicated domain. Before funding, the harness reads the compiled wallet key and checks it against the deployment. Crossing rates 5 and 8 fails this check. The gate transcript starts from the program key, the 352-byte statement and the proof commitment root. The opening transcript also binds the key and statement. The note root anchors membership. The table root binds the prover's data.

#pagebreak(weak: true)

#counterexample-box("Testing only the memo hash")[
  Swapping two memos tests the router's hash check. That check can reject the call even if the opening verifier ignores the statement. The direct delivery test isolates the latter dependency. It obtains the arithmetic result once, holds that result and the proof tail fixed, and calls the opening verifier twice. The original statement returns one. Changing only the appended statement makes the second call revert.
]

Wallets can share evaluation of the circuit's public wiring map. A relay takes the statement and 2,840 bytes after each proof's eight-byte marker. It replays each transcript to recover that wallet's evaluation coordinates. Each row binds the statement, 46 coordinates and two claimed wiring answers in 1,520 bytes. One certificate checks the answers for the group. The wiring book records a Merkle root for each eight rows, so a sixteen-wallet certificate writes two book roots. A later vault root publication covers the resulting notes.

A replacement submitter can reconstruct a 192-byte lookup from the public certificate transaction. It contains the two answers, an index and three sibling digests. The submitter still needs each wallet's proof and memo. The router checks the row, the remaining arithmetic and the full salted opening. It lets only the configured vault confirm the matching key and spend digest during the current call. The vault checks known membership roots, distinct fresh nonzero nullifiers and sufficient liability for a payout.

A book entry reserves nothing. In a snapshot test one wallet settles directly after certification. Its shared submission then reverts, consumes gas at the calldata floor and emits no logs. Every other row completes. The relay pays up front even if everyone later uses the direct route.

== Preparing once and paying later

All three recipients in the example prepare their withdrawals against the same published root. The wallets close before the first submission. Three separate fee accounts then submit the authorized packets in order, with a root publication after each payout. Kit's packet sees zero intervening publications, Mira's one and Sol's two. Each destination gains exactly its authorized amount before the next publication. Replays fail. Each recipient reopens to an empty spendable balance. The vault ends empty.

#invariant-box("Readiness across other withdrawals")[
  Fix a valid packet for amount $a$ against a known root with two unused nullifiers and liability $L >= a$. A publication preserves old known roots. Another withdrawal for $b$ preserves readiness if its nullifiers are disjoint and current liability covers $a + b$. Induction extends these steps to any finite such history. If liability just before execution is $L_t$, paying the packet credits its destination by $a$, reduces liability to $L_t - a$ and precludes replay.
  #v(2pt)
  #text(size: 8.6pt)[`PreparedExit.oneStep` in `docs/notes/PreparedExit.lean` models these transitions. The implementation checks are in `DreggFiVault.lean`.]
]

Applying the model to a real payout also requires static validity, backing, insertion capacity, an accepting destination, sufficient gas and inclusion. `oneStep` leaves bytecode correspondence and time to inclusion open. A competing spend of either input breaks the hypothesis. Anyone who holds the prepared bytes can trigger the fixed payout while the guards hold. A wallet that needs control over timing must also control release of those bytes. The fixture keeps them in memory.

At rate 8, recovery and preparation took 8.76–8.91 seconds per recipient. The local automining chain returned a receipt 23.4–43.3 milliseconds after submission. Each spend still consumed 11.31–11.35 million gas. Preparation moves proving outside the interval between release and payment. Network inclusion and finality remain separate delays.

#pagebreak(weak: true)

== Pricing a payment

Count each external payment once and exclude change from the denominator. Each phase in the table includes individual calls, any certificate and one vault root publication. Gas excludes deployment, deposits, initial publication and branch tests. Round after division.

#manual-table((1.76fr, 0.46fr, 0.77fr, 1fr, 0.91fr, 1.08fr),
  [*Send pattern*], [*Rate*], [*Payments*], [*Send total*], [*Send each*], [*Each through all exits*],
  [16 senders, one payee each, shared], [8], [16], [125,407,157], [7,837,947], [15,714,539],
  [8 senders, two payees each plus change, shared], [5], [16], [74,904,826], [4,681,552], [18,785,201],
  [One sender, three payees, exact total, direct], [8], [3], [11,383,246], [3,794,415], [15,202,312],
)

In the first row each recipient gets 200. The withdrawal phase costs 126,025,460 gas, averaging 7,876,591 per recipient. Replaying the same proofs directly from snapshots costs 361,760,951 gas across both phases, against 251,432,617 shared, a 30.5% saving. The transfer calls alone average 7,035,859 gas before certificate and publication.

In the second row Jo would keep the 50 as change under a separately retained test credential. Each of eight wallets pays two people. All 24 receiving wallets recover independently and find zero spendable notes after withdrawal. The two recipient withdrawal phases cost 75,223,987 and 75,227,676 gas. The cumulative average reaches 14,084,781 per external payment before the change withdrawals add another 75,206,721 to the group bill. Fresh encryption randomness offers no way to regenerate a lost change credential.

In the third row Jo has the exact total for three payees. Their independent exits bring the bill to 45,606,936 gas. Both multi-recipient cases average under five million per external send. Each withdrawal still costs more than five million.

#example-box("Two notes in one payout")[
  Suppose a second sender also pays Mira 70. She can withdraw immediately after the first publication or use both input slots for one public payout of 140. Combining notes reveals the sum at one address.

  In a separate rate-8 run two groups of eight senders paid three people each. The same 24 recipients received 48 notes. Sending averaged 2,700,980 gas per note. The 24 withdrawals cost 195,453,577 gas, averaging 4,071,950 per note redeemed and *8,143,899 per payout*. The full cost was 6,772,930 per note. At rate 5 the corresponding full cost was 7,822,375.
]

=== The last note

What if Mira has only one note and wants all of it? The wallet can
use the dummy second input and three canonical empty outputs. It binds
the hash of an empty memo. After checking the proof, the router replaces the three canonical commitments
with absent slots for the vault. No leaf is appended, so this exit needs no
root publication.
The browser still proves the full relation.

The rate-8 standalone recipient used 11,139,227 gas to take 150 test
wei. In a separate group of sixteen 200-wei notes, replaying the same
packets on two local histories cost a mean 11,132,832 gas directly
and 7,685,196 with verification shared. Each of those means buys one
public payout from one note. Compare it to the cost per *payout* in
the two-note experiment above. See `docs/notes/p3-cash-out.md`.

=== Browser cost and encoding rate

The rate number is the base-two logarithm of the inverse code rate. Moving from 5 to 8 expands the encoded domain eightfold. The three WHIR trees then disclose 27, 22 and 17 rows before deduplication, down from 43, 31 and 22. Each authenticated leaf includes a 64-byte salt. Only the row enters the arithmetic fold. This salt is separate from the 24-byte note salt and the randomness used to encrypt the memo.

The threaded wallet retains the message, upper tree and a seed per matrix. It regenerates queried cosets and their salt streams on demand. The sixteen-wallet run used two threads, a median 8.95 seconds per transfer proof and at most 41.44 MiB of allocated Wasm memory for transfers. This excludes startup, scanning and the rest of Chrome.

#pagebreak(weak: true)

== What the experimental profiles establish

How much does the proof reveal about the payment witness? Salted Merkle leaves address guesses about unopened rows. The rows and algebraic answers actually disclosed require a masking argument.

Rate-8 wallets here run a local rank check to test whether masks cover the algebraic measurements for the realized challenges. The rate-5 fixtures omit it. In the shared harness only a rank refusal permits another draw, up to three attempts with fresh proof entropy and unchanged payment and memo. Two sends and two exits each needed one retry in the paired rate-8 run. The program key alone cannot attest to this local policy.

The conditional *witness indistinguishability* argument uses `screened` in `P3Hiding.lean`. It compares two modeled sources with the same public data and release rule over a complete, duplicate-free list of coins. For each complete challenge sequence, the fixed-challenge masking argument gives equal multiplicities of measured views under its algebraic hypotheses. Filter each list by replaying the transcript and retaining only consistent sequences. If every successful execution corresponds to exactly one retained entry and a refusal to none, the released observations and a single generic refusal have equal multiplicities. Applying this to whole packets requires the model to account for everything released. This reasoning allows challenges to depend on earlier messages.

Correspondence between the model and wallet remains an assumption. The hiding argument for unopened leaves additionally uses ideal independent salts and a classical random oracle. The wallet derives mask and salt seeds from one fresh 32-byte input. A joint argument for replacing these generators, an efficient witness-free simulator and an analysis of the complete Fiat–Shamir system remain open. The result gives no general zero-knowledge or quantum security guarantee. The `retries` lemma covers ordered independent attempts. Timing and distinguishable errors require further analysis. Public withdrawal terms and certificate groupings remain visible.

Soundness has its own assumptions. In the interactive model, `native_or_pcs` in `NativePaymentSound.lean` bounds acceptance of a table with a nonzero gate residual by $137 / abs(S)$ plus the probability of accepting a false opening. This assumes a fixed table, compiler laws and 69 independent uniform draws from a nonempty finite set $S$ in a characteristic-two integral domain. The theorem leaves the opening error unevaluated and gives no security level for S03.

== Reproducing the checks

Run this check from the repository root.

```sh
(cd dreggference/lean && lean -j1 ../../docs/notes/PreparedExit.lean)
```

At revision `818992368`, `cargo test --locked -p dreggference-p3 --test payment` proves and verifies an S03 transfer and an ExitP withdrawal natively. `scripts/check-pool5-preproduction exit` uses Node Wasm by default. Set `POOL5_CHROME=1` for Chrome on loopback Anvil. This checks a separate 739-wei payout. The earlier split and batch drivers are at revision `3713280c43` in `dreggference/web/scripts/{p3-delivery-wallet,p3-batch-wallet}.mjs`. See `docs/notes/p3-paired-exits.md` and `docs/notes/p3-salted-simulation.md` for the two-note payouts and the conditional privacy argument.
