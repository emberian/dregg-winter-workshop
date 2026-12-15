# What can I do after the other participant leaves?

Use [Lair, Anchorcall and Powercall](portal-recursion.md) for policy, execution and consumption. A common wallet activity view should distinguish an observation, independently checked evidence and an effect applied by its host. An HTTP timeout is an unknown outcome. A successful proof check doesn't establish that the asset moved.

## The first interchain demo

1. The sender sees both assets, the destination note, the origin refund account, both clocks, who may fill, what is public and when recovery becomes possible. Persist a local recovery record before submission. Give it a stable operation ID that can be reopened after browser restart.
2. Show the origin reservation separately from destination delivery. Lair watches for progress. A watch observation can schedule proof retrieval. It cannot authorize a payout.
3. Offer a solver the exact terms, deadline and payout account. The [wire model](../../dreggference/crates/dreggference-wire/src/interchain.rs) supports a preselected solver and a separate open mode. Open mode commits the mode and pool scopes before funding. A new destination outbox leaf binds the existing claim and all 32 bytes of the solver account. Still needed are atomic destination emission for the winning fill, independently authenticated finality and real origin credit. Do not reinterpret legacy leaves.
4. Show destination fill, evidence available, origin paid and recipient spendable as distinct milestones. Recover the destination note from a second browser and spend it with the sender offline. Record which public events link the two legs. This requires the complete [EVM verifier](joined-row.md).
5. Repeat without a solver. Display request and completion as separate actions. In the reference schedule, a destination fill through 100 may preempt a refund requested at 111 through 121 inclusive. Without a fill the refund can finalize at 122. Show the actual request time, never reset that clock on refresh. Price the relay and finality delay assumptions explicitly. A grace period cannot prove non-delivery.

## Other flows worth shipping

| User need | Working piece | Acceptance test still due |
| --- | --- | --- |
| I closed my laptop after submitting | Wallet preserves a relay receipt across refresh errors and separates proof status from submission | Reopen by operation ID, reconcile host signature, spent inputs and owned outputs without issuing a second spend. Resume interrupted Solana proof uploads from the confirmed offset. |
| My balance covers this but no two notes do | Browser selects inputs by tree | Offer a consolidation plan showing fees and trees. Rescan after each applied step. |
| I want to leave an order overnight | Wallet distinguishes queued, netted and atomic responses | Create and fund the order, show outstanding quantity, cancel or expire it, discover both assets after a partial fill. Never silently turn an immediate swap into a resting order. |
| The auction operators disconnected | [Local auction regression](../../dreggference/crates/dreggference-sdk/tests/funded_pool5.rs) debits both orders from Pool5, then recovers and spends the buyer’s 10 goods and 140 quote and the seller’s 110 quote. An alternate run refunds both after expiry. | Persist the reservations, account for capacity through exit, authenticate actual SPL custody and prove private allocation-to-note conversion. |
| I want inference with a hard spending limit | [Native purchase](paid-inference-cli.md) requires a confirmed, backed lease and the registered 2B. [Local funded inference](funded-inference.md) splits 20 fixture quote across two workers. Use the local browser controls to stop the worker, resume a paid generation and recover a lost payment. Lair gates native Bonsai replay. The buyer can recover even with an unreadable memo. | Bind remote worker selection to the funded lease and wallet. Confirmed banks can roll back. Persist the policy controller and reconcile interrupted callbacks. Devnet registration alone locks nothing. |
| I want to forget old data | Owned paths, delta history and projected refunds | Crash after each transition and recover solely from the retained data and promised public horizon. Test a missed delta window. Keep historical evidence for optional future disclosures only under an explicit policy. |

## Reuse experiments

* Compare [ZODA Y](../../dsig-v2/crates/dsig-binfield/src/zoda.rs) with the [row encoder](../../dsig-v2/crates/dsig-binfield/src/row_tree.rs) on the same public or encrypted matrix. Match the message transform, five skipped row steps, point order, padding and tree domains. Require identical sampled columns and dropout recovery. Count bytes exposed across **all** consumers. Reconstructing a private witness would defeat its hiding budget. A delivery acknowledgement alone also says nothing about computation correctness.
* Measure recursion after closing child obligations. Allow deferred openings only if the root verifier can discharge them against the original commitments and a prover still holds the needed data. Compare static routing and shared dynamic link reductions on that same workload. Require an independent process with the book registry, public effect and receipt to verify after every child exits.
* For late lattice carries, test consistency of the two separately timed commitments with the folded witness. Linear addition alone only binds the sum. Account for every cross term and norm message in the joint view before quoting a hiding proof size.

## A test for forgetting

Take a deterministic interface with a read operation and actions returning either a result and updated state, or a rejection leaving state unchanged. Specify the allowed actions, available public history and participant first. A wallet and a worker need different records for the same tab.

* [ActionCut](ActionCut.lean) proves that preserving the view and each attempted action, including the projected successor, suffices for every finite adaptive client. The converse holds when the contract includes the projected successor. The order example shows why a balance alone loses the ability to request a refund at the right time.
* [MinimalRecovery](MinimalRecovery.lean) compares only what clients can return. Identify two states if all such clients return the same result. The quotient itself supports the interface. Any exact representation has to distinguish at least those classes. This says nothing about the time to compute a representative, the size of a cryptographic proof or physical deletion of old records.
* [ParticipantRecovery](ParticipantRecovery.lean) composes two independent machines. A client can check a tab total before deciding whether to request a refund, try a rejected action and come back later. The projected machine retains the tab tip and the pending deadline. This theorem does not allow a single action to debit both resources. A shared reservation would require its own joint transition.

### What must survive

| Interface | Sufficient under the modeled assumptions | Where the remaining information lives |
| --- | --- | --- |
| [Interchain refund](EscrowWindow.lean) | The wallet can look up the intent ID. A pending deadline suffices for the modeled decisions. | The origin ledger still holds the bound owner, asset, quantity, lifecycle and terms. Audit of when the request was submitted needs the timestamp. |
| [Meter](MeterRecovery.lean) | Latest authenticated tick and corresponding chain word for live acceptance and gross bills, given the same terms | The authoritative settled tick and chain word determine what can be collected. Restart must preserve uncollected work. |
| [Branch budget](BranchBudget.lean) | The frontier's remaining quantities and permissions for an accepted continuation | The transition checker still authenticates grants and topology. A separate host enforces exclusive consumption across competing continuations. |

### Executable boundaries

Run `docs/notes/check-recovery.sh` with the existing Lean projects built. The script also checks the [timing vectors](EscrowVectors.lean) against the Rust fixture. Reproduce the native checks with

```sh
export DSIG_THREADS=2
cargo test --offline --locked -j2 -p dreggference-wire --lib -- interchain::tests
cargo test --offline --locked -j2 -p dreggference-node --lib -- tab_resumed_from_partial_settlement compacted_voucher tab_journal::tests restarted_worker_restores_escrow_bill --test-threads=1
cargo test --offline --locked -j2 -p dreggference-sdk --test funded_pool5 -- --nocapture --test-threads=1
```

Two strict inequalities put the earliest possible finalization at expiry + 2 × grace + 2. Refuse funding if that time is unrepresentable. A request made later starts its own window and must still have a representable finish. After the window ends, a qualifying solver receipt can still win until a refund actually succeeds. A rejected host credit leaves the request live. The host must roll back its own partial writes. Finality remains an input to this model.

The inference worker can restart from a compacted voucher spanning more than one live step limit. It reuses the SDK's bounded settlement checkpoints, stages the entire replay and keeps the previously paid frontier. Replaying a long chain still costs work proportional to its unclaimed length. The journal saves storage.

## Pool5 auction admission and exit

The [backed fixture](../../dreggference/crates/dreggference-sdk/tests/support/auction_funding.rs) starts with two ordinary local Pool5 deposits. Each owner proves a depth-12 spend into the auction. Its binding covers the pool, ordered asset pair, batch, slot, terms, order, lock, owner, discovery directory, amounts and expiry. Changing the second expiry refuses the batch before either debit commits. A replacement discovery key with the same spend owner cannot redirect delivery.

| Slot | Clearing run | Timeout run |
| --- | --- | --- |
| 6 | Debit 10 goods and 250 quote. Consume all four nullifiers, including the two dummy inputs. | Start with the same proofs, opening salts and initial pool. |
| 7 | Clear one lot for 110 quote. Both recipients receive encrypted goods and quote slots, including a zero goods slot for the seller. | An early refund fails without inserting a leaf. |
| 8 | Each refund fails because clearing consumed both reservations. | Clearing has expired. Discard the book and certificate. Each owner can recover from its refund opening and the host’s live state. |
| Exit | Buyer withdraws 10 goods and 140 quote. Seller reopens after the buyer leaves and withdraws 110 quote. | Buyer withdraws 250 quote. Seller independently withdraws 10 goods. |

Each branch ends with zero liabilities in both assets. Each withdrawal rejects replay. Run the `partial_fill_reopens` filter above with `DREGG_AUCTION_TIER=Standard128` for the stronger control. The default is Everyday80.

One local run measured the following serialized proof payloads. The cleared branch includes two debits and three withdrawals. Timeout includes the same two debits and two withdrawals. The packet floor sums `ceil(proof_bytes / 4096)` per independent upload. Signed headers, instructions, verification cranks, discovery, state and deposits all add work. These counts assume uncompressed, separately staged proofs and exclude the alternative branch.

| Tier | Both debits | Cleared through exit | Timeout through exit |
| --- | ---: | ---: | ---: |
| Everyday80 | 528,336 B | 1,319,408 B, at least 324 packets | 1,054,440 B, at least 259 packets |
| Standard128 | 1,158,520 B | 2,888,880 B, at least 708 packets | 2,316,272 B, at least 568 packets |

This experiment uses a trusted local ledger, clock and synthetic WebAuthn credentials. Admission reveals which asset and amount move into escrow. The committee certificate authenticates the clear allocation. The host constructs and publishes the output notes. A persistent implementation must atomically commit reserve consumption, delivery availability and pool changes, retain refund capacity and ensure wallets receive their openings before funds become unavailable. The separate inference regression and demos still use trusted external reserves. No SBF fee or settlement claim follows from this native test.

## Refund after the auction book disappears

The Rust reference in `dark_fba/funded/recovery.rs` separates two openings at admission.
The host keeps one salted clearing digest covering the scoped book, terms and ordered
reserve records, plus one live commitment per reservation key. The wallet keeps its
key, owner, reserved goods and quote, expiry and independent refund salt (120 raw
bytes, excluding routing and storage framing). The host supplies the shared digest.
The wallet can recover at expiry without the original limit, order, book salt or
other wallets. Clearing reconstructs the book without the refund salts. Both paths
consume the same live keys. After any refund the complete batch cannot settle.
The remaining owners retain their individual refund rights.

This demonstrates independence from the book. It assumes trusted admission,
externally locked assets and an authoritative live map. The host sees the holdings,
which may imply order details. It provides neither physical erasure nor a bound on
minimum cryptographic storage. Durable ledger integration and shielded issuance
remain open. Run `cargo test -p dsig-dark-coord --lib -- dark_fba::funded`.
