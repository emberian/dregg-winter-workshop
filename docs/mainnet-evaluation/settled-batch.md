# What is proved about a settled batch

An accepted settlement changes the vault's root. To apply the ledger's laws, we also need evidence from the verifier,
a starting ledger and the records consumed from its queue. The theorems describe what follows if the run occurs.

This page covers the seven-instruction `vault_node.so` and the multi-call verifier `last_proof.so` emitted by Lean.
It makes no claim about the Rust vault `solana_squared_sbf.so` on public Devnet. **Proved** refers to Lean theorems.
`scripts/check_lean_spec_lock.py --axioms` checks for axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Proved of an accepted `OP_SETTLE` of `vault_node.so`

Start with a history of the emitted vault under Solana's runtime model `Svm` ([`CleanAssumes`](../../solana-lift/lean/SolanaLift/Whole/Clean.lean#L76)).
Pick a run whose instruction and account keys identify a settlement, vault and receipt ([`SettleInput`](../../solana-lift/lean/SolanaLift/Whole/CleanInput.lean#L25)).
[`settle_once`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledBatch.lean#L108) gives both a `Settlement`
and a `SettleOnce` witness for that run.

| What the vault checks or changes | Evidence |
|---|---|
| The receipt's pre-root matches the vault's old root. Its post-root differs and becomes the vault's new root. | [`SettleOnce.roots`](../../solana-lift/lean/SolanaLift/Vault/CleanRoots.lean#L24) |
| If two **adjacent runs** in the history both settle the same vault, the four-word pre-root at receipt offset 168 differs between runs. The theorem makes no claim about receipt addresses. | [`CleanAssumes.no_replay`](../../solana-lift/lean/SolanaLift/Whole/Clean.lean#L120) |
| The receipt owner matches the vault's verifier program ID. The receipt's first four statement words name this vault. | [`SettledRoots.owner` and `scope`](../../solana-lift/lean/SolanaLift/Vault/CleanRoots.lean#L33) |
| The vault's pin equals the runtime's Keccak hash of `SSQVVK01`, the receipt owner, the circuit name and the vault key, in that order. | [`SettleOnce.pin`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledBatch.lean#L43), [`receiptKeyBytes`](../../solana-lift/lean/SolanaLift/Vault/CleanVk.lean#L21) |
| The receipt names the current committee or zero. Only a nonzero match permits handover to the committee and epoch key in the instruction. Handover increments the epoch without wrap. | [`SettleOnce.committee`](../../solana-lift/lean/SolanaLift/Vault/CleanCommittee.lean#L72) |
| With no new entries consumed, the receipt's inbox chain is zero. Otherwise it matches the vault's chain if consumption reaches the tip, or the last consumed record's chain if it stops earlier. | [`SettleOnce.inbox`](../../solana-lift/lean/SolanaLift/Vault/CleanInboxChain.lean#L29) |
| In this history the batch number increases by one without wrap. The cursor becomes the receipt's `consumed_to`, with `old cursor ≤ consumed_to ≤ inbox tip`. It stays put if no entry is consumed. The reserve falls by the exit lamport total while the vault's balance stays unchanged. | [`SettleOnce.lamports`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledBatch.lean#L47) |

[`CleanAssumes.calls`](../../solana-lift/lean/SolanaLift/Whole/CustodyRuntime.lean) supplies the call contract for a run in this history.
[`settled_runtime`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledRuntime.lean) gives the accounting on the SVM accounts
immediately before and after this invocation. A later instruction can still change them.

### From the receipt to the proof

Both results below require three more inputs for the same settlement.

* [`MultiEvidence`](../../solana-lift/lean/SolanaLift/Whole/MultiProof.lean#L76) supplies the completed verifier calls, statement, transcript, opening assumptions, table binding and fixed circuit cells.
* [`ReceiptAt`](../../solana-lift/lean/SolanaLift/Whole/CleanReceipt.lean#L28) matches every eight-byte read within the first 448 receipt bytes to the verifier's final state.
* [`CustodyRoom`](../../solana-lift/lean/SolanaLift/Whole/VaultReceipt.lean#L82) requires the verifier's custody checks, the public words in custody order and checks pinning the eight book words just before the statement. `CustodyRoom.of_check` gives this premise if the room passes those tests. The vault's pin alone is insufficient.

[`settled_batch`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledBatch.lean#L116) retains both vault conclusions
and gives one of three outcomes. In [`SettledRun`](../../solana-lift/lean/SolanaLift/Whole/VaultReceipt.lean#L105), the binary
verifier accepts proof streams whose statement names the book, entry 0 and outcome `Ok`, with both vault roots, the vault key
and the receipt's twenty output words. The alternatives are a counted case for the proof's coins (`Unlucky`) or a failed
opening (`View.Broke`, a collision or a coin in a bad set).

The verifier image contains a projection of the circuit. [`RecordedOpening.no_raw_custody`](../../solana-lift/lean/SolanaLift/Whole/RecordedRows.lean)
rules out using the raw rows parser's output as the checked custody room. Use the full room and show that its projection
is what the image builder read. For a multi-call plan, [`multi_decoded_iff`](../../solana-lift/lean/SolanaLift/Whole/RecordedClosing.lean)
reduces opening agreement to excluding a closing weight mismatch under the layout, defined-read, execution and no-collision conditions.

### From the proof to the ledger

[`settled_ledger`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledLedger.lean#L103) is a separate theorem.
It fixes the room to `custodyBookWords` and requires all of the following.

* A matching book configuration (`BookCfg`) and a well-formed, bounded starting ledger (`Good`) under the vault's pre-root, with the required hash queries and mint registrations (`StateIn`, `RootIn`).
* Fewer than 2⁶⁴ records whose chain from a supplied prior digest matches the receipt, with zero for an empty list. The receipt's `consumed_to` must equal the ledger's starting inbox index plus the list length in 64-bit arithmetic. Each record must map to the corresponding deposit in the queue starting at that index.

In the ledger case, kernel actions take that state to one under the vault's post-root. The records meet the sequence and posting-slot
checks. The actions' exits match the receipt's depth-11 tree, count and lamport total. [`Lawful`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledLedger.lean#L28)
says each asset's supply, including native fees, changes by deposits less exits. The vault balance changes by the
same amount for assets it counts. For a bridged asset, [`SettledActions.tokens_covered`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledLedger.lean)
bounds exits by starting supply plus deposits in the consumed prefix. Each executed transaction was absent from
the ledger's `done` set immediately before execution. A verification-key account retains its floor and changes only through
authorized legs, a consented upgrade or a queued deposit.

The batch theorem alone gives no ledger laws. The ledger theorem allows five exceptions, including `Unlucky` and `View.Broke`.
The other three concern the proof and the hash inputs.

* [`Groundless`](../../solana-lift/lean/SolanaLift/Whole/CustodySettles.lean#L125) means the binary verifier accepts but no custody book run satisfies the statement (`SettledBy`).
* [`Broken`](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/Hashing.lean#L48) means two distinct ledger hash queries collide or a queried block hashes to zero.
* [`PrefixConflict`](../../solana-lift/lean/SolanaLift/Whole/CustodySettles.lean) requires a different list of the same length that passes the sequence and posting-slot checks, reaches the same receipt digest and has a colliding inbox link with the supplied prefix.

### What would rule out an accepted proof of no run?

For the one-batch room, [`CustodyExtraction.settled`](../../solana-lift/lean/SolanaLift/Whole/CustodyExtraction.lean)
derives `SettledBy` from acceptance and a matching plain trace with the required entry wiring, gates, hash coverage
and links. [`MultiEvidence.settled_frame`](../../solana-lift/lean/SolanaLift/Whole/CustodyExtraction.lean) instead takes
the installed opening and batch layout, evidence about the candidate list, and `Reads`. The last premise must recover
the wiring, trace and links from a single member whose claims are true. The alternatives then include a draw in a counted
opening or batch set for this replay. Neither result extracts a trace from acceptance alone. Those interactive counts
give no bound here on choosing a replay adaptively from hash challenges.

[`settled_ledger_from_calls`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalRecordedLedger.lean)
combines this reduction with [`RecordedOpening.evidence`](../../solana-lift/lean/SolanaLift/Whole/RecordedOpening.lean).
It starts from recorded verifier calls and a journal, without taking a ready-made oracle view or `MultiEvidence`.
It still takes the installed image and transcript conditions, defined inputs, opening soundness, binding and fixed cells,
matching receipt and custody room, the three extraction conditions above and the ledger and journal inputs.
A conflict in the authenticated opening or a discrepancy in the closing arithmetic is a separate outcome.
After the verifier exceptions, it gives the 32 statement words, `SettledRun` and `SettledBy`. The ledger hash and
prefix-conflict alternatives still apply. The ledger branch gives the actions and exact cursor.
With a trace satisfying `Rows`, `Covered` and `LinksOk custodyBook`, [`settled_ledger_of_extraction`](../../solana-lift/lean/SolanaLift/Whole/CustodyLedger.lean)
is the shorter route from `MultiEvidence`.

### What the custody book proves about the queue

[`custody_settles`](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3Kernel.lean#L396) starts with a
`SettledBy` statement, the book configuration and a valid starting ledger under the pre-root. Outside `Broken`,
if the queue matches the records the book took, the resulting ledger's inbox index is the starting index plus
the record count. This equality holds in natural numbers.

With a zero committee root, the action and record counts agree as 64-bit words.
[`forced_custody_actions`](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3Kernel.lean#L229) leaves two possibilities.
Either there are at least 2⁶⁴ actions, or the actions replay the records in order, one per record, and produce exactly
the replayed state. Each action credits the deposit if possible and refunds it otherwise. The record count alone
cannot rule out action counter wrap. [`CustodyEffects`](../../solana-lift/lean/SolanaLift/Whole/CustodySettles.lean) carries this alternative, zero rotation
and the exact inbox index through `settled_ledger` and `settled_claim`. A nonzero committee instead gives `Approved` for some data digest and nonce. Identifying that digest with a particular published header is separate.
The same final state satisfies `Good`, `StateIn` and `RootIn`. The exit count is exact and at most 2,048.

The host builds each crossing and checks the record sequence and slot with [two Lean decisions](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/CustodyInputC.lean).
[`custody_next`](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3Kernel.lean) connects these checks and the comparison with the batch deposits
to `Taken` and `NextDeposits`. It still requires the carried hash inputs in the log and agreement with the kernel queue.
Rust supplies the decoded words, the first index and the deposit comparison.

Across batches, [`settled_directory`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalHome.lean)
starts with the checked directory genesis, its hash evidence and a nonempty ordered sequence of settlements
with connected roots and cursors. Outside the ledger exceptions, the last batch has a balance-only run.
The key history reaches the current key from its first key or an earlier upgrade used another instance.
This does not establish key origins for arbitrary snapshots or for the fixed faucet, pool and house addresses.

On the vault side, [`enqueue_chained`](../../solana-lift/lean/SolanaLift/Vault/CleanEnqueueRun.lean#L382)
extends an existing [journal of prefix hashes](../../solana-lift/lean/SolanaLift/Vault/CleanEnqueueChain.lean#L29)
by the record written by one `OP_ENQUEUE`. This covers lamports and tokens. It assumes a dispatched handler,
the starting layout, a valid vault, `AccountScan.Calls`, `Hashes` and byte and word hash agreement for inbox links.

[`settled_prefix`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledClaims.lean#L63)
derives the prefix length, chain and `consumed_to` premises of `settled_ledger`. The vault's new cursor equals
the starting cursor plus the prefix length without wrap. This takes `SettleOnce`, `AccountScan.Calls`,
`MultiEvidence`, `ReceiptAt` and a journal starting at the old cursor. For a partial prefix the last consumed
record must still match the journal (`BoundaryRecord`).

### From a settlement to a claim

[`claim_verified`](../../solana-lift/lean/SolanaLift/Vault/CleanClaimPath.lean#L285) checks a dispatched
`OP_CLAIM_EXIT` index against the count and the eleven-step path against the outbox root. It requires the initial
account layout, a valid vault, `AccountScan.Calls`, `Hashes` and agreement between byte and word hashes of leaves
and nodes (`Compatible`).

[`settled_claim`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledClaims.lean#L107) combines this
with the settlement and ledger evidence. It requires the journal to start at the ledger's inbox index, queue agreement
for the consumed prefix, and the same vault key, exit root and count at claim time (`SameOutbox`).
For a lamport payment, the vault's balance falls by the amount shown. This debit holds even in the five exception
cases above. In the ledger case the vault's new cursor equals the final ledger inbox index. The result keeps
the entire [`SettledActions`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledLedger.lean) witness, including the instance, outbox,
payments and ledger laws, alongside [`PaidAt`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalSettledClaims.lean#L101).
The claim matches the kernel actions' exit at the given index or there is a leaf or node collision on that path.
[`settled_claim_at_run`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalClaimHistory.lean) uses the call and hash contracts
of a recorded runtime. Its inputs still identify the claim walk and dispatch and link its outbox to the settlement.
[`settled_claim_logged`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalClaimLogged.lean)
starts from the observed claim opcode in a logged run and returns the walk, dispatch and `Turn` for that run.
It requires outbox continuity for the matching transition. Under the one-batch extraction conditions above it
replaces the `Groundless` alternative with the two counted cases and retains the exact 32-word frame.

For a direct exit without a call or settler sentinel, [`claim_native`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalCreditNative.lean)
proves the native credit, including a possible return of rent when the recipient also opened the account.
For a positive classic token payment, [`claim_site`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalCreditSite.lean)
identifies the transfer invocation. [`CleanAssumes.claim_credit`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalCredit.lean)
derives the change to the destination token account given `OwnerCalls` for the invoked SPL program and room for the amount
without 64-bit overflow. Its indexed result uses the same `PaidAt`, retaining the collision case. This is the classic owner
path for direct payments. It leaves Token-2022 and calls outside its scope.
[`settled_credit_at_run`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalCreditSettlement.lean)
takes a successful `ownerCheck` on the recorded course and token image. For a positive direct classic transfer it
gives recipient credit. With `SameOutbox` it also carries the ledger result and the indexed token payment or path collision.
This requires the checked owner path, including sufficient units and room in the destination account.

### Runtime hash agreement

[`custody_keccak`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalHashAgreement.lean) proves the agreement required by
[`custody_hash_layouts`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalCustodyLayouts.lean) for the Svm byte implementation
and the book's word permutation on at most 32 whole words, excluding length 16. The link, leaf and node use 25, 20 and nine
words. With just the history, run membership and the opcode read after the account walk, `CleanAssumes.enqueued_link` gives
the new link on the record and vault, and `CleanAssumes.claim_path` gives the path check and lamport debit.
Hash agreement still leaves the collision cases.

## Proved of the other instructions, each by itself

A claim checks and sets its bitmap mask before payment (`claim_mark`). Reclaim and escape require a frozen vault or an expired
wind-out window and set the freeze flag (`Dispatched.custody`). With `AccountScan.Calls`, a nonzero lamport claim leaves the
reserve and rent covered (`clean_vault_sol_reserve_accounting_sound`), and only settlement can change a vault's state root
(`clean_vault_state_root_changes_only_on_settle`).

## Assumed

[What Solana² assumes](what-solana-squared-assumes.md) lists the wider assumptions.

* Applying the model to a deployment requires [runtime agreement](what-solana-squared-assumes.md#solana-runtime) and the [emitted program bytes](what-solana-squared-assumes.md#deployment). `AccountScan.Calls` adds memory guarantees for system and token calls and return data. It follows for events in the history from `CleanAssumes.calls`. An isolated dispatch still needs it.
* The verifier evidence relies on [proof extraction](what-solana-squared-assumes.md#proof-extraction) and [proximity bounds](what-solana-squared-assumes.md#proximity-bounds), including the cited WHIR bounds. The theorems assign no probability to the [hash](what-solana-squared-assumes.md#hash-collision) or [Fiat–Shamir](what-solana-squared-assumes.md#fiat-shamir) exceptions.

## Open

* **History and verifier.** The history assumes careful invocations (`Fair.careful`), including distinct keys for distinct key pointers and no writable executable accounts. [`History.custody_today`](../../solana-lift/lean/SolanaLift/Ran/CustodyAdmission.lean) derives those conditions for a transaction with the specified replay checks, decoded sysvar, course log and layout exclusions. The general `MultiEvidence` interface assumes opening agreement (`View.agrees`) and defined inputs (`MultiExecution.known`). The recorded-call route replaces the former with explicit failure cases. The remaining requirements are tracked in the [assumptions register](what-solana-squared-assumes.md#owed).
* **Account history.** [`Archive.vault_step`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalArchive.lean) preserves a journal through a handler or extends it at enqueue. [`Archive.journal_at`](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalArchiveHistory.lean) reconstructs the journal from the intervening runs after a funded checkpoint with no pending entries. A partial cut still needs the relevant record. The [record and outbox lemmas](../../solana-lift/lean/SolanaLift/SolanaSquared/MainnetEvalCustodyLayouts.lean#L55) still need evidence that the relevant account data persisted between runs. Agreement with the ledger's queue is a separate premise.
* **Exits.** The classic token result needs callee evidence. It does not establish credits for every token program or every escape. [`escape_item.so`](../../solana-lift/lean/SolanaLift/Shown/EscapeItemBase.lean#L156) can write the separate receipt for `OP_ESCAPE_FROZEN`.
* **Forced inclusion.** With a zero committee root the [vault code](../../solana-lift/lean/SolanaLift/Vault/Clean.lean#L559) requires an expired force window and strict cursor progress. A forced call enters the book as value. Replaying the deposit does not execute the call's payload.
* **Other vault.** `solana_squared_holds` concerns the full instruction set. Its conclusions do not transfer to `vault_node.so`.

## Reproducing the theorem paths

[`scripts/proof_paths.py`](../../scripts/proof_paths.py) builds the [selected roots](../../scripts/settled_batch_roots.tsv)
and asks `olean-audit --paths` for their compiled types and dependencies. Run it from the repository root in a build
workspace with an output directory as its argument. The report distinguishes paths through types and definitions from
those that require proof bodies. A row on a path can be a supplied hypothesis, an intermediate fact or a conclusion.
Rows outside the paths may still matter at missing links.

## Settlement evidence

At `a8541af18b`, Rust's [`settlement_word`](../../panzk/crates/panzk-zkvm/src/solana_squared/step/approval.rs#L16) and Lean's
[`settleOf`](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3.lean#L237) list the same eight blocks. The [node](../../panzk/crates/solana-squared-node/src/quorum_seat.rs#L240)
computes `data_root(&h.zoda)` from the batch header. It goes in block seven, immediately before the nonce block.
This comparison checks field order only.

**Custody book and verifier.** `0201b98b6b` added [`Custody::run_input`](../../panzk/crates/panzk-zkvm/src/solana_squared/step/custody.rs#L225),
which requires `Ok` and checks all 32 words of `SettleStatementV3` against the run's arguments, roots and outputs.
The [custody room](../../panzk/crates/panzk-zkvm/src/solana_squared/step/custody_room.rs#L76) supplies a full sample batch
for `panzk/recorded-custody`. On a test overlay based on `7d17ef62a`, `solift/last-proof-custody` emitted the verifier
on burst-3 using 256,835 of 262,144 rows. That leaves 5,309 rows for this version. An overlay on
`068b91b88` with the custody changes from `0201b98b6b` reproduced the circuit name.

| Tested version | Identifier |
|---|---|
| [Custody book digest](https://github.com/emberian/dregg-winter-workshop/blob/ff1e0ffb132ce2ad45998f2ccf47b92a4362dd93/panzk/crates/panzk-zkvm/artifacts/sem_vm/state_book_digests.txt#L5) | `085a247efb5bf3fb2b0eb6fa8e515cb879303605dc75700c358780546c518a14042680f1a280d253db9c0670b941b2e3` |
| Circuit name (`last_proof.name`) | `8c9a1c3bfa04dbea5d1e3d05441d0acba4e999e6762eb1ef64bcb849c33bc6af` |

**Book tests.** Overlays on `b686ab637`, `f4644e228` and `068b91b88` each passed 13 book and approval tests, including
[`an_exit_needs_the_committee`](../../panzk/crates/panzk-zkvm/src/solana_squared/step/custody_tests.rs#L85).
That test exercises the book's committee check. It does not settle a batch through the verifier.

**Forced settlement in LiteSVM.** The [test](../../panzk/crates/solana-squared-node/src/l1_external_custody.rs#L25)
`a_custody_batch_settles_by_the_proof_of_its_own_run` landed in `ff1e0ffb13`. It passed on the `068b91b88` overlay
with the circuit above. The verifier checked the statement and proof (210,465 bytes together) in three calls.
**After the force window, without a committee**, the vault settled a lamport deposit and a token deposit.
The test claimed the tokens from the exit tree and a second claim failed. An earlier run on a `31cbcadb27` overlay
used circuit `b79e68e0…`.

**Committee settlement in LiteSVM.** A separate run of `the_prover_settles_one_approved_batch_by_its_checked_receipt`
passed with the same book and verifier. The test used node and proof sources from `b2f11d9bcf`, the inbox adapter
from `24ee7a677c` and the custody prover patch (SHA-256 prefix `12d80fe1a0bc`) over `068b91b88`.
Three of four members approved a deposit of 1,500,000 lamports before the force window expired. The node resumed
from the checked receipt. The vault advanced from batch 0 to 1, consumed one record and kept the same committee.
The test rejected a changed data root, a damaged proof, a change to each of the 32 statement words and a replay.
It exercised no exit, payout or handover.

These results cover the stated test versions. They establish no live settlement.
The three-call run above predates the change in `b7ac619679` to two calls for [`plan18`](../../solana-lift/lean/SolanaLift/LastProof/Plan.lean).
