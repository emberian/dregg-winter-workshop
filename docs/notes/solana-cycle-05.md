# Cycle 0.5 · Solana implementation briefs

15 December 2026. Eight scouts traced four pairs of flows for the
[three-cycle portfolio](solana-swarm-plan.md). These are proposed
assignments, controls and targets. No new verifier, transaction or
settlement result is claimed here. Run the pairs concurrently. Give the
seller recovery and paid proof delivery experiments their own schedules.

## Where to spend the first hour

| Pair | First executable decision | Stop or redirect if… |
|---|---|---|
| Wallet and recovery | Two independent payments from the same reopened wallet. Interrupt the second after signing. | Reopening requires the original sender, the dummy input repeats, or a pending signature silently loses its budget hold. |
| Opening and transport | Replay a depth-12 PayWord job on a scripted bank. Record every RPC, sleep and remaining root lifetime. Separately trace the last read of each scratch range. | Optimizing the prover cannot rescue the remaining root window, or the verifier reads data proposed for reuse. |
| Private trading | Prove one quoted leg under the existing banked key. Attempt both ordinary consumers and the proposed paired statement builder. | The leg can settle alone, the quote depends on its own digest, or the receiver cannot independently reconstruct its invoice. |
| Interchain | At expiry + 22, fork the same local bank with timely evidence available and run both terminal orders. | A local counter or a missing response is used as evidence about the remote ledger. |
| Auction | Keep the seller delivery already made by the fixture. Have the seller independently collect the outstanding 110 quote. | The test recreates the seller opening from the committee or promotes host issuance into a funding claim. |
| Cross-workshop reuse | Buy one named mathematical result, then recover an alternative valid realization after the first publisher goes offline. | A different proof of the same paid obligation earns a duplicate payment, or verification depends on a trust root selected by the publisher. |

## 1A · A repeatable wallet

The Chrome fixture
opens the recipient in the sender's script and uses fixed indices and
salts. Its one-input exits use the same dummy note and index. The
[WASM vault](../../panzk/crates/panzk-passkey-wasm/src/pool5.rs#L615)
fills credentials for both inputs, the [witness](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit_evm.rs#L615)
derives both nullifiers, and the vault
marks both spent. Those fixture defaults would repeat the dummy
nullifier if the same owner made another single-input spend in that
pool. Confirm it in preview before paying for a proof.

* Start in [vault.ts](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/vault.ts#L708).
  Receiver creates and retains its invoice opening. Send only the
  intended public descriptor and agreed invoice material. Draw fresh
  private salts per distinct operation, preserve them and the actual
  proof across retries. Compare both markers and all outputs in preview.
* Extract the pure invoice lookup from [the EVM snapshot reader](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-snapshot.ts).
  In the Solana SDK
  retain the authenticated publication positions and roots already
  checked while reconstructing the prefix. Enumerate every matching
  commitment and check each candidate's index-specific nullifier.
  The paid transfer uses the memo for the complete fee address.
* Extend the paid row run (deleted on 22 December) with a separate, reusable
  local runner. Shift the invoice position through concurrent appends,
  lose the sender's reference, and let the recipient find it and pay a
  third wallet. Exercise two same-owner spends, a spent first duplicate,
  a changed quote and an exact retry. Keep private witness material out
  of the relay. Compare packet count and fees on the same proof.

Coordinate browser changes with market. The existing Authmesh work
already owns contact selection, pins and named courier delivery.

## 1B · Pay the right actor after a crash

[ServiceWatch](../../dreggference/crates/dreggference-sdk/src/service_watch.rs#L189)
can recommend retry on a changed cursor. Its submit transition handles
collection and refund separately from an expired tick claim. The
[PayWord journal](../../dreggference/crates/dreggference-node/src/chain/payword.rs#L257)
identifies an attempt using the writer and randomized job. A new payer or
reproof can produce another attempt for the same economic obligation.

Keep an obligation keyed by deployment, scope, channel and nullifier.
Keep per-writer attempts beneath it and a durable payer budget across
all obligations. Persist the hold, signed bytes and serial as one
recoverable decision before broadcast. An unknown response retains
exposure. Check the actual signature and observed effect. A consumed
nullifier alone cannot say who won. Give observation, scheduling and
spending separate Powercalls. Market's new grant-at-use test is the
authority control.

The [slab verifier](../../dsig-v2/crates/dsig-solana-sbf/src/program.rs#L597)
permits public cranking. Its receipt consumer and close still need the
writer. Kill that writer after packet 69 and measure restaging. The
proposed opt-in leased path should need at most the remaining 89 cranks
and one application packet on that fixture. Pin refund, payout and
stage ownership explicitly. Keep the separate JSP2 and slab receipt
types intact.

**Pay for canonical progress.** A caller can choose row chunk size and
the cursor resets across phases. Define a schedule-specific cumulative
price on verified phase, row, tree and round milestones. A single
260-row step and two 130-row steps must earn the same total. Test
reordered, stale and overlapping authorizations. The current Lean
[interval model](../../dreggference/lean/Dreggference/RowService/Handoff.lean)
bounds the 29-step JSP2 schedule. At an illustrative 10,000 per canonical
unit, 89 full preterminal units would need 890,000 separately guaranteed
lamports on D12. Recompute the curve and approval budget before reuse.
Keep rent principal and cleanup bond segregated.

## 2A and 2B · One stage, two different cost experiments

**First remove avoidable waiting.** In the current
[driver loop](../../dreggference/crates/dreggference-node/src/chain/payword.rs#L172)
a fresh 159-packet collection with immediate first confirmation uses
318 polls. Each packet needs two genesis reads, one account read, one
blockhash read, one send and one status read. One initial VK read brings
this to 955 RPC method calls. Pending sleeps alone sum to 71.55 seconds.
These are source counts assuming no retries. A fresh non-checkpoint root
in the [208-entry ring](../../dreggference/crates/dreggference-wire/src/pool5.rs#L80)
lasts about 69.3 seconds at a hypothetical three leaves per second.
An already stale root can have much less time left.

Pin genesis once per trusted session and revalidate on replacement.
Cache the deterministic upload plan. Check status immediately, then
back off within the remaining observation and authorization window.
Carry a root lifetime estimate into quote admission. Try an eligible
checkpoint or use the [shared refresh](pool5-path-refresh.md) before
proving. A root change in a bound statement needs a fresh proof. Charge
that branch separately. Try fusing the final check and opcode 102.
The [finish helper](../../dreggference/crates/dreggference-sdk/src/pool_tab.rs#L758)
may need two proof bytes beyond the short account read. Check those
against the exact frozen stage before using a saved copy for scheduling.
Only the CPI can establish receipt validity.

**Then change the lifetime of bytes.** Keep the proof format fixed.
Assign a single owner for the [stage state machine](../../dsig-v2/crates/dsig-solana-sbf/src/program.rs)
and another for the [planner](../../dsig-v2/crates/dsig-solana-wire/src/packets.rs).
First trace the transcript read set, table offsets and freeze dependencies
in [slab.rs](../../dsig-v2/crates/dsig-solana-wire/src/slab.rs). Reject a
schedule that ever parses an unreceived region. Test two separate keys.

| Control | Measured stage geometry | Proposed high-water bytes before new metadata |
|---|---:|---:|
| Banked D12 JoinSplit, write opening after last table use | 31,272 + 268,890 + 395,232 = 695,394 | 31,272 + 5,706 + 395,232 = 432,210 |
| Flat D12 PayWord, minimal front buffer | 31,272 + 263,818 + 653,328 = 948,418 | 31,272 + 8,192 + 653,328 = 692,792 |
| Same PayWord, more room to overlap | 948,418 | 31,272 + 131,072 + 653,328 = 815,672 |

The first row is a capital experiment. Confirm the real freeze frontier
before using a census prefix as the required input. For the flat
no-Shout key, 12,872 rows of 24 bytes span 308,928 bytes. A 260-row
crank could retire 6,240 bytes. Let the writer advance a separate
immutable receive cursor only into proven-dead slots. Keep a high-water
mark and insist on exact coverage before opening or consuming anything.

The optimistic packet target is 5 prelude + 89 remaining + 1 consume
= 95, conditional on growth, account resize limits, first-crank placement,
all later writes fitting alongside real cranks and no blocked transcript
dependencies. This is a hypothesis to falsify. Compare against collection
**and** refund at 4,096 signed bytes and 1.4M CU. Stop at every frontier,
compare with the complete-buffer oracle and measure rent recovery.
Try the low-risk RPC changes even if the overlay fails.

## 3A and 3B · Bilateral private exchange

Both scouts converged on a candidate with no new circuit. The
[Lean body](../../panzk/lean/PanZk/Pool/Pool5JoinSplitAndPoiSlabEmit.lean#L650)
already separates membership scope from the routing input. Test this
binding before writing a new host operation.

1. Use two separately owned D12 banked proofs over the same pool.
   Each leg conserves its private asset. Require zero public withdrawal,
   public asset, relayer fee and canonical zero decimals. Preserve the
   actual pool scope for membership and nullifiers.
2. Each wallet commits to its outgoing statement fields and seals the
   ordered discovery memos. Candidate capsule is the hash of the canonical
   [305-byte argument body](../../dreggference/crates/dreggference-wire/src/pool5_joinsplit.rs#L458)
   followed by the first output commitment. The body omits the derived
   binding, avoiding a hash cycle. Derive the quote from a fresh domain,
   program and pool scope, unique salt, exclusive expiry slot and ordered
   capsules. Require a different value from the ordinary scope.
3. Use the digest as the existing routing target with logical recipient
   and relayer set to zero. Verify both private invoices locally,
   including expected mint, positive amount, owner and standard note
   type. The program cannot infer an exchange rate from hidden assets.
   The [EVM consent flow](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-rfq.ts) is a
   reference. Recompute the capsule after proving before release.
4. Refute standalone and ordinary paired consumption under
   [opcode 103](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs#L1384).
   Add a distinct consumer only if the mismatch is enforced. Check both
   roots against the same pre-state, four fresh distinct nullifiers and
   the deadline. Consume two count-one stages, append all four outputs
   and publish both discovery records atomically. A common writer can
   stage both public proofs with no access to either witness.
5. Force stale leg B, swapped capsules, one expired root and a
   competing spend. Check rollback of the first receipt, markers and
   ledger. Reopen four notes across independent processes and spend
   each. Withhold delivery and recover via retained invoice material.
   Early cancellation needs a competing spend or explicit revocation.

A warm estimate is 2 × 145 + 1 = **291 packets before exits**, using
two measured single-proof costs. Target ten accounts, one signer and
≤450k CU for the new consume packet. Neither packet fit nor end-to-end
cost has been demonstrated. The existing [121-packet pair](solana-workloads.md)
uses both witnesses at one prover. Keep it as a distinct control.

**Ship the smaller auction repair independently.** The [fixture](../../dreggference/crates/dreggference-sdk/tests/support/auction.rs#L110)
already receives two deliveries and returns only the buyer's. Add a
two-delivery helper. Extend [funded_pool5](../../dreggference/crates/dreggference-sdk/tests/funded_pool5.rs#L45)
to reopen the seller after the buyer withdrawals. Scan its own pair,
spend 110 quote once and verify both balances reach zero. Then replace
trusted issuance with funded lock consumption as a separate milestone.

## 4A and 4B · Deliver evidence, survive withholding

Keep the [current 852-byte candidate](solana-origin.md) as the positive
decoder reference. Repeat on local chain 31337 with the origin funded
first. A new ETH-only helper can call both fill and root publication in
one transaction. Authenticate the ordered vault events in the same
successful typed receipt, the vault's code and its membership against
an independently pinned local block. Compare with the current split
[fill and publication](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/evm-check.mjs#L208).
Bind the 32-byte payee, actual amount, scope, inserted note, commitment,
position, published prefix count and path. Preserve the original vault
and proof interface as controls. A local pin leaves consensus finality open.

An alternate design replaces the [shared filled flag](../../dreggference/lean/Dreggference/Evm/DreggFiVaultCrossChain.lean#L109)
with a nonzero typed commitment under the same mapping key. Bind route
at intent creation and enforce it at both entry points. Preserve a shared
first-fill guard. Include fill key, actual proceeds, commitment, full
payee, timestamp and leaf index. A post-expiry state witness could
then distinguish a delivered outcome from authenticated nonmembership.
Require immutable code and storage semantics, an appropriate chain
clock and a published root covering that index. Include the 1,536-byte
depth-16 path separately. Unknown, incompatible and unavailable evidence
remain pending in the strict policy.

Fork the very same [origin bank](../../dreggference/crates/dreggference-sdk/tests/solana_origin.rs#L171)
at expiry + 22 with a timely record present. Execute both terminal orders.
Restart Lair and an independent relay between broadcast and poll. Use
the reservation PDA, genesis, program and intent for idempotence. Verify
the terminal recipient and balances, including failed fees. The existing
[Lean rule](../../dreggference/lean/Dreggference/InterchainConservation.lean#L276)
checks global absence, while the [host refund](../../dreggference/crates/dreggference-wire/src/solana_fill/origin.rs#L156)
observes only local time and state. Keep the timer policy separately
priced with a funded loss budget for delayed evidence.

## Additional work that can proceed without the four pairs

* **Paid proof delivery.** Reuse the [repository permit check](../../panzk/crates/panzk-zkvm/examples/proof_repository.rs#L113)
  and [two-provider recovery](proof-delivery.md). Use the same funded
  one-use authorization in two trials with different receipt digests.
  Pay once per requested obligation. A second provider can still earn a
  separate availability payment. A different library root cannot claim.
* **Game bounty as a second consumer.** Compare the [daemon acknowledgment](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs)
  to an actual funded payout and recipient re-spend. Share the budget,
  tracking and delivery path with proof bounties. Keep theorem and game
  verification separate. A claimed local ledger entry is insufficient.
* **Meter and court.** Feed a signed epoch through [EpochLedger](../../aikwua/crates/aikwua-telemetry/src/state_chain.rs#L574).
  Compare replay and retention with the [defense journal](../../dreggference/crates/dreggference-node/src/defense_journal.rs).
  Demonstrate monotonic advancement across restart and reject an old
  head. Charge verification and retention separately. No inference
  quality or physical telemetry guarantee follows from this exercise.

## Integration boundaries

Market owns current contact pins, private delivery and watcher authority.
Settlement owns shared vault code generation. Proof owns the recursive
consumer. Coordinate those surfaces before writes. The first three
Solana windows of work can proceed against frozen local fixtures if any
peer is occupied. Avoid overlapping edits to `pool_tab/row.rs`, the
PayWord driver and the slab stage format by using separate test modules
and one integration owner per interface. Record clean and interrupted
costs with Everyday80 and explicit stronger controls. No network
deployment or live economic action is required.

## Cycle-one validation order

Use the warm verifier and application ELFs from the matching build.
The first test in each row is the existing control. The additions above
must run against the same input on either side of a change. Log signed
packet bytes, CU per packet, count of confirmed signatures, RPC methods,
fees lost on failed attempts, capital at peak and final balances by role.

| Area | First existing test or runner | New observation |
|---|---|---|
| Wallet | the paid row run, since deleted | Repeated single-input payments and a third owner after cold recovery |
| Journal | `dreggference-node --lib` filter `chain::payword` plus SDK `market_delivery` | Replay the lost reply under a new controller with unchanged risk hold |
| D12 and RFQ | SDK test `pool5_payword102_and_relayer_litesvm`, filters `joinsplit_d12_banked`, `payword_d12_sbf_collection_and_timeout` with ignored tests enabled | Freeze at each legal byte frontier, then independently prove both RFQ legs |
| Seller | SDK test `funded_pool5`, filter `partial_fill_reopens_both_assets` | Buyer and seller see the right assets and close out all liabilities |
| Origin | SDK test `solana_origin`, filter `open_solver_or_timeout` | Same bank, both orders, plus withheld checkpoint and restart |
| Paid artifacts | `dead_drop_daemon`, `chain::artifact_bounty` and node test filter `flappy_bounty_route_verifies` | Separate authenticated delivery, successful verification and funded re-spend |

The portfolio cost script is a forecast. Keep its deadline comparison
separate from the 71.55-second source calculation above. Neither
predicts landing. A participant flow is ready for the next cycle when
a second developer can run it from saved inputs and identify who can
act next, what they can spend, and which costs remain if they stop.
