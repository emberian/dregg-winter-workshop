# Three parallel workshop cycles

Proposal for the four windows, 15 December. The lanes below are invitations
to coordinate. They describe proposed work, not assignments or completed
features. All execution stays local. Use Everyday80 plus explicit stronger
controls. Keep the security and availability assumptions attached to each price.

## How to run the cycles

Each numbered row can start without waiting for the others. Run **across
the columns**. A cycle should yield many independent, usable changes.
For each row give one deputy the participant's actual entry point and
another the highest-cost operation. Have someone from a different row
try to use the result with its original process gone. Rotate those
reviewers next cycle. With limited build capacity, parallelize source
edits, local fixture generation and independent oracles. Let one owner
per shared build integrate the checks.

Use a Lair policy for what the principal accepts, an Anchorcall to bind
the decision to a concrete host fact, and narrowly scoped Powercalls
for execution. Identify who owns the remaining obligation when an
operation pauses. Share implementations where they have the same
meaning. Keep chain domains, nullifier functions, grant types and proof
profiles distinct.

| Independent work | Cycle 1 · Put it in someone's hands | Cycle 2 · Change the price or failure mode | Cycle 3 · Make a different participant use it |
|---|---|---|---|
| 1. SOL-free private wallet | Put the signed rent lease, fee quote and exit scan behind a local wallet and relay command. Show the fee, leased principal, next action and recovery owner before signing. | Overlap upload with verification where the transcript permits. Reuse spent scratch. Try a fully priced alternative to the two tiny durable marker accounts, preserving exact membership. | Empty gas balance on both wallets. Kill uploader, lose the reference, rotate courier, then recover recipient funds and change independently. |
| 2. Token-2022 and PayWord | Drive the actual depth-12 collection and refund through a local bank with the native journal. Test a stale blockhash, missed status and competing claim. | Port bounded sponsorship to slab stages with separate rules for the receipt writer and fee payer. Measure an alternate opening on both JoinSplit and PayWord. | A replacement operator collects after the inference provider disappears. The buyer refunds alone on a separate expired channel. Verify output delivery and onward spending. |
| 3. Orders, RFQs and auctions | Add local create, partial fill, cancellation, expiry and reopen commands. Give each side of the Solana exchange independent custody. Use the EVM RFQ as an acceptance reference. | Settle two independently verified legs with one atomic effect. Compare joint proving only where a single party is allowed both witnesses. Replace trusted auction issuance with explicitly backed deposits. | Seller and buyer independently spend proceeds, one funds inference. Make the last leg fail after the first would pay. Check reserves, markers, fees and unused quantity. |
| 4. Capital providers and paid continuation | Persist the risk account, outstanding tickets and queue position across worker restarts. Run a real quote competition between distinct operators. Price a replacement exactly at the last packet. | Implement authenticated progress intervals and once-only cumulative collection. Compare contingent credit with separately underwritten service. Make the underwriter refuse before overbooking. | Rent provider exits while a competing sweeper acts. Run many jobs sharing one funding budget. Include aliasing, restart, pending charges and loss of the last signer race. |
| 5. Interchain settlement | Bind a local target header to both routes. Check the real transaction, delivered note, full 32-byte beneficiary and the later root publication. Make the EVM evidence independently replayable by a fresh process. | Compare a positive receipt proof with a persistent, typed destination outcome indexed by fill key. Require authenticated post-expiry evidence to certify absence in the strict design. | Run the same intent under prompt delivery, delayed delivery, missing anchor and conflicting histories. Compare a bounded, insured timeout with strict finality under withholding. Keep cross-chain user exits independent of the original relay. |
| 6. Private delivery and recovery | Use the resolver from the wallet. Route direct, deferred and offline delivery with separate observable outcomes. Reopen from a retained ticket after a missed update interval. | Give wallet memos, watcher handoffs and theorem receipts the same retryable opaque transport. Test independent replica failure separately from missing coded groups. Keep receiver-specific checks. | Close the publishing process, lose a replica, refresh the note path, rotate the watcher and pay the right role once. Show what can still be recovered after deleting each cache. |
| 7. Delegation, identity and key custody | Issue two disjoint allowances to different operators. Bind operator, model, fare, expiry and exact grant domain at admission. Demonstrate revocation and cold recovery. | Compare prepared and direct signature costs over a real sequence. Share verified key schedules. Test one-use Keygate release against QSAG, public tabs and private channels with distinct signed frames. | The parent disappears after approval. A child can finish only its own purchase. Present the same work for review and a second payment, recovering slack exactly once. |
| 8. Compute and meter | Buy a real 2B continuation across independently restarted buyer and worker processes. Compare exact local replay against proof verification on the same weights, prompts and output. | Race exact packed evaluation, incrementally shared verification and transferable evidence at 1, 8 and 64 rows. Include preprocessing, cold memory, rounding and data disclosure. | Change provider mid-generation. A third party audits from retained data. Reuse the same transport and accountability path for a signed aikwua meter interval, keeping the physical telemetry assumption visible. |
| 9. Courts and accountability | Connect the paid query authorization to the actual dispute path, model pin and fee debtor. Save a minimal review package before crediting the worker. | Compare exact replay, interactive challenge and direct adjudication on one disputed result. Price watcher capital, response data and failure to respond. | Remove the original operator and one witness source. Run an honest defense, an invalid result and an unavailable result. Measure who can collect, how much and by when. |
| 10. Proof search and paid reuse | Put an actual bounty on an externally pinned theorem. Buy from one provider, verify with a fresh consumer, publish and recover from a second provider. | Separate payment for discovery, checking and availability. Compare a new proof against a typed link to paid parents. Do not pay twice for two encodings of one obligation. | A different project imports the result into a real downstream proof. Withhold a parent, replace the provider and check that changing the library root prevents substitution. |
| 11. Proof engines and chain compilers | Run the same application through each eligible verifier. Expose what is still checked by a host or registrar. Carry the EVM optimizations into measured SBF and recursive controls where valid. | Attack shared layer and matrix arithmetic, openings, and deterministic preprocessing independently. Require full terminal decisions and a budget for every extra challenge. | Build a backend selector that predicts whole-operation cost under fixed assumptions, then test it against held-out payments, folds, upgrades and claims. It can reject an unsupported route. |
| 12. Persistent agents and upgrades | Give a suspended agent budgeted work in flight, a paid receipt, and an actual deadline. Persist its policy and outstanding obligations. | Share receipts for stable library work, handlers and program transitions. Measure private data that must survive to close each deferred claim. | Upgrade between authorization and delivery. Restore on another host after a fork. The new instance must resolve outstanding rights without reissuing them or inheriting excess authority. |

## Cut across the rows

These are experiments in getting the workshop to use its own code. A
second independent consumer should be able to delete a duplicate
implementation or reach something previously confined to a test.

| Source and second consumer | First test that could disprove the reuse |
|---|---|
| [Row market and risk](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs) → [PayWord journal](../../dreggference/crates/dreggference-node/src/chain/payword.rs) → dispute responders | Kill after recording the maximum expense and before confirmation. Reopen with an unresolved packet. Do not let a second job spend the same headroom. |
| [Pool5 path refresh](pool5-path-refresh.md) → wallet, auction seller, dormant worker | Apply one update to all three. Check each old prefix and new root locally. Membership alone cannot establish unspent status, available balance or finality. |
| [ServiceWatch](../../dreggference/crates/dreggference-sdk/src/service_watch.rs) + [Dragon's Breath](market-delivery.md) → proof jobs and service operators | Hand off while the previous actor still has a valid receipt. Reject a stale transfer after a more recent one was accepted. An absent voucher must not become an idle declaration. |
| [Proof repository](proof-repository.md) + [search delivery](proof-delivery.md) → paid upgrades and checking | Keep theorem identity stable across alternate proofs. Alter one imported assumption. A published checkpoint must not authorize the new theorem. |
| [Grant controls](market-grants.md) → application budget for a wallet, worker or game bounty | Deliver twice during and after challenge. Check actual balance changes separately from proof acknowledgements. Never convert voucher formats by relabeling them. |
| [Lean service checks](solana-service-proofs.md) → timeout, court and EVM challenge roles | Run each signed failure trace through the corresponding model. Require the same refusal, fee, state and eligible next action. Reuse the strategic theorem only after discharging its premises. |
| [Shared openings](shared-openings.md) → inference, recursive checking and batch claims | Choose different public points against the same table. Require parity against the individual checks. Do not reuse hiding randomness or a single-use private prover state. |
| [SBF layout work](solana-row-compiler.md) → EVM and recursive readers | Rebuild from one canonical descriptor. Differential-check addresses, transcript and all bank outputs before granting authority to any cheaper route. |

## Price work to run alongside feature work

Proposed targets for the Solana team, except the 25M EVM objective already
under discussion. Keep each current baseline as a runnable control.

* **Native payment.** From 50 packets, 34.47M CU to ≤32 packets and
  ≤25M CU on a complete independently spendable transfer. Try verifying
  early sections during upload. Hold the peak below 1.4M CU and report
  the largest signed packet. A cheaper calculator with no valid proof
  gets its own result column.
* **Ordinary Pool5.** From 159 collection and 157 refund packets to
  ≤100 each. For the 146-packet banked JoinSplit, the last arithmetic
  improvement saved about 51M CU versus flat and only 14 packets.
  At 268,890 proof bytes the raw proof alone needs at least 66 full
  4 KiB payloads. Redesign the opening and ingress together. Price a
  one-client fallback before reporting economies of scale.
* **Order execution.** Separate 100 public-choice and 142 proved-choice
  packets. Try to remove at least 25% from each with the same disclosure.
  Measure the complete maker lifecycle, including failed repayment.
* **Latency and working capital.** Aim to halve the time integral of locked lamports
  per completed operation. Track locked balances over time, p50 and
  p95 from actual timed repetitions, idle provisioning, early failure
  and recovery. Compare whole-run fees and permanent state separately.
* **EVM and proof.** Price a 25M-gas single spend, an independent exit
  and two-party RFQ separately. Report direct checks, extra randomized
  reductions, optimistic challenge paths, registered inputs and
  synthetic controls in separate columns. See [reduction budget](row-reduction-budget.md).
* **Host.** Count bytes recovered, peak RAM, CPU and network round trips
  per independently usable output. A fast partial evaluation is only a
  component. Give exact local recomputation a chance to win.

## First offline experiment

[Run the budget check](../../scripts/solana-swarm-budget) from the root.
It imports the existing [workshop catalog](verification-costs.md), runs
its Solana packet counts through the SDK's actual ReadyQueue horizon and
RiskAccount admissions, and checks them against the closed-form bound.
No Cargo build or RPC. The scenarios mix standalone, cumulative, historical
and component rows. They are not a workload distribution or a success rate.

```sh
scripts/solana-swarm-budget
scripts/solana-swarm-budget 4 500 250000 5000 1
scripts/solana-swarm-budget 4 500 1000000 5000 0
scripts/solana-swarm-budget 1 500 1000000 5000 0
```

Arguments are queue capacity, exclusive deadline in slots from admission,
fee-only risk in lamports, fee per attempt, extra charged attempts, slots
per queue turn and landing delay. Defaults are four jobs, 500 slots,
250,000 lamports, 5,000 per packet, no retries, one slot per turn and
two slots to land. These are deliberately hypothetical. The stress
test charges every packet to one operator, assumes no advance and
serializes the attempts. Use separate actors and real timing in the next
experiment. This test cannot establish on-chain liveness or eligibility
for a lease. Rent and permanent state would require a separate cash check.

| Existing observation | Packets | Minimum window under those assumptions | Base fees |
|---|---:|---:|---:|
| Eight zkLean statements, proof control | 49 | 295 slots | 245,000 |
| Everyday80 native transfer | 50 | 301 slots | 250,000 |
| Standard128 native transfer | 55 | 331 slots | 275,000 |
| Public CoReceipt choice and fill | 100 | 601 slots | 500,000 |
| Proved CoReceipt choice and fill | 142 | 853 slots | 710,000 |
| Banked depth-12 JoinSplit and payout | 146 | 877 slots | 730,000 |
| PayWord collection | 159 | 955 slots | 795,000 |

One paid retry exhausts the native transfer allowance before the final
attempt. Increasing the allowance to one million does not make the
longer flows meet 500 slots under this bound. At one job, the same
collection has a 478-slot bound. This suggests a concrete experiment
in deadline-aware parallel service. Reserve an independent worker for
imminent expiries, compare with shared rotation, measure throughput
lost, and refuse when neither route covers the worst case.

## Decision that belongs in the interchain row

[The model](../../dreggference/lean/Dreggference/InterchainConservation.lean)
requires absence from both global fill sets when reclaiming. The
[origin implementation](../../dreggference/crates/dreggference-wire/src/solana_fill/origin.rs)
sees a request, grace period and whatever evidence has arrived.
The [existing replay](solana-origin.md) injects its adapter root.
A missing relay and an empty destination look identical to the origin
while evidence is withheld. A timer cannot make the distinction.

Start with an independently pinned local checkpoint, bind chain, code
and vault, then prove the relevant outcome. The current
[target](../../dreggference/lean/Dreggference/Evm/DreggFiVaultCrossChain.lean)
has two entry points sharing one filled flag. A set bit cannot by itself
identify the payout route, full beneficiary or delivered note. Preserve
the shared replay guard. Check the fill and the commitment publication
separately or add a typed durable outcome. For strict no-fill require a
post-expiry destination anchor and a proved empty outcome, including
the assumption that fills can no longer be admitted. A missing anchor
leaves this route pending. For bounded local refund, explicitly assign
late-proof losses and price the underwriting. A local checkpoint and
successful inclusion check still leave remote finality open.

## Dispatch for the next cycle

The Solana window can immediately own four independent implementation
pairs. Coordinate with the active market, proof and settlement windows
through the board before editing their surfaces.

1. **Wallet and lease.** SDK stage operator plus restart tester. Reuse
   the signed Chrome fixture and prove a second payer can finish from
   public data. Deliver a callable local runner and per-role cash ledger.
2. **Slab and packet costs.** Opening specialist plus transport specialist.
   Share the same D12 transfer, collection and refund controls. Try
   reductions independently, then price their composition once.
3. **Trading and custody.** Independent wallet builder plus SBF application
   consumer. Demonstrate a first two-asset exchange with no joint witness
   and no partial debit. Retain the trusted-prover comparison.
4. **Interchain and failure semantics.** Target evidence reader plus
   Solana adapter consumer. Deliver one end-to-end local data path, one
   withheld case and an independently checked state-machine model.

For each pair, publish a working command, measured outcome, cheapest
observed alternative under the same assumptions, and one failure trace.
Keep a fast path only when it beats its control in a relevant unit.
Retain a useful negative result where it prevents another lane from
repeating a bad design. A blocked cryptographic experiment should never
stop another pair from shipping a usable flow.
