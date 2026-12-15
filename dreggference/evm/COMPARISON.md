# Ethereum comparison and implementation tracker

Use the December 13, 2026 measurements in the [SEAL paper, Tables 2, 3
and A1](https://docs.sealpool.app/whitepaper.pdf) and its
[versioned benchmark record](https://github.com/Polylog-Labs/seal-mono-repo/blob/v0.3.0-rc.1/benchmarks/2026-12-13.json).
The paper URL is mutable. The copy used here has SHA-256
`ff65316d397af37d2489a4b77a1f9db0ee48c208fd0f31a549320800789c0ff0`.
The comparison script checks the published JSON digest.

## Where policy evidence belongs

The [Pool5 integration test](../../panzk/crates/panzk-zkvm/tests/pool5_joinsplit_poi.rs) compares identical public words for depth-12 clean inclusion and bad-gap exclusion. A single native run measured 176,216 proof bytes and 2.58 ms verification with UniformPlan Standard128, versus 1,194,624 bytes and 96.10 ms with MicroVoleith Fast128. These are different proof profiles. The linked 2-in/2-out relayer bundle test uses depth 2 and Fast128. Neither test proves arbitrary ancestry or exercises the Ethereum 2-in/3-out spend.

A venue can request separate evidence locally. If an effect depends on the result, prove the policy and its exact link to the consumed inputs inside the authorized transition. Record the accepted set roots, their issuer and freshness rules. For splits, joins and refunds specify which provenance predicates survive each transition.

The [vault](../lean/Dreggference/Evm/DreggFiVault.lean) already timestamps known roots and checks nullifiers against current state. Test wallet selection of a retained root containing all inputs. Measure observable output counts, events, fee routes and delivery sizes across ordinary and conditional operations. Fixed calldata slots alone do not equalize the number of inserted leaves.

## Sepolia payment leg of the interchain demonstration

[General recursion and the portal architecture](../../docs/notes/portal-recursion.md) guide the implementation. Keep application policies in Dregg programs. The gates below test the Ethereum leg. A public interchain result also needs real source settlement, authenticated remote evidence and independent recovery.

The [local staged route](../../docs/notes/joined-row.md) now settles a fresh two-input browser payment and a separate withdrawal on Osaka. The sender funded 200 wei from a deposit and a target fill. The recipient retained an invoice, closed the browser, then reopened without the sender and withdrew 150 wei. The vault and recipient balances changed by opposite amounts. Change of 45 and the 5 wei fee remain separate outputs. The browser uses test credentials and the originating Solana terms are synthetic.

| Everyday80 on local Osaka | Calls | Total gas | What the receipt establishes |
| --- | ---: | ---: | --- |
| Accepted private transfer | 9 | 101,589,007 | Fresh proof, two burns and three outputs |
| Root publication | 1 | 76,021 | Outputs become usable against this root |
| Independent withdrawal | 9 | 101,649,933 | Recipient reopened and exited with one real input and one dummy |
| **Through recipient exit** | **19** | **203,314,961** | Excludes setup, funding and prior root publication |
| [Atomic ETH and token trade](../../docs/notes/settlement-rfq.md) | 19 | 203,330,266 | Two full proof approvals, atomic exchange and root publication |
| Trade through both payouts | 37 | 406,562,675 | Both wallets independently reopened and withdrew |
| Trade through all four exits | 55 | 609,773,256 | Both change notes withdrawn too, empty vault balances |
| [GF128 price control](../../docs/notes/settlement-direct.md) | 1 | 12,760,231 | Honest opening of random data, synthetic messages, failed payment equality and rolled-back effects |

The [wider cost controls](../../docs/notes/settlement-wide.md) price the complete opening on a random table. Their payment equality fails and their vault effects are deliberately reversed. At the fixed report quote of 0.758122594 gwei and $1,399.855 per ETH, $30 allows 28,268,239 gas in total. The GF192 control fits that budget over two transactions and the GF256 control exceeds it over three. Neither changes the accepted payment or trade cost.

### Shielded payment and trading demonstrations

1. **Receive and spend twice.** Alice pays an offline Bob who supplied no invoice salt. Bob restores his wallet from his retained secret and the promised public or encrypted feed. He pays Carol after unrelated deposits, then Carol independently withdraws. Separately spend Alice's change and the relayer's fee. Test dropped replies, expired delivery and a replacement relay. Identify what the [pickup service](../../docs/notes/market-delivery.md) promises to retain.
2. **Trade atomically.** The [local bilateral quote](../../docs/notes/settlement-rfq.md) passed. Two independent browser wallets traded 100 wei for 250 mock token units. The [host](../../docs/notes/settlement-rfq-host.md) consumed both approvals and published one root in 295,807 gas. Expiry and a stale second input left the first wallet's notes untouched. A public observer can link the two legs. The counterparty knows the negotiated terms. Next demonstrate recovery without the shared test conductor and measure disclosure after an abandoned quote.
3. **Clear a funded book.** Reserve competing bids and asks. Prove the allocation and issue private proceeds, change and refunds from those exact reserves. The [SDK partial-fill fixture](../crates/dreggference-sdk/tests/funded_pool5.rs) starts with trusted funds and clear amounts. Its buyer reserves 250 quote, recovers ten goods and 140 quote, and the seller is owed 110 quote. Demonstrate both wallets spending, and an unfilled owner reclaiming after expiry with the book gone. A successful fill and its refund must consume the same right. State whether the book is complete and who can learn losing limits. Correct clearing of a supplied list alone cannot answer either question.
4. **Close the interchain purchase.** Use the [Lair and call boundaries](../../docs/notes/portal-recursion.md) to separate authority from observation. Reserve on Solana through a Powercall, accept the target fill, authenticate the finalized remote effect, and credit the winning 32-byte solver key once through the response Anchorcall. Demonstrate independent recipient exit and a separate no-fill refund. Exercise a timely fill racing a refund. The [local origin test](../../docs/notes/solana-origin.md) injects the adapter root.

A public rehearsal would also need independently checkable network scope, verifier digest, deployed code, wallet configuration and receipts. All measurements above are local.

A registrar-admitted root can exercise wallet plumbing locally, but it delegates validity to the registrar. Keep any such rehearsal out of the direct-verification and gas comparisons. If a complete proof exceeds the cap, price staged verification separately with the same immutable public claim and proof binding throughout, live checks at final consumption and accounting for every transaction.

The direct payment route bypasses general SemVM recursion. The [fixed-point verifier](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs) rebuilds public matrix evaluators from the books and decides carried claims on the host. The [EVM component library](../lean/Dreggference/Evm/Zku1SemVmVerifier.lean) has no verifyReceipt entry point. A constant-size universal receipt remains a research goal. Raising the separate Spine bridge limit cannot complete the payment verifier.

### Earlier December 15 model for a single call

Run [row_spend_budget.py](../scripts/row_spend_budget.py) after generating the standard JSP2 statement and [joined row fixtures](../../docs/notes/joined-row.md). This models a full-leaf encoding with derived positions, the actual hint and the same eleven public fields. No contract accepts this proposed encoding yet.

| Seed 25 | Amount |
| --- | ---: |
| Proof with full leaves and quotient hint | 105,696 B |
| Envelope / ABI calldata | 106,048 / 106,436 B |
| Intrinsic gas / calldata floor | 1,713,176 / 4,251,440 |
| Joined opening execution | 9,825,412 |
| Separate settlement proxy | 167,749 |
| Modeled subtotal before remaining checks | 11,706,337 |
| Remaining to 16,777,216 | 5,070,879 |
| Entire verifier allowance at 4,456,311 | 2,575,386 |

The subtotal combines a Cancun execution instrument with a separate settlement test and Osaka calldata accounting. The remaining margin must also cover call overhead, memory expansion and any gas needed to enter nested calls. The quotient already consumes packed tower hints. Counting their conversion as a future saving would double-count an existing optimization. The first target is a complete direct spend with no supplied intermediate claims. The reference price requires a further major reduction in execution.

The [browser preflight](../web/src/evm-snapshot.ts) checks a Sepolia snapshot against independently configured addresses, scope and spend key digest. It checks code presence. Deployment and runtime identity still need independent confirmation.

The [column weight diagnostic](../../docs/notes/row-h.md) matched all 512 entries on seeds 23–25. Factoring reduces the operation model from 35,145 to 1,829 extension products at the cost of extra bit operations and lookup tables. Its EVM cost is still unmeasured.

The modeled opening alone exceeds the entire reference verifier allowance by 7,250,026 gas. The floor leaves 204,871 gas below the standalone reference. At the 3M stretch goal even zero execution would require removing the equivalent of at least 31,286 nonzero bytes. For one funded-pool deposit, one standalone root publication and one self-submitted transfer, the published reference totals 5,605,274 gas. The two measured local setup calls cost 150,530 gas, leaving 5,454,744 gas for a break-even transfer in this combination. Shared publication changes the economics. Neither comparison includes withdrawal.

## Reproduce the measurements

From the repository root, with Foundry available, run

```sh
python3 dreggference/scripts/deposit_gas.py --hardfork osaka --json /tmp/receipts.json
python3 dreggference/scripts/compare_evm.py /tmp/receipts.json
(cd dreggference/evm && forge test --offline -j2 --match-path test/DreggFiSettlementCost.t.sol -vv)
(cd dreggference/web && DSIG_THREADS=2 node scripts/evm-check.mjs --settle)
(cd dreggference/web && DSIG_THREADS=2 node scripts/evm-check.mjs --rfq)
```

For offline use pass `--reference PATH` with the released JSON. See
[the browser instructions](../web/README.md) for dependencies. The script
compares new local measurements with published receipts. It does not rerun
the reference contracts.

## What the numbers cover

The local run used Anvil 1.7.1, the reference 1.5.1. Both used Osaka,
chain 31337 and local contracts. Receipt gas includes calldata and intrinsic
gas. Exclude deployment and setup. Publish roots separately unless an action
explicitly includes publication.

| Receipt | Local gas / calldata bytes | Published gas / calldata bytes |
| --- | ---: | ---: |
| First ETH deposit | 95,913 / 100 | — |
| ETH deposit into funded pool | 61,713 / 100 | 120,484 / 164 |
| Standalone root publication | 88,817 / 4 | 1,028,479 / 4 |
| First ETH deposit with immediate publication | 154,582 / 100 | — |
| Direct transfer verification | — | 4,189,650 / 81,764 |
| Self-submitted transfer | — | 4,456,311 / 81,220 |
| Two-note relayed transfer with fee | 101,589,007 / 385,284 over nine calls | 4,478,156 / 82,372 |
| Two-note ETH withdrawal | — | 4,482,407 / 82,372 |
| Intent fill with 10 bps fee | — | 4,627,739 / 81,540 |
| Intent fill, two orders and two proofs | — | 9,244,282 / 164,484 |
| Atomic RFQ, both legs | 203,330,266 / 770,508 over 19 calls | 8,790,619 / 162,436 |

For RFQ compare two independent parties settling both legs atomically. Record
who learns the pair and size, who can decline after seeing the quote, the
deadline, and whether both recipients can recover and spend. SEAL §4.6 keeps
pair and size off chain but discloses the request to solicited makers.
Track uniform-price auctions separately in the [workshop](../../docs/WORKSHOP_STATE.md).

Local standalone publication follows two deposits. The deposit ABIs and
recovery data differ. Record the exact prefix, token, payer, prior publication
and fee path on every run. A direct verification call in Forge costs 2,896,476
gas in the reference. It excludes transaction and calldata costs.

The local Foundry test isolates settlement by subtracting the nested
test verifier frame. At a padded proof length of 108,040 bytes, the transfer
uses 167,749 gross execution gas outside that frame. At 128 bytes, transfer
and full ETH withdrawal cost 123,489 and 163,165 respectively. Both append
three commitments. These measurements use the Cancun Foundry config and
exclude calldata, intrinsic gas, refunds and a subsequent publication. Leave
the receipt cells empty until a real terminal verifier checks the spend.

### Target for the terminal verifier

Run `python3 dreggference/scripts/opening_budget.py` to split the seeded
proof into components and vary the fold width, rate and cost of paths.
The [recursive proof budget](../../docs/foundations/recursive-proof-budget.md)
compares these estimates with Mina's approach and distinguishes a lattice
fold from a complete settlement proof.

The seeded Quarter proof is 93,656 bytes. Include 352 bytes for the
public words required by the statement front, then ABI padding and the
spend header. The 94,404 calldata bytes cost 1,521,264 gas at ordinary
intrinsic prices and set a 3,771,660 gas floor. With the 167,749 gas
settlement proxy, a verifier could use 2,082,647 gas before exceeding the
floor, or 2,767,298 gas to match the 4,456,311 gas reference receipt.
These numbers are budgets for this encoding. The measured binary Merkle
subcheck alone costs 32,385,074 gas in the Lean runtime. The
[packed tree probe](README.md#packing-verifier-arithmetic-into-256-bit-words)
reduces this to 9,025,306 execution gas. Integrating that result into the
emitter and deriving the indices and expanded leaves remain open.

The [direct WHIR experiment](test/Jsp2WhirPublic.t.sol) checks a polynomial
opening and its public inputs. The [12,392-cell trace](README.md#settlement-experiments)
fits n14. Resizing from n16 and changing the folds to 5/3/2 reduced the
seeded opening from 56,780 to 43,136 bytes and the Osaka transaction with
public inputs from 3,257,897 to **2,594,318 gas**.

| n14 Johnson128 ZK check | Calldata bytes | Osaka receipt gas |
| --- | ---: | ---: |
| Opening only | 43,268 | 2,470,631 |
| Same opening plus public inputs | 43,588 | 2,594,318 |

The Foundry estimate for the second call is 2,597,226 gas. Run
`(cd dreggference/web && node scripts/evm-check.mjs --terminal-only)`
to reproduce both receipts without a browser. Reserving 167,749 gas for
settlement leaves **1,694,244 gas** against the self-submitted transfer
reference for private constraints, extra calldata, call overhead and any
settlement cost above the proxy. Reprice the full transaction once those
constraints are included. The [recursive tree experiment](README.md#settlement-experiments)
also checks a partial claim and currently expands a single proof.

### Immediate settlement and local acceptance

Run [`python3 dreggference/scripts/settlement_budget.py`](../scripts/settlement_budget.py)
to compare two proposed services. Immediate settlement would verify a spend
on Ethereum before crediting it. With local acceptance the recipient would
verify funded ancestry and wait for Ethereum to order authenticated spend
tags. A later checkpoint would validate the ordered transfers on chain.
Keep pending outputs separate from spendable vault roots.

The model uses one order per transaction. Its illustrative 4,648 bytes
include 352 public bytes and two 64-byte keys with 2,084-byte
[one-time signatures](../../qsag/crates/qsag-core/src/jorts_keccak.rs).
All bytes are priced as nonzero before framing. Each hidden note must bind
its unique authorization key. The signatures must bind the entire order.
The existing relation does neither. Standalone guard security needs review.

With proof delivery off chain, the order floor is **206,920 gas**.
Appending the same 93,656-byte JSPQ proof for availability raises it to
**3,935,580**, already 163,920 above the immediate floor. At a target of
one million gas per transfer the off-chain case leaves at most 793,080 gas
for a solo checkpoint or 6,344,640 for eight orders. These are budgets.
Use `--target`, `--order-exec` and `--checkpoint-gas` to vary the target,
order execution (including 800 chain steps and state writes) and total
checkpoint gas across all calls. Each call must fit its own gas limit.

Count encrypted delivery, root publication, proof retention and recovery
separately. Test a two-hop payment followed by a unilateral exit with both
senders and the operator offline. Require bounded exit cost and hidden
ancestry before treating local acceptance as a usable payment.

### What sharing a proof buys today

The [Spine conservation benchmark](../../panzk/crates/panzk-zkvm/examples/conservation_batch.rs)
shows a real benefit and its limit. In one Standard128 run, three individual
proofs totaled 353,624 B versus 181,176 B together. At sixteen, 1,897,840 B
became 475,944 B. Of that joint proof, 207,736 B was the shared opening and
268,208 B remained. Both the per-turn messages and the opening matter.
Multipath sizes vary with the challenges.

One prover derives all witnesses from public conservation statements. This
excludes private JoinSplit data, nullifier proofs, receipts and settlement.
Do not apply this ratio to independent wallets. First show that the prover
can combine their evidence without learning the private openings.

```sh
DSIG_THREADS=2 cargo run --locked -j2 -p panzk-zkvm --profile test --example conservation_batch
```

### Client comparison

Both direct relations have two inputs, three output commitments, uint128
amounts and a 32-bit leaf index. The local tree has 16 four-way levels. SEAL
has 32 binary levels. The native fixture measured 106,120 bytes for Small
and 93,656 bytes for Quarter. SEAL reports 79,264–79,456 bytes for its EVM proof.
The profiles differ. Its P100T direct proof reports 105.67 bits for the
smallest term and 104.72 bits when summing the error terms. Our
[conditional QROM opening certificate](../../dsig-v2/lean/Dsig/ConcreteSecurity/EvmJoinSplitPlan.lean)
targets 128 bits for the opening. Neither figure establishes the other
system's whole-protocol security.

Local Chrome 159 ran the two-input self-transfer workload three times per
mode. Median times for runs two and three include witness construction and
the local proof check. They exclude module loading and tree construction.

| Schedule | One thread | Three threads | Wasm linear memory, one / three |
| --- | ---: | ---: | ---: |
| Fast | 1.664 s | 0.732 s | 37.94 / 40.88 MiB |
| Small | 2.212 s | 0.916 s | 135.19 / 151.63 MiB |
| Quarter | 2.395 s | 1.006 s | 155.50 / 194.31 MiB |

The reference reports
4.35–4.80 s single-threaded and 0.82–0.90 s threaded on an M4 Pro, with 12
Chromium or 8 WebKit threads. For a speed comparison rerun both clients on
one machine with matching threads, browser version, cache state, timer
boundaries and process memory sampling. Keep raw repetitions.

### Acceptance criteria for the remaining work

| Workstream | Current boundary | Next test of parity |
| --- | --- | --- |
| Settlement | The staged verifier settled a two-input transfer and an independent withdrawal on local Osaka. | Test a fresh one-input private send and establish a real lower-cost payment with matching prover, terminal and live vault acceptance. |
| Delivery and recovery | Passkey custody, snapshot reconstruction, proof-bound memo hashes and a log event. | Download the whole encrypted feed, authenticate each envelope against settlement, restore incoming notes from an encrypted export or sender file after relay expiry. Recover change and deposit openings without a daemon. |
| Pending payments and links | Current standard inputs require one owner. Cross-chain refunds concern escrow. | Prove claim and refund branches with a shared nullifier and a delay measured from the recorded root. Test both orderings, old roots and a lone recipient. |
| Relaying | A private fee note is possible. The benchmark withdrawal also uses a fee note. | Bind fee, expiry, submission context and delivery hash. Test sponsored permit deposits, a public withdrawal fee, relay failover and direct resubmission. Compare equivalent fee types. |
| Aggregation and consolidation | A shared prover can batch work. Independent client aggregation and eight-input EVM consolidation remain open. | For 1, 2, 4, 8 and 16 withdrawals, count all authentication, certification and settlement receipts. Test partial queues and direct exit. Track root publication separately. |
| Trading and yield | CREATE2 deposits, CoReceipt fills, cross-chain intents and a yield adapter have contract tests. | The [two-leg private quote](../../docs/notes/settlement-rfq.md) passes locally. Test a bound contract call with a minimum return and a failed redemption. |
| Solana → Ethereum | [Local native SOL escrow](../../docs/notes/solana-origin.md) checks the full payee key against an injected adapter root. The [local EVM run](../../docs/notes/joined-row.md) uses synthetic origin terms. | Authenticate finality between hosts. Show solver credit or refund and independent recipient spending. Measure visibility of amounts, addresses and intent IDs. |
| Wallet privacy and disclosure | Local membership checks and scoped viewing keys exist. | Test separate receiving addresses, account export and restore, selective proof of control that cannot settle, and explicit disclosure of who learns each field. |

The reference's sixteen-withdrawal figure is 18,810,536 gas over **four**
transactions, with a two-input first withdrawal and fifteen single-input
withdrawals. Its eight-action mixed batch is a different workload. Neither
is a rule for publishing a deposit root. Never divide a joint prover's cost
by sixteen to estimate the latency or price of the first independent user.

### Experimental fixed payments

The [CHP1 native experiment](../../docs/foundations/recursive-proof-budget.md#what-now-runs)
uses one public group with private slot selection. It includes private
ownership and output binding. The scope, prefix publication, nullifier set
and asset transfer still require a settlement implementation. Compare this
service separately from the two-input JoinSplit.
