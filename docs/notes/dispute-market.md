# Who pays to check a disputed payment?

This is a local, optimistic alternative to [running the full verifier](incremental-sharing.md). The ordinary browser path requires no monitor. I would keep that path as the default. The experimental market prices a replay service and leaves an open problem in paying for independent observation.

## What the service sells

A buyer publishes the original public packet and names a primary and backup responder. The primary posts eight intermediate hashes. The packet fixes the endpoints of the nine-step check. A relayer can reconstruct the actual intermediate bytes using public RPC simulation with the same Lean-emitted EVM components. The contract sees only the hashes until someone requests a check.

On the quiet route the vault applies the result after an observation period. **An undisputed wrong result can therefore be accepted.** No threshold, bond size or payment split establishes that a watch service exists. A funded, independent watcher with sufficient data, computation and timely inclusion is a real extra assumption. A second observer that always trusts the first observer supplies no independent coverage.

The [local router](../../dreggference/scripts/RowService.sol.in) restricts the experiment to chain 31337 and excludes RFQ legs. It deploys a separate instance of a fixed [judge](../../dreggference/scripts/RowJudge.sol.in) per order. The normal verifier stays callable. An order reserves no nullifiers. In the browser test a fourth account paid the full nine transactions from public bytes with a live challenge. Both nullifiers were consumed. The later conditional claim was refused. That sponsor bore the actual gas and had no right to the challenge deposit. This is permissionless direct payment of network fees, with no protocol-sponsored loan or guarantee against paying for a stale spend.

## What remains due after ordinary settlement

Ordinary settlement retires the payment opportunity. The separate judge still owes a verdict and credits under the original agreement. Recheck the vault before buying verification or paying to submit a conditional claim. With a live challenge, continue monitoring the judge even when the vault already consumed the nullifiers. Missing a response can cost the primary its bond.

The [sponsor regression](../../dreggference/web/scripts/row-service.mjs) forks the same post-spend state and records the remaining calls separately from the sponsor's gas. With one open request, the expected credits are as follows.

| Remaining path | Primary | Customer | Challenger | Sponsor |
| --- | ---: | ---: | ---: | ---: |
| Answer in the primary window and close | 0.041 ETH | 0 | 0 | 0 |
| Let the response deadline pass and close | 0 | 0.021 ETH | 0.020 ETH | 0 |

Both branches must leave the vault unchanged after the direct spend and the judge empty after collection. These are assertions for the next local run. There is no automatic cancellation. Introducing one would change compensation for certified work and let a sponsor end an outstanding challenge. That would require an explicit policy for earned response fees, the primary bond and the right to finish an already funded challenge.

## The pricing rule

These are illustrative prices in ETH outside the private note.

| Event | Cash consequence |
|---|---|
| Order | Buyer pays 0.001. If no provider certifies within 32 blocks the buyer can recover it. |
| Certification | Primary locks 0.020. A 12-block challenge window begins. |
| Challenge | Anyone locks 0.020 for one specific link. There are nine distinct slots, no renewals. |
| Valid response | That link's 0.020 becomes immediately collectible by the assigned provider. No later failure takes it away. |
| Positive contradiction | The job stops immediately. Outstanding request deposits return, the challenger registered on that link gets the primary's 0.020 and the buyer gets the retainer back. |
| Silence | After the response window, outstanding request deposits return. The buyer receives its retainer and the primary's bond as service indemnity. No fraud bounty. |
| Successful service | The primary recovers its bond plus the retainer. Payment application separately checks the actual vault state. |

The primary's right to the fee runs through the end of the observation window plus 32 blocks. The backup then has 32 blocks. The fee recipient must match the current window. A third party can donate a reply but cannot redirect the credit. A positive contradiction requires a successful replay with the pinned input and a different successor. A revert, a missing preimage or a missed deadline alone earns no bounty. The rule attributes an obligation to an address. It cannot identify the cause of every abort. On a positive contradiction the job is rejected. A valid underlying packet can still settle through ordinary verification.

## Actual local receipts

A fresh Everyday80 browser payment used the same pre-order state for every branch. Successful service includes collection, buyer costs and vault application. A failed job includes refunds and leaves the vault untouched. The separate sponsor row counts only ordinary verification and application while the disputed order is open.

| Branch | Gas | What happened |
|---|---:|---|
| Quiet | 3,586,347 | 5 transactions through settlement and provider collection |
| One request at the bank and lane step | 17,749,291 | 14,084,658 gas to answer |
| Backup takes the same work | 17,798,169 | 14,116,436 gas for backup response and collection |
| All nine requested | 105,105,275 | All answered in reverse order, all nine fees paid |
| Wrong projected state | 13,394,266 | Successful contradiction cost 9,897,675 gas, job refused |
| Timed out | 3,598,690 | Challenger principal returned, no earned fee |
| Direct sponsor | 101,582,866 | Ordinary vault acceptance in 9 calls |

The quiet independent withdrawal took 3,637,946 gas, with 76,021 to publish the intervening root. Standard128 input controls used 3,956,283 and 4,043,888 respectively. Waiting is simulated by mining empty blocks. The short deadlines are laboratory settings.

A challenger forcing all nine accepted replies spends 0.180 ETH plus its own fees. At 1 gwei the example backup spends 0.014116436 ETH answering and collecting and earns 0.020 ETH. The difference is 0.005883564 ETH before overhead, capital, lost races or outside obligations. The forfeit covers even a 16,777,216-gas response at that price with 0.003222784 ETH left over. Higher gas prices can invalidate this bid. The extra work remains expensive in aggregate even when the requester pays.

## What Lean proves

[RowDispute.lean](../../dreggference/lean/Dreggference/Evm/RowDispute.lean) models up to nine distinct requests. Every finite adaptive prefix conserves paid and claimable amounts. On success or expiry, aggregate deposits less aggregate challenger refunds equal the total fees for completed answers. A separate identity covers a positive contradiction. A cost policy only admits an attempt if irrevocable income plus explicit risk covers spent and reserved costs. With zero risk it must refuse unfunded work. The policy is a model, not an enforced gas-price oracle. Accounting assumes successful transfers are final.

The [differential](../../dreggference/scripts/row_judge.py) checks 55 representatives of all request and response counts against actual Osaka credits, exercises each index separately, and collects an earned fee before a later failure. It does not exhaustively enumerate participant coalitions. The browser test additionally checks backup handover and a full sponsor bypass.

The model shows why a retainer is insufficient. If a checker can skip work for the same compensation, checking is rational only when its incremental expected reward and avoided penalty cover its cost. Rare errors can make bounty-only checking unprofitable. The buyer and challenger can be the same economic actor, so an indemnity creates a joint interest in delay. A registered complainant may also benefit from someone else's refutation. Blocking inclusion can have external value. Unbounded outside benefits defeat any fixed deterrent.

A fair scheduler can still serve every request too late. Bounding delays for each eligible action can establish a deadline. At seven blocks or less per response and one extra block of delay, nine replies fit the 64-block window if both responders can use the scheduled turns. A backup alone has only 32 blocks. A single timely challenge to a false link suffices if the judge answers only valid links. The monitor assumption, the actual step relation and the deadline remain explicit premises. This is not a UC or incentive-compatibility theorem.

## Reproduce

Use the [joined-row setup](joined-row.md) and a warm browser exporter. The command uses an isolated Anvil instance.

```sh
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2
(cd dreggference/lean && lean -j1 Dreggference/Evm/RowDispute.lean)
python3 -B dreggference/scripts/row_judge.py /tmp/dww-row-transfer
python3 -B dreggference/scripts/check_row_sharing.py service
python3 -B dreggference/scripts/check_row_sharing.py service --standard128
```
