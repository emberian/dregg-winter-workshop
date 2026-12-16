# When should a participant stop waiting?

**A relay can recover the cost of shared work long before it can deliver the advertised average.** In the width-16 [DirectP3Lab run](p3-joint.md), three completed rows would have covered the certificate at the observed prices. All sixteen were needed to average at most 8M gas for the phase. One wallet paying directly instead would erase the headroom. These are two decisions a scheduler needs to make separately.

The [offline calculator](market-interruption-costs.py) checks the receipt arithmetic, then models interruptions. The funded worker example and the registered-model restart below answer different questions in quote units and elapsed seconds. There is no conversion between their evidence, money or proof profiles.

## Before paying for a certificate

Consider one phase, either transfers or withdrawals. The comparison uses the [same packets](p3-joint.json) on both routes in that phase. Write C for the wiring certificate, Dᵢ for direct execution, Sᵢ for certified execution and Δᵢ = Dᵢ − Sᵢ. Both routes paid the same amount to publish the root. With one publication and all other wallets completing directly, the modeled gas saved is

    sum of Δᵢ over certified completions − C − gas on refused attempts

The table sorts the paired savings smallest first. The first k whose sum covers C suffices for **any** k completions at those prices. Surplus is the minimum excess in gas at k. The race case fixes row zero as having already succeeded directly. Its measured failed shared attempt costs the calldata floor. Remove its saving from the candidates and add the failed gas to C. The other rows can still complete. For these captures the calculator enumerates the boundary subsets and checks that even the best k − 1 rows fall short. Each threshold counts completed rows after the **full** group was certified. Three packets cannot buy a width-16 certificate.

| Width | Log inverse rate | Phase | Clean k | Surplus | Race k | Race surplus | Headroom at 8M each, all shared |
|---:|---:|---|---:|---:|---:|---:|---:|
| 8 | 5 | transfer | 2 | 229,362 | 3 | 2,042,599 | −11,655,473 |
| 8 | 5 | exit | 2 | 227,622 | 3 | 2,034,381 | −12,000,336 |
| 8 | 8 | transfer | 2 | 229,316 | 3 | 2,482,075 | −1,457,741 |
| 8 | 8 | exit | 2 | 227,180 | 3 | 2,464,141 | −1,824,464 |
| 16 | 8 | transfer | 3 | 398,944 | 4 | 2,644,683 | 1,723,418 |
| 16 | 8 | exit | 3 | 394,732 | 4 | 2,628,899 | 1,088,710 |

These are aggregate savings. A separate agreement must pay the relay. The calculation holds gas per row and effect order fixed. Storage history, submission order, split publications, fees, missing packets and further refusals can change a mixed execution. Only the full direct and shared routes and the recorded stale controls were exercised. None of these experimental proofs carry a production privacy designation.

## After certification

The certificate is sunk. At width 16, row zero falling back to direct costs an extra 4,639,065 gas on transfer and 4,639,077 on exit relative to using its shared path. Submitting the now stale shared call adds 2,393,280 and 2,404,830 respectively. **Checking for an already completed effect can save that second charge.** A lookup alone cannot exclude a competing submission between observation and execution. A replacement relay needs the retained public packets, authority to publish and a fresh view of the relevant effects. The arithmetic book grants no spending rights.

For a participant with an executable direct fallback, suppose waiting t seconds has a gas-equivalent cost L per second. With chance p of obtaining the cheaper route by then and otherwise falling back cleanly, waiting has positive expected value when L × t < p × Δᵢ. This charges the whole window even if success comes earlier. The default scenario uses p = 1/2 and L = 100,000 gas/s. The smallest paired saving across the six phases gives about **23.19 seconds** of delay budget. Neither assumption is an observed rate. Include additional fees, any expected failed submission and publication differences before using the comparison. Skip the wait when it would jeopardize a deadline. Before certification, include any certificate fee the participant would bear.

The second calculator table asks what happens if the participant also pays for a competing submission on fallback. It uses only row zero because that is the row with an observed refusal. With conditional chance q of losing the stale call cost R after fallback, the waiting advantage before delay is

    p × Δ₀ − (1 − p) × q × R

This compares waiting to going direct immediately **without** a competing submission. If immediate execution also risks a race, include its expected loss on that side. For a deliberately pessimistic q = 1, the width-16 transfer needs p above 34.03% even at zero delay. At p = 1/2 the waiting budget drops to **11.23 seconds**. Use `--race-on-fallback 0` for a clean fallback. A displayed zero means there is no positive waiting budget. No measured frequency is implied.

## When the funded worker drops

The [service network](../../dreggference/crates/dreggference-sdk/examples/service_network.rs) buys verified generation with recovered auction proceeds. A retired donor has earned two ticks. The successor starts at zero, including after the 180-byte continuation. Two audit cuts in one run give the following serialized response and pin sizes.

| Pool5 profile | Idle successor, response / pins B | Completed, response / pins B | Increase, response / pins B |
|---|---:|---:|---:|
| Everyday80 | 2,148,179 / 578 | 4,098,458 / 1,148 | 1,950,279 / 570 |
| Standard128 | 2,148,686 / 578 | 4,099,013 / 1,148 | 1,950,327 / 570 |

Of 140 recovered quote units, 120 stay outside the two leases. Stopping at the idle cut pays 4 and returns 16, leaving the buyer 136. Finishing the two additional tokens pays 8 in total and returns 12, leaving 132. Those extra four quote units buy two verified steps. They are **not** a fee for retrying a response. The idle cut ceases to authorize the old outcome once the successor earns a tick. The watcher checked channel nullifiers after lost replies. The audit size differences measure evidence growth, excluding endpoint storage, retransmissions and ledger proofs.

## When only the acknowledgement is missing

The separate [registered 2B run](controller-restart.md#registered-2b-result) on hbox spent 549.41 seconds through the first resolved callback. After interruption the worker retained a 26,050,627-byte response. Its buyer retained a 1,740-byte controller and client checkpoint in addition to the other recovery material. Rechecking and delivering one payment took 38.71 seconds. Reopening after acceptance and reconciling the lost acknowledgement took another 3.43 seconds with zero additional ticks.

At the first cut, 42.14 seconds remained in this particular two-interruption trace. At the second, only 3.43 remained. Record which cut occurred before estimating a retry. Repeating the whole first phase would repeat startup and verification as well as proving. There is no measured fresh failover time for a second registered worker. This pre-review run used fixture slots and gives no live deadline guarantee.

## Reproduce offline

From the checkout, run `python3 -B docs/notes/market-interruption-costs.py`. It checks the paired archive, the two tables here, the threshold boundaries and mutation controls. Vary `--chance 1/4 --delay-price 200000` to price a different waiting scenario.

On hbox the local wave retained three extra logs. From that wave directory run

```sh
python3 -B docs/notes/market-interruption-costs.py --archive disruption/base/docs/notes/p3-joint.json --hbox .
```

The optional checks compare the service sizes and cold intervals against the source logs. They require `next/converged-Everyday80.log`, `next/converged-Standard128.log` and `cold/2b.log`. The calculator pins their hashes and the paired receipt archive. A different run requires reviewing the correspondence of the rows and refreshing the recorded sample. No chain client or prover is launched.
