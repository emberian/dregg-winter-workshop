# Two incoming notes, one independent payout

Sixteen senders each funded two 100-wei inputs on local Osaka Anvil.
Each paid three different recipients 80, 70 and 50 wei. There were
24 recipient wallets, each paid twice by different senders in two
separate batches. Each recipient redeemed both notes to one public
destination in one spend. The 24 balances increased by 160, 140 or
100 wei respectively. All wallets then reopened, found two historical
notes and zero spendable notes. The vault ended empty.

| Rate | Verification | Send per note | One payout | Redeem per note | Send through payout per note |
|---:|---|---:|---:|---:|---:|
| 5 | Shared | 3,120,871 | 9,403,006 | 4,701,503 | 7,822,375 |
| 5 | Direct | 4,183,066 | 12,589,320 | 6,294,660 | 10,477,726 |
| 8 | Shared | 2,700,980 | 8,143,899 | 4,071,950 | 6,772,930 |
| 8 | Direct | 3,763,170 | 11,330,223 | 5,665,111 | 9,428,281 |

All entries are gas means rounded to whole gas. There were **48 payments
and 24 withdrawals** in each run. Send means divide the two transfer
phases by 48. Payout means divide the three withdrawal phases by 24.
Redeem means divide those same withdrawal totals by 48. The last column
divides the whole bill by 48. Each phase includes a root publication.
Each shared phase includes a separate eight-wallet wiring certificate.
The direct control uses the same packets on a local snapshot, including
one publication per eight calls. It does not measure the latency or
publication cost of a lone user. [Receipt archive](p3-paired-exits.json).

Funding and its publication cost 1,752,615 gas per run. The verifier
deployments cost 39,084,075 and 38,961,141 gas respectively. The
vault cost 5,194,315 gas to deploy. These setup and deposit costs are
separate from the amortized figures above. Kimi's review prompted the
separate accounting. GLM returned no report. Gas excludes relay labor
and off-chain proof generation. The rate-8 browser needed one extra
local proof attempt on two sends and two withdrawals. Rate 5 had no
retries. The archives check accounting and profile consistency. Only the
funded runs execute the verifier and live state changes.

## What changes for a recipient

The previous one-note case used a dummy second input. A wallet with
two valid notes for the same asset in this vault can choose one public
payout instead. The wallet obtains both membership paths from the same
pinned public scan, checks both commitments, and proves consumption
of two distinct inputs. The test matches both source positions to
the two groups of sender outputs. A failed or missing relay leaves the
original direct proof usable. The test settles the first row directly
on a separate branch, confirms that its shared attempt is stale, and
finishes all other rows.

This amortizes a proof over two receipts. A one-note user can still
leave immediately. A pair produces a public sum at one address. The
recipient must agree to that grouping. Each sender in this experiment
uses all three output slots. The [change experiment](p3-salted-joint.md)
uses one slot for the sender and two for payees.

The workbench shows the recorded withdrawals under the salted payment
runs. In its separate browser proof exercise choose **Withdraw from two
notes** to try 60 plus 40 units with a full or partial withdrawal. That
exercise checks JSPE locally with fresh test keys. The funded runs use
S03 and the Lean-generated EVM verifier. Rate 8 includes the disclosure
screen. Rate 5 omits it. General zero knowledge remains open.

## Reproduce

Use the threaded dependencies from [salted delivery](p3-salted-delivery.md).
The per-note budgets are checked independently of the whole-spend
phase ceiling. Archive mode checks the recorded arithmetic. Live local
mode rebuilds the wallet when supplied the dependency targets.

```sh
scripts/check-direct-p3-payment --archive --batch --salted --delivery --pair-notes --rate 8 --send-per-note 3000000 --redeem-per-note 5000000
scripts/check-direct-p3-payment --batch --salted --delivery --pair-notes --width 8 --rate 8 --rank-check --stream-salts --p3-target "$COSET_WORK/target" --axis-deps "$P3_NATIVE_DEPS"
```
