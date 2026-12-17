# Ten wallets, a hundred bills and the cost of leaving

16 December 2026 · local S03 rate 8 · **simulation priced from archived gas**

The browser can already [pay several people from two leaves](pool5-next.md).
What should it select if users eventually want their money out? In one
100-bill workload, using the second input whenever possible costs **one
more send** and saves **23 independent withdrawals**. The net saving
is 18.8% across funding, payment, publication and cash-out.

The [browser](pool5-atomic.md) now offers **Combine two notes if possible**.
Keep single-first for users who want to separate receipts. Measure a
complete funded trace before changing the default. The [model](../../dreggference/scripts/pool5_economy.py)
uses actual receipt gas as unit prices. Only the underlying [standalone
wallet](pool5-next.json) and [shared verifier](p3-paired-exits.json)
experiments ran on Anvil. No new proofs or chain transactions ran here.

## A count that survives scheduling choices

Let D be the starting number of funded notes, P the number of actual
recipient payments, F the number of fee notes and C the positive change
outputs including self-consolidations. Let S count sends with only one
real input and O count wallets holding an odd number of notes at exit.
Every wallet pairs its own notes on exit when possible.

    2 × (send proofs + exit proofs) = D + P + F + C + S + O

Every positive note is eventually consumed once. Counting those notes
gives D + P + F + C. Counting the available input slots gives twice the
proof count, including one dummy for each single-input send and odd
wallet. Padding outputs have zero value and never enter the inventory.
A wallet opting for separate payouts would add more dummies.

The send count drops out. This explains why filling output slots can
shift cost into exits. In particular, a ten-deposit, 100-payment run
needs at least 55 proofs, including at least 34 sends. At the cheapest
direct prices in this model, even allowing zero change and perfect
pairing, that costs at least **618,750,592 gas**, or 6.19M per bill.
This is a loose bound for these prices, two inputs, three outputs, one
root publication per send and full liquidation. It says nothing about
the intrinsic complexity of a new verifier or a continuing economy.

## Same invoices, different policies

Each of ten wallets deposits 60 abstract units once. Over seven time
slots each wallet gets a shuffled schedule of 0, 1, 1, 1, 2, 2 and 3
outgoing bills. Each bill pays 1–5 units to a different person in that
slot. The example has 267 units of turnover. Everyone has sufficient
funds even without incoming payments. The ring below removes that luxury.

Each wallet processes instructions in order. A scheduling round lets
each payer propose at most one send, using published notes from earlier
rounds only. The scheduler tries the largest eligible prefix. It requires
distinct recipients, reserves a slot for positive change, and insists
on exact inputs for three outputs. If even the first invoice needs more
than two notes it first pays itself the sum of its two largest notes.
That preliminary operation costs a full send. A payment counts only
once, however many proofs prepare it.

| Policy | Sends | Positive notes before exits | Exit proofs | Send + publish M gas/bill | Full M gas/bill | All gas fees in ETH |
|---|---:|---:|---:|---:|---:|---:|
| One payee per send | 100 | 67 | 37 | 11.33 | 15.44 | 1.1706 |
| Up to two | 70 | 85 | 47 | 7.93 | 13.15 | 0.9968 |
| Up to three, browser selection | 68 | 85 | 47 | 7.71 | 12.92 | 0.9797 |
| Prefer two inputs | 69 | 43 | 24 | 7.82 | 10.49 | 0.7951 |
| Prefer two, collect two slots | 61 | 46 | 25 | 6.91 | 9.69 | 0.7348 |
| Prefer two, fee note each send | 89 | 126 | 67 | 10.09 | 17.52 | 1.3281 |

The first three policies prefer one funded input. Each policy minimizes
change within the preferred input count. Grouping and scheduling are
simulated. The [browser selector](../../dreggference/web/src/evm-select.ts)
itself takes a requested total and an exactness flag. The model treats
all notes as eligible within an account. A real wallet should only join
receipts the user permits it to use together. Public withdrawals can
reveal a recognizable sum.

The illustrative gas fee is 758,122,594 wei per gas from the archived
fixture, held fixed. Gas is paid externally. The ETH column covers the
whole run, including deposits and all withdrawals. It excludes deployment,
provider labor, proof computation, failed attempts and priority changes.

**Fees consume output slots.** The last row adds a separate collector
to the ten customers. Each customer send adds one unit for that
collector, on top of the unchanged bills. There is no fee for a self-send.
This leaves room for two customers only on an exact match. The collector
receives 89 notes and needs 45 more proofs for its own paired exits,
included above. Fee units move between balances and are separate from
the ETH gas bill. This stress case assumes an accepted service fee,
without implementing a fee marketplace or reimbursement. Test cumulative
service claims before creating a fresh operator note for each job.

## Timing, cooperation and recovery

* With ordinary browser selection, 92 bills settle in the first round of
  their slot and eight in the second. The two-slot policy delays 44 bills
  by one slot just to collect orders. Then 72, 22 and six settle in its
  first, second and third rounds. These are dependencies, not block times.
* Six rounds in the ordinary schedule have eight or more independent
  payers. Only four qualify in the two-slot policy. Each complete group
  of eight saved about 25.49M gas in the [matched shared-router
  experiment](p3-paired-exits.md), comparing the same eight proofs
  with one publication on either route. The group needs a certificate
  costing about 8.47M. If all eight submit directly after it lands, that
  cost is sunk. The ordinary standalone wallet uses a different router.
  No book discounts are applied to the table. Sharing the publication
  itself also has a distinct cost and progress tradeoff.
* After each round the simulation discards the reader's inventory and
  rebuilds it from successful positive openings and a spent-index set.
  The browser schedule has 434,248 memo bytes per cold reader, 214
  published leaves and 230 burns including exits. These counts omit
  statement, proof, transport, log and deposit transaction bytes. The
  test assumes complete histories, correct decryption and an authentic
  mapping from private notes to burns. It checks accounting after restart,
  without testing keys, archive availability, cryptography or RPC behavior.

## Two pressure tests

**Granularity.** All 256 coarse traces use the same distribution as above.
Each fine trace keeps the exact payer, payee, time and order, multiplying
units by one million and subtracting 0–9,999 subunits from each bill.
Pair-first wins through exit in all 256 matched comparisons in each
family. The median number of exact three-recipient sends under browser
selection falls from two to zero. Exact totals cannot be assumed for
arbitrary invoices.

| Median over 256 runs | Coarse proofs | Fine proofs | Coarse M gas/bill | Fine M gas/bill |
|---|---:|---:|---:|---:|
| One payee | 137 | 158 | 15.44 | 17.77 |
| Browser selection | 113 | 128 | 12.70 | 14.37 |
| Prefer two inputs | 93 | 100 | 10.49 | 11.27 |
| Prefer two, collect two slots | 88 | 95 | 9.91 | 10.69 |

**Spend what just arrived.** Every wallet deposits six units. Each slot
it pays the whole balance around a ring. In order the bills are (6),
(1,2,3), (6), (2,4), (1,2,3). Recipient j is j positions ahead of the
payer, starting at one. All 60 units circulate five times. On the third
slot each wallet has six but its biggest two notes total five. Ten
extra self-consolidation proofs are required under this rule. Both
selection preferences now tie at 60 sends including the ten merges
and 20 exit proofs for 902,467,548 gas. Separate bills take 110 sends
and 20 exits for 1,469,119,088 gas. The pair-first advantage is contingent
on wallet inventory.

## Reproduce

From the repository root, use Python 3 and Node with TypeScript stripping
(the local run used Python 3.15 and Node 26). Omit the last flag for a
Python-only replay. No network or build is required.

```sh
python3 -B dreggference/scripts/pool5_economy.py --check --compare-wallet
```

Without arguments the script prints the [forecast](pool5-economy.json).
It checks every instruction, per-holder payout, distinct consumption,
conservation, recovery and the proof identity. The optional differential
compares 47,520 ordinary and exact leaf selections or refusals under both preferences with
the actual TypeScript selector. The model uses a fixed output order for
accounting while the wallet shuffles. Equal values are interchangeable
for costs here. All index-dependent cryptographic work remains outside.

Standalone costs use the first and subsequent deposit samples, median
one-payee send, the two multi-payee samples, median publication, median
one-note full exit and the observed paired full exit. Single and paired
full cash-outs have no new leaves. The model deliberately reuses these
unit prices across different paths, amounts and tree sizes. Individual
receipts vary. Two matched rate-8 phases supply the separate eight-way
cooperation comparison.
