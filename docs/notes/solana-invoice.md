# Spend a native JSP2 invoice after the sender leaves

Run `scripts/check-solana-rows --invoice-paid` from the repository root
with the [Chrome and SBF prerequisites](solana-rows.md). Compare with
`scripts/check-solana-rows --invoice` for subsidized withdrawals. The
ignored Rust tests are `funded_browser_paid_invoice_route` and
`funded_browser_invoice_route`. Both use local LiteSVM,
signed v1 packets, an Everyday80 row verifier and separate Chrome
processes with test PRFs. No live transaction or remote finality
assumption enters the result.

The users start without a funded transaction signer. A depositor funds
Alice twice. The same 50,000,000-lamport opening appears twice on
purpose. Each payment consumes one position. The second deposit lands
after proof generation and immediately before the first payment's final
packet. That stale packet fails at the spend instruction. Both markers
remain absent and the staged proof is unchanged. The closer updates the
append position and uses the same historical root, proof and statement.
No wallet reopens to authorize that retry.

Bob asks for two separate invoices. He forwards the first to Carol and
withdraws the second. Carol withdraws independently. Both restore their
own invoice bytes and test PRF in fresh Chrome processes. Neither gets a
leaf index, transaction reference or path from the sender. A final Alice
restart finds both matching deposits spent and returns without proving.

## Paid withdrawals

The wallet checks a positive fee below the gross amount, a positive
closer share and the separately expected net. The withdrawal proof
debits the full input. The recipient word carries the low 20 bytes of
the exit key. The memo is Keccak-256 over these concatenated fields
in order.

```text
ROWEXIT1 || verifier32 || recipient32 || sponsor32 || writer32 ||
capital_bps_u16le || upload_bps_u16le || fee_lamports_u64le
```

The wallet and verifier reject a memo whose low 20 bytes equal the
recipient suffix. This keeps the two routes disjoint. A plain
withdrawal uses its full recipient as the memo. The paid spend binds
the complete recipient and operator quote. It pays the net recipient
and three service shares, returns the lease and refunds the writer's
bond inside one spend instruction. The closing payer can change.

On a fork of each pre-settlement bank the test changes only the upper
recipient bytes, changes a rate, strips the terms and sponsor, or uses
the memo as a plain recipient after stripping them. Each attempt must
reach the spend after the last crank and roll back the stage, pool,
record, markers, operator accounts and payout. Only the failed
transaction fee remains. These separate controls are outside the
route's cost.

## Two runs on one local SBF build

Each route generated fresh proofs. The paid route used 21 writer
packets and 29 closer packets per leg. The closer's last packet
included settlement and lease return. The final control exit needed
only 20 writer packets because its proof was shorter.

| Paid leg | Delivered lamports | Proof bytes | Signed bytes | CU |
|---|---:|---:|---:|---:|
| Alice → Bob A | 46,500,000 | 77,264 | 89,214 | 34,487,658 |
| Alice → Bob B | 46,500,000 | 77,504 | 89,454 | 34,481,758 |
| Bob A → Carol | 43,000,000 | 77,984 | 89,934 | 34,489,099 |
| Bob B → exit | 43,000,000 | 77,936 | 89,885 | 34,493,397 |
| Carol → exit | 39,500,000 | 76,928 | 88,877 | 34,478,420 |
| Five paid spends | | 387,616 | 447,364 | 172,430,332 |
| Control with two subsidized exits | | 386,752 | 446,365 | 172,437,856 |

The paid route took 250 signed packets with a maximum of 4,028 bytes.
The control took 249 with a maximum of exactly 4,096. Peak CU was
1,315,517 for both. Each run also required two deposits and lease
funding (three packets, 988 signed bytes and 32,006 CU) and the
deliberate stale attempt (one transaction, 1,053,531 CU and 5,000
lamports). The final vault held only its rent. All ten nullifiers
were distinct. The 1.5 SOL line was fully available in its reserve
after each spend. That line is fixture capacity, separate from the
actual advance and the sponsor's cost of capital.

For each 3,500,000-lamport service fee with no priority bid, the
sponsor gets 70,000. The writer gets 210,000 and spends 105,000 on
signatures for a 21-packet upload. The closer gets 3,220,000, spends
145,000 on signatures and leaves 2,926,080 in the two marker accounts
and publication. The three roles together retain 323,920 before setup,
retries and overhead. The failed attempt reduces the first closer's
take by 5,000.

| Actual lamports over five spends | Paid exits | Subsidized exits |
|---|---:|---:|
| Bob and Carol receive at exit | 82,500,000 | 89,500,000 |
| Service fees | 17,500,000 | 10,500,000 |
| Signature fees including stale retry | 1,255,000 | 1,250,000 |
| Durable account balances | 14,630,400 | 14,630,400 |
| Operator margin | +1,614,600 | −5,380,400 |

The paid route covers these measured costs for each operator. The
sponsor retains 350,000, the writer 525,000 and the closer 739,600.
The table excludes setup, priority bidding, the cost of capital,
off-chain work and further failures. This one successful sequence
cannot establish profitable service under arbitrary inclusion delays
or repeated competing settlements.

## Wallet boundary

The [wallet adapter](../../dreggference/web/src/solana-invoice.ts) handles
one exact-value funded note and one fee-bearing invoice or a full exit
with or without a service fee.
The recipient retains a 137-byte opening before sharing it privately
with the payer. Its fields are `DRGINV01`, profile byte, pool scope
(32 bytes), amount (little-endian u64), owner root (32), random salt
(24) and commitment (32). The browser checks scope, profile, ownership,
commitment, amount, quoted fee and a separately supplied commitment pin.
The caller supplies a trusted payment instruction and full destination.
The fixture uses a local channel. This wire alone authenticates neither
a payee's identity nor the quote's commercial terms.

The [SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs)
checks the bounded publication prefix, frontier and publication roots
against its authenticated bank reader. The wallet enumerates matching
positions, reconstructs the path, previews the statement and checks
the current real and dummy markers. A historical root alone cannot
establish spendability. Different operations draw new dummy and empty
output salts. A retry keeps the actual staged proof. The public relayer
needs only the statement, digest, proof and service terms.

The [test driver](../../dreggference/crates/dreggference-sdk/tests/support/row_invoice.rs)
plays the separate wallet store, marker reader and operator roles.
Private test openings are temporary plaintext files with mode 0600 on
Unix. The driver deletes them on normal drop. The local marker reader
sees nullifiers. Sending those lookups to a public RPC would expose them.
The test does not implement production key storage, private RPC, a
replacement market, guaranteed inclusion or a general coin selector.

## Deciding whether to accept a paid exit

Use `RowExitQuote::covers([capital, upload, finish], min_net)` before
issuing the quote. Supply costs in lamports, including the desired
allowance for capital, storage, priority fees, retries and work. The
fixture tests 5,000 for capital, 105,000 for 21 signatures and 3,076,080
for persistent accounts and 30 closer signatures. The 3,500,000 quote
passes with a net floor of gross minus 3,500,000. Raising that floor by
one lamport or raising the closer cost to 3,220,001 refuses the quote.

The [interval calculation](../../dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs)
takes the robust service minimum and caps the price at gross minus the
larger of one lamport and the wallet floor. A floor above gross fails.
The lower bound covers every representable service price at or above it.
This distinction matters because two rounded shares can rise on the same
lamport, reducing the closer share by one. An isolated affordable price
below the robust minimum is deliberately outside this policy.

[Lean](../../dreggference/lean/Dreggference/RowService/Fees.lean)
proves `exit_range_iff` and `exit_conserves`. Every accepted price for
a u64 gross amount covers the three cost caps, leaves a positive net
meeting the wallet floor and conserves gross. The signature still
authorizes exactly one price. Run `scripts/check-solana-service` for
528 exit-range comparisons, including overflow boundaries, and the
other service controls. These are arithmetic and model results. The
signed SBF test separately checks account routing and rollback.

## What would change the quote most

A 50-packet spend costs operators 250,000 lamports of base fees and
2,926,080 retained in accounts. At zero priority bid, eliminating all
base fees would save 7.9% of those two items. In this LiteSVM run the
two 8-byte spent accounts each retain 690,880 and the 176-byte
publication retains 1,544,320. These are locked balances. They are
distinct from signature charges and the recoverable stage advance.

Run [scripts/solana-state-cost](../../scripts/solana-state-cost) for a
candidate layout. Keep both exact 32-byte nullifiers, the published
root and all three output commitments. Store 64 entries per page,
with a 56-byte header. Spread the spent set over 256 prefixes. Each
spend is still independent. On the observed local rent schedule, the
following are *modeled average retained lamports per spend*.

| Completed spends | Grow on use | Provision each page at first use |
|---:|---:|---:|
| 1 | 3,775,869 | 65,182,909 |
| 5 | 2,999,223 | 30,792,639 |
| 256 | 1,798,679 | 10,474,896 |
| 4,096 | 1,048,385 | 1,373,505 |

The model assumes independent uniform prefixes and a homogeneous
spend-only history. It omits any new index, proof or account-lock cost.
An adaptive user may select a crowded or empty prefix. A new page
adds 934,720 lamports of overhead. A spend touching three fresh pages
locks 3,779,520 before fees, exceeding the current quote. A flat quote
therefore needs an explicit reserve or a payer for each new page.

Before changing the layout, require an exact duplicate check across
overflow pages, a bound on the accounts a single exit needs, a fallback
for unavailable path providers, private lookup and a cold reconstruction
test mixing deposits and spends. Compare growing pages to a committed
spent-set root with independently refreshed witnesses. The latter saves
ledger space only if the availability and refresh obligations are met.
