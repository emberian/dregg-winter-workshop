# Recover and spend a native JSP2 invoice from a fresh wallet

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
withdraws the second. Carol withdraws independently. Each fresh
Chrome process receives the test PRF, authenticated public history
and new payment instructions. No source invoice, sender reference or
private local store participates. Bob's second spend skips his spent
first invoice. A final Alice restart finds both matching deposits spent
and returns without proving.

## One publication per send, none per full exit

The [v2 wallet](solana-capsule.md) supplies a 32-byte recovery capsule.
Each opt-in deposit and exact send creates one 144-byte account with
the usual 80-byte publication header, one commitment and the capsule.
Only the commitment enters the frontier. A send pays the service PDA
and binds the capsule with Keccak-256 of `ROWSEND2 || PDA32 || capsule32`.
The last 20 bytes must differ from the PDA suffix. Signed fork tests
change or strip the capsule and require failure at settlement.

The [program](../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs)
checks each omitted commitment against a native note of amount zero,
all-zero salt and owner equal to Keccak-256 of
`ROWPAD02 || scope32 || nf0 || nf1 || slot_u8`. Slots start at zero.
A capsule send must match slots 1 and 2. A positive withdrawal with
all three pads needs no publication. General transfers and withdrawals
with change continue to append all three outputs. The pads reveal the
output shape. Both nullifier markers remain mandatory in every case.

Two deposits and five spends leave five leaves instead of seventeen.
For each exit, a separate bank fork sets only the pool append count to
2³². The same signed path pays out against the genuine historical root
and leaves the count and frontier unchanged. This tests the capacity
branch. It does not reconstruct a four-billion-leaf prefix in Chrome.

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
included settlement and lease return. The second control leg needed
only 20 writer packets because its proof was shorter.

| Paid leg | Delivered lamports | Proof bytes | Signed bytes | CU |
|---|---:|---:|---:|---:|
| Alice → Bob A | 46,500,000 | 77,936 | 89,918 | 34,480,458 |
| Alice → Bob B | 46,500,000 | 78,080 | 90,062 | 34,473,979 |
| Bob A → Carol | 43,000,000 | 77,600 | 89,582 | 34,474,116 |
| Bob B → exit | 44,500,000 | 77,072 | 88,989 | 34,449,050 |
| Carol → exit | 41,000,000 | 76,832 | 88,749 | 34,454,204 |
| Five paid spends |  | 387,520 | 447,300 | 172,331,807 |
| Control with two subsidized exits |  | 387,616 | 447,272 | 172,343,388 |

The paid route took 250 signed packets with a maximum of 4,028 bytes.
The control took 249 with a maximum of exactly 4,096. Peak CU was
1,315,517 for both. Each run also required two deposits and lease
funding (three packets, 1,052 signed bytes and 32,079 CU) and the deliberate stale attempt (one transaction, 1,054,544
paid or 1,053,044 control CU and 5,000 lamports). The final vault held
only its rent. All ten nullifiers were distinct. The 1.5 SOL line was fully available in its reserve
after each spend. That line is fixture capacity, separate from the
actual advance and the sponsor's cost of capital.

The three sends each cost 3,500,000 lamports. Each full exit instead
uses a **2,000,000-lamport** quote because the closer no longer funds a
publication account. This returns 1,500,000 extra lamports to each
withdrawing user compared with the previous flat quote. The test sets
no priority bid. A send pays 70,000 to the sponsor, 210,000 to the
writer and 3,220,000 to the closer. The exit pays 40,000, 120,000 and
1,840,000. At 21 uploads and 29 closer packets the signature fees are
105,000 and 145,000. Each spend locks 1,381,760 in markers. A send also
locks 1,381,760 in its publication. The three roles retain 486,480
per send or 368,240 per exit before setup, retries and overhead.

| Actual lamports over five spends | Paid exits | Subsidized exits |
|---|---:|---:|
| Bob and Carol receive at exit | 85,500,000 | 89,500,000 |
| Service fees | 14,500,000 | 10,500,000 |
| Signature fees including stale retry | 1,255,000 | 1,250,000 |
| Durable account balances | 11,054,080 | 11,054,080 |
| Operator margin | +2,190,920 | −1,804,080 |

The paid route covers these measured costs for each operator. The
sponsor retains 290,000, the writer 345,000 and the closer 1,555,920.
The table excludes setup, priority bidding, the cost of capital,
off-chain work and further failures. This one successful sequence
cannot establish profitable service under arbitrary inclusion delays
or repeated competing settlements.

## Wallet boundary

The [wallet adapter](../../dreggference/web/src/solana-invoice.ts) handles
one exact-value funded note and one fee-bearing invoice or a full exit
with or without a service fee.
The payer checks a trusted Keccak-256 pin over the entire 169-byte
invoice, including the capsule. The receiver recovers candidate openings
with the same unlocked wallet and checks each against its published leaf.
Legacy 137-byte invoices still need their original private openings.
The caller supplies a trusted payment instruction and full destination.
The fixture uses a local channel. This wire alone authenticates neither
a payee's identity nor the quote's commercial terms.

The [SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs)
checks the bounded publication prefix, frontier and publication roots
against its authenticated bank reader. The wallet enumerates matching
positions, reconstructs the path, previews the statement and checks
the current real and dummy markers. A historical root alone cannot
establish spendability. Each operation uses a fresh dummy input. The
public relayer needs the statement, digest, proof and service terms.
For a v2 send it also needs the public capsule before settlement.
The stage memo alone cannot reconstruct it.

The [test driver](../../dreggference/crates/dreggference-sdk/tests/support/row_invoice.rs)
passes each new invoice through a local private test channel. The deposit
instruction still reveals its amount, owner and salt. A dishonest sender
could use a different route without publishing a usable recovery hint.
The recipient must check recovery before accepting payment. The local
marker reader sees nullifiers. Sending those lookups to a public RPC
would expose them.
The test does not implement production key storage, private RPC, a
replacement market, guaranteed inclusion or a general coin selector.

## Deciding whether to accept a paid exit

Use `RowExitQuote::covers([capital, upload, finish], min_net)` before
issuing the quote. Supply costs in lamports, including the desired
allowance for capital, storage, priority fees, retries and work. The
fixture sets cost caps of 40,000 for capital, 120,000 for writing and
1,700,000 for completion. The closer cap covers both markers and 30
signatures plus 168,240 for overhead. The SDK selects the smallest
robust quote from the interval, 2,000,000. Raising the requested net
floor by one lamport or raising the closer cap to 1,840,001 makes this
offer ineligible. These are illustrative operator terms.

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

A general 50-packet spend costs operators 250,000 lamports of base fees
and 2,926,080 retained in accounts. In this LiteSVM run the two 8-byte
spent accounts each retain 690,880. Compared with a 176-byte publication
retaining 1,544,320, each exact send saves 162,560 and each full exit
saves 1,544,320. The route saves 3,576,320 over five spends, or 3,251,200
after the two larger deposit records. These are locked balances. They are
distinct from signature charges and the recoverable stage advance.

Run [scripts/solana-state-cost](../../scripts/solana-state-cost) for a
candidate layout for general three-output spends. Keep both exact 32-byte nullifiers, the published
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
