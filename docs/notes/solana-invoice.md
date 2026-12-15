# Spend a native JSP2 invoice after the sender leaves

Run `scripts/check-solana-rows --invoice` from the repository root with
the [Chrome and SBF prerequisites](solana-rows.md). The ignored Rust
test is `funded_browser_invoice_route`. The test uses local LiteSVM,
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

## Local measurement

One run with the existing row-verifier SBF artifact gave these results.
Proof length and CU vary with fresh randomness. Each row includes 21
writer packets and 29 closer packets. The closer's last packet includes
settlement and lease return, plus fee distribution on the three sends.

| Leg | Delivered lamports | Proof bytes | Signed bytes | CU |
|---|---:|---:|---:|---:|
| Alice → Bob A | 46,500,000 | 77,024 | 88,974 | 34,494,705 |
| Alice → Bob B | 46,500,000 | 77,120 | 89,070 | 34,486,488 |
| Bob A → Carol | 43,000,000 | 77,168 | 89,118 | 34,487,007 |
| Bob B → exit | 46,500,000 | 76,880 | 88,784 | 34,471,461 |
| Carol → exit | 43,000,000 | 77,744 | 89,648 | 34,492,476 |
| Five spends | | 385,936 | 445,594 | 172,432,137 |

The maximum signed packet was 4,028 bytes and peak CU was 1,315,517.
The two deposits and lease funding added three packets, 988 signed bytes
and 32,006 CU. The deliberate stale attempt added one transaction,
1,056,470 CU and 5,000 lamports. The final vault held only its rent.
All ten nullifiers were distinct. The 1.5 SOL line was fully available
in its reserve after each spend. That line is fixture capacity, separate
from the actual advance and the sponsor's cost of capital.

For each 3,500,000-lamport paid transfer with no priority bid, the
sponsor gets 70,000. The writer gets 210,000 and spends 105,000 on
signatures. The closer gets 3,220,000, spends 145,000 on signatures
and leaves 2,926,080 in the two marker accounts and publication. The
three roles together retain 323,920 before setup, retries and overhead.
The failed attempt reduces the first closer's take by 5,000.

**Both exits are subsidized.** Each pays the full balance to its owner.
The operators supply 3,176,080 lamports per exit. Across all five spends
the operators are down 5,385,400 lamports including that one retry,
before setup, capital and off-chain costs. This route demonstrates user
access without a SOL fee balance. It still needs a funded exit policy.

## Wallet boundary

The [wallet adapter](../../dreggference/web/src/solana-invoice.ts) handles
one exact-value funded note and one fee-bearing invoice or a full exit.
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
