# Recover a native SOL invoice after losing the opening

Alice's invoice is funded twice. She spends one occurrence, loses her
local state and returns with the same passkey. Bob also receives two
payments of equal value, this time against distinct invoices. On restart
the [wallet](../../dreggference/web/src/solana-invoice.ts) checks both
positions for Alice and both openings for Bob. A recovered opening alone
says nothing about which payment is still spendable.

The [signed route](solana-invoice.md) uses a public 32-byte recovery
capsule. Each spending browser gets a fresh unlock, the public prefix,
the capsule records and the requested action. Sending also requires the
payee's private invoice, an independently trusted pin and a quote. The
browser receives no saved source invoice. Legacy 137-byte invoices still
require a backup.

## What the recipient creates

Concatenate these fields without length prefixes for a private 169-byte invoice.

| Offset | Size | Field |
| ---: | ---: | --- |
| 0 | 41 | ASCII `DRGINV02`, profile byte (1 Everyday80, 2 Standard128), native pool scope |
| 41 | 8 | Positive lamports, little-endian |
| 49 | 32 | Owner root |
| 81 | 24 | Private salt |
| 105 | 32 | Standard native note commitment |
| 137 | 32 | Public recovery capsule |

Use the unlocked vault's **incoming-only** scoped viewing key K for epochs
0 through 2⁶⁴−1. Its scope ID is Keccak-256 of the ASCII string
`DreggFi/Row/Receive/v2`, the first 41 bytes and the owner root. This uses
a separate domain from named audit exports. Anyone obtaining that exact
viewing key and owner root can recover past and future invoices in this
scope. Keep it local. The browser temporarily handles this key in JavaScript.
Clearing a byte array cannot guarantee removal of all copies, including the
hexadecimal string returned by the vault.

For a fresh random 24-byte nonce N, the recipient computes

```text
pad     = HMAC-SHA256(K, 0x00 || N)[0..8]
capsule = N || (amountLE8 XOR pad)
salt    = HMAC-SHA256(K, 0x01 || capsule)[0..24]
```

Each new invoice needs fresh randomness. Nonce reuse exposes the XOR of
amounts. Reusing an entire request also links payments by equal commitment
and capsule. Accept a decoded amount only after recomputing the published
commitment from the native asset, amount, owner, standard app tag and
recovered salt. No separate authentication tag travels in the capsule.

## What the payer and program check

The payer checks Keccak-256 of all 169 bytes against the trusted pin and
recomputes the note. The old commitment-only pin cannot authorize v2. The
send memo binds the full fee address and capsule via Keccak-256 of
`ROWSEND2 || address32 || capsule32`. Reject a memo matching the address
on the low 20 bytes, which would overlap the plain withdrawal route. The
proof already binds the memo and all three output commitments.

The [program](../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs) sees an
opaque capsule. It cannot tell whether the issuer encoded the right secret.
A payer can independently create an ordinary transfer without a capsule.
A direct deposit also exposes its amount, owner and salt in the instruction.
Check recovery against the actual publication before treating an invoice
as received. This mechanism does not authenticate the invoice channel.

The [wire rules](../../dsig-v2/crates/dsig-solana-wire/src/row_vault.rs)
identify each omitted output by its exact commitment to zero lamports,
a standard app tag, a zero salt and an owner equal to Keccak-256 of
`ROWPAD02 || scope32 || nf0 || nf1 || slotByte`. Slots start at zero.
A send retains output zero. A full exit can omit all three. The browser
previews twice, checking that padding leaves both nullifiers unchanged.
Public padding reveals the payment shape. Keep the ordinary three-output
route when change is real or this disclosure is unacceptable.

## What a returning wallet needs

The [SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs)
checks publication accounts through its supplied authenticated bank reader.
A 144-byte record stores the 80-byte header, one commitment and the capsule.
Only the commitment enters the tree. A Merkle path alone cannot establish
capsule availability or completeness. The wallet scans ordered pairs of
little-endian u64 index and 32-byte capsule. Each record costs two HMACs
and a commitment calculation locally. It keeps one opening per matching
commitment, checks the path against the pinned root and privately checks
current nullifier markers per occurrence. A missing record or a different
passkey epoch can leave funds undiscovered. Sending marker lookups to an
ordinary RPC reveals them.

Run the isolated check with a prebuilt browser vault from the repository root.

```sh
cd dreggference/web
npm run check
node scripts/solana-capsule-check.mjs
```

The [check](../../dreggference/web/scripts/solana-capsule-check.mjs)
uses the real local WASM through preview. It tests independent unlocks,
altered bytes at all 32 capsule positions, repeated deposits, wrong scopes,
malformed history, legacy pins, paths and canonical zero outputs. It stops
before proving. Use `scripts/check-solana-rows --invoice-paid` from the
repository root for the separate signed LiteSVM workflow.
