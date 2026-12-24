# Recover unspent private deliveries

On the local [delivery-only deployment](p3-delivery.md), call
[discoverUnspentEvmPayments](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-discovery.ts)
with the provider, restored wallet, pinned vault and router addresses and
the vault's deployment block. Each result contains the opened note and a
verified membership snapshot. Use `snapshot.indices[0]` and
`snapshot.paths[0]` for the input. `discoverEvmPayments` remains the
historical lookup and can return already consumed notes.

The reader obtains one block number and hash, reads the published prefix
and all subsequent pending insertions through that block, and checks the
chain and original block hash again before returning. Newly inserted notes
await root publication. A burn takes effect immediately, including when
the new outputs still await publication.

The [vault event scan](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/evm-spent.ts) covers the
three writers to the vault's nullifier map.

| Vault operation | Public burn evidence |
|---|---|
| Private spend or withdrawal | Both indexed nullifiers in `ShieldedSpend` |
| Flash co-receipt fill | Second indexed field in `FlashCoReceiptSettled`. The initiating call reverts unless settlement closes its lock |
| Origin escrow | Second indexed field in `CrossChainIntentEscrowed` |

Each private spend must match a router delivery in the same transaction,
including both nullifiers, public terms and the vault's `SpendMemo` digest.
Even an unreadable ciphertext participates in this check. The vault appends
nonzero commitments in output order before emitting the spend. Matching
each slot to its corresponding `NoteInserted` event preserves independently
funded copies of identical commitments. A matching earlier deposit does
not count as a delivery. The published prefix is rebuilt against the
vault root even when the wallet has no surviving notes.

The browser supplies the entire public burn list to the wallet. Custody
derives each position-bound nullifier using the same `pool5_nullifier`
as the spend witness and returns only a spent bit. RPC requests contain
no wallet-specific lookup keys. Request timing can still vary with local
work. The in-memory reader rescans history and must have the isolated
wallet export `dw_evm_spent` for checking owned notes.

## Limits and checks

The vault publishes a commitment root and leaf count but no authenticated
digest of all burns. A trusted complete RPC archive is still essential.
A silently omitted escrow or flash event, or coordinated omissions across
multiple streams, can defeat the local checks. This scan describes a
single observed block. It provides no finality guarantee or reservation
against later spends. Other deployments with alternative spend routes
need their own completeness checks.

Run the synthetic RPC fixtures from `dreggference/web` with
`node scripts/evm-discovery-check.mjs` and `node scripts/evm-spent-check.mjs`.
The second compares owner and stranger RPC requests and checks repeated
commitments, all three writers, unpublished outputs, inconsistent logs,
wallet failures, root mismatches and chain changes. It stubs custody and
Merkle hashing.
