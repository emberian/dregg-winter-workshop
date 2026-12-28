# Recover a frozen custody vault from committee seats

**Only for a vault beside a verifier** (`--vault custody`). No public network has one: [what leaves the others](architecture.md#what-you-keep-when-everybody-is-gone).

Keep the network manifest with its initial ledger and committee. You also need
your own keys, the L1 RPC, a fee payer, and enough reachable seats for each
batch. The sequencer and the light client can both be offline. The vault must
already be frozen. For example, to take all discoverable unspent SOL notes to
one address, run

```sh
solana-squared escape --manifest network.json --payer-key payer.json \
    --notes --recovery-code wallet.code --to "$recipient" \
    --stripe-peer "$seat_a" --stripe-peer "$seat_b" --stripe-peer "$seat_c"
```

Omit all `--stripe-peer` options to use the member endpoints in the manifest.
Each URL is a seat's base URL. For an ordinary balance use `--address` and
`--signer-key` or `--one-time-key`. Add `--below parent/child` for a nested
step ledger. For the SOL leg of a cleared order still awaiting settlement use
`--flow-order file --to "$recipient"`, and add `--goods` for its token leg.
Protect that file like a key. It
contains the 32-byte money owner's key, the 32-byte guard and the raw
`KeeperFillCap::to_bytes()` of the order. The public clearing alone cannot
authorize the withdrawal. In the browser, **Frozen exit** (`#/you/escape`) takes out SOL, bridged tokens, private notes and payment links with one light client left. With every node off it does so from `exit.ssq`, the file that a [follower](following.md) leaves in its directory when the vault freezes, or when it is started again after that.

The client checks handovers and stake signatures from the pinned committee,
reconstructs the batches from zero on, and replays the step tape against each
header. It stops at the first batch that leaves the frozen root and the number
of inbox entries consumed on L1. The vault counts settlements, and one can be
of several batches, so its count only says that there were at least as many
batches. If a later batch left the same root and inbox, the vault does not say
which of them it settled last. The recovered state is enough to leave by, and
is no proof of the vault's history. A note or order also needs
the account's matching history. The `SSQEXIT2` blocks carry what each batch
changed: additions to the note history, encrypted records, the roots that came
and went, the reserve, changed pending clearings and what was done in the
ledgers inside.
Earlier batches have `SSQEXIT1` blocks, with the whole window of roots and all
pending clearings each time. The client reads both. Older publications without those
records cannot retroactively supply them. A wallet can discover a note from
its recovery code only if its encrypted payment record was actually published.

## Storage and retrieval

With `k` data rows and `c` columns the X tree has `n = 4k` leaves. Lay the
roster's stake out in order on an interval of width `n W`, where `W` is the
total stake. Each row spans `W` units. A seat holds every row it touches.
The seat holding the left endpoint is primary. A seat that overlaps a row
at its own left boundary also stores a shadow copy. Thus the primary slots
cover all `k + 3k` addresses, and a seat with no stake gets no slot.
Count each authenticated index once, including when a shadow replies first.
More than a third of the stake covers more than a third of the row positions.
With arbitrary losses, success requires at least `k` valid distinct indices
**after** discarding corrupt replies, for every batch.

Under the node's WAL directory, `batches/N.zoda` is durable before either
the header or settlement signature goes out. It contains the 442-byte header,
a length-prefixed packed handover walk, a four-byte primary count, the
`SSQXROW1` packet, and a 32-byte BLAKE3 file checksum. Lengths and indices
are little-endian u32. The packet has the eight magic bytes, one byte of
word-variable count, and the primary records followed by any shadow. Each
record is a four-byte row index, `c` little-endian 64-bit words, then
`log2(n)` addressed X-tree siblings of 48 bytes each. The separate
`N.zcert` holds the matching header and its packed quorum certificate.
There are three count/flag bytes, 32 bytes per member, eight more per
weighted member, and 65 per signer. The handover walk starts with its own
one-byte count.

Complete batches also support archive and restart services. Set
`SOLANA_SQUARED_CODED_RETENTION=1` on a committee seat to let it discard
older complete batches when it has the coded files and two settled restart
checkpoints. Keep full archives where you offer historical full-batch reads.

`GET /da/zoda/N/stripes` returns a length-prefixed walk, the header, the
packed certificate, and the row packet. Select `?slots=primary` or
`?slots=shadow` to ask for just those records. For a single row use
`GET /da/zoda/N/sample?row=I`. Without an index this gives the first
available record. A sample authenticates an X row. It makes no claim about
liveness of the other seats.

By default delivery is free. A relay can configure a dedicated PayWord
allowance in `batches/zoda.tab`. Its 136 bytes are the tab, allowance and
chain IDs (32 bytes each), the maximum and current ticks (u32), and the
current 32-byte preimage (the root at tick zero). Give one consecutive
108-byte `DTIK0001` frame per record in the GET body or as hex in
`X-Zoda-Tick`. The relay advances the voucher durably before replying.
A lost reply still consumes its ticks. To give the CLI a fixed budget, set
`SOLANA_SQUARED_ZODA_VOUCHERS` to a private directory. Place the concatenated
frames for one full seat response in `VAULT/PEER/N.dtik` under it. Use the
lowercase hex vault key for `VAULT` and the lowercase BLAKE3 hex digest of
the exact seat URL without trailing slashes for `PEER`. The CLI follows no
redirects. It sends no payment unless the corresponding file exists.
Several requests can be in flight when the last needed row arrives.

## Wallet

In the browser use `await core.reconstructEscape(prove, pins, account, blob)`.
The wallet checks the frozen vault and committee certificates. The existing
on-demand spend prover decodes the rows and replays the public ledger.
No wallet seed goes into this job. The native `reconstructEscape` JSON call
runs the same reader directly.
Its blob starts with the L1 vault account and the genesis ledger snapshot,
then one group per batch. Each group starts with a u32 count followed by
the replies from the participating seats. Prefix the vault, snapshot and
each reply with its u32 byte length. The result contains the checked root,
the account opening and the recovered tapes. The caller supplies the L1
account from its trusted RPC. The CLI submits the withdrawal transactions.
