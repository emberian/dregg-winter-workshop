# Private note discovery through three relays

This is an opt-in profile for a network you operate. The public Devnet deployment does not acquire mirrors or prepaid credentials by installing the software. Keep the recovery secret on the phone. Use separate operators for the mirrors, the private read server and the three relays.

A first read downloads the public encrypted archive. The phone uses the archive twice. It rebuilds a signed digest that includes the payment envelopes, and it makes the secret linear projections that check later replies. It also checks every filter bit against the signed sidecars, so a mirror cannot silently remove a candidate. This costs linear bandwidth and local filter work. With tagged payments the wallet needs ML-KEM decapsulation only for candidates. An old record, a record from an older detection epoch or a different mirror count takes the local recovery path.

## Give each mirror one key

1. Pick 2 through 32 mirrors. The wallet uses three bits per mirror. It derives a dedicated seed from the note spending secret, vault address and epoch. Its diversified address can carry the pinned public detection key. The sender needs the public key and fresh payment randomness.
2. Use the private provisioning interface of the unlocked wallet. Get the current certificate from `/sync/root`. Call `mirrorKey` in the wallet with the pinned `anchor`, local Unix seconds in `now`, `epoch` (decimal string), `pin` and `certificate`. Take the binary job and give it to the locally packaged names module with `{"mirror":{"capability":{"mirrors":4,"index":0}}}` for the first of four mirrors. Wipe the job immediately. It contains the vault, epoch, snapshot digest and the epoch detection seed. Never give it to a mirror or page. Deliver only the resulting 83-byte capability file to its operator over an authenticated confidential channel. Repeat independently for each zero-based index. The extension does not offer this export to websites.
3. Set `SSQ_FMD_CAPABILITY` for each mirror process to its own file. It contains the little-endian eight-byte epoch and one 75-byte detection capability. This configuration serves one recipient schedule per process. Rotate the file and receiving address with the epoch. A fresh phone restores the same schedule from its keys. It does not upload any key on a read.

The ordinary payment record holds the original diversified ciphertext, then `SSQFMD01`, the vault, the detection epoch and the CBD₂ flag. The compact note body follows the usual wallet format. Use the private reader's `mirror.pay` operation for an extended address. Its `mirror.memo` call returns a separate flag for an ordered DRGDISC2 JoinSplit frame. Preserve both original frames for the JoinSplit memo hash. This format is separate from the diversified records served by the Solana² archive. The public faucet receives only the base address.

## Set up the route

Run `solana-squared onion-key` with a distinct private key file on every relay and worker. Keep each file on its own machine. The existing route names the ingress, egress and worker. The gateway also pins the middle key locally. Use `solana-squared onion-relay --key-file FILE --bind-addr HOST:PORT --next HOST:PORT` on each station, setting `SSQ_COMPACT_RELAY` to its own TOML file. Set the next address to the middle, egress and node onion listener respectively. A station file has this form.

```toml
hop = 2
epoch = 7
mint = "<hex ML-DSA-44 public key for the full epoch-pass tier>"
allowances = "/srv/private/relay-2"
```

Use a separate allowance for each hop, with one prepaid PayWord tick per circuit and a full relay-bound DRGSTMP2 pass. A tick buys admission to the bounded request and its return tickets. There is no per-byte accounting. Each relay keeps a private `<tab_id hex>.open` file of four consecutive 32-byte values, the tab ID, allowance ID, chain ID and payment root. It records the voucher under the same basename with extension `.voucher` before forwarding. Retain these files across restarts. The stamp verifier's nullifier table lives in memory. Use fresh mint epochs after a restart. This implementation does not fund escrows or redeem vouchers.

Run one local `solana-squared onion-gateway` per worker with the usual network or route argument. Set `SSQ_COMPACT_ROUTE` to the local TOML file below. Omit `sync_mirrors` on the gateways to individual mirrors.

```toml
middle_key_hex = "<onion-key output for relay 2>"
cohort = 7
credentials = "/private/gateway/unused-circuits"
sync_mirrors = ["http://127.0.0.1:18991", "http://127.0.0.1:18992"]
```

Each child directory of `credentials` holds one circuit. For each hop number `i` in 1, 2, 3, supply `i.pass` as `EpochPass::to_bytes()` and `i.pay` as the three 32-byte identifiers followed by that hop's 32-byte private payment seed. Give the seed to the gateway alone. The gateway creates `used` exclusively before setup. A failed call consumes the reservation. Keep credentials outside source control. The localnet example in [private_sync.rs](../../panzk/crates/solana-squared-node/tests/multi_node/private_sync.rs) illustrates issuance and independent relay processes with test funding.

Connect Cipherclerk to the main loopback gateway and review the mirror URLs when pinning the network. With the profile enabled the wallet checks `/relays` for three hops and distinct worker keys and fails closed on refusals. A gateway without the compact configuration serves the existing two-hop protocol. The middle station permutes packets of the same cohort and width in batches of up to 128, closing after 40 ms. There is no minimum occupancy or background cover traffic. A singleton, colluding relays or a global observer can correlate timings.

## What a sync exposes

The archive read quorum signs the ordered leaves, spent nullifiers, envelopes, flags, vault, epoch and sequence at its certified tip. `GET /sync/root` carries the digest and a fresh read certificate. Each signer uses its own complete archive. This is an additional committee attestation. The shielded account root alone does not commit the envelopes. The signing module verifies the certificate and the optional reader recomputes the archive pin before selecting or issuing an address. The wallet still checks the nullifier buckets and the account opening. Missing signatures, stale data, a changed archive or a faulty filter stop private discovery.

For a snapshot with 1,000 payment records, each `GET /sync/fmd/<index>/<epoch>` returns 169 bytes including a masked 16-word bitset. The mirror sees its own candidate positions. Only the phone intersects the verified sets. The wallet asks for exactly 16 rows, filling unused positions with encrypted selections of row zero. Extra matches are already available in the signed setup archive.

`POST /sync/vpir/<epoch>` carries a fresh 3,207,168-byte evaluation key and 116,000 bytes of packed 58-bit query residues. The 1,689-byte rows have 1,931 seven-bit columns. The reply has 223,996 bytes. The Standard128 reader checks the complete reply against four private projections before using its destination secret. The soundness estimate assumes fresh independent field probes. A modified table giving the same encrypted product has made no change to the reply. The accept bit inherits the query privacy bound.

Ingress sees the phone and the middle relay. The middle sees ingress and egress. Egress sees the middle and the worker. Each receives its own hybrid setup, pass, payment session and tick. They see the public cohort, tick, sizes and timing. Only the worker opens the request and reverse tickets. A spend worker sees the proof, public nullifiers and output commitments. One compact forward header is 132 bytes. Each single-use dual-MAC ticket is 276 bytes. A 156-byte return header and 2,000-byte encrypted payload give 2,156 bytes per cell with room for 1,980 application bytes. Filters, root reads and renewals use 64 cells, the private read uses 256, and large public GETs use 4,096 per page. A changed page digest aborts the read. The gateway never repeats a submission to request a larger response.

### What to budget for one read and renewal

The table counts the compact packet at each relay, excluding setup and TCP framing. Each row costs one circuit, with its own pass and one PayWord tick at each hop. Egress sends the worker the sealed payload with a separate cohort prefix. The worker sees the request path. The relays can distinguish the size classes.

| Operation | Padded request | Forward bytes | Return cells | Return bytes |
| --- | ---: | ---: | ---: | ---: |
| One archive page or nullifier bucket GET | 2 MiB | 3,228,956 | 4,096 | 8,830,976 |
| Certificate or one mirror GET | 2 MiB | 2,116,124 | 64 | 137,984 |
| Private read of 16 rows from 1,000 | 8 MiB | 8,460,572 | 256 | 551,936 |
| Renewal fitting the first request size | 2 MiB | 2,116,124 | 64 | 137,984 |

Add 1,308 bytes and 276 bytes per return cell to the padded request. These cover the forward header, the worker seal, the ticket block prefix, the page offset and the tickets. A larger spend moves to a larger request size. A paged archive carries up to 8,110,038 bytes per page. Count all pages, one filter call per mirror and the separate account check. Budget separately for connecting, polling and retries. See the [gateway](../../panzk/crates/solana-squared-runtime/src/onion_compact.rs) and [cell encoding](../../onion/crates/dregg-onion/src/wallet.rs).

### What happens when a row changes

The phone checks the [signed snapshot and each filter](../../panzk/crates/panzk-notes/src/solana_squared/shielded_sync.rs). The [private reader](../../dreggference/crates/oblivious-naming/src/remote/notes.rs) builds its four secret projections from those rows before sending the query. It checks the returned encrypted product against the entire encrypted query, including the components for unselected rows. If a changed row changes that product, all four projections must miss the error for it to reach decryption. Under fresh independent uniform probes in the field of size 288,230,373,735,792,641 the probability is at most the inverse fourth power of that size. Each attempt consumes the reader, including on rejection.

The [acceptance theorem](../../panzk/lean/PanZk/Zkvm/ObliviousDirectoryLookup.lean) bounds the difference in acceptance probabilities by the distinguishing bound for the encrypted queries. Exact equality requires a zero bound. The phone also compares the opened rows with its archive before attempting note recovery.
