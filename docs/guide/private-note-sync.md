# Private note discovery through three relays

This is an opt-in profile for a network you operate. The public Devnet deployment does not acquire mirrors or prepaid credentials by installing the software. Keep the recovery secret on the phone. Use separate operators for the mirrors, the private read server and the three relays.

The default first read downloads the public encrypted archive. The phone uses the archive twice. It rebuilds a signed digest that includes the payment envelopes, and it makes the secret linear projections that check later replies. It also checks every filter bit against the signed sidecars, so a mirror cannot silently remove a candidate. This costs linear bandwidth and local filter work. With tagged payments the wallet needs ML-KEM decapsulation only for candidates. An old record, a record from an older detection epoch or a different mirror count takes the local recovery path.

## Packed reads for known positions

This experimental Rust reader needs the table positions you want, the corresponding leaf indices, and an independently verified account opening. It can read those positions without downloading the rows. The browser’s first discovery still uses the full archive to find unknown notes and verify that no mirror omitted a match.

The read server and committee members serve the versioned requests without a configuration switch. Each member needs a complete local archive and enough memory to compute the encrypted product independently. Keep the committee listener private. The reader relies on the pinned read quorum for envelope integrity and for checking the entire encrypted answer before decryption. This adds an online round and a new assumption about the privacy of the joint query and a single self-switching Galois key. The original archive reader and existing browser use the acyclic key schedule.

1. Fetch `GET /sync/v2/root` (also available as `GET /sync/root` with ordinary padding). Check the account and opening in `packed_opening` against the L1 state at the shared shielded account key. Verify `notes_hex` with `sync::anchored_roots` under that account commitment. Check the archive certificate against the wallet’s pinned roster, vault and clock. Check epoch and sequence against the intended tip. Use `NoteSketch::from_certificate` to verify `packed_certificate` against the vault, epoch, sequence, pin, row count and path width before selecting any rows. Stop if that certificate is missing or invalid.
2. Give `NoteRead::ask_from_sketch` sixteen positions, using cover positions for unused slots. A browser must supply fresh secret random bytes for every attempt. Send the query to `POST /sync/vpir/v2/<epoch>`. Use `NoteSketch::read_path` to select `v2-wide` when the predicted reply plus six framing bytes exceeds 256 cells. Choose the class from the public shape before sending.
3. Hand the entire encrypted answer to `CompactRead::fix`. It keeps both masks and the encrypted output and returns a 64-byte challenge. Send that to `POST /sync/probe/<epoch>` on the same worker. The worker retains up to sixteen encrypted reads for two minutes. Eviction, replay, a changed archive or a missing quorum can abort the read.
4. Pass the pinned pool root, independently obtained targets and a verifier for the exact `NoteSketch::witness` statement to `FixedRead::finish`. Verify the roster, stake threshold, vault and time. The check runs before decryption. The reader then checks each requested position, leaf index, commitment and path. A target may also pin an independently known commitment or envelope digest. The pool root alone authenticates only the commitment at that index. Use `NoteRecord::open` to confirm that the decrypted note has that commitment. Keep every result local. Never retry a particular position or expose whether a note opened.

The [probe theorem](../../panzk/lean/PanZk/Pool/SublinearVerifiedPir.lean) gives the inverse fourth power bound for a fixed changed answer under four independent uniform field probes. In the implementation a secret random seed expands into these probes. The argument assumes that expansion behaves like independent random samples, a correct read quorum, and binding of the statement digest. The [packed reader](../../hfhss/crates/dark-pouw/src/stream_reinspire/verified_pir.rs) uses the existing seeded public polynomials. The original 3,207,168 bytes already contain only the other halves of the key ciphertexts. The packed profile sends eight 45-bit polynomials (184,320 bytes), 58,000 bytes of query residues for 1,000 rows and a 40-byte header. Its 502,940-byte reply carries twelve levels of Merkle siblings with each encrypted payment. The implementation retains the 64 MiB table guard, including paths.

## Updating existing witnesses

[The local updater](../../panzk/crates/panzk-notes/src/solana_squared/oblivious_frontier.rs) takes the same append and spend witnesses for every wallet between two authenticated endpoints. It recomputes both roots, updates paths and gap openings, and marks consumed nullifiers locally. The data grows with the changes since the old endpoint. No wallet index or nullifier query goes to the mirror.

[The SemVm programs](../../panzk/lean/PanZk/Pool/ObliviousFrontierSync.lean) share a commitment to the leaf count, pool root, archive accumulator and global nullifier commitment. The filtered append checks one detector’s bit against the tagged row. Use the filtered program when checking a hit or omission. The plain append only binds an external digest. The opening program belongs on the wallet. Each verifier pins the program emitted locally by `oblivious-sync-emit` and checks its own public inputs. The append accumulator starts from the new snapshot’s header and unchanged prefix. The previous snapshot digest cannot substitute for that prefix because the header changes. These individual checks do not provide one recursive proof of a whole interval. The HTTP reader currently uses the read certificate.

For a dense segment of tagged payments under one schedule, [`advance_filtered`](../../panzk/crates/panzk-notes/src/solana_squared/oblivious_frontier/proof.rs) verifies one proof from every detector for every record, including misses. The wallet supplies its own filtered programs and keys, both endpoint counts and the final archive pin. It checks the vault and detection epoch, intersects locally, and returns table positions with their leaf indices, commitments and envelope digests. The filtered book binds the digest of the entire 1,689-byte base row, excluding the changing Merkle siblings. The packed reader compares each decrypted row with that digest before returning it. These proofs link the envelope to the quorum-signed archive. The L1 root still binds only the commitment. Mixed epochs, omitted records and legacy ciphertexts need a different segment or the original recovery flow. The cost grows with the number of new records and detectors. The [onion client](../../panzk/crates/solana-squared-runtime/src/onion_discovery.rs) takes the resulting positions directly into the packed reader. The public segment and detector receipts must be provided separately. The server does not distribute them over HTTP.

Use `Entry::prove_filter` on each mirror with its own capability, a locally pinned detector book and fresh proof entropy. Check that all mirrors supplied the same envelope digest. Assemble the bindings and proofs in detector order. The wallet supplies the authenticated anchors, record counts and final archive pin to `OnionClient::discover_segment`. A mirror computes the 32-byte prefix with `sync::snapshot_prefix` under the new header. The wallet checks that exactly the expected number of proved updates take that prefix to the signed final pin. Under the collision assumption in `suffix_exact`, this binds the prefix and the new records without transferring the earlier rows. It must choose a fixed number of read rounds independently of the matches. The wallet adds cover selections and finishes all network calls before opening any response. An overfull segment is a local error after all scheduled reads. Never treat it as an empty result or issue an extra read based on that error.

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
| One archive page or nullifier bucket GET | 1 MiB | 2,180,380 | 4,096 | 8,830,976 |
| Certificate or one mirror GET | 1 MiB | 1,067,548 | 64 | 137,984 |
| Private read of 16 rows from 1,000 | 4 MiB | 4,266,268 | 256 | 551,936 |
| Packed root and account opening | 1 KiB | 19,996 | 64 | 137,984 |
| Packed read with paths from 1,000 rows | 256 KiB | 334,108 | 256 | 551,936 |
| Packed read challenge and certificate | 1 KiB | 19,996 | 64 | 137,984 |
| Renewal fitting the first request size | 1 MiB | 1,067,548 | 64 | 137,984 |

The packed read and challenge together use two circuits, 354,104 forward bytes and 320 return cells. Including one compact root fetch brings the total to 374,100 forward bytes and 384 return cells when the metadata fits on one page.

Add 1,308 bytes and 276 bytes per return cell to the padded request. These cover the forward header, the worker seal, the ticket block prefix, the page offset and the tickets. A larger spend moves to a larger request size. A paged archive carries up to 8,110,038 bytes per page. Count all pages, one filter call per mirror and the separate account check. Budget separately for connecting, polling and retries. See the [gateway](../../panzk/crates/solana-squared-runtime/src/onion_compact.rs) and [cell encoding](../../onion/crates/dregg-onion/src/wallet.rs).

### What happens when a row changes

The phone checks the [signed snapshot and each filter](../../panzk/crates/panzk-notes/src/solana_squared/shielded_sync.rs). The [private reader](../../dreggference/crates/oblivious-naming/src/remote/notes.rs) builds its four secret projections from those rows before sending the query. It checks the returned encrypted product against the entire encrypted query, including the components for unselected rows. If a changed row changes that product, all four projections must miss the error for it to reach decryption. Under fresh independent uniform probes in the field of size 288,230,373,735,792,641 the probability is at most the inverse fourth power of that size. Each attempt consumes the reader, including on rejection.

The [acceptance theorem](../../panzk/lean/PanZk/Zkvm/ObliviousDirectoryLookup.lean) bounds the difference in acceptance probabilities by the distinguishing bound for the encrypted queries. Exact equality requires a zero bound. The phone also compares the opened rows with its archive before attempting note recovery.
