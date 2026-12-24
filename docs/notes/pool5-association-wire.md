# Where a supplier payment's relay bytes go

16 December 2026 · D12 supplier send · local single-threaded Wasm

One direct JoinSplit paying five units to a supplier and returning one
unit of change took **3,924,944 bytes** as a browser JSON request.
The same proofs and encrypted deliveries took **2,944,306 bytes** in
the [binary frame](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/joinsplit-wire.ts).
Removing Base64 saved 980,638 bytes (24.98%) before any HTTP compression.

The [offline measurement](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/scripts/check-pool5-association-wire)
recreates the six-leaf [post-claim supplier fixture](pool5-supplier.md).
The service receipts and policy trees are synthetic. The browser’s
[Wasm custody](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/wasm/src/lib.rs) produces and
self-checks one Everyday80 JoinSplit and two depth-six Qrom128 proofs
of association in Both mode. Each association link matches its input
in the JoinSplit. As in [the direct browser route](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts),
the public recipient is the relayer even at zero public withdrawal.
The supplier owns the private output.

## Same request, three encodings

| Payload | Raw bytes | gzip bytes | Zstandard bytes |
|---|---:|---:|---:|
| Full browser JSON | 3,924,944 | 2,972,899 | 2,945,424 |
| Full DRGJSB01 | 2,944,306 | 2,944,093 | 2,944,385 |
| Two raw association proofs together | 2,672,928 | 2,673,766 | 2,673,001 |

One run with Node 26.13.0, built-in codec defaults, Wasm SHA-256
`0e9e3a2848d07c2cf27c640c066e2686c753f68ecd3b70f80e59c3a18cb9d831`.
The JoinSplit proof was 264,578 bytes. The two encrypted delivery
frames totaled 4,272 bytes. Metadata took 2,496 bytes plus 32 bytes
of binary framing. Randomized proofs change exact sizes. With Zstandard
already applied to JSON, switching to uncompressed binary saved only
1,118 bytes here. HTTP headers and network behavior were outside the test.

## The next lever is the number of witness words

The [MVH1 writer](../../dsig-v2/crates/dsig-slab/src/micro_voleith.rs)
uses [eight-byte little-endian words](../../dsig-v2/crates/dsig-binfield/src/wire.rs).
Each 1,336,464-byte association proof contains these parts.

| Field | Derivation | Bytes |
|---|---|---:|
| Masked witness | 5,157 words | 41,256 |
| VOLE corrections | 31 × 5,182 words | 1,285,136 |
| Header, hash rows, challenges, answers, grinding counter, siblings and commitments | Remainder | 10,072 |

The two correction arrays occupy **87.30% of the complete binary
request**. Each correction is the XOR of the reference mask and its
own repetition’s mask. Sharing a public clean root or gap root does
not supply these bytes. The sender draws fresh proof entropy for each proof.
The decoder receives no private input. As a packing control, the checker removes and
restores the magic, profile and two counts inferred for this specific
layout. That saves only 32 bytes per proof. Neither gzip nor Zstandard
reduced the measured pair. These tests establish no compression lower
bound for other representations.

At fixed Qrom128 parameters, each witness word removed from one circuit
saves 8 bytes in the masked trace and 248 in corrections. Removing one
word from **each** input saves 512 bytes per send. Even an idealized
single proof with twice the witness words and unchanged settings
would save just 16,272 bytes from shared fixed overhead. A bigger saving
requires fewer total witness words or a different proof construction.
This arithmetic is conditional and does not supply a paired proof.

## Round trip and boundaries

The checker passes only the DRGJSB01 bytes to a separate Node process.
Its decoder reads six lengths, checks framing limits and reconstructs
the compact browser JSON in the fixture's field order. The result must
be byte-identical. A second sink hashes each binary field incrementally
without accumulating any of the five blobs. The test fragments the first
49 bytes into single bytes and the rest into chunks of at most 8,191.
All five hashes matched. Truncated header, incomplete payload, excessive
metadata and trailing data were refused.

The JSON reconstruction still holds the Base64 strings. The sender and
benchmark retain whole buffers. The hash sink demonstrates a streaming
decoder, without claiming a streaming prover or verifier. Framing checks
establish neither proof validity nor relay or SBF acceptance. There is no
service claim, external request, transaction, gas or CU result here.

```sh
# Repository root, web dependencies installed. Use the single-threaded
# browser artifact in web/public or set DREGGFI_WASM_OUT.
export DSIG_THREADS=2
work=$(mktemp -d)
scripts/check-pool5-association-wire --fixture "$work"
scripts/check-pool5-association-wire --decode < "$work/request.bin" > "$work/roundtrip.json"
cmp "$work/request.json" "$work/roundtrip.json"
```

Without options the script prints the measurements and leaves no
payment files. The options `--binary` and `--request` each emit a fresh
public packet on stdout. Use `--fixture` for matching bytes from one run.
