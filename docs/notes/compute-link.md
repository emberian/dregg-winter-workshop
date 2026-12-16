# Can a remote encrypted worker tell which lease opened the stream?

16 December 2026 · private Unix socket pilot · compact primary and successor grants

**Keep the grant, activation and first registration distinct.** Provisioning
records the private channel and its funding pin. The new handshake confirms
that each endpoint holds credentials for that exact channel. The C++ worker
consumes its first successful registration under the durable
[admission journal](compute-resident.md). A connection that dies before
that point can still require reconciliation. A caller must never infer a
spend, delivery or permission to retry from a transport failure alone.

## What changes on the wire

The [compact grant](../../dreggference/crates/dreggference-sdk/examples/private_purchase/tender/grant.rs)
verifies the typed signed reservation and operator acceptance. Both sides
derive a separate 32-byte activation key from the 92-byte private channel
record, canonical reservation and acceptance with domain separation. The
channel includes its secret, salt, funding pin and leaf index. The adapter
reads only the derived key and public records. Keep the derived key private.
The operator checks the active seat against the held request before issuing
a challenge and again before admission. The buyer checks its pinned public
identity against the reservation.

The [link](../../scripts/compute-private-link) exchanges 169 bytes before
the first DPW frame. The buyer sends DRGACT02, leaf, remaining tick count
and a fresh 32-byte nonce. The operator returns its own 32-byte nonce and
a 32-byte HMAC-SHA-256 proof. The buyer checks that proof and returns a
distinct 32-byte proof. Each proof binds a role, both nonces, the full
invitation header and a digest of the reservation, acceptance and funding
pin. Changing the grant, operator or funding snapshot changes the proof.
The buyer's DPW client still pins the operator's Ed448 and ML-DSA keys.

The count at byte 40 of the 73-byte buyer hello measures **work still
to serve**. The [signed reservation](../../dreggference/crates/dreggference-sdk/src/provider_market/wire.rs)
and signer-side `ticks` instead measure collateral. An initial order
reserves five ticks but purchases at most four groups. Its invitation ID
binds the initial leaf. A suffix reserves only the remaining groups.
Both roles check the signed ask and selected lease against this mapping.
The [worker](../../dark-pouw/dark-pouw-worker.cpp) always starts with zero
credit on a fresh leaf.

| Lease | Reserved ticks | Hello and worker cap | Worker projection base |
|---|---:|---:|---|
| Primary | 5 | 4 | 0 (omit `--pool5-base`) |
| After 24 | 3 | 3 | 24 |
| After 48 | 2 | 2 | 48 |
| After 72 | 1 | 1 | 72 |

Authenticating only the opening would leave room for subsequent byte
substitution. Separate request and reply keys derived from the handshake
authenticate each ordered record, up to 65,536 payload bytes. A 4-byte
length and a 32-byte MAC cover each chunk with an implicit sequence
counter. No application packet is released before its containing records
authenticate. Records can split or combine DPW frames. The DPW parser
and verifier must still check the completed frames. A truncated transport
cannot turn an incomplete answer into an earned voucher.
A zero-length record with its own end domain and sequence number
authenticates the end of each direction. At the adapter, bare EOF even
after a complete prior record is a disconnect. The worker and buyer
still rely on application verification and durable authorization.
A transport close cannot certify a delivered result.

## Discriminating tests

Run `scripts/compute-link-test` with Python 3 and no network services.
[The tests](../../scripts/compute-link-test) create private fixture records,
socket pairs and a small subprocess probe. They exercise the transport
independently of the Rust signature checks and C++ admission logic.

| Change exactly one condition | Required outcome |
|---|---|
| Replay the buyer proof against a different operator nonce | Reject before launch |
| Change the seat during confirmation | Reject even though the proof still matches |
| Both sides agree on a primary with only four reserved ticks or a substituted invitation ID | Reject even when both copies match |
| Buyer supplies no projection offset or tick count for a fresh compact primary | Request four service groups and start the worker without an offset |
| Change either funding pin, held request digest, public pin, signed record or activation key | No joint session |
| Reuse a record on another connection, in reverse or at a different position | Reject before forwarding |
| Start with consumed admission or stale credit | No worker execution |
| Valid handshake and fresh zero credit | Exactly one probe starts with the correct projection base |
| Drop the last record, alter its tag or substitute an end marker at an earlier count | Reject stream completion even when all previous records authenticated |
| Simultaneous request and reply across the record boundary | Identical application bytes in both directions |

The original test sent both endpoints' complete buffers before reading
either. That blocked on small Unix socket buffers. Concurrent readers and
writers now check duplex progress as well as content.

## Remaining trust

Use private owner-only directories and files with umask 077 on both hosts.
The earlier 41-byte DRGACT01 mode requires explicit DREGG_LINK_LEGACY=1
on both sides and cannot open a compact grant. There is no automatic
fallback. The private SSH path still supplies confidentiality. The new
MACs give no independent transport secrecy, nonrepudiation or proof of
funding finality. Both parties know the activation key. A relay can delay
or drop messages. The buyer controller must still confirm the live funded
leaf before launch. Public service needs independent funding observation,
channel-bound network authentication and protected operator state.
