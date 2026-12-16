# When can a private compute peer speak for a signer?

16 December 2026 · private workshop LAN · mutual TLS 1.3

The [service link](../../scripts/compute_service/link.py) carries the
signer protocol and encrypted compute stream over separate direct TLS
connections. It also handles bounded requests for the directory and
funding observer. The caller chooses when to reconnect. A timeout never
causes the link to submit an operation again.

## Enrollment and dispatch

Each participant provisions a fresh self-signed P-256 certificate with
OpenSSL in a private directory. The test certificate expires after 30
days. A peer record includes a numeric private IPv4 endpoint, the PEM
certificate and its SHA-256 over DER. Establish trust in those records
outside the connection. Copy only public records between participants.
Use the encrypted operator vault for an operator's identity. The link
itself writes an unencrypted local PEM key. Protect all local identity
directories and their ancestors.

Both TLS endpoints require a certificate under the configured trust
set and check the exact peer certificate hash and negotiated
`dregg-compute/1` ALPN before routing any bytes. Local names and system
trust stores do not participate in identity selection. Listeners and
dialers accept only literal loopback and RFC 1918 IPv4 addresses.
Rejecting a public peer after TLS setup does not replace an ingress
firewall. The tests establish a private, pre-enrolled trust model.

One TLS connection carries one request or one duplex stream. The mode
byte selects a service type. An operation name selects a configured
handler, never an arbitrary filesystem path or network destination.
Transaction checks stay in the application. RPC handlers and the DPW
admission callback receive the authenticated caller pin. The signer
can further restrict the allowed pins. Sharing a TLS roster alone does
not distinguish buyer privileges from operator privileges.

## Where an EOF is consequential

The native signer uses Unix half-close to delimit an invitation, hold
or voucher while preserving the return direction. TLS closes the entire
connection, so the link frames each direction with big-endian u32
lengths. An authenticated zero-length stream record ends just that
direction. Ordinary RPC messages permit empty bodies. Maximums are
4 MiB per RPC body, 64 KiB per stream record and 128 MiB per direction
plus the initial stream prefix. Each service limits active handlers
after TLS handshake. The handshake deadline is five seconds.

Use `Signer` for a compact signer. Its adapter buffers the final request
through the explicit end record before issuing the local Unix EOF.
The 72-byte grant challenge must run first so the buyer can verify its
2,420-byte response before releasing an opening. No terminal signer
response crosses the network until the configured checkpoint callback
succeeds under the shared lock. A cancelled task waits for an already
started checkpoint before releasing that lock. An unavailable store
can still delay shutdown. A caller that never saw a receipt must use
the retained state to resolve what happened.

The generic Unix path adapter streams bytes immediately. Use it only for
consumers which separately reject truncation. The DPW adapter can inspect
the 73-byte activation prefix before opening its Unix connection.
It preserves any application bytes coalesced with that prefix.
The [inner protocol](compute-link.md) still checks the funded grant
credentials, record order and direction. The C++ journal controls the
first accepted registration. TLS success alone cannot authorize a lease
or prove that an answer was delivered.

## Discriminating controls

Run `python3 -B scripts/compute-service-link-test` with OpenSSL on PATH.
The [test](../../scripts/compute-service-link-test) uses ephemeral
loopback ports, short private Unix paths and temporary identities.
Ten checks passed with Python 3.11 and 3.15 on the editing host.

| One changed observation | Expected effect |
|---|---|
| Wrong certificate on either side | No RPC handler invocation |
| Two trusted callers | Distinct authenticated identities reach the handler |
| Trusted peer outside the signer role | No call to the local signer |
| Expired directory route | No new remote stream |
| 73-byte hello fragmented or coalesced with application bytes | Admit once and preserve the exact byte sequence |
| Unix sender closes its write half | Full reply can still flow back |
| Complete voucher bytes, TLS connection dropped before explicit end | No voucher forwarded to the signer |
| Checkpoint delayed or failed | No early or failed terminal ACK |
| Cancellation while checkpointing | Lock held until checkpoint completes |

These controls exercise transport behavior and signer framing with local
test handlers. They cannot establish financial finality, handler
authorization policy, global admission limits or protection after host
compromise. Existing sessions still need their own policy for expiry.
