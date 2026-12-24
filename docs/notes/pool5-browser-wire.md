# Two association checks in the payment wallet

16 December 2026 · local D12 tests · Everyday80 JoinSplit · no chain submission

**The existing wallet can send roughly 25% fewer bytes to the relay
without changing the proofs.** A separate browser experiment reduced
the raw payment evidence by about 84% by changing the association
argument. It works for two funded inputs and for a funded input with
a dummy. The second route is experimental. The production relay still
requires the original two Qrom128 association proofs.

## What actually traveled

The [Chrome rehearsal](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/pool5-wallet-check.mjs)
used an isolated single-threaded Wasm build with real browser credentials
from a virtual authenticator. Alice received 25 test units from the
fixture and sent one to Bob. After the original wallet closed, Bob
recovered the unit and returned half. Alice recovered 24.5. A later
swap left her 14.5 and 0.02 of the other asset. All balances are
local fixture effects. The fixture is not a Solana validator.

| Bytes | Alice, one real plus dummy | Supplier, two real |
|---|---:|---:|
| Original JSON request | 3,925,180 | 3,923,492 |
| Binary request, same proofs | 2,944,482 | 2,943,218 |
| JoinSplit alone | 264,754 | 263,490 |
| Two encrypted delivery frames | 4,272 | 4,272 |
| Ordinary association proofs | 2,672,928 | 2,672,928 |
| Experimental paired proof | 190,632 | 197,720 |
| Experimental raw JoinSplit, frames and pair | 459,658 | 465,482 |
| Experimental receiver input including metadata and pair wrapper | 461,359 | 467,183 |

The last row includes 1,517 bytes of metadata and 184 bytes of lengths
and repeated public values. It excludes separately held root pins.
Those are files read by a fresh process, not a measured HTTP request.
The two original proofs still went into the lab's ordinary POST. The
compact proof was checked separately before allowing the **first**
fixture payment. The return payment exercised the JSON-only route.

In this Chrome run generating and self-checking just the two original
association proofs took 1,034 ms. The pair took 756 ms. A separate
native process verified the JoinSplit in 195 ms and the pair in 16 ms.
See the [repeated browser measurements](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/wasm/PAIR.md)
for timing and Wasm memory. Local timings vary with load. These are
client and relay costs. The experiment gives no reduction in Ethereum
gas, Solana packet count or on-chain verification work.

## Ordinary transport

The [sender](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts) uses the capability
from the status request that rechecks the current deployment, relayer
and tier after proving. If the relay advertises `joinsplit_wire` equal to
`DRGJSB01`, it sends one octet-stream POST to the existing JoinSplit
endpoint. Otherwise it sends the existing JSON. Select once and never
retry a submitted payment in another format. Chrome switched to JSON
when the fixture stopped advertising support while Bob's tab was open.

[Browser encoding](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/joinsplit-wire.ts) and
[Rust decoding](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/devnet/joinsplit_wire.rs)
use eight ASCII magic bytes and six little-endian 32-bit lengths,
then the six contiguous fields in order.

1. UTF-8 JSON metadata with three binary proof headers and no inline
   proof or memo bytes.
2. JoinSplit proof.
3. First association proof.
4. Second association proof.
5. First 2,136-byte encrypted frame.
6. Second 2,136-byte encrypted frame.

The limit is 16 MiB for the complete request and 64 KiB for metadata.
The receiver borrows both association payloads and copies the JoinSplit
into its existing proof type. It restores the small delivery frames
to the existing journal representation. It still buffers the HTTP body.
The [streaming comparison](pool5-association-wire.md) is a test of the
format. The service has no streaming verification claim.

The daemon's decision still derives the two expected links from its
verified JoinSplit. It checks scope, schema, depth, Both mode, policy
roots and association profile separately. The sender's local
verification field is informational. The native tests compare both
encodings against fixture roots produced independently of the request.
They cover truncation, trailing bytes, invalid lengths, reordered and
duplicated proofs, profile changes and changes to policy roots.
The [receiver test](pool5-association-reader.md) runs the daemon's
decoder and its parsing and verification functions as a cargo test of
the `dreggfi-devnetd` binary.

## What can be shared

The [paired construction](pool5-association-pair.md) keeps two indexed
witnesses and their own hidden AND checks. It shares a commitment,
wiring proof and opening. Most of the saving comes from switching
away from the 31 masked correction columns in each MVH1 proof.
There is no reusable authorization for another spend. Keep the ordered
links, scope, circuit, public roots, schema, mode and transcript context
bound to the exact payment. Do not retain a decision across a fresh
salt or policy change.

The lab uses Qrom148 Uniform with its own transcript domain. That name
does not establish a reduction or privacy equivalence to Qrom128
MicroVOLE. No relay advertisement can select this argument in the
ordinary wallet. The experimental receiver sees no prior proof verdict
or MVH1 proof. It gets fixture roots from the pre-payment ledger or
synthetic supplier tree. Moving beyond the lab requires an explicit
receiver policy, audited transcript and hiding analysis, independently
authorized roots, and real state rechecks at settlement. Larger native
batches currently require a common witness holder. The two inputs of
one payment are already held by the same wallet.

## Repeat

Use a Cargo build of `dreggference-node`,
web dependencies, Node with Playwright and local Chrome. From the
repository root, run `scripts/check-pool5-browser-wire` for the ordinary
route. For the additional experiment build the private
[lab Wasm](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/wasm/PAIR.md), copy its output to
`dreggfi_vault.wasm` in a private directory and set `DREGGFI_WASM_OUT`
to that directory. Run `scripts/check-pool5-browser-wire --pair-lab`.
The wrapper uses synthetic credentials and temporary public fixtures.
Neither mode takes a live endpoint or sends a public transaction.

## Related settlement work

* The [claim-only experiment](pool5-claim-only.md) exercised the SDK's
  retained effect and ordered recovery. It saves three leaves and two
  burns, but a ledger at capacity needs exit room or authenticated
  rollover. The production market does not accept that terminal yet.
* The [private dummy exit](pool5-exit-private.md) fits 528 rounds into
  the smaller grid and preserves the ordinary wallet input convention.
  It still needs a complete pinned proof and funded vault comparison.
