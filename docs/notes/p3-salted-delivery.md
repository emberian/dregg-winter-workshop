# Salted commitments in the browser payment path

The separate S03 profile carries salted polynomial commitments from
Chrome through the Lean-emitted Osaka verifier. The local delivery route
publishes the same encrypted note memo as the ordinary direct payment.
Recipients discover their note from public history, then submit a fresh
withdrawal proof with a separate local fee account. No invoice is retained.

The browser uses fresh WebCrypto input to derive distinct mask and salt
seeds. Every authenticated leaf includes eight Poly64 salt elements.
The program key binds the plan, rate and salted folded profile. Each
compiled wallet reports that key before the local fixture funds a note.

## Protocol connection

The initial gate transcript and each subsequent draw use separate tagged
Keccak domains. The opening challenger starts with the program key and the
same 352-byte statement. The router supplies that statement to the PCS
after checking the outer relation. It is kept outside the Merkle frontier
and the row fold. The root and point come from verification, and the
terminal wiring equation binds the opened value.

The folded proof carries all rows in query order, then all salt words in
the corresponding order, then the three pruned sibling streams. Each
Merkle leaf hashes the row and its salt under the leaf domain. Internal
nodes use a separate domain. Only the rows enter the arithmetic fold. The
few thousand extra salt bytes travel in the proof. Folded ring advice
retains its dedicated domain over the new public inputs and challenges.

The three salt columns add 6,144 bytes at rate 5 and 4,224 at rate 8.
The observed packet length also depends on the pruned paths. The verifier
checks the fixed layout before authentication and refuses a partial
sibling word. Browser and native code share the polynomial commitment
backend. On chain the Merkle and transcript replay are independent Lean
programs. This new profile uses a different program key and envelope
from N01. The wallet checks the compiled key before funding.

## Funded measurements

| Rate | Transfer gas | Recipient exit gas | Through recipient exit and publication | Chrome transfer proof | WASM allocation |
|---:|---:|---:|---:|---:|---:|
| 5 | 13,205,156 | 13,225,585 | 26,574,169 | 1.79 s | 106.2 MiB |
| 8 | 11,909,423 | 11,935,470 | 23,988,321 | 17.88 s | 776.4 MiB |

Rate 8 enables the optional fixed-tape rank check. Rate 5 uses the regular
release path. Each run also withdrew the sender's 50-wei change and left
the vault empty. The [archive](p3-salted-delivery.json) carries full gas
receipts, precise calldata floors and deployment cost. The separate fee
accounts and receipt checks follow the existing local delivery test.

Tests refused a changed salt in each tree, one-byte deletion and insertion,
the N01 marker, a wrong statement used only in the opening call, a changed
proof and replay. The original statement passed that same opening call.
The key check accepted both matching builds and refused crossed rates.
The first rate-8 browser attempts were interrupted by a generic generation
failure and by a dev-server page reload. The completed run uses an isolated
dependency cache and disables automatic discovery and hot reload in the
local harness. No automatic proof retry is added.

## Assurance and remaining work

This addresses the commitment implementation part of the privacy work.
The [fixed tape theorem](p3-privacy.md) assumes ideal independent mask coins
and sufficient rank. A general statement needs a complete algebraic
simulation argument, an appropriate joint Merkle hiding result, a bound
for bad tapes, and a Fiat–Shamir analysis for the actual dependencies.
See the [salted commitment bridge](p3-salted-bridge.md) for the applicable
theorem assumptions, and the [bad tape analysis](p3-bad-tapes.md) for
the rank conditions that can be bounded separately.

The rate-8 browser build can run the existing fixed-tape rank check
against the salted transcript. This retains the same public rank test,
including conservative conditions on unopened leaf evaluations. Such a
test can refuse an attempt. The proof profile still carries no certified
privacy tier. Likewise, the delivery memo's successful decryption is
separate from hiding the payment proof. All measured funds, wallets and
RPC history are local synthetic fixtures.

The scheduler retains all salt rows for each live tree. At the wider rate
that adds appreciable memory, even if the EVM receives fewer rows. A
streamed hash sink and seed-derived salts with explicit per-leaf domains
are worth comparing with the stock backend. A new fold schedule should
also count proof bytes, host memory and gas together. Full compression
of the verifier and batch support for this salted profile remain open.

## Findings from the parallel review

The reviewer traced the statement and all salt offsets through Rust and
Lean, and prompted the pre-funding key check, early length rejection,
independent statement-suffix control and original-profile funded replay.
The requested bounded GLM and Kimi calls each returned no report. Their
source packets and diagnostics remain outside Git.

The [bad tape study](p3-bad-tapes.md) bounds the gate challenge, low folds
and final wiring determinant under independent public coins. The
complete high matrix and wire-rank failure probabilities remain open.
The [opening schedule model](p3-opening-next.md) proposes five bits in
the first fold, three in each intermediate fold and six in the final
polynomial. It retains the current first reduction. The model
estimates a 0.10–0.44M gas opening saving and 16 MiB less raw salt
allocation. That is a separate candidate profile without measured
browser or Osaka settlement yet. It targets a more favorable mix of
base and extension symbols without omitting path checks.

## Reproduce

```sh
scripts/check-direct-p3-payment --salted --delivery --rate 5 --p3-target "$P3_WASM_TARGET"
scripts/check-direct-p3-payment --salted --delivery --rate 8 --rank-check --p3-target "$P3_WASM_TARGET"
scripts/check-direct-p3-payment --salted --delivery --archive
```

Use warm dependencies for the isolated build. The checker launches
loopback Anvil and Chrome. The archive mode recomputes the bill.
