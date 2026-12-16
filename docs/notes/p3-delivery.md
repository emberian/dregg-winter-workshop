# Private payment discovery without a retained invoice

A recipient published its 1,728-byte public wallet descriptor and closed
its browser context. The sender chose fresh note salts, sealed three
outputs using the existing SDK memo format, proved the spend and closed
its context. A separate account submitted the public packet. A newly
opened recipient wallet used its restored credential, the caller-pinned
vault/router addresses and public RPC history to discover and withdraw
150 test wei. The sender independently reopened and recovered 50 wei of
change. The vault ended empty.

The tests run on local Osaka with synthetic credentials and the
experimental DirectP3Lab verifier. They do not establish general zero
knowledge of the payment proof, anonymity of the descriptor, or native
chain finality of the RPC observations. This is the standalone delivery
route, not the shared wiring route.

## Same encryption and memo format as the SDK

The isolated direct browser build includes the actual
[uniform_memo.rs](../../dreggference/crates/dreggference-sdk/src/uniform_memo.rs)
source and existing custody encryption. There is no new encryption scheme.
DRGUMEM1 contains three DRGDISC2 envelopes, each with ML-KEM-1024 and the
existing TurboSHAKE encrypt-then-MAC construction. All envelope plaintexts
bind the pool scope, action kind and full EVM note preimage. The result is
6,386 bytes for transfers and withdrawals alike.

The WASM sealing entry validates the recipient descriptors and matches each
standard output owner against its destination descriptor. Fresh WebCrypto
entropy enters the existing custody sealer. Note opening checks scope,
ownership, standard application tag and positive amount inside WASM.
Only a recipient's opened notes are returned to its own page. The sender
of course knows the outgoing note it created. It receives no recipient
secret. The descriptor's authenticity still requires an authenticated
address exchange or directory policy.

An isolated delivery-only [Lean router](../../dreggference/lean/Dreggference/Evm/NativePayment.lean)
requires the memo and proof in the same call. Its hash must equal the memo
field of the statement. After verification and the vault effect, the router
emits the already-public statement and complete ciphertext. A failed spend reverts the ciphertext log.
The deployment omits alternate spend methods that would authorize the
same statement without delivering the memo. Existing direct and batch
deployments use their previous routes. There is no public deployment.

The event makes ciphertext available to log readers even when the call is
nested. The [browser discovery reader](../../dreggference/web/src/evm-discovery.ts)
validates event framing, statement scope and digest, ciphertext digest, and the opened note’s exact output-slot commitment. It decapsulates locally, then reconstructs
the commitment path from all public vault leaves. It does not ask the RPC
to search for a particular note. All note candidates are checked against the scan’s original block. Normal head advancement is permitted. A changed original hash or chain is refused.
No sender invoice or relayer-held opening is used by the recipient.

## Measured complete paths

| Profile | Transfer | Recipient exit | Through recipient exit and publications | Including sender change exit and its publication |
|---|---:|---:|---:|---:|
| Rate 5 | 13,071,546 | 13,101,540 | 26,316,514 | 39,464,135 |
| Rate 8 | 11,824,691 | 11,844,406 | 23,812,525 | 35,709,574 |

The recipient column includes publication after both the transfer and
withdrawal. Every proof transaction fits Osaka. Funding and one-time
deployment are excluded. The [archive](p3-delivery.json) includes verifier
deployment costs, exact calldata counts, floors, proving times, change
exits and publication costs. Delivery-only router runtime is 2,970 bytes.

Sealing the complete memo took about 1.4 ms. Rate-5 proof calls took about
1.2 seconds. Rate-8 calls took 6.2–6.3 seconds. Recipient discovery and
proving together took 1.30 and 6.32 seconds. These are local observations
on a small synthetic tree, not predictions for a large pool or phone.

## Review integration

Three recovery issues were fixed following independent source review. A new
head during discovery no longer forces candidates onto different snapshots.
A decryptable but nonexistent note can no longer prevent scanning later valid
deliveries. Each decrypted note now matches its slot in this exact statement,
preventing attribution of an unrelated old note as the current payment. The
new event data has 352 statement bytes followed by 6,386 memo bytes, in one
canonical bytes field of 6,738 bytes (6,816 bytes including ABI framing).
The atomic contract still binds the memo and statement through the proof.

The real reader’s synthetic-RPC regressions cover head advancement,
duplicate logs, unpublished and absent notes, malformed ciphertext,
wrong slot, scope, digest and padding, a changing chain, reorgs, root
corruption and missing history. Root and history failures remain hard
errors. Funded tests then passed with this reader and both rates.

The final records also integrate a compatible terminal-check optimization.
Its component tests saved 81,898/59,256 gas at rates 5/8, at the cost of a
larger 20,281-byte runtime and higher one-time deployment. These savings
are included in the table and do not change ciphertext or proof encoding.

## Controls and limits

The fresh recipient found exactly one positive owned note. An unrelated
wallet found none. A different pool scope opened none. Two encryptions
of the same outputs produced different ciphertexts. Changed public
delivery logs, mismatched memo hashes, short memo framing, a changed
proof and replay were refused. The original bare spend and prepare
methods were refused by the delivery-only router.

One unreadable memo must not suppress unrelated deliveries. In the final
rate-5 test an injected memo had correct event framing and a matching
ciphertext digest but no valid encrypted envelope. It was skipped, and the
legitimate payment remained recoverable. RPC corruption of a ciphertext
without updating its digest still fails immediately. The scoped TypeScript
check of vault and discovery passed. The repository-wide web check also
reported an unrelated missing local @noble/curves/ed25519.js dependency in
solana-claim.ts, reported to its lane.

The proof binds the ciphertext hash. It does not prove correct encryption
to an intended recipient. A malicious sender can create an undecryptable
memo and its own unrecoverable output. A complete delivery contract may
require proof of correct encryption or an authenticated recipient
acknowledgement, depending on policy. The test demonstrates recovery for
properly formed payments after honest senders disappear.

Historical RPC data must remain available. The receiver must retain the
credential and independently trust the deployment and chain history.
This reader finds owned historical notes but does not maintain a durable
spent-note cache. The vault still rejects spent nullifiers. Batch delivery,
RFQ memo multiplexing, directory privacy, large-pool indexing, wallet
backups, finality proofs and recovery without archives remain work.

## Reproduce

Build a new isolated wallet from warm artifacts. Older warm direct WASM
does not export dw_evm_seal or dw_evm_discover.

```sh
scripts/check-direct-p3-payment --delivery --p3-target "$P3_WASM_TARGET"
scripts/check-direct-p3-payment --delivery --wasm "$NEW_DIRECT_WASM"
scripts/check-direct-p3-payment --archive --delivery
```

Rate 5 is the local default. Add --rate 8 when using the matching build.
No public WASM was overwritten. The SDK cryptography and note semantics
remain shared with the existing native implementation.
