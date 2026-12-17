# One encrypted projection under a prior payment mandate

16 December 2026 · personal · private persvati · R1 Everyday80

## Decision

Pay for an exact, verifiable encrypted answer under a mandate made before
dispatch. Keep the ordinary buyer’s final plaintext check separate.
[ChargedLease.next](../../activities/ChargedLease.lean) gates
[Conditional.next](../../activities/Conditional.lean) on the corresponding
owner-approved Bushel form and its current checkpoint. The [Rust host](../../dreggference/crates/dreggference-lease/src/host.rs)
runs that compiled Lean function against freshly authenticated evidence
and executes its effects. [Activity](../../activities/README.md) compiles
the delivery, worker and relay programs to direct Rust calls. The workspace
Cargo test rebuilds their observed trees and checks them in Lean.

## Who can do what

1. **Buyer and payer.** At the group boundary, the native
   [buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
   sends the exact pending query, accepted prefix digest and next voucher
   over a private socket. Before the worker can see the query, the payer's
   [controller](../../dreggference/crates/dreggference-lease/src/authority.rs)
   checks current funding, price, terms, tick and previous credit. It signs
   the mandate, persists custody and a worker-side pending record, and
   suspends the [actual Bushel charge](../../activities/charged-bushel.md)
   in a new owner process. The controller rereads the pinned head and
   obtains a Lean ACK before releasing the request. It holds the
   disposable payer key. The ordinary zero-fee query signature alone grants
   no payment right.
2. **Deputy.** An observer selected by the payer signs the observation.
   The deputy pins the worker identity and the independent
   [replay executable](../../dreggference/crates/dreggference-node/examples/conditional_replay.rs).
   That executable checks both signatures, matrix, model and exact R1
   arithmetic. The buyer checked the preceding prefix as it ran. Only
   the last answer receives this separate verification. This offer
   supports boundary 24 or 48.
3. **Worker.** During the decision window even an earned earlier claim
   must wait. Silence and a fast local clock cannot establish lapse.
   Once the funding clock reaches cutoff, an unresolved offer can lapse
   and the prior voucher can be collected without deputy custody.
   A committed higher answer excludes that fallback. Commitment must
   finish before cutoff, including verification time. A stalled arithmetic
   checker times out after 30 seconds. It runs before taking the per-channel
   lock so another process can still exercise a timely lapse. Collection
   must still fit before expiry.
4. **Returning holder.** The ordered worker journal holds the mandate
   identifier and one choice. A successful choice commits to the whole
   typed request, reply, signed observation, grant and checker policy.
   The deputy retains the actual records. The `archive_replay` theorem
   shows why a matching archive can drive the same choice for a fresh
   view, and why a different archive must fail or exhibit a collision.
   The operator reauthenticates the records and the current contract.
   `recover ROOT CUSTODY` takes no model or verifier path. An archive
   without that durable decision cannot authorize a payment. After a saved
   lapse, the same command can return the prior receipt with the channel
   name alone, even when the custody directory has disappeared.
5. **Auditor and relay.** A reader can independently replay the signed
   ciphertext against an approved model and inspect the payment receipt.
   Reopening a local checkpoint relies on the trusted ordered store.
   A separate relay with an exported transaction and independently pinned
   hash can broadcast exactly that claim. It cannot choose a smaller tick.
   The optional [FAEST exercise](faest-applications.md) recovers those
   exact bytes after public verification.

## What survives a process boundary

`decide ROOT CUSTODY CAPTURE GGUF VERIFIER` checks the last answer and
stops at the durable decision. `advance ROOT CUSTODY` runs one more effect.
On the high path that first parks the receipt. The next invocation consumes
the allowance and writes the result in Bushel. At that point no voucher has
been published and the public balance can still show zero paid.
`inspect ROOT CUSTODY` reads the private checkpoint and current channel.
`recover ROOT CUSTODY` continues to the receipt, including after a missing
acknowledgement. `select ROOT CHANNEL` lets the worker pursue its previous
voucher without custody after a lapse.

A reader with only the public pins can run
`statement PUBLIC_ROOT CHANNEL HASH TICK PRICE_WEI`. Channel and hash
are 0x-prefixed. A returning holder uses
`reconcile PUBLIC_ROOT ARCHIVE TRUST PERSONAL_CHARGE HASH` with the
[exported checkpoint](../../activities/charged-bushel.md#detached-read).
The first command cannot establish that an owner approved a Bushel action.
The second authenticates the charge and compares it to the payment. The
two commands let the user keep the private record off the public route.

## What ran

The workspace [acceptance test](../../dreggference/crates/dreggference-lease/tests/native_r1.rs)
launches the [native driver](../../dreggference/crates/dreggference-lease/src/driver.rs)
with a new local contract and disposable identities per case. On persvati
the full path charged two Bushel units, paid 2,000,000,000,000 test wei
and returned the same amount to the payer. The three query-48 records in
custody occupied 365,621 bytes. A different, detached reader recovered the
result identifier and checked the exact payment with 102,813 bytes of Bushel
evidence including a separately pinned 303-byte head. It also needed the
selected transaction hash, public deployment and a canonical bank read.
The operator, buyer outbox, original capture and deputy directories had
been removed from the disposable fixture.

| Cut or substitution | Observed consequence |
| --- | --- |
| Valid signed predecessor 47 presented for 48, stale time, other observer, other checker, same-sized wrong GGUF | No decision, release, claim or credit advance |
| All three correct records staged before commitment | Model-free recovery refused |
| Buyer gone, two decision-only calls, original capture removed, funding time past cutoff | 365,621 bytes in custody, no lower claim, no premature publication |
| Changed checker policy or damaged retained receipt | Refused before release. Restoring the verified records allowed recovery |
| Fresh park, deletion of the checker seed, fresh charge | Same form and signed receipt. Meter 2, public payment 0 |
| Two fresh collectors followed by refund, expiry and replay | Two ticks, one signer nonce, identical transaction hash |
| Reopen the external receipt after a refund rollback and reconfirmation | Payment stayed fixed. Only the refund balance changed |
| Worker signs corrupted arithmetic or a different valid opening replaces the original lease | No claim |
| Missing or incorrect custody ACK | Query 48 never sent. With the deputy offline the first tick became collectible only at cutoff |
| Disconnect on either side of reply 96 | Three ticks collected and one refunded in each order. Only one buyer had a recoverable result |
| Keyless relay with the wrong pin or an earlier contract-valid voucher | Both refused. The chosen transaction paid four ticks with one nonce |

## Reproduce

Use an isolated workspace on the workshop host, two build threads, a
reserved GPU, Foundry with cached solc 0.8.30 and the
[Lean-emitted kernel](../../dreggference/evm/README.md). If needed run
`lake exe emit-dreggfi-evm` in `dreggference/lean`. Set `DWW_WORKER` to
the Vulkan `llama-dark-pouw-worker` with its sibling libraries,
`DREGG_BONSAI_2B_GGUF` to the registered Ternary-Bonsai 2B file, and
`PRIVATE_SKETCH_DIR` to its private warm sketch directory. Use
`DWW_FAEST_RELEASE` for the optional handoff. All paths must be absolute.

```sh
export LEAN_NUM_THREADS=2 DSIG_THREADS=2 RAYON_NUM_THREADS=2
export VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/radeon_icd.json
export DPW_STREAM_CPU_SCAN=1 DPW_FHAT_CACHE_MB=3072 DPW_WINDOW_BLOCKS=8
(cd activities && swarm-build taskset -c 12,13 lake build)
swarm-build taskset -c 12,13 cargo build --locked -j2 -p dreggference-node \
    --example confidential_buyer --example conditional_replay --example personal_charge
export DWW_BUYER="${CARGO_TARGET_DIR:-$PWD/target}/debug/examples/confidential_buyer"
private_bin="$(mktemp -d)"
export DWW_R1_VERIFIER="$private_bin/conditional_replay"
install -m 0700 "${CARGO_TARGET_DIR:-$PWD/target}/debug/examples/conditional_replay" "$DWW_R1_VERIFIER"
export DWW_PERSONAL_CHARGE="$private_bin/personal_charge"
install -m 0700 "${CARGO_TARGET_DIR:-$PWD/target}/debug/examples/personal_charge" "$DWW_PERSONAL_CHARGE"
swarm-build taskset -c 12,13 cargo test --locked -j2 -p dreggference-lease
swarm-build taskset -c 12,13 cargo test --locked -j2 -p dreggference-lease \
    --test statement --test eth_recover -- --ignored --nocapture
swarm-build taskset -c 12,13 cargo test --locked -j2 -p dreggference-lease \
    --test native_r1 -- --ignored --exact buyer_departure --nocapture
```

## Trust and limits

The owner and checker use separate local ML-DSA-44 keys. The Bushel
bootstrap uses the fixture's fixed era, four-unit grant and trusted class.
The conditional host supplies fresh wall and bank clocks. It must keep
a single ordered operator journal and a trusted Bushel head without
forks or rollback. Its locks, host clock, designated Ed25519 observer, model register,
native checker, local RPC view and filesystem durability are assumptions.
The payer signs with the Ethereum account. Worker identity combines Ed448
and ML-DSA. Everyday80 labels the encrypted R1 calculation. No deployment
or public funds were involved. The native [WebSocket operator](eth-operator.md)
is a separate service. Never share its journal or signer with this fixture.

The public replay checks ciphertext arithmetic. It cannot recover
the native buyer's ephemeral decryption session or promise that the
buyer possesses the decoded token. This new offer pays for correct,
retrievable encrypted work. A payment for a usable plaintext result
needs an additional output-binding and decryption path.

For this public deterministic model, a returning buyer has a separate
[native local replay](../../dreggference/crates/dreggference-node/examples/recover_local_buyer.rs).
Given the original prompt, an independently retained digest of its
token IDs and the pinned GGUF, a fresh process recomputed
`[11751, 13]` and “ Paris.” with 192 local projections in 1.50 s.
A different valid prompt and a newline change both failed the
independent digest before computation. The result is labeled
`local_recomputed`, `remote_verified=false` and `paid=false`.
This restores a usable token while preserving the distinction from
the worker's paid ciphertext service. The 32-byte prompt digest in
this test was supplied from the original fixture, not recovered from
the killed buyer's outbox.


## Related laws

1. **What did the owner authorize?** The [Bushel host](../../panzk/crates/panzk-zkvm/src/bushel_host/agent.rs)
   checks an owner tag covering the form, result and action. If the owner
   leaves before the result exists, a grant must describe which pairs
   the delegate may finish. [ResultCharge](../../panzk/lean/PanZk/Bushel/ResultCharge.lean)
   proves that the inner Lean resume rule accepts evidence and actions
   independently at a fixed form, world and time. If acceptable results
   carry different prices, those checks alone cannot enforce exact
   charging. The executable `pricedResume` retains precisely the
   originally permitted actions at the price specified for the verified
   result. The theorem `delegation_iff` says exactly when this reproduces
   an owner's individual decisions. Among otherwise admissible alternatives
   for each output the owner must accept either none, or all and only the
   alternatives at a single price. If two same-price cases differ by
   supplier and that matters to the owner, carry the supplier distinction
   into the verified result or the form. Existence uses choice. A concrete
   offer must provide a computable price rule fixed by the authenticated
   specification. Neither consumption nor durable publication follows
   from accepting a pair.
2. **Can a worker collect the earned prefix?** The ETH lease closes on
   the first collection. The existing DRGTAB01 tab advances a cumulative
   checkpoint. [ClaimOrder](../../dreggference/lean/Dreggference/ClaimOrder.lean)
   proves when two claims admissible at the same cursor leave the same
   ledger for every subsequent action sequence. The higher voucher must
   extend the lower one. Incompatibility yields a hash collision witness.
   Even for compatible vouchers, per-claim rounding can change the distribution.
   The [native test](../../dreggference/crates/dreggference-wire/tests/claim_order.rs)
   reproduced 8 worker / 0 treasury versus 7 worker / 1 treasury for
   two four-unit increments versus one eight-unit claim, with no royalty
   and the default treasury rate, before any recipient fallback.
   For fixed terms, preserving each payee's cumulative entitlement forces
   payment of its difference between checkpoints. Lean checks that this
   rule is nonnegative, split independent and conserves each debit.
   The actual payout policy has not changed.

Both modules passed Lean 4.37.0-rc2 and `#assert_std_axioms` on persvati.
The native test passed against a warm `dreggference-wire` library with
matching escrow, payment split and voucher sources. To run from a checkout,
build `PanZk.Bushel.ResultCharge` and `Dreggference.ClaimOrder` in their
respective Lean workspaces and run
`cargo test -p dreggference-wire --test claim_order` from the root.
