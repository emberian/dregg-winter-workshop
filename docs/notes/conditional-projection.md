# One encrypted projection under a prior payment mandate

16 December 2026 · personal · private persvati · R1 Everyday80

## What counts as an implementation

The experiment below establishes behavior of a Python controller and ETH
operator with a native buyer and a native arithmetic verifier. Python
still decides whether to release the voucher. In particular, after those
checks [the cold delivery adapter](../../dreggference/web/ops/conditional_release.py)
answers `answered` with `True`. The [Lean delivery theorem](../../activities/Delivery.lean)
assumes a host implementing its stated answer relation. It does not show
that a deputy checking one response satisfies that relation. The ordinary
buyer and the deputy make different observations.

### Two laws for the native design

1. **What did the owner authorize?** The [Bushel host](../../panzk/crates/panzk-zkvm/src/bushel_host/agent.rs)
   checks an owner tag covering the form, result and action. If the owner
   leaves before the result exists, a grant must describe which pairs
   the delegate may finish. [ResultCharge](../../panzk/lean/PanZk/Bushel/ResultCharge.lean)
   proves that the inner Lean resume rule accepts evidence and actions
   independently at a fixed form, world and time. If acceptable results
   carry different prices, those checks alone cannot enforce exact
   charging. The proposed executable `pricedResume` retains precisely the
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

### Next decision

Define one suspended purchase in Lean. Distinguish the owner's original
offer, the verified result, the one permitted charge and the durable fact
that discharges it. Account for the period after arming a request but
before learning whether it left the buyer. A lost acknowledgment must not
silently extinguish the previous earned claim. Specify the cancellation
evidence or time bound that makes it safe to release that claim.

The first Rust target is the existing [R1 grant and terminal decision](../../dreggference/crates/dreggference-node/src/paid_service/r1.rs)
and [Lair obligation book](../../panzk/crates/panzk-zkvm/src/lair/obligations.rs).
The D12 grant, incremental tab and ETH lease have different settlement
rules. Only use a rule where the corresponding transition is established.
The acceptance run must start from a native suspended call and finish on
the same evidence after a crash, without a Python process deciding
authorization, publication or retry.

## Question

The current confidential buyer issues a PayWord voucher after it checks
24 encrypted matrix replies. A buyer who vanishes just before issuing the
voucher can leave an honest worker unpaid. The experiment asks whether the
buyer can arrange in advance for an independent deputy to pay for **one
specific encrypted request** after checking the worker's answer.

This experiment makes a separate offer to pay for correct encrypted
arithmetic. The ordinary buyer issues vouchers after its own checks
and saves the token before the fourth voucher. The new condition is
signed before the selected request goes to the worker.

## Participants and retained bytes

The ETH payer funds the existing local [InferenceLease](../../dreggference/evm/script/InferenceLease.sol).
The native R1 buyer produces a signed, zero-fee query. A separate
EIP-191 mandate from the actual payer binds the channel, lease scope,
worker ETH address, worker Ed448 and ML-DSA pins, model, session,
exact tick cap and expiry, exact authorized query, buyer-asserted
preceding reply digest and one
cumulative DTIK voucher. The deputy holds that voucher. The worker
receives a voucher-free signed fence. The request goes forward only
after both files have been synced.

The current native buyer has no ETH payer signing key and its
query authorizations specify zero fee. The private controller creates
the distinct payer mandate with the real disposable account that
funded Anvil. This is an honest new service agreement, not an
interpretation of the buyer's ordinary QAUTH as payment authority.

The [capture](../../scripts/conditional_projection_capture.py) records
the actual query and worker answer in private durable files. It expands
the compact ML-DSA receipt using the authenticated HELLO key. The
[cold verifier](../../dreggference/crates/dreggference-node/examples/conditional_replay.rs)
checks the signed query, both worker receipt signatures, current R1
geometry and the pinned model, then recomputes the encrypted answer
from public model weights and encrypted query bytes at offset zero.
The [mandate host](../../scripts/conditional_mandate.py) saves the
verified response before releasing the exact voucher.

The [private runner](../../scripts/check-conditional-projection) kills
the native buyer before it sees reply 24 or 48. A separate
[deputy process](../../scripts/conditional_deputy.py) checks the
current lease and verified answer and releases its voucher.
The [operator's selection step](../../dreggference/web/ops/bonsai_eth.py)
checks the signed fence and the earned tick before choosing a new
transaction. A retry of the deputy's release returns the same voucher.
When the original control connection disappears, a fresh local worker
can recheck the deputy and credit the saved answer before collection.
The first fixture used
[a private reattachment script](../../scripts/conditional_reattach.py).
The [operator's locked `resume-conditional` action](../../dreggference/web/ops/bonsai_eth.py)
now owns that path. It checks an operator-approved Rust verifier hash
and the reply time signed by the observer selected in the payer
mandate. The CLI has no network listener.

## What ran

On persvati a real Ternary Bonsai 2B R1 session reached request 24.
The buyer was killed before reply 24, while the durable capture
retained the target request and signed answer. Request 23 and reply
23 were also saved as a separately valid wrong-request control.
Request 24 contained a 291-byte buyer query authorization, a
44,568-byte encrypted query and the session's 118,784-byte KSK
upload. Its encrypted answer was 14,888 bytes, followed by an
expanded 4,135-byte signed receipt. The mandate's request digest
matched the capture's canonical, length-delimited bytes.

The first run used a verifier that returned no verdict. The deputy
withheld the voucher. The retained capture at
`~/mdpool/dww-activities/buyer/conditional24` then passed the real
Rust verifier in 2.46 s with 955 MB peak RSS. Replaying the separately
valid signed request and receipt for projection 23 against the
projection-24 mandate failed at the exact request digest. A changed
answer failed at the signed receipt.

| Local Anvil execution | Payment | Result |
| --- | ---: | --- |
| Correct request 24, native buyer killed before reply | 1 tick | Deputy released exact voucher after cold replay. Actual collection receipt and signer balance agreed with the fee. |
| Worker `--inject-fault-call 24` | 0 | Worker signed a wrong `b*` value. Cold arithmetic replay refused it, no voucher or claim. |
| Correct request 48, tick 1 already earned | 2 ticks | Deputy released tick 2. Receipt, fee, signer balance and single nonce matched. A fresh worker retry used no second nonce. |
| Request 48, original control connection lost before deputy decision | 0 initially | Worker attempted to select tick 1. The signed fence refused it before signing and suspended new admissions. |
| Same cut, fresh worker and fresh deputy processes | 2 ticks | Deputy verified and durably published reply 48. New worker credited tick 2, collected once and tolerated another restart. |

The last two rows ran in one 11.05 s private fixture. The other
observed warm times were 11.01 s for request 24, 8.18 s for the
injected fault, 12.47 s for ordinary request 48 and 7.22 s for
the isolated fence cut. These are single runs under shared host load.
Only a local contract, generated test accounts and a private model
were used. The production service was not deployed.

The new [service acceptance](../../scripts/check-conditional-service)
used the established native buyer binary with controller-side
pre-dispatch authorization. A fresh operator CLI paid tick two once
after buyer and control death in 17.38 s. It rejected a separately
valid signed request 47 under the request-48 mandate, a wrong or
stale signed observer record, and an unapproved verifier binary.
A same-channel reopening after an Anvil rollback with expiry
increased by one second was also refused before collection. The
new [Rust buyer hook](../../dreggference/crates/dreggference-node/src/paid_service/conditional_request.rs)
typechecks and its two helper tests pass, but a new linked buyer
binary has not yet been run because persvati has under 2 GiB free.

The final production acceptance used a private tmpfs fixture with a
10 GiB job cap. After tick-two settlement the deputy custody retained
the exact request, receipt and signed observer record. The test
removed only its disposable ingress capture, then a fresh CLI call
using custody as `--capture` returned the same receipt with signer
nonce still one. The payer refunded the two unused ticks on Anvil,
and a further custody-only retry again returned that receipt without
a new transaction.

Focused payer mandate tests passed four cases, including rejected
alternate worker pins, a changed request, tick, lease expiry and
cap, a forged fence and process death on either side of release.
The earlier ETH Anvil recovery suite passed 25 tests with the
worker fence present. The real Rust verifier built in a private
source/target lane on persvati with `swarm-build -j2`.

## Reproduce on the private build host

Use the pinned 2B GGUF, a native `confidential_buyer`, the Vulkan
`llama-dark-pouw-worker` with its sibling `libggml-base.so.0`,
Foundry Anvil and the operator's Python dependencies. Build the
`conditional_replay` example from
[the current node source](../../dreggference/crates/dreggference-node/examples/conditional_replay.rs)
under an isolated target. Set the private warm sketch directory.

```sh
export PRIVATE_SKETCH_DIR="$PWD/sketch"
export VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/radeon_icd.json
export DPW_STREAM_CPU_SCAN=1 DPW_FHAT_CACHE_MB=3072 DPW_WINDOW_BLOCKS=8
swarm-build taskset -c 4,5 python3 -I scripts/check-conditional-projection \
  "$BUYER" "$WORKER" "$GGUF" "$COLD_REPLAY" --index 48 --fence-cut --reattach
swarm-build taskset -c 4,5 python3 -I scripts/check-conditional-service \
  "$BUYER" "$WORKER" "$GGUF" "$COLD_REPLAY"
```

The script creates fresh private directories and a local chain. A
reserved workshop GPU, two build threads and a fixed model pin were
used. The private capture and Rust build artifacts remain on persvati.

## Remaining boundary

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

The production worker enforces the signed pending fence at claim
selection. The operator now has the cold local entry point.
The native buyer source has an opt-in pre-dispatch authorization
interface. Its runtime path remains untested on a linked binary.
The FAEST adaptor pilot in
[its own note](faest-applications.md) demonstrates recovery of an
already selected claim. This payment experiment does not use FAEST
as the payment verifier.
