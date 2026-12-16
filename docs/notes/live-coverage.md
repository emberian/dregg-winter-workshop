# Coverage against current personal-machine premises

The [SDK reader](../../dreggference/crates/dreggference-sdk/src/personal/coverage.rs)
constructs an opaque Checked value only by calling the original
ReturnView::read. It reopens and checks the payment and service using
receiver-supplied heads. The scope commits to the exact payment intent,
funding and admission, channel, owner, holder, selector and host identity.
The premise ID adds every observed head and clock. These digests are
public identifiers. They do not authenticate themselves.

The existing ReturnView requires a terminal payment. The new Pending
reader instead checks a prepared payment draft and live service request.
It verifies the original owner mandate and grant before any holder response.
The driver separately opens the current parent obligation book and requires
both children to be unconsumed before the first finish. This absence
check is distinct from reading a draft that can survive completion.
After finish, Checked reads the terminal payment or refund beside the
requested or verifiably collected service.

The returned service observation keeps the pending request and its channel
outcome distinct. ConsumedUnknown requires reconciliation. Applied means
the original reader verified the channel payout. Whether that payout
matches the controller's last attempt is a separate Option<bool>.
A false match must not be interpreted as permission to collect again.

## Native Lean checks

[Coverage.lean](../../consensus/compiler/Coverage.lean) recomputes feasibility
for the current context and funds. Its exactness theorem says acceptance
requires matching request/head pins and runs of the supplied plan. A
successful older report cannot certify a sibling, a changed head, a
revoked key, an underfunded account or a missed deadline.

[Remedy.lean](../../consensus/compiler/Remedy.lean) searches a finite,
independently authorized catalog. Every remedy consumes a ticket.
Value moved to one role is deducted from another, including the fee.
The checked proposal must make the same plan executable in its projected
context, with exact conservation and no second use of the ticket.
The proposal is a value. Nothing is transferred or delegated by search.

[Live.lean](../../consensus/compiler/Live.lean) binds such a proposal to
the host's request and head IDs and proves preservation of those IDs,
plan feasibility, cash conservation and ticket consumption. The registeredApply boundary looks up the plan in a caller-owned registry.
The host must authenticate that registry and serialize the actual
effect against fresh state. Two copies cannot independently consume
one ticket safely. No claim of distributed agreement is made.

The CLI `recovery live` runs the checked examples. Its `personal`
command currently checks the handoff of request and premise identifiers
from Rust. It does not evaluate real personal-machine resources. The
integration deliberately says identity and heads only. A stub equality
checker could pass that boundary test. The native coverage and remedy
laws are separately checked, including changed context and resources.

## What ran on hbox

The private snapshot at ~/lanes/dww-recovery.xNiaud reused its compatible
Rust dependencies and built both actual SBF programs with two jobs.
The personal_continuation driver completed the paid and strict-refund
histories, restored the private machine from two shards, checked the
restricted finish grants and preserved the service obligation. The new Pending reader ran before the first holder signature, with
wrong draft and changed-during-read refusals. The parent book established
the original unconsumed children. The Checked reader ran against
the paid service and the pending service
on the refund path. The Lean CLI accepted the exact derived identifiers,
rejected a different request and rejected a changed premise ID.

Unit controls change every head and clock independently, distinguish
a consumed channel from a checked payout, retain pending requests and
expose a payout that differs from the last attempt. The Lean theorem
audit uses only propext, Classical.choice and Quot.sound.

Use the [personal continuation prerequisites](personal-departure.md),
including private SBF binaries, local EVM artifacts and loopback tools,
then run on a private build host:

```sh
scripts/check-live-coverage
```

The script builds the native Lean executable and runs both library and
signed local fixture checks. No public deployment or real funds.

## Corrections from review

Both reviewers identified that a channel outcome can coexist with an
older pending request and need not match the last local attempt. The
adapter now exposes both. GLM also pointed out that a plan argument is
not cryptographically bound by comparing opaque string IDs. That remains
a host registration obligation, spelled out at Live.apply. Kimi noted
that recomputation against old snapshots cannot give freshness or global
uniqueness. The existing FinishGate and publication path remain responsible
for actual authorization. The tests do not infer custody, available
capital or an inclusion bound from a coherent read.

## Repair integration and remaining boundary

[Finish repair](finish-repair.md) now connects the prepared-latch reader
to a Lean proposal, actual holder response acquisition, native signature
verification and the original FinishGate. Lost response, changed premises
and exact retry are exercised in the paid and refund journeys.

General before-departure coverage remains unfinished. Dedicated reserve
revisions, resource availability and evidence retention must be bound to
the live context. A coherent snapshot is not a promise that later
permitted disposal preserves a recovery route, nor an atomic transaction
across the service and payment children.
