# Can I leave my application unfinished and go to bed?

A print cooperative wants two copies. Its agent can collect quotes overnight. The desk author wants to fix the user interface while replies arrive. Can the cooperative authorize a purchase before the author has written the final handler?

## Let the programmer leave the explanation blank

Proposed syntax for a Live Image ML application, with the second declaration reviewed separately by the owner.

```sml
on print job =
  let q = await paper from printer.quote(job.stock)
  in show (job, q, (?explanation : Text))

permit paper once for job on QuoteV1 n =
  propose job.printer (checked_mul job.copies n)
  when debit <= job.remaining
```

A request produces one payable wait plus an immutable local copy of the checked reply for the desk. The editable desk can display it, annotate it, ask for a different quote or stay broken. A small total evaluator can complete the already approved order even if nobody fixes the desk. Editing the rule affects future requests. Changing a live mandate requires fresh authority and retirement of the previous one at the consuming host.

The workshop Res experiment (see also [forking a parked counter](../live-image-cut.md)) revealed a trap. Inserting an earlier `ask` redirected a suspended frame to a sibling form with the same result type and **the same price**. The Rust fixture refused the sibling because the original approval covered one exact resume. Its 30-unit proposal debited 90. Show both amounts. A named source site helps people migrate an edit. Each outstanding invocation still needs its own authenticated [pending form](../../../panzk/crates/panzk-zkvm/src/agent_continuation.rs#L892).

## Smallest experiment

Add a trusted signing adapter for one fixed rule. Before dispatch, bind the owner's mandate to the form digest, decoder, captured quantity, payee, grant and deadline. On verified evidence, independently derive the exact action, including its debit, forbid delegation, durably reserve one decision per form before signing, and sign the ordinary [resume message](../../../panzk/crates/panzk-zkvm/src/agent_continuation.rs#L986). Retries must reproduce the same decision. Keep [native delivery checks](../../../panzk/crates/panzk-zkvm/src/bushel_host/agent/live.rs#L172). This adds trust in the adapter. Today's fixture preapproves one known output. Its kernel words have no intrinsic price semantics.

The alternative is compiling the whole edited handler into a verified transition. Prefer that when counterparties rely on the handler's computation. A separate rule keeps desk edits cheap and leaves fewer captured values to migrate.

## Try to separate the designs

At 15, a constant 30 and twice the quote agree. In a fresh order at 16, require 32 even with the desk asleep. Restore the [host checkpoint](../live-agent-upgrade.md) at a replacement, keep the old host alive and race both deliveries. Require one accepted publication and one debit across hosts, with the sibling still parked. This needs an independent ordering decision and a recoverable mandate. Two locally successful restores cannot establish it. Repeat with a revoked grant and require zero debits.
