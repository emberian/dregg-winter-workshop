# Recover the response, preserve the decision

The recovery compiler now drives a concrete missing-resource repair:
obtain the holder response for an already prepared payment latch, then
submit it to the original finish gate. It grants no new authority and
does not choose another payment.

## Executable path

Run `scripts/check-live-coverage` on a private hbox tree with the
[personal continuation prerequisites](personal-departure.md).
The native Lean executable is required by that script. The underlying
Rust fixture can also run without Lean for existing callers.

1. `personal::coverage::Pending::read` checks the original funding,
   approval, draft, finish grant and service observation against receiver
   supplied heads. Its constructor is private.
2. `Finish.evaluate` receives request, draft, premise digest and challenge.
   It proposes obtaining the exact response when the checked challenge is
   available but the response is missing.
3. The fixture starts a separate holder process, discards its response,
   and starts another. Grant root, protected authority head and selected
   draft remain identical across that loss.
4. `personal::repair::Prepared` rechecks the selected latch, original
   funding and owner-authorized challenge. It verifies the actual
   ML-DSA-44 response. Lean proposes finishing only on the corresponding
   observation.
5. `Prepared::finish` checks captured premises and calls `FinishGate`.
   The gate reads current authority under its shared directory lease,
   checks owner mandate and holder signature again, and invokes the
   original immutable publication path.

The native gate remains authoritative even if the planner is bypassed or
given dishonest flags. The fixture's planner inputs are checked host
observations, not a proof that the Lean binary authenticates them.

## Evidence, 2026-12-16

Private tree `hbox:/home/hbox/lanes/dww-recovery.xNiaud`, two CPU
threads, 10 GiB build limit, warm artifacts. `repair.log` records the
full `cold_continuation` paid and strict-refund run passing in 3.26 s.
`repair-run` records its private fixture directory. This uses the
existing signed local fixtures and installed local SBF/EVM artifacts;
it is not a mainnet finality or public deployment result.

Both terminal paths recovered the lost holder response. Controls rejected
changed request/draft/premise/challenge, changed service controller,
impostor response, same-holder signature on a different challenge,
expired authority, corrupted owner mandate and revoked grant head.
Repeated calls returned the same terminal ID. This establishes the
existing exact-retry behavior in this fixture, not general exactly-once
execution across arbitrary remote stores or crashes.

The Lean audit checks exact proposal conditions and exact response
acquisition conditions using only propext, Classical.choice and
Quot.sound. The executable checks cover all 16 flag combinations,
eight current/response binding substitutions and malformed CLI inputs.

## Review and remaining boundary

Independent GLM and Kimi reviews identified the stale-snapshot and
caller-supplied-reader boundaries. `complete_exact` is a conditional
snapshot theorem, not liveness. Callers must rebuild observations after
response acquisition; the live gate independently prevents publication
under revoked authority. The service-head read is advisory and is not
locked through payment publication. No atomic multi-child transaction
is implemented.

The premise digest includes service heads, grant era and pool slot;
these are not omitted merely because the Lean binding uses one digest.
String equality relies on that native derivation. The owner mandate
binds the holder public key, so substituting a key does not preserve the
checked challenge. The native gate additionally checks the enrolled
authenticator.

A reviewer correctly caught an imprecise test message saying the gate
was reached once: retries invoke it again. The corrected message says
the retries returned the same terminal. Signature loss now explicitly
checks unchanged grant and draft state.

Availability remains external: the holder can decline or disappear.
A readable snapshot can also cease to support a future repair if
another permitted operation discards its only evidence. PanZK's receipt
renewal demonstrates this with a retained 32-byte sibling. The next
shared obligation is to preserve enough authenticated recovery material
across permitted disposal, then have its actual consumer validate the
reassembled opening. This repair provides no such retention guarantee.
