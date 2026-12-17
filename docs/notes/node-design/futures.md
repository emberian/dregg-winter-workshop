# Step until someone learns something

Give the debugger a button called **Show me where these futures part**.
A scholarship committee can nominate one pair of finalists for a fair
draw. It wants either A or D. Pause before nomination, fork two copies
of the selection program, and change the pair in one. Each copy may
inspect the same public rules and run every hypothetical draw offline.
The debugger aligns outcomes by the same hidden coin in both branches.

| Nomination | World 1 | World 2 |
| --- | --- | --- |
| AB | A | B |
| BC | C | B |
| CD | C | D |

Select the objective and ask for the smallest witness. For any single
finalist, previewing everything gives the same best odds as choosing
first. For A or D, inspecting AB and CD raises success from half to
certainty. One bit from AB suffices. If A loses, select CD. Even a
perfectly enforced single payout leaves this advantage intact.
[Branch rights](../branch-rights.md) establishes the general distinction.

## Where to stop

Offer three controls. **Rehearse** substitutes public possible answers
and labels every dependent value hypothetical. **Choose** binds one
request at the issuer before releasing a live observation. **Recover**
asks for the bound request's answer after a timeout. Discarding a
branch never restores its choice. Keep the choice visible across undo.

I would put the breakpoint *before dispatch*. The
[Bushel host](../../../panzk/crates/panzk-zkvm/src/bushel_host/agent/live.rs)
already separates inspection, parking verified evidence and authorized
delivery. By parking time, the recipient may already have learned the
answer, even from a low-entropy output digest. Distinct pending forms
can coexist. The issuer must recognize one shared entitlement across
all those forms and devices. Bind its identity to the authenticated
holder, round and menu, then record the selected request and stable
answer atomically. The [payment mandate](../conditional-projection.md)
offers a precedent for a pre-dispatch decision with separate recovery.

For a simpler first release, allow only replay of observations already
released to this principal, and stop at every new remote call. That
works even when no public model of possible answers exists. Including
fresh observations requires explicit issuer support.

## Separating test

Run `python3 -B docs/notes/node-design/futures.py`. The [small model](futures.py)
finds the witness, drops the first reply after commit, reopens SQLite
from a sibling branch, then retries the original choice in both worlds
and both orders. Predict the same sibling refusal in every case. This
models a trusted issuer holding one ticket. Authentication, independent
rollback protection, timing leakage and real host integration remain open.
