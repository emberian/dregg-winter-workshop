# A community press that publishes its fifth issue without us

Design workshop, 16 December 2026. Ten proposals and six small experiments.
This is a candidate for the next private network exercise. No running node
policy changed.

A neighbourhood collects oral histories and publishes a weekly edition.
Interviewees can withdraw a cut. Members privately decide who keeps the
archive. Readers commission music for the issue. One school lends idle
machines and spends the proceeds on its next simulation. After issue four,
retire the editors, original operator and their machines. **Can a new editor
put out issue five using only what the participants agreed to leave behind?**

Two moments would convince me. A narrator opens a clean device and learns
exactly which cut the library can hear. A new volunteer writes an application
we didn't anticipate, installs it without patching a daemon and gets paid
by the existing cooperative. Neither should need the founding administrator.

## Where the designs disagree

**How much of the application should Dregg own?** The [live desk](live.md)
wants a persistent, editable computation. The [oral history editor](outsider.md)
wants one decision from inside an existing application. Build both against
a small interface for a decision, its evidence and its outstanding delivery.
Let the application define validity and the destination define completion.
If either needs a privileged write outside the interface, keep the failing
history before expanding it. Test migration with an unfinished handler.

**When do we give up the right to change our mind?** [Rehearsal](futures.md)
can fork public history freely. A live request can reveal a choice before
money moves. A [shared spare](fleet.md) can learn a private droplet before
its acknowledgement reaches the scheduler. Record exposure before dispatch.
After a timeout show that exposure as possible and payment as unresolved.
Decide which requests need an issuer to bind a choice before any reply.

**Can the cooperative afford its promises?** [Circulation](circulation.md)
predicts a purchase priced at eight can need sixteen available to tolerate
one interruption. [Private governance](collective.md) can need seven paid
slots to hide three rotation decisions over four issues from the invoices.
[Receipt renewal](memory.md) may let every member download the same patch.
Try combining these. A uniform download could remove a distinguishing
read, but the archive provider can still see who uploaded, when and how
much. Budget for contingency and disclosure before accepting votes.

## Try the experiments first

On persvati, with Cargo, Lean 4.37.0-rc2, Python 3.10+ and the workshop checkout, give the
[questions](predict.md) to participants separately before showing results.

```sh
swarm-build taskset -c 4,5 python3 -B docs/notes/node-design/predict.py
swarm-build taskset -c 4,5 docs/notes/node-design/check
```

All six ran on persvati with local fixtures. To run only the native
absence rehearsal use `docs/notes/node-design/check --absence`.

| Probe | What changed the answer |
| --- | --- |
| [Absence](../../../dreggference/crates/dreggference-lease/tests/absence.rs) | Rehearse the [native ETH functions](../../../dreggference/crates/dreggference-lease/src/program/generated.rs) offline. Before selection the worker needs a signer. After export the relay can follow an existing selection. Lose the independent hash and it stalls even with a receipt. An unanswered RPC never counts as an absent transaction. |
| [Decision](decision.py) | Race release, withdrawal and replacement, then east against west in the [publication store](../../../panzk/research/public_agent/publication.py). Eight serial schedules and two concurrent races produced one winner per scope. Repeat the draft bytes at a new revision. Old decisions fail and the original winner remains readable. Independent stores accepted both routes. |
| [Archive](memory.py) | A common 128-byte patch plus a 105-byte checkpoint renewed seven openings in either fill order. Omission and corruption produced the predicted reader failures. Earlier caching shifts 64 bytes off the return path. |
| [Invoices](collective.py) | Exhaustive two through six issue model. Labelling each real block defeats all invoice cover. |
| [Debugger](futures.py) | Two previews change success from half to certainty. Bind the first request at the issuer and lose its reply. Four histories recover the chosen answer and exclude its sibling. |
| [Prediction](predict.py) | One calendar clear makes both late retries conflict. The archive identifies the winner. Neither history determines the independent lease's spent ticks. |

Absence uses hand-labelled requirements and hypothetical replies for one
lease. It cannot inspect actual eligibility. Decision assumes prior approval,
a trusted writer and intact archive. It moves no water, keys or money.
The memory probe assumes valid answers and finality. The other models
establish properties of their specified observations. No live privacy or
distributed agreement follows.

## Parallel builds I would commission

| Independent teams | Deliverable and failure to force |
| --- | --- |
| Application author and runtime | A browser editor and an editable rule share the same offer. Revise audio back to identical bytes. Require new approvals. Keep every old receipt queryable by offer. |
| Personal node and debugger | [Rehearse my absence](steward.md) with no outgoing requests. Restore identical backups, revoke a grant on one live host, then require opposite execution decisions. |
| Ordering and worlds | Give [The Singing Delta](worlds.md) two conductors. Retire the winner before it replies. Reproduce one phrase, one payment and one downstream parcel from a fresh reader. Two unrelated reaches must both progress. |
| Market and capacity | Run the 15 versus 16 experiment on one private D12 ledger. Cut at projection 30. Separately race two requests for one standby and inspect every exposure after restart. |
| Coordination and archive | Give the two providers the combined transcript and ask what they can infer. Remove one archive and require offline readers to recover without identifying their positions. |
| Independent readers | Predict outcomes before each run. Remove one record at a time. A missing receipt should obscure its own answer without making the entire application unavailable. |

Keep separate accounting for publication, private delivery, spendable
settlement and remaining authority. Avoid one public identifier tying those
views together. The first joint rehearsal should use a single declared
ordering authority. Replacing it while old writers are still alive is a
separate release condition for any claim of independent succession.

Review follow-up. Compare constant and computed rules on a fresh quote of
16. A successful result at 15 cannot distinguish them. The [existing
experiment](../../../activities/res-bushel/README.md) refused the sibling form. Its authorized
30-unit action on the original incurred 90 debit. Show both amounts in the
approval interface and pin the pricing rule alongside the code.
