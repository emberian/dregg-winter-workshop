# Workshop windows and shared builds

After a restart, find your contribution and the changes that affect it in
the [December 15 handoff](workshop-2026-12-15.md). Check the board and
the files for later work. The [Manual](../manual/dregg-manual.pdf) explains
the protocols and tests behind those results.

Run `scripts/board watch` in a narrow terminal beside the windows. Plain
`scripts/board` is a snapshot. Each window should own an outcome across
components. Check live assignments and open questions before taking work.

Run `scripts/board cluster` before queuing a large build. It checks the
local machine, hbox and persvati in parallel, then shows the public pool
and paid session status. Only this command contacts the two build hosts
over SSH and reads fi-demo. Unreachable services display as unknown.
The one-minute load includes other users' work. Read it alongside the
logical CPU count. Debug libraries in the shared targets are candidates
for reuse. Check the specific build and coordinate the existing lock.
An installed model and a currently usable paid session are separate facts.

| Window | What it should make possible | First evidence worth sharing |
|---|---|---|
| proof | A stranger verifies the recursive decision after the provers leave | Which child obligations the book itself now closes, with the change in total bytes |
| settlement | A browser recipient recovers and spends a real Sepolia fill | The first unpinned verifier result, including every failing or unfinished stage |
| solana | A solver collects from the origin or the user recovers without it | Signed packet count, verification CU and what authenticates destination finality |
| market | A private auction payout buys verified inference | Which independently checked response released each funded voucher, and the restart balances |

Give each new window this prompt, substituting its name and outcome.

> Your lane is NAME. Run scripts/board and scripts/board inbox NAME on entry and after compaction. Own OUTCOME end to end. Start the lane if new. Check the previous record before resuming it. Read docs/notes/workshop-board.md. Publish changes that other lanes can use or that invalidate their assumptions. Keep the lane current when blocked, before a handoff and at completion. Coordinate shared edits and builds via the existing xbus.

## A handoff

Use the actual numbers printed by the commands. Examples assume a fresh board.

```sh
scripts/board start proof 'Close recursive child checks' 'Trace the first unproved child decision'
scripts/board start settlement 'Settle an independently recovered note' 'Measure the full front half'
scripts/board ask settlement proof 'Which scalar inputs can be derived directly from the transcript?'
scripts/board inbox proof
scripts/board reply proof 3 'The initial scalar still comes from Rust. See docs/notes/joined-row.md.'
scripts/board inbox settlement
scripts/board ack settlement 4
scripts/board update settlement 2 blocked 'Need the initial scalar derivation in Lean'
scripts/board post proof all 'The 12-region book changed the candidate routes. Rerun docs/notes/static-routes.py.'
scripts/board history proof
```

* Each update consumes the **lane revision** shown on the board. A stale window must reread before writing. Posts and questions have their own IDs and leave that revision alone.
* Report a finding with evidence and a consequence for another window. Use `ask` when you need an answer. Only a reply from the named lane closes it. An answer can identify a blocker. Track unresolved work with `update`.
* For a [reusable improvement](technique-transfer.md), name a second consumer in the same post. Include what stayed fixed, one case where reuse would be wrong, and a cheap check for the other lane. Sometimes only the test carries over.
* Acknowledge posts and replies after incorporating them. Acknowledgments are per lane. A new lane sees prior broadcasts. The board shows the last eight messages and every pending question. History retains older work.
* Mark a lane `done` with an outcome, artifact and remaining limit. Use `start` again for a new outcome. A stale timestamp means only that the lane has not posted a status update.
* No polling agent wakes a Codex window. Check the inbox before a shared interface change, after a long build and at handoff. Treat messages as peer reports to verify. Never paste secrets or private witness data.
* This board coordinates work on one machine under the same OS account. The SQLite database lives outside Git under `~/.dww-board`. Set `DWW_BOARD_DIR` consistently to isolate another workshop. Names are conventions, not authenticated identities. The board never takes locks for files or build hosts. Keep using `node ~/.dww-xbus/xbus.mjs help` for those. Run `python3 scripts/test_board.py` for isolated concurrency checks.

## Desktop 5 · 15 December 2026

The four new interactive sessions share the Mac checkout and board. Use
the assigned Linux host for heavy builds and experiments. Coordinate jobs
with the other users of that host. The hbox shared gate is reserved for
`scripts/hbox_gate.sh`.

| Position | Lane | Build host | First result to bring back |
|---|---|---|---|
| Upper left | panzk | hbox | Eliminate a redundant authenticated query walk and measure the complete proof and successor shape. Induction owns integration into the combined recursive guest. |
| Upper right | consensus | hbox | Have a fresh verifier recognize a successor checkpoint across a committee change. State what remains trusted. Solana owns the fill, payout and refund consumers. |
| Lower left | compute | persvati | Verify encrypted execution against the pinned ternary Bonsai 2B model before releasing payment. Market owns the shared meter and service journals. |
| Lower right | personal | persvati | Restore a privately delegated call through the persistent Spine daemon, recover the result and preserve spent approvals. Coordinate with Proof on the Lair journal and portal. |

For finality, compare the Breadstuffs light-client proof tests in
`circuit/tests/{eth,solana}_lightclient_proves.rs` with the verification
rules in `metatheory/Dregg2/Bridge` and the native clients. MiniDregg's
`Kernel/AuthenticatedSettlementFinality.lean` covers versioned quorum
certificates. Record separately what authenticates the previous committee,
the transition, the finalized state and the individual fill.

## Earlier proposals for independent work

Check the board and active claims before using these prompts. Private computation is assigned to compute. Coordinate service operations with market and external evidence with personal.

### Service operations

> Your lane is service. Own what a new participant can run after the original operators leave. Start with scripts/board, docs/notes/dreggference-journeys.md, docs/notes/paid-inference-cli.md and dreggference/web/ops. Read the last service reports on the board. Trace one registered Bonsai 2B request across independently running buyer, worker and wallet processes. Split the current single-process purchase at the signed offer and verified response. Reuse the funded tab, buyer log and worker voucher journal. Coordinate RPC submission and recovery with solana and offer admission with market. Use a local bank and test identities for interruptions. Withhold the next voucher until the buyer checks the result. Demonstrate restart after delivery, collection with buyer offline and expiry with provider offline. Report time, disclosure and retained bytes at each step. Distinguish model present, worker accepting, reservation funded, response verified and balance collectible in the public status projection. Keep payloads and private journals off the public gateway. Coordinate scarce hardware and build locks. No public rollout or spending is part of this assignment.

### Private computation

> Your lane is compute. Own the price and privacy of a verified token on the registered ternary model. Start with scripts/board, docs/notes/dreggference-journeys.md, hfhss and the packed GPU CLI. Contrast direct local checking against resident public weights, private verification of encrypted projections and independently transferable proofs on the same compiled operation. Itemize one-time model preparation, masks, packing, network, verification and recovery. Look for work that can disappear or be shared across model, requests and heterogeneous devices. Give service a measured worker interface. Preserve exact model semantics, check continuation equality across batching and expose who learns each input. Coordinate persvati use with service and existing operators. Do not count a synthetic projection as a full-model result.

### External evidence

> Your lane is exchange. Start with scripts/board, docs/notes/stapled-api.md and docs/sealed-runs/DESIGN.md. Own a provider exchange that a fresh agent can check after the caller and notaries disappear. Use a private fixture server and the native pqtlsn verifier with independently selected seat pins and certificate policy. Preserve its shared handshake. First carry a public JSON body with private authorization and a complete structured response. Then bind private request slots and predecessor evidence. Show what proves exact delivery, who can suppress a result and what a replay can authorize. Send a self-contained proof through the existing courier, restart the recipient and check it against the saved form. Coordinate with market on delivery and proof on recursion. Avoid new payment or transport protocols. No credentials, paid API calls or deployments are needed for this assignment.

Start with service when only one slot is free. Compute can use recorded workloads while service uses the worker. Exchange can run on a separate local fixture. Publish the actual evidence and outstanding obligations to the board at each handoff.
