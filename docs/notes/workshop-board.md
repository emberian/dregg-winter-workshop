# Four windows, one workshop

Run `scripts/board watch` in a narrow terminal beside the windows. Plain
`scripts/board` is a snapshot. Each window should own an outcome across
components. The names below are suggested starting points, not assignments.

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
* Acknowledge posts and replies after incorporating them. Acknowledgments are per lane. A new lane sees prior broadcasts. The board shows the last eight messages and every pending question. History retains older work.
* Mark a lane `done` with an outcome, artifact and remaining limit. Use `start` again for a new outcome. A stale timestamp means only that the lane has not posted a status update.
* No polling agent wakes a Codex window. Check the inbox before a shared interface change, after a long build and at handoff. Treat messages as peer reports to verify. Never paste secrets or private witness data.
* This board coordinates work on one machine under the same OS account. The SQLite database lives outside Git under `~/.dww-board`. Set `DWW_BOARD_DIR` consistently to isolate another workshop. Names are conventions, not authenticated identities. The board never takes locks for files or build hosts. Keep using `node ~/.dww-xbus/xbus.mjs help` for those. Run `python3 scripts/test_board.py` for isolated concurrency checks.
