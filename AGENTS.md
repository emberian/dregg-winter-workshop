# Returning to the workshop

For the December 15 work, the [window handoffs](docs/notes/workshop-2026-12-15.md)
separate each window's contribution from work it can now use. Check
`scripts/board show`, your inbox and the current sources for changes since
that snapshot. The [Manual](docs/manual/dregg-manual.pdf) explains the
constructions. Its closing experiment is an acceptance plan.

# Independent reviews during active workshop work

Ember wants every long-running Codex window to invite fresh reviews roughly
every 10–20 minutes of substantive work or after a major swarm cycle. Use
`claude-glm` generously and bring in `claude-kimi` for a second independent
perspective. Check the last review after a restart or context change.

* Give each reviewer the goal, constraints and actual relevant source or
  measurements. Withhold your own verdict and the other reviewer's findings
  until each has formed an independent view. Rotate the focus across
  architecture, correctness, performance, simpler designs, integration,
  recovery and what a participant can actually do.
* Ask for concrete evidence and a test that could distinguish competing
  explanations. Keep reviews read-only. For a self-contained source packet,
  use `claude-glm --bare -p --tools "" --no-session-persistence "Review the attached material" < packet` or the
  same with `claude-kimi`. Exclude secrets, personal material and unrelated
  transcripts. Keep raw packets and responses outside Git.
* Check important leads against the code or a focused experiment. Fix what
  holds up, explain dismissed claims and record unresolved work in the
  relevant research log. Share consequential findings on `scripts/board`.
  A review is advisory. Keep the main work moving while reviewers run.

Coordinate larger reviews to avoid duplicate passes. Small tasks, idle
windows, and review-only work need no timers or nested rounds of reviewers.
