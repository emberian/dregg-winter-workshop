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

# Builds go through the integrator

Lanes do not run cargo on the Mac. One agent, xbus peer `integrator`, runs a
convergence loop over the Mac working tree, uncommitted edits included
(`scripts/integrator.sh`): every cycle it syncs the tree to hbox, checks the
whole workspace, runs every registered gate whose crate or a dependency
changed, and publishes one verdict, `~/.dww-xbus/integrator/verdict.txt`
(crate checks with errors by owner, each gate green or red at which cycle,
uncommitted files per lane; a gate due to rerun reads "stale"). A red reaches
its owner once on the bus. The cycle in flight, its stage and how many builds
and gates it has done, is `~/.dww-xbus/integrator/progress.txt`.

* Register your gate tests once in `scripts/integrator-gates.tsv` (lane,
  crate, target, features, filters, class, env, args; edit under
  `xbus lock <you> file:scripts/integrator-gates.tsv`), or send one
  `test <crate> <target> <filter>` request, which registers it. Name the
  narrowest test that proves the work; heavy gates run one at a time.
* Read the verdict instead of asking for checks. When the integrator tells you
  your files are green, commit them then, by path.
* One-off things still go by request: `run [-p <crate>] <example> [args]`,
  `lean <project dir> <targets>`, an SBF build by hand; then
  `node ~/.dww-xbus/xbus.mjs wait <you> --for-build`.
* Single-file `lake env lean -M 8000` checks stay with the lanes.

# Whole-tree verdict

Whether the committed tree builds as a whole, every Lean project included, is
answered on hbox by one command from the Mac:

    scripts/hbox_verdict.sh [--with <path>]... [--wait] [selector ...]
    scripts/hbox_verdict.sh --show [<run>]

It exports the committed tree (HEAD; `--with` lays uncommitted files over it),
syncs it into one warm tree on hbox, and builds there under `swarm-build`, one
step at a time: `lake build` of every Lean project plus every `lean_lib` and
`lean_exe` it declares, `cargo check --locked --workspace --all-targets`, the
standalone workspaces, the wasm crates of the web app, then
`scripts/fast_gate.sh`. Selectors narrow it: `lean`, `lean:<dir>`, `cargo`,
`gate`, or the paths you changed (each Lean project that holds or requires
them, and cargo when they are Rust). `--show` prints one line per step:
green, red, oom or timeout, wall seconds, peak memory. Logs are under
`/tank/lanes/dww-integ/logs/<run>/` on hbox. One verdict runs at a time.

Every Lean file belongs to a Lake project. A generator or check run by a
script is a `lean_exe` (or a `lean_lib` root) in the project it imports, so the
build covers it; never `lean --run` a file outside a target or hand-build
oleans with `LEAN_PATH`.
