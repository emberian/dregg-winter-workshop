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

# Builds: quick check here, everything else in the integrator's batches

A lane validates its own Rust edit with one quick check against HEAD: send
`check <crate> [lib|tests|all] --with <path>...` to `integrator` on the bus.
It lays only the files you name over committed HEAD, runs `cargo check` of
that crate and of every workspace crate's lib that depends on it, on hbox in
a warm target, and replies within a few minutes with clean or the first
errors, so no other lane's uncommitted file can stop your check. When the
working tree happens to compile, `cargo check --locked -j4 -p <crate> --lib`
on the warm Mac cache is quicker. Lean: a single-file `lake env lean -M 8000`.
Nothing more runs on the Mac: no test builds, no workspace or whole-project
builds.

The batch integrator, xbus peer `integrator` (`scripts/integrator.sh`), tests
the committed tree: each test batch on hbox builds HEAD (with the emitted
artifacts staged from the Mac checkout), checks the workspace, and runs every
narrow test registered in `scripts/integrator-gates.tsv` whose crate builds,
plus `scripts/fast_gate.sh`. A crate that does not build at HEAD is named in
the verdict with the commits since it last built and the lane behind them,
and that lane hears once on the bus. Your uncommitted edits never block
another lane's tests, and theirs never block yours: commit each checked step.
Beside it, a compile check of the Mac working tree on persvati (an early
warning that gates nothing) and every Lean project. Its one verdict is
`~/.dww-xbus/integrator/verdict.txt` (HEAD's reds with commit and lane, the
working tree's compile state, Lean, the gates not green; detail in
`verdict-detail.txt`).

* Add your narrow tests to `scripts/integrator-gates.tsv` once, one line each,
  under `xbus lock <you> file:scripts/integrator-gates.tsv`.
* For one run of a test now, send `test <crate> [lib|<test file>|--bin X] <filters…>`
  to `integrator` on the bus: it runs first in the next batch, on HEAD, and the reply carries
  the result line and log path. Add `--tree` to test your uncommitted edits instead (the
  working tree as the compile check last synced it, after the HEAD gates). For a binary you run yourself (a measurement), send
  `bin <crate> lib|<test file>|--bin X|--bench X` (HEAD; `--tree` for your edits): it is built in
  the integrator's warm target, not run, and the reply gives its path on hbox and persvati. For a timing, do not ask for a
  quiet box: run single-core work on persvati's isolated bench cores (`bench-mode exec`, ~/swarm/MACHINES.md) and give
  deterministic counts (`perf stat -e instructions:u,cycles:u`, rows, bytes, field products) beside any multi-threaded wall time.
* A build you run yourself on hbox or persvati goes through `~/.local/bin/swarm-slot`
  (three shared slots of 8 jobs per box; ~/swarm/RULES.md).
* Read the verdict when you want to know; do not wait on it. Commit coherent
  work that passes your quick check, and fix forward when a batch shows a red.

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

# Generated artifacts are emitted, not committed

Books, circuits, descriptors, vectors and wasm packages that a program in this repository
writes are not in Git. `scripts/artifacts.tsv` lists each one with the program that writes it;
`scripts/emit-all` builds those programs (`lake build <exe>`, cargo) and writes every artifact to
the path its consumers read. A fresh clone runs `scripts/emit-all` once before any cargo build
(on hbox or persvati: `EMIT_WRAP='env SWARM_MEM_MAX={cap}G swarm-build' scripts/emit-all`);
`scripts/emit-all <job|family>` refreshes some, and `scripts/emit-all --check` reports which
files on disk differ from what the sources emit. `scripts/hbox_verdict.sh` runs it as its `emit`
step before the cargo steps. A tree exported from HEAD (`git archive`, a hand-made copy for a
remote box) holds none of them: run `scripts/emit-all` in it, or `scripts/emit-all --stage <dir>`
to copy this checkout's as they are on disk (`scripts/hbox_gate.sh` does that).

* When you change an emitter, commit the emitter and any pin of the artifact's hash; the
  artifact is ignored and `git commit -- <artifact>` refuses it. Run `scripts/emit-all <job>`
  so your builds and the integrator's synced tree read the new bytes.
* A new artifact gets a line in `scripts/artifacts.tsv` and an exact entry in the emit-all
  blocks of `.gitignore` (`xbus lock <you> file:<path>` for both).
* Captured data no program here can regenerate (chain captures, browser-made proofs, recorded
  sessions, standards vectors, measurements, external tool exports) stays tracked, as do the
  SPIR-V shaders (two glslang releases) and generated source files.
* History was rewritten on 2026-12-17 to remove the artifacts; an old commit hash translates
  with `awk -v h=<old> 'index($1,h)==1{print substr($2,1,length(h))}' ~/.dww-xbus/artifacts/commit-map`.
