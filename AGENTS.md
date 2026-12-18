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

The batch integrator (xbus peer `integrator`, `scripts/integrator.sh`) tests the Mac working tree,
uncommitted edits included: where a crate does not compile, it takes the files the errors name (then
the crate's directory) from HEAD or from the last tree in which that crate built, says so in the
verdict and tells the lane, and runs every gate whose crate then builds. Nobody waits on anyone's
broken file, and you need not commit to be tested (commit and push each checked step anyway).

* Requests on the bus to `integrator`, each answered with the result and log path:
  `test <crate> [lib|<test file>|--bin X|--bench X] <filters…>` (in the request lane, beside the batch;
  a registered gate's line too), `bin <crate> <target>` (built, not run: the binary's path on hbox and
  persvati, for measurements), `check <crate> [lib|tests|all]` (cargo check of it and its dependents'
  libs, in minutes). Each runs on the Mac working tree as it is when the request starts, never on an
  older one, and the reply names that tree's time. `--head` uses HEAD of then instead; `--with
  <path>...` lays exactly those files of yours over HEAD, or over the working tree with the last
  batch's substitutions for crates that did not compile (so another lane's broken file does not stop you).
* Your quick check is that `check` request; `cargo check --locked -j4 -p <crate> --lib` on the
  Mac works when the tree happens to compile. Lean: a single-file `lake env lean -M 8000`. Nothing
  more runs on the Mac.
* Register your narrow tests in `scripts/integrator-gates.tsv`, one line each, under
  `xbus lock <you> file:scripts/integrator-gates.tsv`.
* The verdict, `~/.dww-xbus/integrator/verdict.txt`: the substitutions, the working tree's compile
  state, Lean, the gates not green (every gate in `verdict-detail.txt`). Read it; do not wait on it.
* A timing comes from a `measure`-profile binary (`bin` requests and timing gates are built with it);
  a `cargo test` binary's time includes debug assertions.
* Timings: single-core work on persvati's isolated bench cores (`bench-mode exec`,
  ~/swarm/MACHINES.md), with deterministic counts (`perf stat -e instructions:u,cycles:u`, rows,
  bytes, field products) beside any multi-threaded wall time. A build you run yourself on hbox or
  persvati goes through `~/.local/bin/swarm-slot` (~/swarm/RULES.md).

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
