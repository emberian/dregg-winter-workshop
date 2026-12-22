# Returning to the workshop

For the December 15 work, the [window handoffs](docs/notes/workshop-2026-12-15.md)
separate each window's contribution from work it can now use. Check
`scripts/board show`, your inbox and the current sources for changes since
that snapshot. The [Manual](docs/manual/dregg-manual.pdf) explains the
constructions. Its closing experiment is an acceptance plan.

# What is in this tree: look before you build

This repository holds about 1.7 million lines of Lean in twenty Lake projects and 112 Rust crates, and
its relatives hold more (`~/dev/obend` 0.65M lines, `~/dev/minidregg` 0.73M, `~/dev/trjitt` 0.2M,
`~/dev/breadstuffs`). Several times a lane, and once the coordinating session, rebuilt something that
was already here because nobody had listed the tree. Before you design or build, run
`scripts/lean_tree_map.sh [DIR]` (one line per Lean file: size, path, the first line of its header),
read the lines of every directory near your subject, then open the files. A header is its author's
description, written by many different models; some overstate. What a theorem says is in its statement.

The table is a map by directory, from those headers. It is not a status report.

| Where | What is there |
|---|---|
| `panzk/lean/PanZk/Zkvm` (199 files) | The semantic VM: region compiler (`SemVmRegionsEmit`), typed DSL with a VC generator (`SemDsl`), what a compiled region means (`SemVmRefine`), a whole-book relational verification engine (`SemBookWP`), links and calls as lookups, state books; the recursion (`Cycle*`, `KeyWeight*`); the child verifier as a VM program (forty `Transparent*` modules); RV64IM with guarded page tables on the VM, with a static lifter (`Rv64ImGptMmap`, `Rv64ImGptSpec`); an e-graph certificate checker as a book (`EqSatAndCfgBooks`); the Pancake to VM weld (`PancakeSemVmWeld`); `ProgramBundle`, `Events`, `DagPcdAndMegacircuit`, `GigacircuitSparseRam`, `StraightlineIvcReduction`, `VoleQs`, `WordCompile`, `Word256*` |
| `panzk/lean/PanZk/ZkLean` (46) | Lean 4's kernel as declarative judgments `HasType` / `DefEq`, checked from certificates without search (`ConvCert`); inductive blocks; a VM book whose regions refine those judgments; a proof compiler that shrinks kernel proofs; reflective-tactic regions (LRAT, Farkas, PAC, congruence closure); `LeanExport` (a theorem from a real `Environment`, private constants kept inside the proof term); `UpgradeFloor` (an upgrade admitted by a proof that new code refines a public floor and stays live) |
| `panzk/lean/PanZk/HolMeta`, `OpenTheory`, `ZkHol` | HOL's logic, models and soundness in Lean; an OpenTheory article checker; linking of articles as theories (`Link`, `SemLink`); the Lean Pancake semantics tied to the HOL4 article; a HOL proof-DAG checker as a VM book; HOL embedded in the Lean calculus (`HolToLeanBridge`) |
| `panzk/lean/PanZk/Pancake`, `Compile` | panLang and crepLang in Lean with the upstream compile proof ported; the verified compiler to regions and descriptors (`ProcToRegion`, `ToRegion`, `Subword`, `TwistRam`, `CallInline`, `AngelicCert`, `FoldKnown`) |
| `panzk/lean/PanZk/Bushel` (66) | Classes of durable objects with conservation ports (`Spec`, `Meta`), a verified compiler from `BushelProg` to panLang and word circuits, the ideal distributed-actor semantics and its refinement contract (`IdealVatWorld`, `RefinementContract`), `UmemPcm`, `Footprint`, `Modality`, cells and classes of the recursive cycle, capabilities (`Cap*`, `Authmesh`), upgrades (`LiveUpgrade`, `TabFloorInstance`, `CompiledFloor`), export of laws to OpenTheory (`HolExport`, `HolDerivExport`) |
| `panzk/lean/PanZk/{WitnessedCall,ToolCall,ZkTls,Passkey,Pool,Layerless,Authmesh,Keccak}` | Witnessed API calls and sealed runs; tool-call records; ChaCha20-Poly1305 and TLS pieces; WebAuthn; the shielded pool's circuits; the useful-work chain and the conservation kernel |
| `panzk/lean/{PanZk/Solana,Solana}` | Solana's bank hash, lattice hash, BLAKE3 trees, proof of history, the bank fold, Alpenglow certificates, the slot receipt and the chain of slots |
| `dsig-v2/lean/Dsig/{Spine,Piop}` | The opening as an oracle protocol with round-by-round soundness, extraction and Fiat-Shamir (`Opening*`, `FiatShamir*`, `BinPcsVerify*`), the claim batch and linear batch, the multiplier (`IntMulSound/*`), the PIOP verifiers and their soundness (`PiopSound*`, `PiopZkSoundMain`, `SlabExtractorBridge`), Twist (about thirty modules, one-bit and one-hot digits, ports), the read/write table (`MemCheck`, `MemBatch`, `MemRuns`, `MemSpan`, `SpanWindow`), pointer links |
| `dsig-v2/lean/Dsig/Compiler` | The slab circuit form and its passes (`SlabCircuit`, `SlabLinElim`, `SlabRun`, `SlabMask`, `SlabMerge`, `SlabKey`, `SlabPlan`, `SlabBlock`, ARX programs); and an older structured stack that no lifter uses yet: `WRegion`, `Rvsdg`, `LcnfToRvsdg`, `SlottedEgraph`, `FutamuraWordMembrane`, `FutamuraSlabEmit`, `CatenaLower`, `PanCatenaWeld`, `ZeroCopyParser`, `Coeffects` |
| `dsig-v2/lean/Dsig/{Verifier,Sheetpan,Sidecar,Curves,Bls12381,BinField,Cost,ConcreteSecurity}` | The verifier as compiled Lean (`*C` modules and their specs); recursion keys; the native-field prover's circuits and links; curve arithmetic; fields; the cost model and the security accounting |
| `dsig-v2/lean/Dsig/Horn`, `Datalog`, `Automata`, `Kripke`, `Logic`, `Policy`, `Certs` | Logics compiled to Datalog and one descriptor (context-free membership, e-graph congruence, CTL, greatest fixpoints, parity games, heap programs as linear Horn clauses); stratified Datalog; regular, visibly pushdown, tree, Büchi and register automata; modal mu-calculus with epistemic modalities; well-founded reasons; agent policies |
| `dsig-v2/lean/Dsig/{Rewrite,Coalgebra,Category,Hypergraph,Ir,Prelude}` | Interaction nets and double-pushout rules; bisimulation up to, and a symbolic bisimulation upgrade gate as a circuit; open PIOPs and blinded ports; the open-hypergraph IR with optics and e-graph extraction; canonical descriptors; a finite probabilistic relational Hoare logic and counting games |
| `dsig-v2/lean/Dsig/{Crypto,Emit,Infer,DarkCoord,CallTree}` | Proof-system and lattice constructions (BaseFold in hiding form, ring switching, Phi71, VOLE, RMFE, SmallWood, ZODA); emitted descriptors with their soundness; inference as integer programs; the dark auction; call trees |
| `dsig-v2/lean-proximity`, `lean-real` | Proximity and query-phase soundness over Mathlib; curve group laws tied to Mathlib; `Secp256k1Recover` |
| `dreggference/lean/Dreggference/Evm` (350) | The EVM lifter (`Sym*`, `Seg*`, `SegCost`, `LowerExpr`, `CompileSound*`), block and trie state, transactions, verifiers written in the EVM DSL |
| `dreggference/lean/Dreggference` (rest) | Ethereum light-client finality, the row service, courts and disputes, vault and interchain conservation, naming |
| `solana-lift/lean`, `rvlift/lean`, `rvlift/sail-bridge` | The sBPF lifter and its refinement to `Svm`; the RISC-V lifter, plans and the Sail bridge |
| `qsag/lean/Qsag/Machine` (51 files) | Real hardware as Lean: decoded x86-64 and AArch64 semantics with leakage traces (`IsaCt`, `X86Step`, `Arm64Step`), constant-time verifiers, ELF and `.rlib` parsers, compiled machine-code bytes proved equivalent to specs (`ElfFunctionalEquiv/*`: Keccak, GFNI, carry-less multiply), cut-point translation validation (`SydTv`), binary SPIR-V compute semantics with data-race freedom and the shipped GPU kernels proved against field specs (`SpirvSimt`, `SpirvPoseidon2FullEquiv`, `SpirvNttFixture`) |
| `qsag/lean` (rest; 390 files, 0.48M lines in all), `qsag/aeneas` | Custody: WHIR schedules and multi-round Fiat-Shamir in the QROM, hash-signature and threshold protocols, a UC execution engine, coding theory, ideal functionalities and end-to-end compositions; `Tactic/CathedralKit` (GPaco, polynomial (co)algebra proof repair, `#assert_no_scar`); Rust extracted by Aeneas with proofs |
| `hfhss/lean` (237) | Homomorphic secret sharing and threshold computation: soundness, erasure, concrete security |
| `consensus`, `activities`, `aikwua/lean`, `dragons-breath/lean`, `veil`, `docs/Coordination` | Recovery and dispatch compilers; finite activities; telemetry attestation; coded inference; the operatorless agent model (`CommonsMind`); coordination and clearing |
| `docs/foundations/survey` | A survey (2026-12-10/11) of obend, breadstuffs, minidregg and this tree against one frame: `FRAME.md`, `SYNTHESIS.md` and a report per repository |

Relatives worth knowing before designing here: obend's `Judge` and `Format` (a registered certificate
checker with its meaning, refuting clauses, a planted refusal and a trust base), `Slot` and `Intention`
(a cached choice usable while its supports hold), `Category/Refines` and `Projection` (graded
simulation with both compositions; when a change of representation preserves every observation),
`Logic/Rewrite` (rewrite certificates sound at an observer level), `Judge/Genealogy` (a checker
replacing itself with labelled trust), `Lower/*` (a Lean kernel as a pure function; inductives and LCNF lowered to a core calculus with soundness and a converse on the typed fragment; a narrow fragment on to RTL);
trjitt's `Lcnf/ReflectDef` (a Lean definition reflected with a kernel-checked equation) and its
verified compilers to sBPF and x86-64. Read before designing an IR, a lowering, a rewrite pass, a
backend choice or a proof gate: minidregg's `ATLAS.md` (what breadstuffs taught; seventeen design laws),
`docs/KERNEL-NECESSITY.md`, `Theory/Signature.lean` (one term language, every reading a fold, agreement by
`fold_unique`), `Effects/EffectSpec.lean`, `Compiler/DistributiveLaw.lean`, `PROOF-ENG-DESIGN.md`
(`StepCases`); breadstuffs' `metatheory/CONSTRUCTIVE-KNOWLEDGE.md`, `Dregg2/Circuit/Argus/`,
`Dregg2/Metatheory/CertifiedPresentationChange.lean` and its neighbours (representations as objects,
certified changes with costs, certified search), `Dregg2/Circuit/GateExpr.lean`, `Dregg2/Verify/`.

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
  Mac works when the tree happens to compile. Lean: a single-file `lake env lean -M 4096`, one at a
  time (a module that needs more goes to hbox or persvati under `swarm-build`). Nothing more runs on
  the Mac.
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
standalone workspaces, the wasm crates of the web app, each crate that has a
`vulkan` feature with it on (`cargo:vulkan`), then `scripts/fast_gate.sh`. Selectors narrow it: `lean`, `lean:<dir>`, `cargo`,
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
  sessions, standards vectors, measurements, external tool exports) stays tracked, as do
  generated source files.
* Compiled SPIR-V is never tracked (`*.spv` is ignored). The build scripts of `dsig-vulkan` and
  `dark-pouw` compile their shaders into `OUT_DIR` with the glslang release that the crate's
  `shaders/GLSLANG_VERSION` names (`dark-pouw` also with the glslc of `shaders/GLSLC_VERSION`), and
  stop when they do not find it: another release writes different bytes. They look in `GLSLANG` /
  `GLSLC` (lists in `PATH` syntax) and then on `PATH`; ~/swarm/MACHINES.md says where each machine
  keeps the compilers. A new shader is its source and a `spirv!` row; nothing is regenerated by hand.
* History was rewritten on 2026-12-17 and 2026-12-20; an old commit hash translates
  with `awk -v h=<old> 'index($1,h)==1{print substr($2,1,length(h))}' ~/.dww-xbus/artifacts/commit-map`.
