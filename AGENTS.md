# Where things stand

The public work is Solana² (SolanaSquared): https://solsqrd.dregg.pro/, a network on Solana Devnet at `/node` and a
Playground at `/play/node`. What it is and how to run a node, a prover or a program on it: [docs/guide](docs/guide/README.md).
The constructions: the [Manual](docs/manual/dregg-manual.pdf).

* What is red on `main`, and since when: `~/.dww-xbus/integrator/verdict.txt`.
* Does my change check: `scripts/check.py` (section "Builds").
* Who works on what: `cv bus overview --channel dww`, and `cv bus inbox` there. Lock a shared file (`cv bus lock file:<path> --why "..."`) before you edit it.
* What lanes left open and what they ask ember: `~/.dww-xbus/root/open.md`.
* What has landed since you last looked: `git log origin/main`. A note with a date in its name is a record of that day.

# What is in this tree: look before you build

This repository holds a million and a half lines of Lean in seventeen Lake projects and more than a hundred Rust crates, and
its relatives hold more (`~/dev/obend` 0.65M lines, `~/dev/minidregg` 0.73M, `~/dev/trjitt` 0.2M,
`~/dev/breadstuffs`). Several times a lane, and once the coordinating session, rebuilt something that
was already here because nobody had listed the tree. Before you design or build, run
`scripts/lean_tree_map.sh [DIR]` (one line per Lean file: size, path, the first line of its header),
read the lines of every directory near your subject, then open the files. A header is its author's
description, written by many different models; some overstate. What a theorem says is in its statement.

The table is a map by directory, from those headers. It is not a status report, and it names no counts: the script has them.

| Where | What is there |
|---|---|
| `panzk/lean/PanZk/Zkvm` | The semantic VM: region compiler (`SemVmRegionsEmit`), typed DSL with a VC generator (`SemDsl`), what a compiled region means (`SemVmRefine`), a whole-book relational verification engine (`SemBookWP`), links and calls as lookups, state books; the recursion (`Cycle*`, `KeyWeight*`); the child verifier as a VM program (forty `Transparent*` modules); RV64IM with guarded page tables on the VM, with a static lifter (`Rv64ImGptMmap`, `Rv64ImGptSpec`); an e-graph certificate checker as a book (`EqSatAndCfgBooks`); the Pancake to VM weld (`PancakeSemVmWeld`); `ProgramBundle`, `Events`, `DagPcdAndMegacircuit`, `GigacircuitSparseRam`, `StraightlineIvcReduction`, `VoleQs`, `WordCompile`, `Word256*`; the ledger SolanaSquared (`SolanaSquared*`), agents on it that nobody has the key of (`SovereignAgent`, `SovereignReflex`, `SovereignMind`), its shielded notes and swaps (`Shielded*`), markets (`BasketMarket`, `Partition*`, `Market*`) and sealed orders (`SlotEncryption`) |
| `panzk/lean/PanZk/Zkvm/SolanaSquaredBook` | The step book, the program that says what a batch of the ledger may do: its regions' contracts (`Regions*`, `Closed*`), that a run is a batch of the kernel (`Refine*`), what a proof of it says (`Sound`, `ClosedSound`), ledgers inside ledgers (`ChildSettles`), Solana as the mempool (`Mempool*`), and the end of a vault whose committee is gone (`WindOut`) |
| `panzk/lean/PanZk/Zkvm/Samasika` | The network's consensus, Ouroboros Samasika: Theorem 2 for the rules that run (`Theorem2`, `Rules`), certified blocks (`Finality`, `CertifiedGrowth`), keys that forget, stake, bonds and slashing |
| `panzk/lean/PanZk/Zkvm/ProofFission` | Venues whose batches are proved without the VM: constant-product and concentrated pools, order books |
| `panzk/lean/PanZk/ZkLean` | Lean 4's kernel as declarative judgments `HasType` / `DefEq`, checked from certificates without search (`ConvCert`); inductive blocks; a VM book whose regions refine those judgments; a proof compiler that shrinks kernel proofs; reflective-tactic regions (LRAT, Farkas, PAC, congruence closure); `LeanExport` (a theorem from a real `Environment`, private constants kept inside the proof term); `UpgradeFloor` (an upgrade admitted by a proof that new code refines a public floor and stays live); `HolographicEnv` (the environment roots and goal hashes that `.zolean` receivers pin, computed in Lean, with the theorem from the settled root to an inhabited goal; `zolean-genesis-emit` writes them) |
| `panzk/lean/PanZk/HolMeta`, `OpenTheory`, `ZkHol` | HOL's logic, models and soundness in Lean; an OpenTheory article checker; linking of articles as theories (`Link`, `SemLink`); the Lean Pancake semantics tied to the HOL4 article; a HOL proof-DAG checker as a VM book; HOL embedded in the Lean calculus (`HolToLeanBridge`) |
| `panzk/lean/PanZk/Pancake`, `Compile` | panLang and crepLang in Lean with the upstream compile proof ported; the verified compiler to regions and descriptors (`ProcToRegion`, `ToRegion`, `Subword`, `TwistRam`, `CallInline`, `AngelicCert`, `FoldKnown`) |
| `panzk/lean/PanZk/Bushel` | Classes of durable objects with conservation ports (`Spec`, `Meta`), a verified compiler from `BushelProg` to panLang and word circuits, the ideal distributed-actor semantics and its refinement contract (`IdealVatWorld`, `RefinementContract`), `UmemPcm`, `Footprint`, `Modality`, cells and classes of the recursive cycle, capabilities (`Cap*`, `Authmesh`), upgrades (`LiveUpgrade`, `TabFloorInstance`, `CompiledFloor`), export of laws to OpenTheory (`HolExport`, `HolDerivExport`) |
| `panzk/lean/PanZk/{WitnessedCall,ToolCall,ZkTls,Passkey,Pool,Layerless,Authmesh,Keccak}` | Witnessed API calls and sealed runs; tool-call records; ChaCha20-Poly1305 and TLS pieces; WebAuthn; the shielded pool's circuits; the useful-work chain and the conservation kernel |
| `panzk/lean/{PanZk/Solana,Solana}` | Solana's bank hash, lattice hash, BLAKE3 trees, proof of history, the bank fold, Alpenglow certificates, the slot receipt and the chain of slots |
| `dsig-v2/lean/Dsig/{Spine,Piop}` | The opening as an oracle protocol with round-by-round soundness, extraction and Fiat-Shamir (`Opening*`, `FiatShamir*`, `BinPcsVerify*`), the claim batch and linear batch, the multiplier (`IntMulSound/*`), the PIOP verifiers and their soundness (`PiopSound*`, `PiopZkSoundMain`, `SlabExtractorBridge`), Twist (about thirty modules, one-bit and one-hot digits, ports), the read/write table (`MemCheck`, `MemBatch`, `MemRuns`, `MemSpan`, `SpanWindow`), pointer links |
| `dsig-v2/lean/Dsig/Compiler` | The slab circuit form and its passes (`SlabCircuit`, `SlabLinElim`, `SlabRun`, `SlabMask`, `SlabMerge`, `SlabKey`, `SlabPlan`, `SlabBlock`, ARX programs); and the structured stack: control-flow code to regions to words to a circuit, an iff at each step (`LcnfToRvsdg`, `RvsdgWRegion`, `WRegionSlab`, composed in `RvsdgSlab`; a certified rewriter `SlottedEgraph`, `RvsdgRewrite`; examples `StructuredKernels`), which also proves Catena's GPU kernels (`CatenaLower`, `dsig_catena::catena_to_slab`); policies specialized to public inputs (`Futamura*`), the Pancake weld (`PanCatenaWeld`), `ZeroCopyParser`, `Coeffects` |
| `dsig-v2/lean/Dsig/{Verifier,Sheetpan,Sidecar,Curves,Bls12381,BinField,Cost,ConcreteSecurity}` | The verifier as compiled Lean (`*C` modules and their specs); recursion keys; the native-field prover's circuits and links; curve arithmetic; fields; the cost model and the security accounting |
| `dsig-v2/lean/Dsig/Horn`, `Datalog`, `Automata`, `Kripke`, `Logic`, `Policy`, `Certs` | Logics compiled to Datalog and one descriptor (context-free membership, e-graph congruence, CTL, greatest fixpoints, parity games, heap programs as linear Horn clauses); stratified Datalog; regular, visibly pushdown, tree, Büchi and register automata; modal mu-calculus with epistemic modalities; well-founded reasons; agent policies |
| `dsig-v2/lean/Dsig/{Rewrite,Coalgebra,Category,Hypergraph,Ir,Prelude}` | Interaction nets and double-pushout rules; bisimulation up to, and a circuit that checks one joint trace of two fixed vaults (upgrades are admitted by `ZkLean/UpgradeFloor`); open PIOPs and blinded ports; the open-hypergraph IR with optics and e-graph extraction; canonical descriptors; a finite probabilistic relational Hoare logic and counting games |
| `dsig-v2/lean/Dsig/{Crypto,Emit,Infer,DarkCoord,CallTree}` | Proof-system and lattice constructions (BaseFold in hiding form, ring switching, Phi71, VOLE, RMFE, SmallWood, ZODA); emitted descriptors with their soundness; inference as integer programs; the dark auction; call trees |
| `dsig-v2/lean/Dsig/LastProof`, `solana-lift/lean/SolanaLift/LastProof` | The last proof, which Solana checks for a batch: its table and what an accepted one says (`Wired`, `Hashed`, `KeccakTable`), and the sBPF program that checks it (`Verifier`, `Wired`, `Plan`) |
| `dsig-v2/lean-proximity`, `lean-real` | Proximity and query-phase soundness over Mathlib; curve group laws tied to Mathlib; `Secp256k1Recover` |
| `dreggference/lean/Dreggference/Evm` | The EVM lifter (`Sym*`, `Seg*`, `SegCost`, `LowerExpr`, `CompileSound*`), block and trie state, transactions, verifiers written in the EVM DSL |
| `dreggference/lean/Dreggference` (rest) | Ethereum light-client finality, the row service, courts and disputes, vault and interchain conservation, naming |
| `solana-lift/lean/SolanaLift/{Vault,Asm}` | The vault program on Solana, written and emitted in Lean: its statements compiled to sBPF (`Stm*`), each instruction against the model (`Settles`, `Claims`, `Leaves`, `Crossing`, `Stakers`), and the life of the whole program (`ProgramWorld`, `ProgramLife`); the assembler under it |
| `solana-lift/lean` (rest), `rvlift/lean`, `rvlift/sail-bridge` | The sBPF lifter and its refinement to `Svm`; the RISC-V lifter, plans and the Sail bridge |
| `hfhss/lean` | Homomorphic secret sharing and threshold computation: soundness, erasure, concrete security |
| `consensus`, `activities`, `aikwua/lean`, `dragons-breath/lean`, `veil`, `docs/Coordination` | Recovery and dispatch compilers; finite activities; telemetry attestation; coded inference; Veil's model checker on the workshop's own step functions (`veil/ClosedWorld`); coordination and clearing |
| `identity/crates`, `onion`, `tee-verify`, `wallet-authority` (Rust) | Grants and their one verifier (`dregg-authmesh`, compiled from Lean), Ed448 and ML-KEM transport (`dregg-id`), PayWord tabs (`dregg-tab`), tool calls, ML-DSA-44, the release latch (`dregg-belt`); relays and streams through two of them (`dregg-onion`); attestation of SEV-SNP, TDX and Nitro; custody by tiers of devices |
| `dark-pouw` (C++) | The GPU worker of blind mining and inference, a tool of a llama.cpp tree: it builds in the fork `llama-dark-pouw`, not here |
| `docs/foundations/survey` | A survey (2026-12-10/11) of obend, breadstuffs, minidregg and this tree against one frame: `FRAME.md`, `SYNTHESIS.md` and a report per repository |

The custody library `qsag` (threshold hash signatures, WHIR aggregation, constant-time and machine-code
proofs) left this tree on 2026-12-22. An older copy is `~/dev/qsag`; the last one here is
`git show 4ca030912:qsag/...`. Its single-signer ML-DSA is `dsig-v2/crates/dsig-mldsa`, its capability
fold and tabs are `panzk_zkvm::{cap_fold, tab}`, and its release latch is `identity/crates/dregg-belt`.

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

# What ember said: read what it answered

ember's replies are sparse, and they are always written in the context of a long message of an agent's: a list of
options, a design, a report. "yes #2, we MUST have that demo" says nothing without the list whose item 2 it is. You
must have that text in your context to understand what ember was saying. On 2026-12-24 a session presented "what the
product is" as seven quoted phrases of ember's, taken from a keyword filter over the prompts with none of the messages
they answered. One was attributed to the wrong thing; the others flattened a specific arrangement into a general
wish, or reported a hedge as a decision; a design was being proposed on it.

* Before you cite, summarize or act on anything ember said, read the message it answers, whole, and as much before it
  as it takes to know what "it", "that", "#2" and "yes" refer to: `cv show <session> --around <N> --context <K>`, or
  `cv show --frozen <session> --json` and the agent's reply before ember's prompt. A list of prompts
  (`cv show --kind prompt`, `cv search`) says where ember said something. It is an index and never the reading.
* Say what ember did with each part of what was proposed: took it up, hedged, declined, or did not mention. The
  proposal's words are the agent's.
* When you write ember's words into a brief, a note, a report or a bus message, put what they answered beside them,
  or the session and message number. A bare quote of ember's in a file you were given is a pointer to go and read.
* If the context cannot be found, say that you do not know what ember meant, and ask.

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

A commit does not wait for a test run. Commit and push a piece when its Lean file checks and its crate
type-checks; the batch integrator (`scripts/integrator.py`, `cv bus` peer `integrator` in channel `dww`) takes the newest
`origin/main`, emits the artifacts whose emitters changed, builds every registered test once (at the commit those
artifacts are of; which machine has the light, the heavy and the GPU ones is in ~/swarm/MACHINES.md), runs those whose executable or data changed, builds
the Lean projects that changed and checks the whole workspace once an hour, then starts again.
A red on `main` is fixed forward by whoever can.

* Register your narrow tests in `scripts/integrator-gates.tsv`, one line each, under
  `cv bus lock file:scripts/integrator-gates.tsv --why "register gate"`. Class `heavy` (over 8 GB or 90 seconds) runs in a
  slower loop beside the batches; a light test that passes those limits is moved there by itself. Each filter has to
  name a test that runs, or the line is not green. A crate of `tree:<dir>` with the target `node`, `forge` or `tsc` is for
  tests that are not cargo's. `scripts/gate_census.py [<crate>]` names the tests on main that no line reaches.
* For one run, ask `integrator` on `cv bus` (`--channel dww`): `cv bus ask integrator "test <crate> [lib|all|test:<name>|bin:<name>] <filters...>"`.
  It runs in the next batch, on `origin/main`, and the answer names the commit and the log.
* The verdict is `~/.dww-xbus/integrator/verdict.txt`: the last batch of each machine and where its time
  went, then what is not green by cause (an error value or a failing line shared by many tests is one
  cause), since which commit, with a log's machine and path; `verdict-detail.txt` has every gate with its
  seconds and memory. Read it; do not wait on it. When a crate's library does not compile, the batch takes
  the files its errors name (then the crate's directory) from the last commit in which it did, and the
  verdict names each substitution.
* **Does my change check against main?** Trace it through its callers first, write the whole step, then ask once,
  from the Mac:

      scripts/check.py lean <file.lean>... [--with <other file you changed>]...
      scripts/check.py cargo <crate> --with <file or directory you changed>...
      scripts/check.py test <crate> [lib|test:<name>|bin:<name>] <filters...> --with <path>... [-- --nocapture]
      scripts/check.py run '<command>' --with <path>...

  It is one desk for all lanes. What the integration cycle has already built or run on this code is answered from
  that, a question about main itself from the next build or by the integrator, a question somebody else is
  asking from their run, tests and checks of one crate by several lanes from one build; the rest runs in turn over a
  warm tree of `origin/main` in a view of its own, on hbox or on a second machine, short ones first. Ask `cargo <crate>`
  and `test <crate> <filters>` rather than a script around cargo: a script can only wait for a long place. You get a ticket, your place and an estimate; `--later` returns at once and answers on the bus. The last
  line names the verdict and the commit. **Every log is kept: `scripts/check.py show <ticket>`; do not run again to
  read again.** A lane that asks the same thing over and over goes last. `--help` has the rest (`--as` for your
  version of a file that also holds another lane's edits, `--patch`, `--at <rev>`, `--mem`). An artifact you emitted
  is a path like any other (`--with`); one main lacks is taken from this checkout.
* **A new helper in a Lean library that others are writing in:** `scripts/check_lean_names.py origin/main --with <your files>` says in seconds whether another module
  declares the name. Two that do are green alone, and nothing can import both.
* On the Mac: `cargo check --locked -j4 -p <crate> --lib`, and one single-file `lake env lean -M 8000` at
  a time, when this checkout compiles. Nothing heavier.
* A `cargo test` binary's time includes debug assertions; `--profile measure` leaves them out.
* Timings: single-core work on persvati's isolated bench cores (`bench-mode exec`,
  ~/swarm/MACHINES.md), with deterministic counts (`perf stat -e instructions:u,cycles:u`, rows,
  bytes, field products) beside any multi-threaded wall time. A build that needs a tree of
  its own goes through `~/.local/bin/swarm-slot` on the machine (~/swarm/RULES.md).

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

Every Lean file belongs to a Lake project. Outside of every target are four, each for a reason: the readers of
`consensus/research/epoch` (`Schedule`, `Quorum`, `Captured`) compile against a Solana client in another repository, and
`hfhss/lean/scripts/cost_gate_control/PlantedBallDecide.lean` is what the cost gate has to refuse. A generator or check run by a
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
to copy this checkout's as they are on disk.

* When you change an emitter, commit the emitter and any pin of the artifact's hash; the
  artifact is ignored and `git commit -- <artifact>` refuses it. Run `scripts/emit-all <job>`
  so your builds read the new bytes; the integrator emits its own from `origin/main`.
* What a Lean emitter reads of a proof (the transcript shapes of the L1 rooms, the fold and the transparent
  children) is emitted too: the jobs `panzk/recorded-{shapes,children,rooms}` prove one statement of each shape in Rust and
  write it, and the emitters come after it. A change of the proof format or of a book needs no recording.
* `scripts/check-artifacts [<rev>]` (two seconds, reads the commit alone) says whether every generated file
  a commit reads is declared, ignored and written by something. Run it on a commit before you push it.
* A new artifact gets a line in `scripts/artifacts.tsv` and an exact entry in the emit-all
  blocks of `.gitignore` (`cv bus lock file:<path> --why "new artifact"` for both).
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
