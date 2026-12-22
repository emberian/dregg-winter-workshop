# Converging the semantic zkVM

The best single elaboration of the zkVM we can get away with, a staged path to it in which every
step leaves the tree working, and a study of where Rust can be deleted by compiling Lean down.
The facts it rests on, with file:line, are in [`ZKVM_INVENTORY.md`](ZKVM_INVENTORY.md); drift ids
(`V2-3`, `B-1`, `S-1`, ...) refer to its section 4.

Tags as there: **[R]** read in the code, **[I]** inferred.

## 1. The hypothesis, tested

The working hypothesis: one machine with `sem_vm`'s model (Lean-authored word regions, pointer
links between tables, write-once arena, hash table, fuel and calls; one commitment, the
dsig-slab bit table; transparent and hiding modes; Lean as the single source for regions and,
increasingly, protocol contracts); frontends compile into it (the verified Pancake compiler
retargeted to emit `sem_vm` region books, building on `compileSemRegion`); the bushel, spine and
receipt modules become programs or statements on the machine where possible.

**Agreed: `sem_vm` is the right core.** It is the only machine with calls, recursion, fuel, a
memory and a hash table, and its regions are already `WordCompile.WordCircuit`s, the one
constraint format that the verified Pancake compiler (`compileWordRegion`), the Bushel compiler
(`compileBushelProg_wprg_sound`), the layerless conservation kernel and the production W runtime
all speak [R]. The pointer-link work removed most of the protocol overhead around it
(`dsig-v2/notes/pointer-link.md` section 3). Nothing else in the crate is a better candidate.

**Where the code says otherwise:**

1. **`compileSemRegion` does not exist** [R]. The name appears only in the module doc of
   `PZ/Zkvm/SemVmRegionsEmit.lean:22-28`. What exists is `SemRegM`, a hand-driven `StateM` gadget
   builder, finalized by `SemReg.compile` (`:1466`), with per-gadget theorems. The seven books are
   hand-written in it. The bridge from Pancake is not that builder but `entryRegion` followed by
   `compileWordRegion`, whose output is already a `WordCircuit` with `word_region_eval`; it needs
   to be wrapped in `sem_vm`'s preamble and epilogue (stage 3).
2. **`sem_vm` has no Lean meaning** [R]. No definition says what a region or a book computes; the
   only semantics is the Rust interpreter `exec_region` (V2-5), and the only Lean call theorem is
   about a different protocol whose key hypothesis (unique call ids) the shipped circuit does not
   enforce (V2-6). Until a Lean `SemVm.evalBook` exists, no end-to-end theorem can name the
   machine as its target. This is stage 1, before any frontend work.
3. **The arena is not write-once and not bound to the inputs** [R]. Allocation pointers are
   oracles; the arena is a free witness table; under the pinned entries `pre_root` is used only by
   the revert mux. A state book or a root-bound book opens it (V2-8 in `DRIFT_LEDGER.md`).
   What the machine proves today is "for *some* heap consistent with the reads, the result is
   `ret0`". That is the right semantics for a lookup memory, but it has to be the stated one, and
   any input that matters has to be hashed into the statement by the program.
4. **The hash port is too narrow for the rest of the stack** [R]. Ports are one 64-byte block in,
   256 bits out (Keccak-256 or TurboSHAKE12). Every Bushel and spine commitment is a 400-bit
   `Digest50` over 100-128-byte framed messages; PayWord frames are 104 bytes; the M2 programs use
   SHA-256 and BLAKE3. No bushel, spine or M2 statement can move onto the machine until the hash
   port generalizes (stage 2).
5. **Most of bushel/spine/receipts is host protocol, not program** [R]. `BushelHost` authority,
   journals, migration, cohort exits, `apply_block` orchestration, DPWT signatures and PoUW checks,
   and every verifier of a foreign proof (Fp61 hypergraph, zkTLS, ML-DSA) are host logic over
   proofs; the machine has no recursive verification. What can move is each protocol's *step
   relation* (the tab step, the conservation kernel, nullifier insertion, MMR append, membrane
   fills, the ZkLean/zkHOL tables). Two-prover compositions (blinded-port co-receipts) cannot be a
   single-prover machine's program at all; they compose outside, over public port commitments.
6. **Lean is the single source for regions, not for the protocol** [R]. About 1,140 of
   `sem_vm.rs`'s lines mirror Lean; the other ~2,600 are protocol orchestration (layout, links,
   channel, statement binding) with no Lean model, and the pointer link has no mechanized soundness
   (`pointer-link.md` 5.1). "Lean as the single source of protocol contracts" is the larger open
   item, not an increment.
7. **The deployed on-chain rails are not slab proofs of this machine** [R]. The outbox rail is
   `prefix_spine_d4.slbc` and the conservation kernel is a WPRG, both verified by
   `dsig-solana-wire`'s separate reader in a different field and hash. "One commitment" holds
   off-chain; an on-chain `sem_vm` verifier is a separate project and should not gate convergence.
8. **The transparent modes are a hazard, not a feature** [R]. `slab_law1_ast_gate.rs:348-364`
   lists `SemVmProgram::prove`'s BinPcs and OuterLab71 modes as transparent provers "to be gated or
   deleted". The converged machine's default is the hiding mode; transparent stays for public
   witnesses and profiling.

## 2. The target machine

One machine, `sem_vm`, with:

- **Program**: a book of regions, each a `WordCompile.WordCircuit` with a fixed port ABI, emitted
  by Lean, pinned, and checked byte-for-byte by an emitter `--check`.
- **Meaning**: `SemVm.evalBook : Book → Arena → Entry → Fuel → Outcome × Word × Fuel`, a Lean
  definition; the circuit theorem `SemReg.compile_sound` per region and the machine theorem
  `semvm_trace_sound` (section 4) connecting an accepted trace to it.
- **Memory**: a lookup arena (prover-chosen, read through pointer links), with inputs bound by
  in-program hashes; plus, only when a frontend needs mutable cells, a time-ordered RAM coprocessor
  (Twist) whose ports are region ports.
- **Hashing**: hash ports into a sponge instance table, generalized to multi-block absorption and
  per-port output width, so `Digest50` TurboSHAKE256 and the 256-bit Keccak forms are both
  instances. Other compressions (SHA-256, BLAKE3) as further instance tables of the same kind.
- **Calls**: the exec channel with fuel descent, with call ids either constrained to be unique or
  the merged-tuple argument proved (V2-6).
- **Outcomes**: `Ok | OutOfFuel | Trap`, plus a refusal range (a typed reason in `ret0` or a status
  range), with the atomic revert of `entryCircuit` as the one settlement rule (it subsumes
  `TotalFuel.settleRoot` and Bushel's "a refused call changes nothing").
- **Modes**: hiding by default (`WordAndZkCo` + `ChannelZkCo` + `PointerLinkZkCo`), oblivious for
  public-fuel envelopes, transparent for public witnesses.
- **Frontends**: the verified Pancake compiler; `SemRegM` for hand-written infrastructure; the
  Bushel compiler; the ZkLean/zkHOL row programs.

### Design constraints the machine imposes

- **Write-once memory makes lookups sufficient.** A read is a pointer into a committed table; no
  ordering, no multiset of reads and writes, no coverage condition (`pointer_link.rs:17-18`). The
  price is value semantics: equal cells may alias, freshness and identity are not provable, and a
  "store" is a fresh record. Functional programs (trees, Merkle paths, state-passing) fit as is.
- **Mutable state needs time ordering.** Pancake's heap, resident Bushel state, or any program
  that reads what it wrote at the same address needs a read/write memory checked in time order
  (Twist's read-id/write-id identities; `TwistRam.checkRam_of_twistRealizes`). This is a separate
  coprocessor, not an arena mode.
- **Inputs are existential unless hashed.** The arena is a witness. Anything a statement is about
  must be bound by a hash the program computes and the entry exposes (as `ArenaHashPtr` already
  does for the output root).
- **Two words in, one word out.** Wider arguments and returns travel as arena records behind a
  pointer, which is cheap (one lookup per word) and keeps the exec tuple fixed. A wider tuple is
  possible but every port pays for it.
- **Fuel is per activation.** Loops are self-calls that cost `cost` each; a frontend's clock has to
  map onto that (cost 1 per iteration matches Pancake's `decClock`).
- **Both arms of a branch are evaluated inside a region** (`gamma` lowering). Calls under a branch
  must be gated by the enable bit (`SemReg.call` takes `condBit`).
- **No recursion over proofs.** Verifying another proof is host logic or an IVC step outside the
  machine.
- **Shape bounds**: lanes per region `<= 2^24`, arena `2 <= log_k <= 32`, hash and IntMul slots
  `<= 2^20`, cons pointers `< 2^31`, hash pointers `< 2^30`, mul operands bare words (V2-11),
  `word_count >= 12`. OuterLab71 needs `>= 12` table variables.
- **Single prover.** Multi-party compositions sit above the machine.

## 3. Staged path

Each stage leaves the tree working (all existing tests keep their meaning) and names the theorems
it needs. Stages 0-1 touch no proving code; stage 2 adds coprocessor capabilities without moving
any caller; stages 3-5 move programs one at a time, each behind its own tests, and retire nothing
until the conditions in `ZKVM_INVENTORY.md` section 5 hold.

### Stage 0: make the existing machine honest about itself (hygiene)

- `panzk-zkvm-emit sem-vm-artifacts --check`, and have Rust load the pins from the emitter's
  output (V2-12). Same for `prefix_spine_d4.slbc`, which is on chain and has no regenerate path
  (S-8), and for the ZkHol/ZkLean emitter mains (make them `lean_exe`s).
- `SVB1` carries the preamble and entry layouts (V2-3, V2-4), so Rust reads positions instead of
  restating them. (Done 2026-12-11: `SVB3` carries each region's ports, `SVE1` the entry's layout
  and ports.) Add a Lean `decodeSemBook` and **`decodeSemBook_encode`**, matching the WPRG
  treatment.
- Fix the docstrings and notes: V2-1 (`compileSemRegion`), V2-2, V2-7, V1-10, V1-11, S-9.
- Merge `ShiftOp` tag 8 into `WordCompile.ShiftOp` (V2-10) so `decodeWordCircuitWprg_encode`
  covers everything Rust loads; drop the second WPRG v1 encoding or give it its own magic (V2-9),
  and bind the pinned Lean bytes in `statement_bytes`. (Bound 2026-12-12: the statement absorbs
  `SemVmBookDigest.bookDigest`, TurboSHAKE256 of the `SVB6` bytes. That equal bytes are equal
  compiled books still wants `decodeSemBook_encode`.)
- Lean-evaluated KATs for the WPRG readers, both `dsig-slab/src/word_ops.rs` and the on-chain
  `dsig-solana-wire/src/wprg.rs`, using the `SlabCircuitKat` pattern that already ties the SLBC
  loader to Lean (`dsig-slab/tests/slbc_codec_kat.rs`). Today only the descriptor interpreter
  (dsig-satkat) and the SLBC loader have Lean-evaluated vectors.

Theorems: `decodeSemBook_encode`; nothing else new.

### Stage 1: a Lean meaning for `sem_vm`

New `PZ/Zkvm/SemVmSem.lean`:

```lean
-- the denotation of each SemReg gadget, not the untrusted tape
def SemVm.evalRegion (B : Book) (A : Arena) (k : RegionId) :
    (callId arg0 arg1 fuelIn : Word) → Fuel → Outcome × Word × Word   -- status, ret0, fuelOut
def SemVm.evalBook (B : Book) (A : Arena) (e : Entry) : Outcome × Word × Word × Root

theorem SemReg.compile_sound (m : SemRegM Unit) (w : Witness)
    (hsat : (SemReg.compile m).circuit.Sat w)
    (harena : ∀ p ∈ arenaPorts w, A p.addr = some p.val)          -- the pointer links' content
    (hhash  : ∀ p ∈ hashPorts w, p.out = H p.in)
    (hcalls : ∀ c ∈ subcallPorts w, c.en → (c.status, c.ret0, c.fuelOut) =
                SemVm.evalRegion B A c.region c.callId c.arg0 c.arg1 c.fuelIn) :
    (status w, ret0 w, fuelOut w) = SemVm.evalRegion B A k (callId w) (arg0 w) (arg1 w) (fuelIn w)

theorem semvm_trace_sound (B : Book) (tr : Trace)
    (hregions : ∀ lane ∈ tr.lanes, (B.region lane.k).circuit.Sat lane.w)
    (hexec : ExecBalanced tr)                -- the 8-tuple channel's multiset identity
    (hlinks : LinksHold tr tr.arena tr.sponge)
    (hentry : entryCircuit.Sat tr.entry) :
    tr.result = SemVm.evalBook B tr.arena tr.entryInputs
```

- `SemReg.compile_sound` is built from the gadget lemmas that exist (`add64Row_*_sound`,
  `muxRow_sat_iff`, `compile_epilogue_sound`, `preamble_rows_sound`,
  `subcall_fuel_descent_sound`). Its completeness twin `SemReg.compile_complete` (the denotation
  yields a satisfying witness) is what lets the tape go.
- `semvm_trace_sound` needs a decision on V2-6: either constrain `call_id` (for example derive it
  from the caller's id and the port index, with an injectivity lemma), or prove that the merged
  8-tuple makes duplicate ids harmless because each region is a function of its inputs and the
  fixed arena. `ActivationChannel.proc_activation_trace_sound` is the template; it must be restated
  for one channel of 8-tuples.
- Fuel: well-founded descent through the channel tuple (`subcall_fuel_descent_sound` gives it per
  call; the trace-level induction is new).
- The links' contract (`LinksHold` from an accepted `PointerLinkCo`) is the pointer-link Lean of
  `pointer-link.md` 5.1, in the style of `Dsig/Piop/Twist*.lean`. Until it exists, `hlinks` is a
  hypothesis and is stated as one.

Tree impact: Lean only. Validation: a KAT that runs `SemVm.evalBook` on the seven books' test
traces and compares with Rust `execute` (and with the drift cases of V2-5). This is also the
definition that replaces `exec_region` in section 5.

### Stage 2: machine capabilities, each independently

Each lands as a coprocessor or format extension with its own tests, used first by a new book.

- **2a. General hash port.** Hash ports `(en, in[0..n], out[0..m])` into instance tables of a
  multi-block sponge (TurboSHAKE256 at rate 136 bytes, 7-word `Digest50` output) as well as the
  one-block Keccak forms; a Lean `spongeNCircuit` with `spongeN_sound` in the style of
  `keccakSponge64_sound`. Needed by everything in stage 5. Decision for the owner: whether Bushel
  and spine commitments stay at 400 bits (wider port) or move to 256 bits (state-format and
  on-chain change; the PQ collision target argues for staying).
- **2b. Refusals.** A status range or a typed `ret0` reason, with `entryCircuit_sound` extended so
  a refusal reverts like `Trap`. Bushel's `TabRefusal` and `TabStepEmit`'s total step map onto it.
- **2c. Wide ABI by convention.** Arguments and returns as arena records behind `arg0`/`ret0`; a
  `SemReg.readRecord`/`allocRecord` pair of gadgets with soundness lemmas. No machine change.
- **2d. Time-ordered RAM (only when stage 3's memory step needs it).** Twist as a coprocessor of
  the book, region ports as `RamEvent`s, reusing `TwistRam.twistRealizes_of_checkRam` and
  `twistRam_sound`; `semvm_trace_sound` gains a `TwistRealizes` hypothesis.
- **2e. More compressions.** SHA-256 and BLAKE3 instance tables (the XOR-AND circuits already proved
  in `Sha256XorAnd.lean`, or word-spine gadgets) so M2's programs can move.

### Stage 3: the verified Pancake compiler emits books

Tap point [R]: `Proc.Stmt` → `entryRegion` (`ProcToRegion.lean`) → `compileWordRegion`
(`WordCompile.lean:1076`), with `entryRegion_eval`, `word_region_eval`, `execEntry_sound` and
`compile_prog_correct` already composing.

- **3a. Single-region books.** `semWrap L body : SemRegM Unit` splices `compileWordRegion (entryRegion
  L body)` between the preamble and the epilogue: `arg0/arg1` to parameter slots, `fuelIn` to the
  clock port, `rv` to `ret0`, `ok = false ∧ clock = 0` to `OutOfFuel`, other failures to `Trap`.
  Needs a "`WordCircuit.Sat` is preserved under word renaming" lemma (the `WordLin.eval_congr` /
  `Bounded` lemmas in `WordCompile.lean:256-285` are the start). Scope: `PanSafe` single-function,
  memory-free programs (`pan_sound_strong`), which is what `TotalFuel` already covers. Theorem:

  ```lean
  theorem pan_semvm_sound_single (code start) (book := panBook code start)
      (hsafe : PanSafe code start) (tr : Trace) (hacc : SemVm.Accepts book tr)
      (s : PanState) (hready : PanReady code s) (hholds : SemHolds tr.entry s) :
      ∃ v s1, Pan.evaluate (.Call none start []) s = .ok (some (.Return v), s1) ∧
        (Pan.flatten v).head? = some (.Word tr.ret0) ∧ s1.clock = tr.fuelOut.toNat
  ```
  factored as `semvm_trace_sound` (stage 1) + `SemVm.evalRegion (semWrap …) = ⟦execEntry …⟧` (new) +
  `pan_sound_strong` (exists).
- **3b. Region per function.** Lower crepLang `Call f args` to `SemReg.call`; functions become
  regions; `CallInline` remains the fallback for programs outside the ABI. Needs `PanSafe` for
  multi-function code (today `pan_inline_sound` still assumes a non-failing run).
- **3c. Loops as self-calls.** `while c b` becomes a region over a state record that runs `b` and
  tail-calls itself under `c`, proved against `Proc.loop` with cost 1 per iteration matching
  `decClock`. This is where `sem_vm` pays only for iterations taken, instead of `theta` unrolling.
- **3d. Memory.** Functional threading (each store allocates a fresh record) for programs whose
  memory is a value; stage 2d's Twist for programs that need a heap. `TwistRam` is `FStmt`-only
  today and must be lifted to `Proc.Stmt`.

The Rust `pancake_catena_weld.rs` frontend (59-bit words, its own inlining) is untouched by this;
it retires only when the Lean pipeline covers its subset.

### Stage 4: move the v1 programs

- `slice_k4`, `kv_commit_blake3`, `merkle_update_sha256` as books (needs 2e and 3d), with M2's teeth
  and the CakeML parity harness (`target_a.rs`) pointed at the book. Then M1 and M2 meet their
  retirement conditions (`ZKVM_INVENTORY.md` section 5, item 1).
- App-glue and the angelic certificates: Lean `AppGlue.GlueProgram.lower` and the Lean
  `AngelicCert` programs emitted as books (closes V1-4..8). VOLE-in-the-head stays available as a
  backend for small circuits.

### Stage 5: statements on the machine

In order of readiness [I]:

1. **Layerless conservation kernel** (`conservation_k4.wprog`): already a `compileWordRegion`
   output; one region, no hashing. Keep the WPRG artifact for the on-chain verifier.
2. **Bushel tab step**: the body is already a compiled `BushelProg` WPRG; needs 2a (Digest50 state
   root via a hash port), 2b (refusal reason) and 2c (7 argument words, 10-12 cells as a record).
   Theorem: `tab_step_circuit_refines` restated for the region, via `compileBushelProg_wprg_sound`.
   The authority words stay host-computed public inputs (see section 5, candidate 5).
3. **Nullifier insertion and MMR append** (`verify_sorted_gap_witness`, `mmr.rs`): pure hash
   computations over witnesses, so the lookup arena suffices; needs 2a. Theorems:
   `SortedGapNft.batch_insert_sound_or_collision` and `Mmr.mmrVerify_sound` instantiated with the
   concrete sponge. Turn validity and DPWT stay host checks.
4. **Residual membranes**: straight-line word programs whose in-circuit TurboSHAKE sponge becomes
   hash ports (2a).
5. **ZkLean tables**: uniform row blocks map onto regions reading earlier entries through pointer
   links; needs records of 4/10/17 words (2c). zkHOL additionally needs a sorted copy or a
   permutation argument for its distinct-views check, which the machine lacks.

What does not move: host protocols (authority, journals, migration, cohort exits, `apply_block`
orchestration), signature and PoUW checks, verification of foreign proofs, two-prover
compositions, and the on-chain SLBC/WPRG rails.

## 4. Theorems, collected

| stage | theorem | builds on |
|---|---|---|
| 0 | `decodeSemBook_encode` | `decodeWordCircuitWprg_encode` |
| 1 | `SemReg.compile_sound`, `SemReg.compile_complete` | gadget lemmas in `SemVmRegionsEmit.lean` |
| 1 | `semvm_trace_sound` (with call-id uniqueness or the merged-tuple lemma) | `ActivationChannel.proc_activation_trace_sound` as template |
| 1 | pointer-link soundness (`LinksHold` from an accepted `PointerLinkCo`) | `pointer-link.md` 5.1, `Dsig/Piop/Twist*.lean` style |
| 2a | `spongeN_sound` | `keccakSponge64_sound` |
| 2b | `entryCircuit_sound` with refusals | `entryCircuit_sound` |
| 2d | `semvm_trace_sound` + `TwistRealizes` | `twistRealizes_of_checkRam`, `twistRam_sound` |
| 3a | `semWrap_eval`, `pan_semvm_sound_single` | `entryRegion_eval`, `word_region_eval`, `pan_sound_strong` |
| 3b | multi-function `PanSafe`, `pan_semvm_sound` | `pan_inline_sound`, `compile_prog_correct` |
| 3c | loop-region refinement against `Proc.loop` | `execEntry_sound` |
| 5 | per-statement refinements (tab step, nullifier insert, MMR, membranes, ZkLean) | the existing artifact theorems |

Not on this list and still open everywhere: verifier acceptance ⇒ `Sat` for the slab
(`theorem-chain.md` gap 5), composed zero knowledge, Fiat-Shamir. The machine theorem above is
stated over satisfied circuits and holding links; it does not close those.

## 5. Compile Lean down

The owner's idea: "We could zap a lot of Rust code if we just compiled some of our Lean
constructions right down." The point is to remove drift by having one definition, without
refinement proofs between two (Aeneas-style extraction is out of scope).

### 5.1 The four mechanisms, measured

An experiment (scratch project, Lean 4.36.0, M-series Mac, load average 10-14) compiled a small
Lean library to a static archive and called it from Rust [R, measured]:

| quantity | value |
|---|---|
| runtime + module init | 1.8-2.5 ms once per process |
| scalar call (`UInt64 → UInt64`) | 4.0 ns Lean vs 4.0 ns Rust: call overhead not measurable |
| straight-line region interpreter, 1 M instructions | Rust 15.4 ns/ins; Lean `Array UInt64` 67 ns/ins (4.3x); register file in a `ByteArray` 140 ns/ins (9x) |
| same, 16 instructions per call (marshalling-dominated) | Rust 10.2 vs Lean 243 ns/ins (24x) |
| 8 threads (`lean_initialize_thread`) | correct, results equal to Rust |
| stripped binary size | +1.65 MB (runtime, `Init`, gmp, libuv, cadical, mimalloc) |

What it takes: `lake build` with a static facet; a 25-line C shim because the useful parts of
`lean.h` are `static inline`; linking `Init leanrt uv gmp cadical` and `c++`;
`MACOSX_DEPLOYMENT_TARGET=15.0`. Snags in 4.36: exported functions cannot take borrowed arguments
(every call transfers ownership); `Array UInt64` boxes each element (the slowdown); an
out-of-bounds `get!` prints a panic and returns a default instead of stopping, so a linked
witness generator must use bounds-proved indexing or `LEAN_ABORT_ON_PANIC`.

Link closures [R]: `SemVmRegionsEmit` (49 modules), `WordCompile`, `ToRegion`,
`PrefixSpineSlabEmit` and dsig `WRegion` need only `Init`/`Std`; `ProgramBundle` pulls the 206 MB
`libLean.a` through `PanZk.Tactics.RegionSimp`, so tactic imports must be split from runtime
modules before linking. dsig/panzk oleans are fully built only on bb2, so a cargo build that
links Lean needs either Lake in `build.rs` with those trees built, or checked-in generated C plus
a checked-in runtime.

Verdict per mechanism:

- **(a) Lean emits an artifact Rust interprets** (Law #1 today). The default for anything that is
  a relation, a layout, a program, or must be checked on chain or in the browser.
- **(b) Lean compiled to C, linked by FFI.** Works on host targets as measured. Fit: host-only code
  off the hot loop (witness generation, reference executors, decision procedures of host
  protocols, specializers). Not for Solana SBF (no malloc, C++ or threads) and not cheaply for
  `panzk-passkey-wasm` (`wasm32-unknown-unknown`): Lean's generated C compiles with emcc, but the
  runtime is a C++/libuv/GMP library shipped for arm64 only and would have to be rebuilt for
  emscripten or WASI, with the passkey crate moved off its target. None of the candidates below is
  used by a wasm or SBF target [R], so a native-only archive serves all of them. Performance needs
  Lean written for the compiler (unboxed words, `Fin`-indexed accessors); the measured 4x is
  acceptable where execution is a small share of proving (it is, for `sem_vm`: proving is
  dominated by sum-checks).
- **(b') Lean as a subprocess.** Already in the tree: `dsig-v2/lean/Dsigc.lean` serves
  `eval-wregion` and `eval-pan` over length-prefixed dCBOR, driven by
  `dsig-hypergraph/src/dsigc.rs` and `dsig-catena/src/bridge.rs`. The lowest-risk first step for any
  (b) candidate: same single definition, no linking.
- **(c) Lean as an offline generator** of tables, layouts and witness schedules (and, newly, Rust
  source). The only route that reaches SBF and the browser. Cost: an emitter, a `--check` in CI, a
  pin; generated Rust source would need a home in `law1_ast_gate.rs`.
- **(d) Keep Rust**: protocol drivers, SIMD evaluators, codecs with no Lean source, the generic
  propagation solvers.

### 5.2 Candidates

Lines are non-test Rust that would go. "Drift closed" refers to the inventory's register.

| # | Rust today | Lean that replaces it | mech. | ~lines | drift closed | precondition |
|---|---|---|---|---|---|---|
| 1 | `sem_vm.rs` `execute`/`exec_region` (`:1608-2022`), the padding interpreter (`:473-610`), `BodyOp` and the tape half of the `SVB1` decoder | `SemVm.evalRegion`/`evalBook` from stage 1, the denotation of each gadget | (b), or (b') first | 650-900 | V2-3, V2-5, and the tape itself | stage 1; `SemReg.compile_complete` so the honest witness comes from the denotation |
| 2 | app-glue compiler and witness generator (`panzk-app-glue/src/lib.rs:456-1812`), `angelic_cert.rs` builders (`:143-634`), codec glues (`:1892-2181`) | Lean `AppGlue.lower`, `AngelicCert` and `CodecGlue` programs emitted as M2 bundles now, books after stage 4 | (a) | ~2,100 | V1-4..8 | the Lean programs made the ones that run (they differ today) |
| 3 | zkHOL: `check_dag` (`zkhol.rs:199-707`), `Builder` (`:720-1356`) and `floor_hol` (`:48-273`), `zkhol_circuit` shape and fill (`:64-479`) | `ZkHol.checkDag` (redundant with the circuit's own `check_witness`), `HolDerivExport.prove` extended to the gate with a theorem against `UpgradeFloor`, `ZkHolShape`/`SlabShape` at run time | (c) for the gate, (b) for shapes | ~1,800 | C-9, C-11; lifts the one-shape-per-offline-run limit | the HOL gate statement authored in Lean |
| 4 | `residual_membrane.rs` IR, specializer, evaluator, LCNF lowering, packer (`:46-808, 1026-1080`) | `FutamuraWordMembrane.specializeMembraneExpr` + `FutamuraSlabEmit.encodeResidualMembraneSlbc` at capture time | (b) | ~800 | C-10; lifts the three-shape limit (`:613-645`) | split `FutamuraSlabEmit`'s imports from tactics if needed |
| 5 | Bushel authority, meta/migration, capability table, peer exit (`bushel_host.rs:161-620, 682, 968-1023, 3904-3989, 5163-5296, 5446-5643`) | one Lean entry over canonical bytes, `bushelDecide : ByteArray → ByteArray`, from `Authmesh`, `Meta`, `CapGraph`, `Spec.PeerExitModel` | (b) | ~730 | B-1..B-5 (after deciding which side is right) | the drift cases resolved in Lean first; host-only (`spined`, `dreggference-node`) |
| 6 | `zklean.rs` parser and filler (`:105-517`), `floor_checker` term decoding (`:109-194`) | the executable ZkLean pipeline (`Prover.flatten`, `Place.val`, `zkLeanSlabCircuit`) and `statementOk`, which Rust lacks | (b) | ~500 | adds `statementOk` (a capability, not just deletion) | none beyond linking |
| 7 | spine witness builders and layouts: permuted-conservation witness (`layerless_spine.rs:1460-1583`), prefix-spine layout and filler in two copies (`prefix_umem_circuit.rs:59-69, 213-260`; `dreggference-wire/src/spine_outbox.rs:59-75, 266, 368-`) | `PermutedConservationSlab.fillStep`, `PrefixSpineSlabEmit` layout, emitted beside each SLBC | (a)/(c) | ~380 | S-8 (one consumer instead of two) | a witness-schedule format next to SLBC |
| 8 | spine checks: `verify_sorted_gap_witness` (`:1786-1920`), fee/era helpers (`:321-364, 902-956`) | `SortedGapNft.verifyBatchInsert` with the concrete hash; `SpineTransition.fakeExp`, `nextEraRing`, `mortalWindowOk` | (b) or (c) KATs | ~225 | S-3 | the Lean `Nat` fee made a `UInt64` with the Rust clamp, or the reverse |
| 9 | M2 bit wiring (`bundle.rs:702-915`) and fixed-point evaluator (`:945-1098`) | Lean emits the bit-level wiring with a hash-layout lemma; `Events.execAll` for the witness | (a), (b) | ~365 | V1-9 | stage 4 may make this moot |
| 10 | `simd_jit` row solver (`compile`/`classify_row`, `:171-443`) | a Lean-emitted witness schedule beside each WPRG (which row defines which word, by which recurrence), with a theorem that executing it satisfies the rows | (a) | ~280 | none (it mirrors nothing today) | the SIMD evaluators (~1,000 lines) stay |
| 11 | zero-copy parser host checkers (`zero_copy_parser.rs:57-484`) and the dsig twin (575) | Lean `checkBijectiveTlv`, `checkShoutDfa`, `sliceViewRead`, or tables (`dfaShoutTable`) | (b)/(c) | ~1,000 | V1-1..3 | none; the ideal first FFI target (small, pure, bytes in, bool out) |
| 12 | M1 `program.rs` + `System` wiring/trace (`lib.rs:522-669`) | M2 `slice_k4` (already emitted) | (a) | ~335 | — | M1's retirement condition |

Keep in Rust (d): the prover/verifier drivers of every machine; `simd_jit` evaluators; `wire.rs`,
`settlement_wire.rs` and the snapshot codecs (no Lean source); `apply_block` orchestration (the
Lean transition is abstract over hashes and `verifyTurn`, and the Rust threads mutable bushel
state, S-4); `mmr.rs` and `prefix_umem.rs` (faithful mirrors with a deliberate representation
change; cover them with Lean-generated vectors instead); `verify_resume` (higher-order over
foreign verifiers); the sparse/salted Merkle verifiers (Lean is generic in the hash).

Total across the table: roughly 9,000 lines of Rust (upper estimates), a little over half of it
by mechanisms (a) and (c), which need no FFI.

### 5.3 How to retire a Rust mirror safely

1. Make the Lean the definition you want (resolve the drift in Lean or in Rust first; several
   cases in the register are Rust being *more* careful than Lean: B-1's `no_wrap`, C-1's
   temperature rule, C-4's cumulative spend).
2. Generate a Lean-evaluated KAT corpus that includes the drift cases, and require the Rust to
   agree byte for byte (the `dsig-satkat` pattern).
3. Switch the caller to the Lean path ((b') subprocess or (b) archive, or the emitted artifact),
   keeping the KAT as the regression test.
4. Delete the Rust only then, in place, with no twin left behind.

### 5.4 Order of work

1. Stage 0 hygiene and the WPRG KATs (cheap, and they protect every later step).
2. Candidate 11 as the first FFI integration (small, pure, no callers at risk), to settle the
   build plumbing: Lake in `build.rs` or checked-in C, the shim, the panic policy.
3. Stage 1 (`SemVm.evalBook`), then candidate 1: the machine's semantics and its executor become
   one Lean definition.
4. Candidates 2, 7, 10 (mechanism a/c, no linking).
5. Candidates 3, 4, 6 (research machines and specializers; (b)).
6. Candidate 5 once the Bushel drift cases are decided.

## 6. Decisions for the owner

- Digest width on the machine: widen the hash port to 400-bit `Digest50` (keeps the PQ collision
  target and today's state formats) or move Bushel/spine commitments to 256 bits.
- Call ids (V2-6): constrain them in the circuit, or prove the merged-tuple argument.
- Arena inputs (V2-8): decided. The root-bound entry reads `pre_root` from the arena, and its book
  hashes what it reads from there.
- Whether M1's F_p SHA-256 backend (the descriptor + BitZ demonstration) stays as research.
- For candidate 5 and the spine drift (S-1, S-2), which side is the intended rule.
- Whether generated Rust source (mechanism c beyond tables) is welcome, and where the Law #1 gate
  should allow it.
