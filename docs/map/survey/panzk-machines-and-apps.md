# Survey: panzk machines, compilers and applications

Commit read: `95298427` (main), 2026-12-11. Working tree had uncommitted edits in
`dsig-v2/crates/dsig-sheetpan/` and `panzk/lean/PanZk/Bushel/VatProofs/CommonsMindSimulation.lean`
(another lane); nothing in `panzk/crates/panzk-zkvm` was dirty when read. Paths below are from the
workshop root; `Z/` = `panzk/crates/panzk-zkvm/src/`, `PZ/` = `panzk/lean/PanZk/`.

Tags: **[R]** read at the cited `path:line`; **[I]** inferred. **[Inv]** = taken from
`panzk/docs/ZKVM_INVENTORY.md` (2026-12-09, read whole) for files that `git diff 35c788b5 HEAD`
shows unchanged or touched only by the drift fixes of `DRIFT_LEDGER.md`; I spot-checked those
citations where they carry weight (tab step, conservation kernel, emitters) and say so.

**Read whole:** `panzk/docs/ZKVM_INVENTORY.md`, `ZKVM_CONVERGENCE.md`, `DRIFT_LEDGER.md` lines
1-140; the module docs (whole) of every `.rs` file in `panzk-voleith`, `panzk-xorand`,
`panzk-app-glue` (head), `panzk-zktls`, `panzk-passkey`, `panzk-passkey-wasm`,
`panzk-passkey-vectors`; every `Cargo.toml` of the seven crates plus `panzk-zkvm`; the module docs
of `PZ/Zkvm/{SemVmRegionsEmit,SemVmRefine,ExecLookup,PortChecks,SemVmFuelDescent,ShaOrder}`,
`PZ/ZkTls/*` (4), `PZ/Passkey/{ZkPasskeySound,JointWhirP256,Final,WebAuthnSlab,GlueSound,
ClientDataDfaSound,MacLink,Delegation}`, `PZ/Authmesh/*` (3), `PZ/Bushel/{Compiler,TabStepEmit,
PrefixSpineSlabEmit,SaltedLeafSlab}`, `PZ/Layerless/{WprgEmit,PermutedConservationSlab}`;
`panzk/lean/lakefile.toml`, `ZkvmEmit.lean` command list; `dsig-v2/notes/ports.md` section 1,
`recursion.md` section 0.
**Read by signature / grep:** `Z/sem_vm.rs` (header whole, lines 180-530, 1035-1075, 1437-1470,
1777-1800, 3440-3500, plus every `pub` item); `SemVmRefine.lean` theorem list and the statements of
`book_sound`, `entry_sound`, `book_sound_ports`; `ExecLookup`/`PortChecks` theorem lists;
`SemVmRegionsEmit` books `permChainBook`, `digest50ClimbBook`, `allSemBooks`; voleith/xorand/
passkey public items; zktls pins; `bushel_host.rs:1560-1660, 832-875`; `layerless_spine.rs:70-95`.
**Not reached:** `PZ/HolMeta/` (63 files, 32k lines), `PZ/OpenTheory/`, `PZ/Tactics/`; the bodies
of `PZ/Compile/*`, `PZ/Pancake/*`, most of `PZ/Bushel/*`, `PZ/ZkHol/*`, `PZ/ZkLean/*` (I rely on
the inventory's classification); `bushel_host.rs`, `layerless_spine.rs`, `co_receipt.rs`
beyond the spot checks; `panzk-passkey-wasm/src/chan.rs` beyond its header.

---

## 1. Constructions

### 1.1 `sem_vm`: the semantic zkVM (machine "V2")

- **What**: proves that a book of straight-line 64-bit word regions, called dynamically with fuel,
  over a write-once-per-proof pair-cell arena and a Keccak-family hash table, produced the entry's
  `(ret0, fuel_out, status)` and settled root. [R] `Z/sem_vm.rs:1-60`.
- **Where**: `Z/sem_vm.rs` (4,537 lines; tests from `:4039`). Types `SemVmProgram` (`:1385`),
  `SemRegion` (`:478`), `SemEffect` (`:378`: `Call`, `Read`, `Alloc`, `Hash`, `Mul`, `Field`,
  `HashAl`), `SubcallPort` (`:343`, with `carry_words` and `adj`), `FieldBlock` (`:465`),
  `SemTraceShape`/`SemTileCounts` (`:1039`, `:1059`), `SemVmStatement` (`:801`),
  `CondSClkEnvelope` (`:882`, oblivious fixed-lane envelopes). Entry points
  `from_lean_book_bytes` (`:1437`, magic `SVB5`, `:198`), `execute` (`:1777`), `prove`/`verify`
  (`:3456`, `:3470`), `prove_zk_oblivious` (`:3075`). 15 embedded books with SHA-256 pins and 4
  entry layouts `SVE1` + 2 sponge WPRGs (`:204-262`).
- **Layer**: machine.
- **Proof system**: dsig-slab bit table over `GF(2^64)` with `GF(2^320)` challenges; three
  openings: transparent `BinPcs` (`SVM7`), OuterLab71 compression via `dsig_compress` (`SVA7`), hiding
  `ZkSlabProver` (`zk/v8`) (`:87-95`). Coprocessors: `RaggedSimdWordAndCo` (all regions in one
  sum-check), `PointerLinkCo`/`PointerLinkZkCo` (calls, arena, hash lookups), `AdjacentLinkCo`,
  `AlignedLinkCo`, `KeccakSponge1BlockCo` or `KeccakCo` GKR, `IntMulCo`/`IntMulZkCo`,
  `SimdBinExtMulCo` for `GF(2^320)` field rows, `Wiring`/`WiringZk` (`:64-82`). [R]
- **Interface**: in: Lean `SVB5` book bytes, `(entry_region, arg0, arg1, fuel_limit, pre_root,
  initial_arena)` (`:1777-1785`); out: `SemExecution`, then a `SemVmProof` against a
  `SemVmStatement`. The guarantee is existential over the heap: the circuit does not make an
  allocation fresh, nor bind `initial_arena` or `pre_root` to anything; "a statement is about
  *some* heap consistent with every read" (`:34-40`, drift V2-8, open in `DRIFT_LEDGER.md`
  summary). Anything a statement is about must be hashed by the program into `ret0`/the root.
  Two words in, one word out (wider data via arena records or the new carried inputs).
- **New 2026-12-10/11** [R]: (1) the body tape is gone: a region runs by staged solving of its
  own emitted rows between effects (`CompiledWordWitness::compile_staged`, header `:6-13`; commits
  `3907bd70`, `02545035`); (2) calls are lookups of an 8-word record `(en, region, arg0, arg1,
  fuel_in, ret0, fuel_out, status)` with no call id (`:24-33`); (3) ports and entry layout come
  from Lean (`SVB3`→`SVB5`, `SVE1`), Rust checks shape only (`:11-13`); (4) field rows in
  `GF(2^320)` (`FieldBlock`, `SimdBinExtMulCo`, `:2537-2550`); (5) adjacent ports (next lane of
  the same region), aligned ports (companion table entry per lane) including the 25-word Keccak-p
  permutation port, carried inputs (`:343-357`, `:378-398`; `1c4bab6f`); (6) tiling: transparent
  proofs commit only live lanes per segment (`SemTileCounts`, `:1055-1066`; `6c2cd5ec`).
- **Hiding-mode gaps** [R]: the hiding mode refuses field rows ("the hiding mode proves no field
  rows", `:2552-2556`) and adjacent/aligned ports and carried inputs (`:2559-2561`). So every
  feature added on 2026-12-11 is transparent/OuterLab71 only.
- **Security**: profile is the opening's (`BinTarget`/`BinZkProfile` passed in); no sem_vm-specific
  accounting in the crate [I]. The transparent provers are on the Law-1 hazard list
  `dsig-v2/crates/dsig-slab/tests/slab_law1_ast_gate.rs:348-364` [Inv].
- **Lean**: about the emitted artifacts. `SemVmRefine.book_sound` (`PZ/Zkvm/SemVmRefine.lean:1881`):
  if every lane satisfies its compiled region and field system, every enabled exec port's words
  are some lane's record (`hExec`), every enabled arena port reads a fixed `heap` (`hArena`), and
  every enabled hash port is in a `sponge` relation (`hHash`), then every enabled lane's record is
  in `BookSem`; `entry_sound` (`:1930`) for the entry; `books_sound` (`:1949`) discharges
  `cost ≥ 1` for `allSemBooks`; `book_sound_ports` (`:2046`) replaces `hExec`/`hHash` by per-kind
  facts (`hLook`, `AdjFact`, `hLookHash`, `AlignedFact`). Named hypotheses: `hcost`, `hSat`,
  `hExec`/`hLook`, `hAdj`, `hArena`, `hHash`/`hLookHash`, `hAl`. The link protocols' soundness is
  in `PZ/Zkvm/ExecLookup.lean` (`exec_lookup_sound` `:177`, `exec_port_reads_lane` `:292`, teeth
  `tooth_lookup_rejects_swapped_returns` `:242`, `tooth_equal_fuel_cycle_forges` `:268`,
  `tooth_unconstrained_lane_forges` `:361`), `PZ/Zkvm/PortChecks.lean` (`shift_check_sound` `:305`,
  `aligned_link_sound`) over `Dsig.Piop.PointerLinkSound`; fuel descent in
  `PZ/Zkvm/SemVmFuelDescent.lean` (`books_fuel_strict` `:44`, `books_call_en` `:52`,
  `tooth_cost_zero_no_descent` `:79`). Not composed: the region coprocessor
  (`RaggedSimdWordAndCo`) acceptance ⇒ `Sat`, the openings, and the sponge-relation ⇒ Keccak
  (`keccakSponge64_sound` exists per instance) are not chained into one statement [I].
- **Used by**: no production caller [R]: users are `Z/lib.rs` (module), `tests/sem_vm_v2.rs`,
  `tests/sem_vm_fields.rs`, `tests/sem_vm_ports.rs`, `examples/sem_vm_{bus_profile,tiling,
  field_profile}.rs`, and measurement scripts in `dsig-v2/notes/{recursion,ports}/` (grep for
  `SemVmProgram`).
- **Overlaps**: M2 (programs + Twist RAM + hash calls on the same table), W (one region, no
  calls), zkHOL/ZkLean (write-once tables read by lookups), `TotalFuel` (same atomic revert).
- **State**: changed heavily on both days. Stale bits [R]: section comment at `:336` says
  "`SVB3` Book Loader" while the magic is `SVB5` (`:198`); `SemVmFuelDescent.lean` and
  `SemVmRefine.books_sound`'s docstring say "the seven books" while `allSemBooks` has 13
  (`SemVmRegionsEmit.lean:3074-3077`) and Rust embeds 15 book/entry pins; V2-12 still open: the
  emitter `panzk-zkvm-emit sem-vm-artifacts` only writes, there is no `--check`
  (`panzk/lean/ZkvmEmit.lean:64, 234`), so the Rust pins are maintained by hand.

### 1.2 `SemSrc` + `SemReg.compile`: the sem_vm region compiler (Lean)

- **What**: compiles a region's source program (a list of `SOp` over value ids, authored in the
  `SP` monad, Lean loops unrolled at authoring time) into a `WordCircuit` with effects, ports,
  record words and an optional `GF(2^320)` field system. A word is committed only for a nonlinear
  row's output, an oracle or a port coordinate. [R] `PZ/Zkvm/SemVmRegionsEmit.lean:6-41`.
- **Where**: `PZ/Zkvm/SemVmRegionsEmit.lean` (3,380 lines): `SemReg.compile`, `SemReg.Inv`,
  books (`allSemBooks` `:3074`), `encodeSemBook` (`SVB5`), `encodeSemEntry` (`SVE1`).
- **Layer**: compiler/frontend (the only one into sem_vm).
- **Proof system**: none (emits a constraint format).
- **Interface**: `SemSrc` in; `CompiledSemRegion` (circuit, `record`, `execPorts`/`adjPorts`/
  `arenaPorts`/`lookupHashPorts`/`alignedPorts`, `bx` field rows) out.
- **Lean**: `SemReg.preamble_rows_sound`, `compile_epilogue_sound`, `compile_calls_fuel_strict`,
  `compile_call_en`, `compile_disabled`, `compile_ports_sound` (all from `SemReg.Inv`,
  `good_step`); `SemVmRefine.compile_refines` (the evaluator `evalSrc` is the only meaning:
  every satisfying enabled lane equals `evalSrc` on its port replies), `compile_slots_canonical`,
  `field_rows_rejected`. Teeth `tooth_heap_load_bearing`, `tooth_field_rows_load_bearing`. [R]
  `SemVmRefine.lean:1-56`.
- **Used by**: `sem_vm.rs` only. Every book is hand-written in `SP`; no frontend (Pancake,
  Bushel, ZkLean) lowers into `SemSrc` [R: no `semWrap`, no `decodeSemBook` anywhere in `PZ/`].
- **Overlaps**: `WordCompile.compileWordRegion` (the Pancake/Bushel route to the same
  `WordCircuit` format, with a different cost model); `PZ/Zkvm/TotalFuel.lean`
  (`word_compile_total_sound`, no Rust consumer [Inv]).
- **State**: rebuilt 2026-12-11 (`7091f216`, `7643a119`, `fb375743`). The inventory's V2-1 name
  `compileSemRegion` no longer appears in the module doc [R `:1-41`].

### 1.3 `WPRG` / `WordCompile.WordCircuit` (constraint format)

- **What**: 64-bit word constraint system: AND rows over `WordLin` (XOR of shifted words and a
  constant) plus `IntMul64Row` (64x64→128). [R] `PZ/Zkvm/WordCompile.lean:36-50`.
- **Where**: Lean `PZ/Zkvm/WordCompile.lean` (2,980); Rust reader
  `dsig-v2/crates/dsig-slab/src/word_ops.rs` (`from_bytes` `:1065`, `from_lean_wprg_bytes`
  `:1074`, `from_csr_wprg_bytes` `:1084`).
- **Layer**: constraint format.
- **Interface/meaning**: `word_region_eval`, `word_compile_sound`, roundtrip
  `decodeWordCircuitWprg_encode` [Inv].
- **Used by**: sem_vm regions (inside `SVB5`), W runtime (tab step), conservation kernel (also
  verified on chain by `dsig-solana-wire`'s own reader [Inv]), zkTLS gadgets.
- **State/defects** [R]: two encodings share magic `WPRG`: the Lean 36-byte header and a Rust
  "CSR" 20-byte header (V2-9); `PZ/ZkTls/ChaChaPolyEmit.lean:3-6` *emits the CSR variant*, so the
  second encoding is also Lean-emitted, by a second Lean `ShiftOp` (`ExtShiftOp`, with lane
  rotations) that `WordCompile.ShiftOp` (`:40-48`, 8 constructors, no `LaneRot32`) lacks (V2-10
  still open). `decodeWordCircuitWprg_encode` therefore does not cover the zkTLS artifacts [I].

### 1.4 W: the single-circuit word runtime (`WordBundle`)

- **What**: proves one WPRG circuit with Rust-authored public/secret/output word lists and
  64x64 mul bindings, plain or hiding. [Inv] `Z/bundle.rs:1400-2235`.
- **Layer**: machine (single region, no calls). **Proof system**: dsig-slab `WordAndCo`/
  `WordAndZkCo` + `IntMulCo` + `Wiring`.
- **Used by**: **production**: `BushelHost` evaluates the tab step through it and makes hiding
  proofs of off-spine steps and sparse ZK turns [Inv; spot-checked `Z/bushel_host.rs:1588-1660`,
  `TabStepCircuit::run` `:1650`]. `sem_vm.rs:82` still imports `WordMulBinding` and
  `INTMUL_OFF_*` from it [R].
- **Witness**: `Z/simd_jit.rs` (`CompiledWordWitness`), which inverts rows; mirrors no Lean
  evaluator [Inv]; changed 2026-12-11 to add `compile_staged` for sem_vm [R header `sem_vm.rs:8`].
- **Overlaps**: sem_vm with one region and no effects is the same thing [I].
- **State**: unchanged.

### 1.5 M1: the `System` vertical slice

- **What**: one hard-coded program `sliceK` (magic, length, payload, SHA-256, digest compare) as
  GF(2) gate or XOR-AND rows + Twist RAM + SHA-256, Rust-authored wiring. [Inv] `Z/lib.rs`,
  `program.rs`, `zk.rs`.
- **Layer**: machine. **Proof system**: dsig-slab `BinPcs`, SHA-256 by `Backend::Fp` (Fp
  descriptor + BitZ) or `Backend::XorAnd`.
- **Lean**: `sliceK_sound`, `binary_compile_sound`, `sha256_xorand_sound` about Lean models; the
  Rust wiring is unproved [Inv].
- **Used by**: own tests, `target_a.rs`, `panzk-voleith/examples/slice.rs` (dev-dependency) [Inv].
- **Overlaps**: M2 runs the same program from the Lean `slice_k4` bundle. **Redundant** except for
  its `Backend::Fp` demonstration [Inv].
- **State**: unchanged.

### 1.6 M2: `CompiledZkvmProgram` (Lean `ProgramBundle`)

- **What**: general `.sexp` programs from Lean (`.wiring/.gates/.xorand/.pnk`), witness by
  fixed-point iteration, plain or hiding proof on the slab. [Inv] `Z/bundle.rs:47-1397`.
- **Layer**: machine. **Formats**: GF(2) gate rows (`BinaryCircuit`) lowered to XOR-AND; Lean
  `WiringSpec` text; SHA-256/BLAKE3 XOR-AND circuits (BLAKE3 built in Rust, `panzk-xorand/src/
  blake3.rs` uses `CircuitBuilder` [R]).
- **Lean**: `wiringSpec_sound`, `wiringSpec_xorand_sound`, `program_run_eq_runF` about the Lean
  `WiringSpec.Holds`, which Rust re-implements by hand; hash padding/byte order only in Rust
  (V1-9) [Inv].
- **Used by**: `tests/bundles.rs`, `target_a.rs`; no production caller [Inv].
- **Overlaps**: sem_vm (designated successor, `ZKVM_CONVERGENCE.md` stage 4). **Redundant** once
  its three bundles move.
- **State**: `bundle.rs` touched by 4 lines since 12-09 [R diff stat].

### 1.7 Verified Pancake compiler + `compileWordRegion` (`PZ/Pancake/`, `PZ/Compile/`)

- **What**: Lean port of HOL4 panLang/crepLang (`Pan.evaluate`, `Crep.evaluate`), the
  `pan_to_crep` port (`compile_prog_correct`), fragment and procedure lowering to a `Region`, and
  four backends of one `Region`: Fp61 word descriptor, Fp61 bit descriptor, GF(2) gate rows,
  WPRG (`compileWordRegion`). [Inv §3.2]
- **Where**: `PZ/Pancake/` (30 files, 9,192 lines), `PZ/Compile/` (28 files, 21,242 lines) [R wc].
- **Layer**: compiler/frontend. **Lean**: `pan_sound_strong` (`PanSafe.lean:56`, single-function
  `PanSafe` programs, no run assumed), `pan_inline_sound`, `twistRam_sound`,
  `emitted_pan_sound(_strong)` [Inv]. These are about the Lean definitions whose artifacts Rust
  loads (WPRG, gates) [Inv].
- **Used by**: the Bushel compiler (1.8), the conservation kernel (1.12), M1/M2 gate rows. No Rust
  loads the Fp61 descriptors [Inv]. **Does not target sem_vm** [R: no `semWrap`].
- **Overlaps**: the unverified Rust Pancake frontend `dsig-hypergraph/src/pancake_catena_weld.rs`
  (59-bit words) [Inv]; `SemReg.compile` (1.2).
- **State**: small edits to `CallInline`, `TwistRam`, `AngelicCert` [R diff stat].

### 1.8 Bushel compiler (`BushelProg` → panLang → WPRG)

- **What**: verified compiler from a first-order one-operation language (`BExp`, `BBody`,
  `BushelProg` trees ending in `accept`/`reject`) to panLang and word circuits.
  [R] `PZ/Bushel/Compiler.lean:1-30`.
- **Layer**: compiler/frontend. **Lean**: `compileBushelProg_wprg_sound` (`:2044`, hypotheses
  `h : p.ok sg`, port encoding `hin`, clock bound `hcl`), `compileBushelProg_panSem_sound`,
  `compileBushelProg_fitsU32` [R `:20-30`].
- **Used by**: the tab escrow artifacts (1.11).
- **Overlaps**: `SemReg.compile` — two Lean compilers into `WordCircuit` with no bridge [I].

### 1.9 `panzk-xorand`: XOR-AND rows over GF(2) and their coprocessors

- **What**: R1CS over GF(2): row `k` defines `w(out_k) = A_k(w) B_k(w) + C_k(w)` for XOR forms;
  coprocessors prove all rows hold on a dsig-slab segment. [R] `panzk-xorand/src/lib.rs:1-36`.
- **Where**: `src/lib.rs` (`Circuit` `:296`, `XorAndCo` `:576`, embedded Lean `SHA256`
  circuit `:61`), `src/zk.rs` (`XorAndZkCo`), `src/simd.rs` (`SimdXorAndCo`, `B = 2^b` lanes of one
  circuit, verifier independent of `B`), `src/blake3.rs`, `src/chacha20.rs` (Rust-built circuits,
  `CircuitBuilder`) [R]. 5,949 lines.
- **Layer**: constraint format + relation/coprocessor. **Proof system**: dsig-slab over
  `GF(2^64)`/`GF(2^320)`.
- **Security/Lean**: `sha256_xorand_sound` (`PZ/Zkvm/Sha256XorAnd.lean`) for the SHA-256 circuit;
  `ShaOrder.shaCircuit_ordered` for row order (`PZ/Zkvm/ShaOrder.lean:1-28`). The two sum-checks
  and the rearrangement are "not proved in Lean" (`lib.rs:35-36`); the ZK mode's implication to
  `JointSpans` "is not mechanised" (`zk.rs:30-31`) [R]. BLAKE3 and ChaCha20/Poly1305 circuits have
  no Lean [I, Rust-built].
- **Used by** [R grep]: `panzk-passkey` (production through `dreggference-node` and
  `keygate-solana-policy`), `panzk-passkey-wasm`, M1/M2 (`bundle.rs`, `zk.rs`), app-glue,
  `panzk-voleith`, `hfhss/crates/witness-enc` (`src/xorand.rs`), an hfhss spike.
- **Overlaps**: `panzk-zktls` proves ChaCha20-Poly1305 on the *word* spine from Lean gadgets
  (1.17); the XOR-AND ChaCha20/Poly1305 here is a second, Rust-built circuit for the same cipher,
  used by app-glue [R imports `panzk-app-glue/src/lib.rs:31`].

### 1.10 `panzk-voleith`: VOLE-in-the-head + Quicksilver, and its 3-custodian variant

- **What**: ZK proof that an XOR-AND circuit is satisfied: VOLE commitments with MACs in
  `GF(2^320)`, a batched Quicksilver check, Fiat-Shamir in three rounds. `collab.rs`: the witness
  2-of-3 replicated-shared among three custodians with pair seeds, identifiable abort, same public
  verifier. [R] `panzk-voleith/src/lib.rs:1-60`, `collab.rs:1-30`.
- **Where**: `src/lib.rs` (`Params` `:144` with `faest_128s/f`, `everyday_80`, `qrom_s/f`
  `:166-199`; `prove` `:1064`, `verify` `:1285`, `prove_linked`/`verify_linked` `:1235-1269`,
  `simulate` `:1329`), `src/vole.rs`, `src/collab.rs` (`prove_collab` `:760`,
  `verify_collab` `:1212`). 4,989 lines.
- **Layer**: commitment+opening (a whole proof system). **Proof system**: VOLE-in-the-head over
  `GF(2^320)` MACs; no slab.
- **Security**: every round's RBR error ≤ `2^-B`, `B = 127` classical, `B = 265` QROM at `2^64`
  queries (`lib.rs:47-60`). Lean `PZ/Zkvm/VoleQsRbr.lean` (`Params.ok`), `VoleQs.lean`,
  `BinExtVole.lean`; the Rust doc says `Params::check` is "the same three conditions" [R].
- **Used by** [R grep]: `panzk-app-glue` (no production caller), `Z/zero_copy_parser.rs`
  (tests), `panzk-zkvm` tests/examples. `prove_linked` and `prove_collab` are called only from
  `panzk-voleith/tests/{linked,collab}.rs`. **No production caller.**
- **Overlaps**: `XorAndZkCo` on the ZK slab proves the same relation; the passkey moved from VOLE
  to it (`panzk/docs/PASSKEY.md:43`: "the VOLE-in-the-head mode ... was removed").
- **State**: unchanged.

### 1.11 Tab escrow step (`tab_step.wprog`, `tab_escrow.wprog`) — production step relation

- **What**: the Bushel tab escrow step made total (refusal reason in a cell), compiled by the
  Bushel compiler; the host computes every tab step by evaluating these bytes. [R]
  `PZ/Bushel/TabStepEmit.lean:1-18`; `Z/bushel_host.rs:1576-1600, 855-870`.
- **Where**: artifacts `panzk/crates/panzk-zkvm/artifacts/tab_step.wprog` (104,446 B, pinned
  `TAB_STEP_WPROG_SHA256`), `tab_escrow.wprog` (95,092 B); `tab_step` `:860`, `tab_decode` `:832`,
  `checked_tab_step_on` `:3247`. Emitted by `panzk-cycle-tab-emit`
  (`panzk/lean/PanZk/Zkvm/CycleTabEmit.lean`).
- **Layer**: program/statement. **Format**: WPRG. **Runs on**: W.
- **Lean**: `tab_step_circuit_refines` (`TabStepEmit.lean` [Inv `:290`]), `tabTotalStep_accepted`,
  via `compileBushelProg_wprg_sound`; artifact-level (Law #1 shape).
- **Used by**: `BushelHost` (production via `spined` → `dreggference-node` [Inv]).
- **On sem_vm**: needs a Bushel→`SemSrc` path (none exists; 1.2), 7 argument words + 12 cells
  (now expressible as carried inputs, but the hiding mode refuses carried inputs, `sem_vm.rs:2559`),
  a refusal in `status`/`ret0`, and Bushel's 400-bit `Digest50` hashing [I; convergence stage 5.2].

### 1.12 Conservation kernel (`conservation_k4.wprog`) — production, on chain

- **What**: fixed-shape (K=4) conservation of a turn's legs, written once as a pure word
  program, lowered by `lowerPanToRegion` and `compileWordRegion`. [R]
  `PZ/Layerless/WprgEmit.lean:1-12`.
- **Where**: `Z/layerless_spine.rs:79-85` (pinned `295bc340…`), emitter `layerless-conservation`.
- **Layer**: program/statement. **Format**: WPRG; proved with `ZkSlabProver` + `WordAndZkCo` in the
  spine [Inv]; also verified by the Solana verifier's WPRG reader
  (`dsig-solana-sbf/tests/svm_pq_zk_verifier.rs`) [Inv].
- **On sem_vm**: trivially a one-region book semantically, but the on-chain verifier reads WPRG,
  not `SVB5`; moving it buys nothing until an on-chain sem_vm verifier exists [I].

### 1.13 Lean-emitted `SLBC` statements in panzk (constraint format: dsig `SlabCircuit`)

`SLBC` v1 is dsig's `Dsig.Compiler.SlabCircuit` (AND rows, mul rows, `SelfShout` tables/reads,
public I/O); panzk emits these statements in it:

| statement | Lean | Rust consumer | notes |
|---|---|---|---|
| permuted conservation, 2K=8 legs | `PZ/Layerless/PermutedConservationSlab.lean` (SelfShout permutation + 128-bit scan) [R `:1-20`] | `Z/layerless_spine.rs:87-93` (production) | needs a multiset/permutation check sem_vm lacks [I] |
| prefix-spine climb `d=4` | `PZ/Bushel/PrefixSpineSlabEmit.lean` (hidden-depth climb, in-circuit TurboSHAKE256 `nodeHash`, domain `0x1F`, label `"PZK.UMEM.NODE/v1"`, 128-byte message) [R `:1-20`, `:47`] | `Z/prefix_umem_circuit.rs:44`; **on chain** via `dreggference-sdk` / `dreggference-wire` VK digest [Inv] | no `lean_exe` regenerates it (S-8 still open: no such command in `ZkvmEmit.lean`) [R] |
| salted cell op | `PZ/Bushel/SaltedLeafSlab.lean` (`cellOpLeg_sound`) [R] | `Z/bushel_host.rs:4600` | |
| residual membranes (3 shapes) | dsig `FutamuraSlabEmit` | `Z/residual_membrane.rs:557-561` | Rust specializer mirrors Lean by hand (C-10) [Inv] |
| zkHOL / ZkLean circuits | 1.14 | | |
| folded capability attenuation, pool spend `DRGPOOL4`, onion stamp `DRGSTMP2` | `PZ/Authmesh/{CapFold,PoolSpend,OnionStamp}SlabEmit.lean` [R headers] | `onion/crates/dregg-onion` (stamps) [R grep]; others no Rust grep hit [I] | outside the zkVM story |
| WebAuthn hashing + `authenticatorData` | `PZ/Passkey/WebAuthnSlab.lean` (`webauthn_slab_refines`) [R] | **none** [R grep] | the passkey runs on XOR-AND instead (1.19) |
| sorted-gap NFT lanes | `PZ/Zkvm/SortedGapNftSlabEmit.lean` | `dsig-sheetpan` [Inv] | |

- **Proof system**: dsig-slab `slab_circuit` (plain, hiding, or SLBZ compressed) [Inv].
- **Lean**: each has an artifact-level soundness theorem (`prefixSpineSlabCircuit_sound`,
  `cellOpTurn_sound`, ...) [Inv].

### 1.14 zkHOL (machine "H") and ZkLean (machine "L") — checker machines

- **What**: zkHOL proves a HOL primitive-rule DAG over a write-once arena + memo table, one SLBC
  circuit per DAG shape (`zkHolSlabCircuit_sat_implies_deriv`); ZkLean proves a Lean-kernel typing
  derivation over three write-once tables as uniform row blocks (`zkLeanSlabCircuit_sat_implies_
  hasType`). [Inv] `Z/zkhol.rs`, `zkhol_circuit.rs`, `zklean.rs`, `PZ/ZkHol/` (11 files, 5,914),
  `PZ/ZkLean/` (12 files, 7,266) [R wc].
- **Layer**: machine. **Format**: SLBC (+ `ZHSH` shape, `ZLPROG`/`ZLWIT`/`ZLPUB`). **Proof
  system**: dsig-slab.
- **Lean**: about the emitted circuits (`ZkHol/Slab*`, `ZkLean/{SlabDsl,SlabEmit,SlabWitness}`);
  `zkhol::check_dag` is a Rust transliteration of `ZkHol.checkDag` [Inv]. Rust lacks ZkLean's
  `statementOk`, so a verifier cannot admit a new statement [Inv].
- **Used by**: the upgrade floor (`floor_checker.rs`, `floor_hol.rs`) inside `spined`
  (`spined.rs` `:93, 956-1053`) [Inv]; artifacts pinned, emitter mains not `lean_exe`s
  (`panzk/lean/lakefile.toml` has 8 exes, none for ZkHol/ZkLean) [R].
- **Overlaps**: each other (two checker machines for proof-term checking), and sem_vm's
  lookup arena (convergence stage 5.5). The HOL upgrade-gate statement is authored in Rust
  with no theorem to `ZkLean/UpgradeFloor.lean` (C-11) [Inv].
- **State**: unchanged.

### 1.16 M3: app-glue compiler on VOLE (`panzk-app-glue`)

- **What**: a Rust surface AST (`GlueExp/GlueStmt/GlueProgram`) with `pub`/`sec`, angelic
  witnesses and typed coprocessor calls (`@sha256`, `@blake3`, `@chacha20_poly1305`, `@dfa`),
  compiled to one `panzk_xorand::Circuit`, proved by `panzk-voleith`. [R]
  `panzk-app-glue/src/lib.rs:1-20`; 2,181 lines.
- **Layer**: compiler/frontend. **Lean**: `PZ/Zkvm/AppGlue.lean` lowers a *different* AST to
  Pancake event steps (`angelic_witness_sound`); no theorem about the Rust compiler (V1-8)
  [Inv]. The wire-offset constants are restated as Rust `const fn`s "Lean-checked" by name
  (`lib.rs:40-60`) [R].
- **Used by**: re-exported by `panzk-zkvm`; tests and examples only (`angelic_cert.rs`,
  `zero_copy_parser.rs`) [Inv]. **No production caller.**
- **Overlaps**: the passkey's `glue_gen` (a second Rust lowering of Pancake glue into XOR-AND, 1.19).

### 1.17 zkTLS record proof (`panzk-zktls`, word spine)

- **What**: proves a TLS 1.3 ChaCha20-Poly1305 record opens under a hidden key (optionally with
  one public plaintext slice), or, in `session`, under a key derived in-proof from a hidden
  handshake secret by the RFC 8446 HKDF-SHA256 schedule (20 SHA-256 compressions). [R]
  `panzk-zktls/src/lib.rs:1-25`, `schedule_circuit.rs:1-15`, `key_schedule.rs:1-25`.
- **Where**: `src/lib.rs` (`prove_tls_record_word_spine`, pins `:353-387` for 9 WPRGs),
  `src/schedule_circuit.rs`, `src/session.rs`, `src/provenance.rs`, `src/http.rs`, `src/json.rs`.
  12,546 lines total.
- **Layer**: relation/statement composed by hand: `WordSystemComposer` (`lib.rs:800`) stitches
  Lean gadgets with `WordAndZkCo` + `IntMulZkCo` + `WiringZk` [R imports `:36-44`].
- **Proof system**: dsig ZK slab over `GF(2^64)`, `BinZkProfile::Standard128` or `Everyday80`.
- **Lean**: per-gadget soundness about the emitted bytes: `chacha20Otk_sound`,
  `chacha20EncBlock_sound`, `poly1305Step0_sound`, `poly1305_mod1305_step_sound`,
  `poly1305Finalize_sound` (`PZ/ZkTls/ChaChaPolyEmit.lean:1-25`), `sha256Compress_sound`
  (= `Passkey.Sha256Slab.compressRows_sound`), `xor3_sound` (`HkdfSha256Emit.lean:1-24`),
  `jsonStringByte_sound`, `http11HeaderValueByte_sound`. Not in Lean: how gadgets chain, which
  words are public, the SHA-256→ChaCha20 byte-order wiring ("That wiring is `panzk-zktls`'s
  `key_schedule` module", `HkdfSha256Emit.lean:22-24`) [R].
- **Emission**: only the five ChaCha/Poly gadgets have an emitter command
  (`zktls-chacha-poly-artifacts`, `ZkvmEmit.lean:68-71, 237`); `sha256_compress`, `xor3`,
  `json_string_byte`, `http11_header_value_byte` have Lean emit functions but no `lean_exe`
  command [R grep]; `artifacts/SHA256SUMS` is the only pin list.
- **Used by**: `Z/zktls_oracle.rs` (Bushel caveats) [Inv]; `panzk-zkvm` is its only crate
  dependent [R].
- **Overlaps**: XOR-AND ChaCha20/Poly1305 in `panzk-xorand` (Rust-built). Structurally a
  hand-assembled multi-region word program, i.e. what sem_vm does generically [I].

### 1.18 zkTLS host protocols: provenance, session notary, threshold notary, dealerless handshake

- **What**: `provenance`: an ML-DSA-44 co-signing proxy's attestation of a record bound into the
  proof's statement; `session`: a notary checks the certificate flight under the opened `SHTS` and
  signs record digests; `threshold_notary`: `(t, n)` deferred decryption, handshake secret
  Shamir-shared over `GF(2^8)`; `distributed_handshake`: dealerless `X25519MLKEM768` among the
  seats, on `mpc_circuit` (GMW with Beaver triples) and `mpc_ot` (ML-KEM base OT, IKNP extension,
  Gilboa). [R module headers]
- **Layer**: host protocol (+ `substrate (FHE/MPC/other)` for `mpc_*`).
- **Security**: MPC layers passive-secure only (`mpc_ot.rs` header "against a passive
  (honest-but-curious) adversary"; `mpc_circuit.rs` "A seat that deviates can flip any wire") [R].
- **Lean**: `PZ/Bushel/ZkTlsProvenance.lean` (`discharge_sound`) is a model over abstract `Prims`
  and pins a byte slice where Rust pins a JSON path (C-8) [Inv]. No Lean for the MPC.
- **Used by**: `zktls_oracle.rs` caveats in `BushelHost` [Inv].

### 1.19 ZK passkey (`panzk-passkey`): binary half + Circle-P256 + MAC link

- **What**: proves a WebAuthn L3 §7.2 assertion verifies for a public RP ID, challenge, origin
  and a key commitment (`PanZk.Passkey.Relation.verifies`). [R] `panzk-passkey/src/lib.rs:1-12`.
- **Where**: `src/zk_passkey.rs` (`ZkPasskeySystem`, `PasskeyProfile::{Standard128,Everyday80}`),
  `src/binary_half.rs` (one XOR-AND instance: lowered glue, SHA-256s, prefix-folded
  clientDataJSON DFA), `src/glue_gen.rs`, `src/cdj_xorand.rs`, `src/mac.rs`, `src/statement.rs`,
  `src/schedule.rs`. 7,413 lines.
- **Layer**: host protocol composing two proofs. **Proof systems**: binary half on the dsig ZK
  slab (`XorAndZkCo` + a batched linear co, "the only engine"); P-256 ECDSA by
  `dsig-sidecar`'s linked mode (`P256Linked`, the Lean-emitted circuit `Dsig.Sidecar.P256.circuit`
  under Circle-BaseFold + ZK Quad-GKR over `F_{p256}`; 83,319 B at `Everyday80`, 160,217 B at
  `Standard128`, 17b6a1a33); linked by a 3-repetition `GF(2^128)` Frigo-shelat MAC over the 768
  interface bits `(qx, qy, e)` (`mac.rs:1-25`;
  `const _: () = assert!(dsig_sidecar::mac_link::REPS == mac::REPS)` `zk_passkey.rs:48`).
- **Formats**: XOR-AND text; `cdj_dfa.dsig.cbor` (a `PiopDescriptor`); `.schedule`. Rust
  `glue_gen` regenerates the glue circuit for any shape "mirroring" `PanZk.Passkey.Program`; the
  Lean-emitted `glue_{132,241}_131.xorand.gz` are used only by a test that compares inputs count
  and 8 random evaluations (`glue_gen.rs:1197-1215`) [R].
- **Lean**: `GlueSound.glue_sound`, `Final.passkey_sound_final`, `ClientDataDfaSound`,
  `DfaXorAnd.dfaCircuitPrefixFolded_sound`, `MacLink.mac_reps_sound`/`mac_reps_hiding`, composed
  in `ZkPasskeySound.zk_passkey_sound` / `zk_passkey_rbr_sound_qromS`. **Drift [R]**: the
  composed RBR theorem is about a *VOLE-in-the-head* binary half (`ZkPasskeyParams.vole :
  VoleQsRbr.Params`, `deployedQromS := ⟨VoleQsRbr.qromS, MacLink.REPS, 128⟩`,
  `PZ/Passkey/ZkPasskeySound.lean:205-219`; its composition with a WHIR P-256 opening through
  `JointWhirP256` was deleted with the linked `F_p` descriptor in b606afdc2), while the Rust has no
  VOLE dependency (`panzk-passkey/Cargo.toml`) and uses ZK-Ligero on the slab and the sidecar's
  linked P-256 proof. The Lean composition no longer describes the
  deployed system. Also `lib.rs:1` calls the crate "on the semantic zkVM", meaning the
  `SEMANTIC_ZKVM.md` design (M1 lineage), not `sem_vm`.
- **Used by**: **production**: `dreggference-node` (`src/channel.rs:47-51`, `http_node.rs:6402`),
  `keygate-solana-policy` (`src/passkey.rs:52-61`), `panzk-passkey-wasm` [R].

### 1.20 Passkey delegation `DRGDEL02` and the browser build (`panzk-passkey-wasm`)

- **What**: binds a session key `pk_chan`, epoch and channel scope `(channel_id, spend_cap,
  expiry_epoch)` to a per-tab blinded credential commitment through the passkey proof's challenge;
  the wasm crate exposes register/prove/verify/pack over a linear-memory ABI and derives vault,
  wrap, index and latch keys from the WebAuthn `prf` output, emitting `dregg-tab` PayWord ticks.
  [R] `panzk-passkey/src/delegation.rs:1-22`, `panzk-passkey-wasm/src/{lib,chan}.rs` headers.
- **Layer**: host protocol. **Lean**: `PZ/Passkey/Delegation.lean`
  (`passkey_channel_delegation_sound`, `_rbr_sound_qromS`, composing the VOLE-based
  `zk_passkey_rbr_sound_qromS`, so it inherits the drift above) [R `:1-28`].
- **Used by**: `dreggference-node`, `keygate-solana-policy` [R]; `panzk-passkey-vectors` generates
  the test vectors from passkey-rs (`main.rs` header) [R].

### 1.21 Bushel host, layerless spine, `spined`, receipts (host protocols)

- **What**: `BushelHost` (class objects, tab escrows, journal, authority, migration, capability
  table, PayWord vouchers, co-receipts, zkTLS/zkML caveats), `LayerlessSpineHost` (`apply_block`
  over 8 turn-proof arms, nullifiers, MMR, DPWT), the `panzk-spined` daemon wrapping both, and
  `co_receipt`, `agent_continuation`, `dark_batch`, `commons_mind`, `zkml_oracle`. [Inv §2.3-2.5]
- **Layer**: host protocol. **Step relations that run as Lean artifacts** [Inv, spot-checked]:
  the tab step (1.11), the conservation kernel and the permuted conservation (1.12, 1.13), the
  salted cell op, the prefix-spine climb, the residual membranes, the sorted-gap NFT lanes in
  `dsig-sheetpan`. Everything else is hand-written Rust mirroring Lean models
  (`Bushel/{Authmesh,Meta,Spec,CapGraph,PrefixUmem,UmemPcm,CoReceipt,AgentContinuation,...}`,
  `Layerless/{SpineTransition,DpwtForkChoice,Mmr}`), or has no Lean.
- **Used by**: `dreggference-node/src/settlement.rs` (3 `panzk_zkvm::` uses) [R grep].
- **State**: drift B-1, B-2, S-1, S-2, C-1 fixed on 12-10 (`DRIFT_LEDGER.md` summary) [R].

### 1.22 Lean machine models with no artifact consumer

- `PZ/Zkvm/ActivationChannel.lean` (two-channel call/return, unique call ids): superseded for
  sem_vm by `ExecLookup` (which still imports it for `tooth_duplicate_callId_forges_return`)
  [R `ExecLookup.lean:1, 42-45`].
- `PZ/Zkvm/TotalFuel.lean` (`ExecOutcome`, `settleRoot`, `word_compile_total_sound`): same atomic
  revert as sem_vm's entry circuit, no Rust consumer, imported only by
  `HolMeta/CompilerBridge.lean` [R grep].
- `PZ/Zkvm/{Events,GuardedEvents}` (basis of M1/M2/AppGlue), `ZeroCopyParser`, `CodecGlue`,
  `Compile/AngelicCert` (programs never emitted to Rust; V1-4..7) [Inv].
- Bushel spec layer with no Rust (`IdealVatWorld`, `RefinementContract`, `VatProofs/*`,
  `CoreCalculus`, `SurfaceSyntax`, `TabRefinement`, `SpineBridge`, `CompiledFloor`, ...) [Inv].

---

## 2. Composition

- **`SemReg.compile` → `sem_vm.rs`**: hands `SVB5` bytes (per region: WPRG circuit, record
  words, effects, ports by kind, slot base, `BXPR` field system) and `SVE1` entry layouts;
  Rust checks shape only (`from_lean_book_bytes`, `sem_vm.rs:1437`). Seam: the 15 SHA-256 pins
  (`:204-262`), with no emitter `--check` (V2-12) [R].
- **sem_vm ↔ dsig-slab**: each port kind is a dsig-slab coprocessor whose acceptance must give
  `book_sound`'s hypotheses: `PointerLinkCo` → `hLook`/`hArena`/`hLookHash`; `AdjacentLinkCo` →
  `AdjFact`; `AlignedLinkCo` → `AlignedFact`; `KeccakSponge1BlockCo`/`KeccakCo` → the `sponge`
  relation is Keccak; `RaggedSimdWordAndCo` → `circuit.Sat`; `SimdBinExtMulCo` → `FieldSat`.
  The Lean for the link coprocessors is per protocol (`PortChecks`, `PointerLinkSound`); the
  assembly "verifier accepts ⇒ all hypotheses" is not one theorem [I].
- **sem_vm `ExecLookup` part geometry ↔ Rust placement**: `exec_port_reads_lane`'s `hcov`
  (each part has exactly `2^lv` entries) is a fact about Rust's `exec_parts`, restored on 12-11
  after `tooth_unconstrained_lane_forges` showed the hiding mode violated it (`ExecLookup.lean:
  46-70`) [R]. Nothing checks it mechanically; a Rust layout change re-opens it [I].
- **`book_sound`'s `heap` ↔ the statement**: the heap is universally chosen; `pre_root` and
  `initial_arena` are not bound (V2-8). Weak seam: the Lean theorem is as strong as the circuit,
  and both are "for some heap" [R `sem_vm.rs:34-40`].
- **Bushel compiler → W → `BushelHost`**: `compileBushelProg_wprg_sound` → `tab_step.wprog` →
  `TabStepCircuit::run` (`bushel_host.rs:1650`) → `tab_decode` (`:832`). Port layout constant
  `TAB_STEP_NVARS = 22` is restated in Rust from `tabStepSrc.L.nvars` (`:1584-1586`) [R].
- **Pancake compiler → conservation kernel → spine and Solana**: one WPRG read by two readers
  (`dsig-slab/word_ops.rs`, `dsig-solana-wire/src/wprg.rs`) [Inv]; only the slab reader has
  Lean-evaluated vectors [Inv, convergence stage 0].
- **Lean SLBC statements → `slab_circuit`** (permuted conservation, prefix spine, salted cell op,
  membranes, zkHOL/ZkLean): pinned bytes; prefix spine's bytes also pinned on chain by VK digest in
  `dreggference-wire` [Inv].
- **zkTLS gadgets → `WordSystemComposer` + `WiringZk`**: Lean gives per-gadget soundness; the
  chaining (20 SHA-256 embeddings, byte-order bridges to ChaCha20 key words) is Rust only
  (`schedule_circuit.rs`) [R].
- **Passkey binary half ↔ Circle-P256**: the 768 interface bits as six `GF(2^128)` blocks;
  MAC challenge drawn after both commitments; `REPS` agreed by a compile-time assert
  (`zk_passkey.rs:43`) [R]. The Lean composition of this seam (`ZkPasskeySound`) is stated for a
  VOLE binary half [R].
- **Passkey → dreggference/keygate**: `DelegationBundle` (`DRGDEL02`) and `PasskeyProfile`
  imported; `dreggference-wire/src/anon_pool.rs:348` claims bit-identity with
  `panzk_passkey::statement::spend_ticket_nonce` by comment only [R].
- **panzk-xorand → hfhss witness encryption**: `hfhss/crates/witness-enc/src/xorand.rs` consumes
  the XOR-AND circuit format [R grep]; outside this area.
- **Hash conventions that must agree**: sem_vm's `digest50_climb` book hashes `left50 ‖ right50`
  (100 bytes) with domain `0x1B` and no label (`SemVmRegionsEmit.lean:3008-3049`); the prefix-umem
  node hash is domain `0x1F` over `"PZK.UMEM.NODE/v1" ++` 112 bytes (`PrefixSpineSlabEmit.lean:
  6-8`). The book is therefore a demonstration of the shape, not a drop-in verifier of any
  deployed `Digest50` tree [R both; I on intent].

---

## 3. Observations

1. **The passkey's composed Lean proof describes a system that no longer exists.**
   `ZkPasskeySound.zk_passkey_rbr_sound_qromS` and `Delegation.passkey_channel_delegation_
   rbr_sound_qromS` take VOLE-in-the-head parameters and a WHIR P-256 schedule
   (`ZkPasskeySound.lean:205-219`, `:4`); the shipped passkey proves its binary half with
   `XorAndZkCo` on ZK-Ligero and P-256 with Circle-P256 (`PASSKEY.md:28-43`), with no VOLE
   dependency. This is the production ZK path (dreggference-node, keygate) [R both]. The
   per-piece theorems (glue, DFA, MAC) still apply; the RBR accounting and the composition do not.
2. **sem_vm is now the best-grounded machine but still has no caller and a hiding gap.**
   Stage 1 of the convergence plan is done (`SemVmRefine.book_sound`, `ExecLookup`,
   `PortChecks`, `SemVmFuelDescent`), the tape is gone (V2-3/V2-5 closed), calls need no ids
   (V2-6 superseded). But every 12-11 feature (field rows, adjacent and aligned ports, carried
   inputs) is refused by the hiding mode (`sem_vm.rs:2552-2561`), and the transparent modes are on
   the Law-1 hazard list. No production statement can move until the hiding mode catches up [R].
3. **Two Lean compilers into `WordCircuit`, no bridge.** Production step relations (tab step,
   conservation kernel) come from `compileWordRegion` via panLang; sem_vm regions come only from
   `SemReg.compile` over `SemSrc`, every book hand-written in `SP`. The convergence plan's
   `semWrap`/`decodeSemBook` do not exist [R grep]. Until a Pancake/Bushel → `SemSrc` (or
   WordCircuit → region) path exists, "the Pancake compiler targets sem_vm" is a plan [I].
4. **Redundant machines** [I from R/Inv]: M1 (superseded by M2 on the same program), M2 (no
   production caller; sem_vm is its designated successor), M3 app-glue + `panzk-voleith` (no
   production caller; VOLE removed from the passkey; `prove_linked`/`prove_collab` tests only),
   `ActivationChannel` and `TotalFuel` (superseded models). zkHOL and ZkLean overlap as proof-term
   checkers. W is load-bearing (tab step) and is sem_vm-with-one-region.
5. **Two WPRG encodings, both now Lean-emitted.** `ChaChaPolyEmit` emits the Rust "CSR" variant
   with its own `ExtShiftOp` (lane rotations); `WordCompile.ShiftOp` has 8 constructors and no
   lane rotation [R]. The WPRG roundtrip theorem covers only one encoding; V2-9 and V2-10 are
   still open and are now a Lean-side duplication too.
6. **Artifacts with no regenerate-and-compare path** [R]: sem_vm books/entries (no `--check`),
   `prefix_spine_d4.slbc` (on chain; no emitter command), zkHOL/ZkLean artifacts (emitter mains
   not `lean_exe`), four of nine zkTLS WPRGs (Lean emit functions, no command). The on-chain one
   is the riskiest.
7. **Hand-restated layout constants at seams** [R]: `TAB_STEP_NVARS = 22`
   (`bushel_host.rs:1584`), app-glue's "Lean-checked" wire-offset `const fn`s
   (`panzk-app-glue/src/lib.rs:40-60`), the passkey glue circuit regenerated in Rust and compared
   to the Lean artifact at two shapes by 8 random evaluations (`glue_gen.rs:1197-1215`), and
   `anon_pool.rs:348`'s bit-identity claim by comment.
8. **Three implementations of ChaCha20-Poly1305 in-circuit** [R]: zkTLS Lean word gadgets,
   `panzk-xorand/src/chacha20.rs` (Rust-built XOR-AND, used by app-glue), and the reference
   `panzk-zktls/src/aead.rs`. Two SHA-256 in-circuit forms: XOR-AND (`Sha256XorAnd`, passkey, M1/M2)
   and word rows (`Passkey.Sha256Slab.compressRows`, reused by zkTLS's `sha256_compress.wprog`
   and by `WebAuthnSlab`, which has no Rust consumer).
9. **zkTLS is a hand-built multi-region word program.** It composes Lean gadgets with
   `WordSystemComposer` and Rust wiring; sem_vm (regions + `IntMul` + wiring + hash) is the
   generic form of that, but sem_vm's hash ports are Keccak-only and its hiding mode lacks the new
   ports, so zkTLS cannot move today [I].
10. **What each production step relation needs to run on sem_vm** [I]: tab step: a Bushel →
    `SemSrc` route, carried inputs in hiding mode, a refusal status, 400-bit `Digest50` hashing;
    conservation kernel: nothing semantically, but the on-chain reader speaks WPRG, so keep it;
    permuted conservation: a multiset/permutation argument (sem_vm has one-way lookups only);
    prefix-spine climb: the `digest50_climb` shape exists but with a different node-hash convention,
    and the on-chain rail is SLBC; zkHOL: a permutation check for distinct views; ZkLean: records
    of 4/10/17 words (now possible as carried inputs, transparent only); passkey and XOR-AND
    circuits: not a fit (bit-level), keep on `XorAndZkCo`.
11. **Stale docs** [R]: `sem_vm.rs:336` "SVB3 Book Loader" (magic `SVB5`); "the seven books" in
    `SemVmFuelDescent.lean` and `SemVmRefine.books_sound` (13 books); `SEMANTIC_ZKVM.md` never
    mentions `sem_vm`, and `panzk-passkey/src/lib.rs:1` uses "semantic zkVM" for the older design;
    `ZKVM_INVENTORY.md` V2-1 (`compileSemRegion`) is resolved in the module doc but still listed.

## 4. Not reached

`PZ/HolMeta/` (63 files), `PZ/OpenTheory/`, `PZ/Tactics/`; proof bodies of `PZ/Compile`,
`PZ/Pancake`, most of `PZ/Bushel`, `PZ/ZkHol`, `PZ/ZkLean` (classification from the inventory);
`bushel_host.rs`/`layerless_spine.rs`/`co_receipt.rs` bodies beyond spot checks; whether the
Authmesh pool-spend and cap-fold SLBCs have Rust consumers outside `onion`; the security
accounting of sem_vm's profiles (none found in the crate); `panzk-passkey-wasm/src/chan.rs` body.
