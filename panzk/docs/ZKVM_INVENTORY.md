# panzk-zkvm inventory

What every module of `panzk/crates/panzk-zkvm` is, which machine it runs on, what proves it, who
calls it, and what Lean stands behind it. The companion plan is
[`ZKVM_CONVERGENCE.md`](ZKVM_CONVERGENCE.md).

Tree: `main` at `378e9590` (2026-12-09), with other agents editing `sem_vm.rs` and
`pointer_link*.rs` while this was read, so `sem_vm.rs` line numbers can be off by a few lines
(the file went from 3,749 to 3,755 lines during the reading). Paths are relative to the
workshop root; `src/` means `panzk/crates/panzk-zkvm/src/`, `PZ/` means `panzk/lean/PanZk/`.

Tags: **[R]** read in the file at the cited line; **[I]** inferred from what was read. Rust files
were read whole (test modules by test name). Lean definitional files were read whole; Lean proof
files by their statements.

Classes: **machine** (an execution model), **frontend** (compiles into a machine),
**application** (a program or statement on a machine, or a protocol built from proofs),
**infrastructure**, **experiment** (research construction with no production caller).

## 1. Main finding

The crate is not one zkVM. It holds **four program machines**, **two checker machines**, and a
shared single-region word runtime, plus two large host protocols that are not machines at all:

| id | machine | where | status |
|---|---|---|---|
| M1 | `System` slice: one hard-coded program (`sliceK`), GF(2) gate rows or XOR-AND rows, Twist RAM, SHA-256, Rust-authored wiring | `src/lib.rs`, `program.rs`, `zk.rs` | superseded by M2 on the same program [R] (`panzk/docs/SEMANTIC_ZKVM.md:713-717`) |
| M2 | `CompiledZkvmProgram`: general `.sexp` programs from Lean `ProgramBundle` (`.wiring/.gates/.xorand/.pnk`) | `src/bundle.rs:47-1397` | no production caller [R] |
| M3 | app-glue on VOLE-in-the-head: a Rust compiler from a Rust AST to one XOR-AND circuit, proved by `panzk-voleith` (not on the slab) | `panzk/crates/panzk-app-glue/src/lib.rs`, re-exported as `panzk_zkvm::app_glue` (`src/lib.rs:68-70`) | no production caller [R] |
| W | WPRG word bundle: one Lean-emitted `WordCompile.WordCircuit` per statement, `WordAndCo` + `IntMulCo` + `Wiring` | `src/bundle.rs:1400-2235`, `simd_jit.rs` | **production**: the Bushel tab escrow (`src/bushel_host.rs:81-83, 1601-1745`) [R] |
| V2 | `sem_vm`: a book of Lean-authored word regions linked by an exec channel (calls, fuel) and pointer links (arena, hash table) | `src/sem_vm.rs` | no production caller; its transparent modes are on the `slab_law1_ast_gate.rs:348-364` hazard list [R] |
| H | zkHOL: per-shape slab circuit checking a HOL primitive-rule DAG over a write-once arena + memo table | `src/zkhol.rs`, `zkhol_circuit.rs`, `floor_hol.rs` | experiment; used by the upgrade floor [R] |
| L | ZkLean: uniform row blocks checking a Lean kernel typing derivation over three write-once tables | `src/zklean.rs`, `floor_checker.rs` | experiment; used by the upgrade floor and `spined` config [R] |

Everything else is either a **statement compiled to its own slab circuit** (SLBC: residual
membranes, blinded legs, permuted conservation, prefix spine, salted cell op) or a **host
protocol in Rust** that verifies such proofs: `BushelHost` (8.5k lines) and
`LayerlessSpineHost` (5.8k lines), with `spined` as the daemon around both.

The core, by what the code shares [I]: **`WordCompile.WordCircuit` / WPRG** is the one constraint
format that the verified Pancake compiler (`compileWordRegion`), the Bushel compiler
(`compileBushelProg_wprg_sound`), the layerless conservation kernel (`conservation_k4.wprog`),
the W runtime and every `sem_vm` region all speak. `sem_vm` is the only machine with calls,
recursion, fuel, a memory and a hash table, so it is the machine the others would converge on.
But today it is the least grounded of the machines in Lean: its regions are Lean artifacts, its
execution semantics exists only in Rust (section 4, drift V2-5).

Counts of parallel ideas (section 5): 4 program machines + 2 checker machines; 5 Lean region IRs
plus a Rust one; 6 memory models in the compiler alone and 9 accumulator/memory shapes across the
spines; 8 state or receipt chains; 3 call strategies, 3 loop strategies, 3 fuel/outcome models;
3 Lean row-constraint DSLs; at least 6 copies of `ShiftOp` evaluation; 4 copies of the zero-copy
parser; 4 Merkle-verify programs.

## 2. Rust modules

Lines are total / before the first `#[cfg(test)]`.

### 2.1 The machines and their runtime

**`lib.rs`** (960) — M1. **machine** (legacy instance).
- [R] The vertical slice `sliceK k` (magic, length, payload, SHA-256, digest compare), statement
  `(base, digest)`, one `BinPcs` table (`lib.rs:1-50`, `System` `:209-221`, `prove_table_timed`
  `:811-876`, `verify_with` `:884-928`). Coprocessors: `CircuitCo` or `XorAndCo`, SHA-256 by
  `Backend::Fp` (dsig-realcrypto descriptor + BitZ) or `Backend::XorAnd` (`:159-175, 365-387`),
  `TwistCo` (`:388-404`), `Wiring` authored in Rust (`System::wiring` `:522-632`). Also hosts the
  module list (`:66-104`), `le_words` (`:142-145`, used by `panzk-voleith/examples/slice.rs:26`)
  and `lowering_mismatch` (`:934-954`, checks `.xorand` is `GatesXorAnd.lower` of `.gates`).
- Callers [R]: own tests/examples, `target_a.rs:422-499`, `panzk-voleith/examples/slice.rs`.
- Lean [R]: `binary_compile_sound` (`PZ/Zkvm/BinaryCompile.lean:142`), `lowerSat`,
  `binary_compile_sound_xorand` (`GatesXorAnd.lean:55,69`), `sha256_xorand_sound`
  (`Sha256XorAnd.lean:325`), `sliceK_sound` (`Slice.lean:100`): all about Lean models. The Rust
  wiring is unproved (`lib.rs:45-47` says so).

**`program.rs`** (185) — M1 infrastructure. [R] Hand restatement of `sliceK`'s variable numbering
(`reqVar = 12+i`, `respVar = 22+k+i`, `program.rs:111-119`) from `PZ/Zkvm/Slice.lean:35,38`; guarded
by `tests/slice.rs:80-107` (equality on honest runs).

**`zk.rs`** (275 / 244) — M1 hiding mode. **machine**. [R] `ZkSlabProver` with `XorAndZkCo`,
`TwistZkCo`, `WiringZk` (`zk.rs:68-242`). `twist_bytes` (`:46-52`) is byte-identical to
`bundle.rs:446-452`.

**`bundle.rs`** (2,335 / 2,237) — two unrelated halves.
- **M2 `CompiledZkvmProgram`** (`:47-1397`), **machine**. [R] Parses the Lean `WiringSpec` text
  (`:161-345`), loads `.gates` + `.xorand`, re-derives the bit-level `Wiring` in Rust from the spec
  (`wiring` `:702-915`, including SHA-256 padding/byte order/chaining `:784-834` and BLAKE3
  flags/counter/cv `:835-910`), computes the witness by a fixed-point iteration over gate
  evaluation, RAM replay and hash replay (`evaluate` `:945-1098`), proves plain (`:1120-1214`) or
  hiding (`:1257-1396`). Embedded bundles `slice_k4`, `kv_commit_blake3`, `merkle_update_sha256`
  (`:518-546`). Callers: `tests/bundles.rs`, `target_a.rs:976-1348`. Lean: `wiringSpec_sound`,
  `wiringSpec_xorand_sound` (`PZ/Zkvm/ProgramBundle.lean:1064,1273`), `program_run_eq_runF`
  (`:637`), about the Lean `WiringSpec.Holds` (`:743-781`), which the Rust `wiring()`
  re-implements by hand.
- **W `WordBundle`** (`:1400-2235`), **infrastructure**. [R] A `WordSystem` from WPRG bytes
  (`from_wprg_bytes` `:1565`), a Rust-authored `WordBundleSpec` (pub/sec/out words, 64x64->128
  `WordMulBinding`s, `:1421-1436`), witness by `simd_jit` (`:1757-1775`) or a topological solver
  (`:1777-1912`), plain and hiding proofs (`:1978-2235`), codec `WBP1`. Callers: **production**
  `bushel_host.rs:81-83, 1601-1745`; `sem_vm.rs:64` imports `WordMulBinding` and `INTMUL_OFF_*`.
  Lean: the WPRG is `WordCompile.encodeWordCircuitWprg` with roundtrip
  `decodeWordCircuitWprg_encode` (`PZ/Zkvm/WordCompile.lean:2812`) and meaning
  `word_region_eval` / `word_compile_sound` (`:2110, :2180`).

**`simd_jit.rs`** (1,550 / 1,407) — **infrastructure** (prover performance). [R]
`CompiledWordWitness` turns a `WordSystem` plus input words into a step tape by repeatedly finding
rows that define exactly one undefined word (`classify_row` `:171-299`, `compile` `:307-409`),
recognising XOR-linear, AND-XOR, add-carry chains (`:472-519`) and bit recurrences (`:522-570`);
scalar, portable 4-lane, AVX2 and NEON evaluators (`:573-1404`). It mirrors **no** Lean
evaluator: it inverts constraint rows, and Lean's completeness `word_region_complete`
(`WordCompile.lean:2142-2176`) is existential. Callers: `bundle.rs`, `sem_vm.rs` (prover path).

**`sem_vm.rs`** (3,755 / 3,682) — V2, **machine**. Read whole. Execution model [R]:
- *Book* `SemVmProgram { regions, hash_kind, root_mode }` (`sem_vm.rs:1153-1159`), loaded only
  from Lean-emitted `SVB1` bytes (`from_lean_book_bytes` `:1197-1541`); 7 embedded books and 6
  infrastructure WPRGs with SHA-256 pins (`:181-221`), artifacts under
  `panzk/crates/panzk-zkvm/artifacts/sem_vm/`.
- *Region*: a Lean `WordCircuit` (AND rows + `IntMul64Row`s) + port metadata + an untrusted body
  tape (`SemRegion` `:434-464`). Fixed ABI: inputs `en, call_id, arg0, arg1, fuel_in`, outputs
  `ret0, fuel_out, status` (`PZ/Zkvm/SemVmRegionsEmit.lean:1123-1160`).
- *Calls*: one exec channel of 8-word tuples `(region_id, call_id, arg0, arg1, fuel_in, ret0,
  fuel_out, status)` balanced by a grand product (`build_channel_ports` `:2388-2474`;
  `dsig-slab/src/channel.rs`). Native execution is the recursive interpreter `exec_region`
  (`:1691-2022`) with a global call-id counter (`:1626`, `:1970`).
- *Fuel*: each activation pays `cost >= 1`, out-of-fuel is a total outcome; outcomes
  `Ok | OutOfFuel | Trap` (`:82-86`); atomic revert at the entry,
  `settled_root = ok ? post_root : pre_root` (`entryCircuit`, `SemVmRegionsEmit.lean:742-794`).
- *Arena*: one committed segment of `2^log_k` words; cons cells at `(2p, 2p+1)`, hash records at
  `2p..2p+4` (`:1785-1871`). Every allocation and read is a lookup through a committed one-hot
  pointer (`PointerLinkCo` / `PointerLinkZkCo`, `:2188-2302`). There is no write: `ConsAlloc` and
  `HashAlloc` allocate an oracle pointer constrained only to `< 2^31` / `< 2^30`
  (`SemVmRegionsEmit.lean:1332-1333, 1363-1364`).
- *Hash table*: a sponge segment of one-block 64-byte Keccak-p instances (Keccak-256 or
  TurboSHAKE12); hash ports `(en, in[0..8], out[0..4])` are pointer lookups into its instance
  records (`:2254-2265`).
- *Modes*: transparent `BinPcs` (`SVM3`), OuterLab71 (`SVA3`), hiding `ZkSlabProver`, hiding oblivious
  (`CondSClkEnvelope`, fixed lanes per region) (`:67-75`, `:845-1013`, `:2852-3246`).
- Coprocessors: `RaggedSimdWordAndCo` (all active regions in one sum-check), `WordAndZkCo`,
  `ChannelCo`/`ChannelZkCo`, `PointerLinkCo`/`PointerLinkZkCo`, `KeccakSponge1BlockCo`,
  `IntMulCo`/`IntMulZkCo`, `Wiring`/`WiringZk` (`:43-62`).
- Callers [R]: `lib.rs:87`, `tests/sem_vm_v2.rs`, `examples/sem_vm_bus_profile.rs`, and the
  hazard list in `dsig-v2/crates/dsig-slab/tests/slab_law1_ast_gate.rs:348-364`. It is not
  mentioned in `SEMANTIC_ZKVM.md` or `dsig-v2/notes/theorem-chain.md`.
- Lean [R]: gadget lemmas (`add64Row_*_sound`, `sub64BorrowRow_sound`, `muxRow_sat_iff`,
  `SemVmRegionsEmit.lean:221-539`), `keccakSponge64_sound` (`:638`), `entryCircuit_sound`
  (`:815`), `SemReg.compile_epilogue_sound` (`:1510`), `SemReg.preamble_rows_sound` (`:1554`),
  `SemReg.subcall_fuel_descent_sound` (`:1600`), `leafTransformWordRegion_sound` (`:1985`). These
  are about the Lean definitions whose bytes Rust loads, but per gadget: no theorem says what a
  whole region computes, and none composes regions, the exec channel and the links into an
  execution semantics. The pointer link has no Lean (`dsig-v2/notes/pointer-link.md` section 5.1).
  `PZ/Zkvm/ActivationChannel.lean`'s `proc_activation_trace_sound` (`:468`) is about a different
  protocol (drift V2-6).

**`target_a.rs`** (1,374 / 1,350) — **experiment** (dual-target differential harness). [R] Compiles
Pancake with `cake --pancake` plus a C99 harness and compares with the proved run
(`verify_dual_target` `:422-499`, `verify_bundle_dual_target` `:1272-1348`). Four Pancake sources
are written as Rust string generators (`:58-96, 508-685`) with no Lean emitter; `compile_bundle`
(`:979-1053`) instead takes the Lean `.pnk` (`ProgramSexp.toPancake`). C SHA-256 is pasted three
times. All callers gated on `CAKE_BIN`.

**`wire.rs`** (193) — **infrastructure**. Bounded LE codec primitives; callers are the settlement
modules (`settlement_wire.rs:47`, `residual_membrane.rs:37`, `spined.rs:2003`), not v1. No Lean.

### 2.2 Frontends and program kits on M3

**`panzk-app-glue`** (separate crate, 2,181, re-exported) — **frontend** to M3. [R] Surface AST
(`GlueExp`, `GlueStmt`, `GlueProgram`, `G/src/lib.rs:170-269`), a Rust compiler to one
`panzk_xorand::Circuit` (`XorAndAssembler` `:456-750`, `compile` `:905-1532`), witness generator
(`:1599-1812`), codec glues (COSE, JWT, ChaCha20-Poly1305, `:1903-2181`). Lean `PZ/Zkvm/AppGlue.lean`
lowers a **different** AST to Pancake event steps (`:213-238`) and proves `angelic_witness_sound`
(`:733`) about that lowering; no theorem is about the compiler that runs (drift V1-8).

**`angelic_cert.rs`** (639) — **application** on M3. [R] `U256AddGlue`, `U256ModWitnessGlue`,
`FarkasCertGlue`, `MerkleVerifyGlue` (`:267-634`). Claims to mirror `PZ/Compile/AngelicCert.lean`
(`:3-17`), whose theorems are about Lean programs never emitted to Rust (drifts V1-4..7).
Callers: `tests/angelic_certs.rs`, `examples/zk_angelic_certs.rs`.

**`zero_copy_parser.rs`** (580 / 486) — **experiment**. [R] Host checkers (`slice_view_read`,
`verify_bijective_tlv`, `derive_der_skeleton`, `ShoutDfa`) and one M3 glue (`SliceViewGlue`
`:130-169`). No caller outside its unit tests. Lean `PZ/Zkvm/ZeroCopyParser.lean`
(`sliceView_sound`, `bijectiveTlv_sound`, `shoutDfa_sound`) is about the Lean functions. A twin
exists in dsig: `dsig-hypergraph/src/zero_copy_parser.rs` (575) mirroring
`dsig-v2/lean/Dsig/Compiler/ZeroCopyParser.lean` (760).

### 2.3 The Bushel host

**`bushel_host.rs`** (8,509 / 5,760) — **application** layer over a large **infrastructure** host;
not a machine. [R]
- A single-process interpreter of the Bushel protocol: class objects (`MetaState`), tab escrows, a
  hash-chained journal (`verify_log` `:2379`), authority (`AuthGrant`/`AuthCtx`, delegation chains,
  folded proofs, capability slots, third-party caveats, `:147-657`), ordering domains
  (`OrderingDomain::judge` `:682`), off-spine sessions (`:3263-3902`), two-phase migration
  (`activate_on_target` `:3944`), class turns under a method table (`accept_class_turn` `:3575`),
  sparse and salted Merkle objects (`:4287-4968`), bonded-cohort exits (`:5106-5296`), a capability
  table (`CapTable` `:5446-5757`), PayWord vouchers (`:2722-2973`), co-receipt acceptance (`:3440`,
  `:3674`), zkTLS and zkML caveats.
- The only step semantics that runs as a Lean artifact is the tab escrow: `tab_step` (`:860`)
  evaluates the pinned `tab_step.wprog` (`:1588-1591`) through the W runtime and decodes with
  `tab_decode` (`:832`); each call is re-run through `tab_escrow.wprog` and the host refuses on
  disagreement (`checked_tab_step_on` `:3241`). The hand transcription of `tabStep` survives only
  as a test oracle (`:6260`). Everything else is hand-written Rust.
- Proof systems used: W hiding proofs (off-spine steps `:1774-1825`, sparse ZK turns
  `:4159-4231`), `slab_circuit` SLBC (class turns `:1080, :3645`; `salted_cell_op.slbc` `:4594`),
  residual membranes, co-receipts, dark batch, oracle discharges.
- Callers: `spined.rs` (one per daemon, `:1183, :2296`), about 15 panzk-zkvm modules,
  `dreggference/crates/dreggference-node/src/settlement.rs:48` (wire types of `op_bond`/`pay_vault`
  only). No keygate or dsig caller.
- Lean: most of `PZ/Bushel/` is a model the Rust transcribes; the theorems about artifacts are
  `Compiler` (`compileBushelProg_wprg_sound`), `Translate`, `TabStepEmit`
  (`tab_step_circuit_refines`, `:290`) and `SaltedLeafSlab` (`cellOpTurn_sound`).

**`bushel_host/agent.rs`** (362) — **application**. Agent instances with a umem boundary;
delegates to `agent_continuation::verify_resume`. Lean: `PZ/Bushel/AgentContinuation.lean` (model).

**`bushel_host/identity.rs`** (223) — **infrastructure**. Content-addressed ids. No Lean.

**`bushel_host/op_bond.rs`** (982 / 660) — **application**. Operator bonds slashed by
`dreggference_wire::scan_slash` fraud proofs. No PanZk Lean.

**`bushel_host/pay_vault.rs`** (984 / 781) — **application**. `UserVault`/`PayChannel` on the host
ledger over `dregg_tab::vault` (shared with the Solana program). No PanZk Lean.

**`bushel_host/snapshot.rs`** (813) — **infrastructure**. `BUSHSNP4`/`5`/`6` codec.

**`bushel_cap_fold.rs`** (297 / 131) — **infrastructure** (authenticator plug-in, feature
`cap-fold`). ML-DSA-44 call tags and `panzk_zkvm::cap_fold` folded presentations as
`CallAuthority::Folded`.

### 2.4 Spines, chains and memories

**`layerless_spine.rs`** (5,795 / 3,352) — **application** (a chain on dsig-slab; host-level, not
a program on a machine). [R] `LayerlessSpineHost`, a full-node state machine over `NecessityState`.
`apply_block` (`:2553-3345`) verifies a `CheckpointBlock`: 8 turn-proof arms (`:1174-1189`),
nullifier batch insertion, MMR appends, era roll, mortal-ring eviction, DPWT checkpoint, sheetpan
cursor, staged then committed. Proof systems: `ZkSlabProver` + `WordAndZkCo` (`:1343-1403`),
`slab_circuit` (`:1600-1721`), `SLBZ` v2 via `dsig-compress` (`:1726-1763`), dsig-sheetpan
sorted-gap proofs, DPWT via `dark_pouw::chain`. Lean artifacts it interprets:
`conservation_k4.wprog` (pinned `:80-85`, also verified on chain in
`dsig-solana-sbf/tests/svm_pq_zk_verifier.rs:189-194`), `permuted_conservation_k4.slbc`
(`:88-93`). Lean models it mirrors: `PZ/Layerless/SpineTransition.lean` (`spineStep`),
`DpwtForkChoice.lean`, `Mmr.lean`, abstract over hashes and `verifyTurn`
(`SpineTransition.lean:521-541`).

**`layerless_spine/snapshot.rs`** (440) — **infrastructure**. `SPNSNAP2` codec that re-validates
every accumulator on load.

**`spined.rs`** (3,251 / 1,519), **`spined/snapshot.rs`** (107), **`bin/panzk-spined.rs`** (186) —
**infrastructure**. [R] The `panzk-spined` daemon: TCP framing, 18 opcodes, ML-DSA-44 keyring,
tag-chained journal `DRGSPNJ2`, snapshots, RPC client (`:2227-2466`), genesis. Wraps one
`LayerlessSpineHost` and one `BushelHost`. Caller: `dreggference-node/src/settlement.rs:48-53, 805`.
No Lean.

**`spine_forks.rs`** (198) — **application**, no caller outside its tests. `ForkTracker` over cloned
hosts with `prefers_fork`. Lean: `DpwtForkChoice.prefersChain` and its order lemmas
(`DpwtForkChoice.lean:858-884`).

**`spine_sheetpan.rs`** (303 / 272) — **application**. [R] `SheetpanCursor` and
`SpineSheetpanCheckpoint` (`SSC1`): one spine block's eternal nullifier insertions proved as
dsig-sheetpan blocks; a light client's check, explicitly not of turn validity (`:17-20`). Lean:
`PZ/Zkvm/SheetpanStepSound.lean` is about the dsig-sheetpan receipt step, not the cursor.

**`mmr.rs`** (308 / 208), **`mmr/snapshot.rs`** (11) — **infrastructure**. [R] TurboSHAKE256 MMR
for `tct_root`. Lean `PZ/Layerless/Mmr.lean` (`mmrVerify_sound`,
`mmrAppend_extends_witness_locally`) over abstract hashes; the Rust doc states the deliberate
representation reversal (`mmr.rs:10-17`).

**`prefix_umem.rs`** (902 / 783) — **infrastructure** (memory model). [R] `PrefixRadixUmem` with typed
leaves (RwTwistPage, RoShoutPage, ConfluentJoin, SaltedSparseMap, SealedRegion), an Iris-style
PCM (`pcm_op`, `sensory_core`, `reanchor_frame`), `BlindFrameSpine`. Branch hash equals Lean
`nodeHash` (`:366-369`). Lean `PZ/Bushel/PrefixUmem.lean`, `UmemPcm.lean` (86 theorems) are a
model; the PCM case analysis matches `pcmOp` clause for clause (`:431-460` vs
`UmemPcm.lean:106-125`).

**`prefix_umem_circuit.rs`** (472 / 295) — **application** (a statement on dsig-slab). [R] Fills the
witness of the Lean `prefixSpineSlabCircuit 4` and proves it with `slab_circuit`. The bytes
`descriptors/prefix_spine_d4.slbc` are the on-chain outbox rail
(`dreggference-sdk/src/spine_vault.rs:431`, VK digest in
`dreggference-wire/src/spine_outbox.rs:36-45`). Lean `prefixSpineSlabCircuit_sound`
(`PZ/Bushel/PrefixSpineSlabEmit.lean:228`) is about the emitted circuit.

**`catena_umem.rs`** (1,401 / 975) — **experiment**, no caller outside its tests. [R] Catena
open-hypergraph kernels mounted on `PrefixRadixUmem` prefixes (open / anchored / veiled pages),
`ContinualLearner`, `UmemTimeline`; proves over Fp61 with `dsig_hypergraph`, not on the slab. No
PanZk Lean.

### 2.5 Receipts, agents, applications, oracles

None of these runs on V2 or M1/M2 [R]: each proof is its own SLBC slab circuit, an Fp61 hypergraph
proof, or a proof from another crate.

**`co_receipt.rs`** (2,845 / 1,819) — **application**. [R] Two-party pending forms and `k`-party batch
clearing (`2 <= k <= 8`), composed from two `BlindedPortZk` legs (`:50-55, 137-155`), a residual
membrane fill and the conservation circuits (`:64-73, 1129-1142, 1716-1728`); outputs a
`TurnEnvelope`. Callers: `agent_continuation`, `dark_batch`, `settlement_wire`, `spined`,
`bushel_host`, `layerless_spine`. Lean `PZ/Bushel/CoReceipt.lean`: a model with abstract hashes
(`coReceipt_blind_assembly_sound_or_collision` `:257`,
`batchCoReceipt_conserves_and_zero_leakage` `:767`).

**`agent_continuation.rs`** (2,442 / 1,169) — **application**. [R] Agent tool calls as
capability-guarded continuations (`verify_resume` `:901-999`, `ToolCallTree` `:1135-1168`); tool
evidence checked by foreign verifiers (Fp61 kernel receipts, zkTLS, ML-DSA-44); agent RAM moves
along a Twist umem chain. Lean `PZ/Bushel/AgentContinuation.lean`: a model "of `verify_resume`"
(`:4`) over an abstract `World`.

**`commons_mind.rs`** (1,790 / 1,248) — **application** (host protocol, no proof of its own). Callers:
`prefix_umem.rs` only. Three Lean models of it: `PZ/Bushel/CommonsMindModel.lean`,
`PZ/Bushel/VatProofs/CommonsMindSimulation.lean`, and `veil/CommonsMind/*.lean`; none is about the
Rust, and the first disagrees with it (drift C-1..3).

**`residual_membrane.rs`** (1,500 / 1,302) — **frontend** + **infrastructure**. [R] A three-tier word
IR, a binding-time specializer, LCNF lowering and linearity check, TurboSHAKE commitment, witness
packer, `RSV1` vk codec; proves via `slab_circuit`. Only three membrane shapes are pinned
(`:556-561`); others return `UnsupportedResidualShape` unless the caller brings Lean bytes
(`:613-645, 1145`). The IR, specializer and evaluator are hand mirrors of
`dsig-v2/lean/Dsig/Compiler/FutamuraWordMembrane.lean` (`specializeMembraneExpr` `:1200-1270`); the
packer mirrors `FutamuraSlabEmit` (`:2652, :3754, :3832`).

**`settlement_wire.rs`** (1,598) — **infrastructure**. Canonical codecs (`ACR2`, `BCR2`, `CK41`,
`ZTL3`, `ZTS1`, `SPB1`, ...). Caller: `spined.rs`. No Lean.

**`dark_batch.rs`** (374 / 250) — **application**. [R] Binds a batch co-receipt's clearing vector to a
verified sealed uniform-price auction (`dsig_dark_coord::dark_fba::verify_encoded` `:207`). No Lean.

**`zkml_oracle.rs`** (932 / 447) — **application** (caveat verifier). Ternary Bonsai layer proofs over
Fp61/WHIR bound to a Twist `UmemBoundary`. No Lean.

**`zktls_oracle.rs`** (938 / 387) — **application** (caveat verifier). [R] `ZkTlsOracleCaveat`,
`ZkTlsSessionOracleCaveat` over `panzk-zktls` proofs. Lean `PZ/Bushel/ZkTlsProvenance.lean`
(`discharge_sound` `:207`) is a model over abstract `Prims`.

### 2.6 The HOL and Lean-kernel floor

**`zkhol.rs`** (1,449 / 1,399) — H, **experiment**. [R] HOL proof-DAG witness (arena nodes, memo rows,
steps), the checker `check_dag` (`:199-707`) and an honest prover `Builder` (`:720-1356`).
`check_dag` is a transliteration of `PanZk.ZkHol.checkDag` (`PZ/ZkHol/RuleCheck.lean:196`); it runs
only on the prover side as a pre-check (`zkhol_circuit.rs:817, 843`). `zkHolDag_sound_implies_deriv`
(`PZ/ZkHol/Soundness.lean:104`) is about the Lean checker.

**`zkhol_circuit.rs`** (1,024 / 854) — H, **experiment** (machine instance). [R] Computes the public
`Shape` of a DAG, fills the primary words, completes the rest by propagation over the circuit rows
(`solve` `:480-737`), proves with `slab_circuit` or SLBZ. The circuit is
`PanZk.ZkHol.Slab.zkHolSlabCircuit` per shape, pinned (`artifacts/zkhol_default.{zhsh,slbc}`); a new
DAG needs an offline Lean run (`:456-461`). Lean: `zkHolSlabCircuit_sat_implies_deriv`
(`PZ/ZkHol/SlabEmit.lean:295`), about the emitted circuit.

**`zklean.rs`** (860 / 674) — L, **experiment** (machine instance). [R] Parses Lean-emitted `ZLPROG`
row programs, `ZLWIT` tables, `ZLPUB` words; fills the word trace (`:489-517`); one
`UniformRowBlock` per table (levels 4 words, expressions 10, facts 17). The filler re-implements
the layout of `PZ/ZkLean/SlabDsl.lean` (`Place.base` `:181` ...) at `zklean.rs:362-395`. Lean:
`zkLeanSlabCircuit_sat_implies_hasType`. Rust has no `statementOk`, which a verifier needs to admit
a new statement (`zklean.rs:30-32`).

**`floor_checker.rs`** (540) — **infrastructure** (upgrade gating) over H and L. Decodes the code term
from public expression words, mirroring `PZ/ZkLean/Flat.lean` rows and `denE`
(`SlabEmit.lean:126`). Caller: `spined.rs` (`:93, 956-1053`).

**`floor_hol.rs`** (301 / 275) — **experiment** (application on H). [R] The Bushel upgrade gate of
`PZ/ZkLean/UpgradeFloor.lean` restated as a HOL case table authored in Rust (`:126-273`), with no
theorem relating it to `UpgradeFloor`.

### 2.7 Tests and examples

`tests/sem_vm_v2.rs` (V2 scenarios), `tests/slice.rs` and `zk_slice.rs` (M1 teeth),
`tests/bundles.rs` (M2), `tests/app_glue.rs` and `angelic_certs.rs` (M3; `angelic_certs.rs:178-195`
asserts generated Pancake *text* with `contains`, a source-grep test),
`tests/zklean_floor_upgrade.rs` (H and L floors end to end). Examples: `sem_vm_bus_profile.rs`
(the measurements of `dsig-v2/notes/pointer-link.md`), `slice.rs`, `zk_slice.rs`, `dual_target.rs`,
`zk_angelic_certs.rs`, `zk_jwt_or_cose_glue.rs`.

## 3. Lean modules

### 3.1 `PZ/Zkvm/`

| module | what [R] | about | consumed by | class |
|---|---|---|---|---|
| `SemVmRegionsEmit` (2,112) | `SemRegM` builder DSL (`:1095-1463`), `SemReg.compile` (`:1466`), entry circuits, Keccak sponge, 7 books (`:1634-1863`), `SVB1` encoder (`:1867-1951`) | the emitted artifacts, per gadget | `sem_vm.rs` | frontend (hand-driven) + application (books) |
| `WordCompile` (2,995) | `ShiftOp` (8 ctors), `WordCircuit`, `compileWordRegion` (`:1076`), `word_region_eval/complete`, `word_compile_sound`, WPRG codec + roundtrip | the artifact format | dsig-slab `word_ops.rs`, W, V2, Bushel | frontend + infrastructure |
| `TotalFuel` (1,004) | `ExecOutcome {ok,outOfFuel,trap}`, `settleRoot`, `word_compile_total_sound` (`:550`) | `compileWordCircuit` | no Rust | experiment |
| `ActivationChannel` (721) | char-2 LogUp unsoundness, grand-product channel soundness, `proc_activation_trace_sound` (`:468`), duplicate-call-id tooth (`:649`) | an abstract two-channel call/return model | cited by `pointer-link.md` only | machine model |
| `Events` (416), `GuardedEvents` (463) | `Step` pure/load/store/call, `execAll`, `run_sound`, `grun_sound` | effects-as-events model | basis of Slice, ProgramBundle, AppGlue | machine model |
| `Slice` (113) | `sliceK`, `sliceK_sound` | M1 program | `panzk-zkvm-emit`; restated in `program.rs` | application |
| `BinaryCircuit` (298), `BinaryCompile` (177), `GatesXorAnd` (78) | `GateRow`, `RowSat`, `binary_compile_sound`, XOR-AND lowering | GF(2) relation | `.gates` read by `dsig-slab/src/circuit.rs` (hand mirror, `theorem-chain.md` claim 1 link 5B) | infrastructure |
| `XorAnd` (336), `Sha256XorAnd` (338) | XOR-AND rows, SHA-256 circuit, `sha256_xorand_sound` | relation | `panzk-xorand` | infrastructure |
| `ProgramBundle` (1,599), `ProgramSexp` (558) | `ZkvmProgram`, `WiringSpec`, `wiringSpec_sound`, sexp codec, `toPancake` | M2 | `bundle.rs`, `target_a.rs` | machine spec + frontend |
| `AppGlue` (816), `CodecGlue` (1,184) | Lean glue AST lowered to `Step`s; COSE/JWT glue programs | M3 surface, as a model | nothing emitted | frontend model / application model |
| `ZeroCopyParser` (654) | parser kit as Lean functions | host functions | nothing emitted | experiment |
| `SortedGapNft` (1,167), `SortedGapNftSlabEmit` (962) | gap-leaf partition, `verifyBatchInsert`; gap lane circuits | model; artifacts | `layerless_spine.rs`, `dsig-sheetpan` | spec; application circuits |
| `SheetpanStepSound` (341), `ScopedSheetpan` (307), `StraightlineIvcReduction` (845) | straight-line IVC soundness for dsig-sheetpan, over one fixed query log | model of the verifier | dsig-sheetpan | infrastructure (proof) |
| `BinExtVole`, `VoleQs`, `VoleQsRbr`, `BinExtRecursion` (5,297 together) | `panzk-voleith` algebra, Quicksilver soundness and RBR errors, `BinExtMulCo` | models of M3's proof system | Passkey proofs | infrastructure (proof) |

### 3.2 `PZ/Compile/` and `PZ/Pancake/` (the verified Pancake compiler)

| module | what [R] | theorems | class |
|---|---|---|---|
| `Pancake/{Syntax,Machine,Vector,Pan,Crep,Sexp,Codec}` | panLang/crepLang ASTs, `Pan.evaluate` and `Crep.evaluate` (ports of HOL4 `panSem`/`crepSem`; shared memory returns `.error`), codecs | checked against HOL4 vectors by `panzk-pancake` (differential, 79 points) | infrastructure (source semantics) |
| `Pancake/Compile` + `CompileProof/*` | `compileToCrep` (port of `pan_to_crep`) | `compile_prog_correct` (`CompileProof.lean:108`), `SafeProg.entry_total` | frontend |
| `Compile/{Frag,FragSem,ToRegion,Correct,Recognize,FragCheck}` | `FStmt` fragment, `mexec`, `fragRegion` via `lowerPanToRegion` | `mexec_sound/complete`, `fragRegion_eval`, `compile_sound` (`Correct.lean:78`) | frontend |
| `Compile/{Proc,ProcSem,ProcToRegion,ProcCheck,ProcRecognize,PanEntry,PanCorrect}` | function bodies with `ret/brk/cnt/tick`, `entryRegion`, `panDescriptor` | `execEntry_sound`, `entryRegion_eval`, `pan_sound` (`PanCorrect.lean:89`) | frontend |
| `Compile/PanSafe` + `PanSafeTooth` | decidable `PanSafe` | **`pan_sound_strong`** (`PanSafe.lean:56`): no run assumed; `PanSafe` excludes calls, so single-function programs only | frontend proof |
| `Compile/CallInline` | acyclic fuel-bounded inlining | `pan_inline_sound` (`:2082`), still assumes `res ≠ some .Error` | frontend pass |
| `Compile/Subword` | byte/32-bit loads/stores lowered to words | `subword_sound`, `subword_twist_sound` | frontend pass |
| `Compile/TwistRam` | `RamEvent` ports, `twistRegion` (FStmt only) | `twistRam_sound` (`:2317`), `twistRam_binary_sound` (`:2346`), `twistRam_complete` | frontend pass + memory model |
| `Compile/AngelicCert` | u256, Farkas, Merkle programs | `farkas_twistRam_binary_sound`, `merkle_verify_angelic_sound` | application (models; never emitted to Rust) |
| `Compile/Artifact` + `Emit.lean` | `buildArtifact`, `buildPanArtifact` | `emitted_sound`, `emitted_pan_sound(_strong)` | infrastructure |

The compiler's `Region` has four proved backends [R]: Fp61 word descriptor (`compileRegion`), Fp61
bit descriptor (`compileRegionBit`), GF(2) gate rows (`regionGatesBit`, consumed by M1/M2), and
WPRG word circuits (`compileWordRegion`, consumed by W, the layerless spine and dsig-slab). No
Rust in the workshop loads the panzk Fp61 descriptors (`sha_msg.dsig.cbor` sits in
`panzk-zkvm/artifacts` with no loader) [R]. The Pancake compiler does not target `sem_vm`.

### 3.3 `PZ/Bushel/`, `PZ/Layerless/`, `PZ/ZkHol/`, `PZ/ZkLean/`

Covered with their Rust in sections 2.3-2.6. Summary of what is about artifacts Rust runs (Law #1
shape) versus models Rust transcribes:

- **About the artifacts**: `Bushel/{Compiler,Translate,ClockPad,CompiledExamples,TabStepEmit,
  SaltedLeafSlab,PrefixSpineSlabEmit}`, `Layerless/{WprgEmit,PermutedConservationSlab}`,
  `Zkvm/SortedGapNftSlabEmit`, `ZkHol/Slab*`, `ZkLean/{SlabDsl,SlabEmit,SlabWitness}`.
- **Models the Rust mirrors by hand**: `Bushel/{Authmesh,Meta,Spec,Modality,Examples,SparseCompile,
  Footprint,CapGraph,PrefixUmem,UmemPcm,CoReceipt,AgentContinuation,CommonsMindModel,
  ZkTlsProvenance}`, `Layerless/{SpineTransition,DpwtForkChoice,Mmr}`, `Zkvm/SortedGapNft`,
  `ZkHol/{Arena,SubstMemo,RuleCheck}` (for `zkhol::check_dag`).
- **Spec layer with no Rust counterpart**: `Bushel/{IdealVatWorld,RefinementContract,VatProofs/*,
  CoreCalculus,SurfaceSyntax,TabRefinement,SpineBridge,CompiledFloor,HolExport,HolDerivExport}`,
  `Layerless/{NecessityLaws,FarkasSlackness,ConservationKernel}`.
- Emitter mains `panzk/lean/{ZkHolSlabEmit,ZkLeanSlabEmit,ZkLeanUpgradeEmit}.lean` and
  `PrefixSpineSlabEmit.emitMain` are not `lean_exe` targets in `panzk/lean/lakefile.toml` [R], so
  their artifacts have no regenerate-and-compare path.

## 4. Drift register

Concrete places where the Rust and the Lean it mirrors (or the docs) disagree, both sides cited.
"Completeness" means honest proofs would fail; "soundness-relevant" means the Rust decides
something a Lean theorem is cited for.

### V2 (`sem_vm`)
- **V2-1** The Lean module doc advertises `compileSemRegion`, `compileSemRegion_preamble_sound`,
  `compileSemRegion_epilogue_sound`, `compileSemRegion_subcall_fuel_descent`
  (`SemVmRegionsEmit.lean:22-28`). No definition of that name exists anywhere in the workshop
  (grep); the compiler is `SemReg.compile` (`:1466`) and the theorems are `SemReg.*` (`:1510,
  :1554, :1600`).
- **V2-2** `dsig-v2/notes/pointer-link.md:158-160` lists the `port_bridge_{3,13}.wprog` emission as
  open; the Lean already removed it (`SemVmRegionsEmit.lean:543-545`, `allInfraWprgArtifacts` has 6
  entries `:1954-1960`). Doc drift.
- **V2-3** Preamble slots 6..11 are hard-coded twice in Rust (`sem_vm.rs:1724-1730`, comment says
  "words 6..12"; and `:495-500`) to match `SemReg.initState` (`SemVmRegionsEmit.lean:1130-1135`).
  `SVB1` carries the other port positions (`:1926-1929`) but not these. Completeness.
  *2026-12-11: gone. Rust no longer writes preamble words; it solves the emitted rows in stages
  (`SVB2`, `SemRegion::run_lane`).*
- **V2-4** Entry circuit layout (`w_en=0 .. w_settled_root=17..20`, `w_fuel_envelope=21`, ...)
  duplicated in Rust (`sem_vm.rs:676-698`) from `entryW*` (`SemVmRegionsEmit.lean:702-731`); the
  entry `.wprog` carries no port metadata. Completeness.
  *2026-12-11: gone. Lean emits the entry circuit with its layout and ports (`SVE1`,
  `encodeSemEntry`, `entry_ports_sound`) and each region's exec, arena and hash ports (`SVB3`,
  `compile_ports_sound`); Rust loads them and checks their shape.*
- **V2-5** The body tape has no Lean semantics (`SemBodyOp` is "untrusted native witness-evaluator
  tape", `SemVmRegionsEmit.lean:1013`). Its meaning exists only in Rust, twice: `exec_region`
  (`sem_vm.rs:1733-2021`) and the `en = 0` padding interpreter (`:502-603`), whose disabled-case
  values must coincide with the constraints (e.g. `ConsAlloc` disabled at `:532-538` and again
  `:1800-1804`). The public statement's `ret0`, `fuel_out`, `outcome` come from this interpreter.
  Completeness for the circuit; but it is the only definition of what a book means.
  *2026-12-11: the tape is gone. A book is a Lean source program (`SemSrc`, `SOp`) compiled by
  `SemReg.compile`; Rust runs a lane by solving the emitted rows between the effects the book
  lists, with each disabled effect's values fixed by Lean (`SemReg.compile_disabled`). `SemVmRefine.evalSrc` gives a source
  program its meaning and `compile_refines` proves every satisfying assignment is an evaluation;
  `book_sound` is the end-to-end statement, with the exec link, the heap and the sponge as its
  only hypotheses.*
- **V2-6** `ActivationChannel.lean` models two channels (Call, Return), one argument, strict
  `fuelIn` descent, and assumes unique `(region, callId)` (`hUniqueId` `:477`;
  `tooth_duplicate_callId_forges_return` `:649` shows the attack without it). Rust uses one channel
  of 8-tuples (`sem_vm.rs:2398-2470`) and `call_id` is an unconstrained oracle in the circuit
  (*2026-12-11: there is no `call_id`; calls are lookups of the 8-word record
  `(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)`, `ExecLookup.exec_lookup_sound`*)
  (`SemVmRegionsEmit.lean:1429`); only the honest prover's counter makes it unique
  (`sem_vm.rs:1970`). Soundness-relevant: the hypothesis of the only Lean call theorem is not
  discharged by the shipped circuit. [I] The merged 8-tuple makes a return swap need identical
  inputs, which is harmless if regions are functions of their inputs and the arena; that argument
  is written nowhere.
- **V2-7** `tests/sem_vm_v2.rs:5-14, 32, 81, 90` still describe a `SelfShoutCo` arena; it has been
  `PointerLinkCo` since 2026-12-09.
- **V2-8** "Write-once arena (`birth_idx == addr`)" (`sem_vm.rs:22-23`): no constraint relates
  allocation order to address; allocation pointers are oracles (`SemVmRegionsEmit.lean:1332,
  1363`) and the target is a plain committed table (`LinkTarget::words(arena, log_k)`,
  `sem_vm.rs:2252`). The arena, including `initial_arena` (`:1617`), is a free witness and is not
  bound to `pre_root` (the entry circuit uses `pre_root` only for the revert mux,
  `SemVmRegionsEmit.lean:772-775`). Soundness-relevant to what a statement means [I]: the tree
  evaluator proves "for some heap where `arg0` points to a tree, the result is `ret0`".
- **V2-9** Two WPRG v1 formats share one magic: Rust CSR (20-byte header, `word_ops.rs:1002-1013`)
  and Lean (36-byte header, `:1746-1758`); `from_bytes` tries one then the other (`:1046-1051`).
  `statement_bytes` bound the Rust re-encoding, not the pinned Lean bytes (since 2026-12-12 it
  binds the digest of the Lean `SVB6` bytes, `SemVmProgram::book_digest`).
- **V2-10** Rust `ShiftOp::LaneRot32` (tag 8, `word_ops.rs:101, 140`; `simd_jit.rs:22,93-103`) has no
  counterpart in `WordCompile.ShiftOp` (`WordCompile.lean:39-47`), whose `decodeTag` rejects tag 8
  (`:2260-2270`); a second Lean `ShiftOp` in `PZ/ZkTls/ChaChaPolyEmit.lean:40` has it. So
  `decodeWordCircuitWprg_encode` does not cover everything Rust loads. The shift arithmetic itself
  agrees across copies.
- **V2-11** `sem_vm` rejects `IntMul64Row` operands that are not bare words (`sem_vm.rs:1259-1265`);
  Lean `IntMul64Row` takes arbitrary `WordLin`s (`WordCompile.lean:120`). A future frontend
  emitting general mul rows would fail to load.
- **V2-12** No byte check for the `sem_vm` artifacts: `panzk-zkvm-emit` has `check-bundle` for M2
  (`panzk/lean/ZkvmEmit.lean:33-34`) but `sem-vm-artifacts` only writes (`:234-235`); the 13 SHA-256
  pins (`sem_vm.rs:181-221`) are maintained by hand.

### M1/M2/M3 and the parser kit
- **V1-1..3** Zero-copy parser: Rust accepts DER length `0x83` (`zero_copy_parser.rs:213-214`), Lean
  only `< 0x80`, `0x81`, `0x82` (`ZeroCopyParser.lean:272-280`); Rust rejects high-tag form and
  checks the constructed bit (`:202-203`), Lean checks only `tok.tag == b0` (`:272`); Rust accepts
  dCBOR majors 6/7 with `value_len == 0` (`:249-255`), Lean rejects them (`:285-288`); Rust caps TLS
  records at 16,640 bytes (`:267`), Lean has no cap (`:301-303`). `bijectiveTlv_sound` is not about
  the Rust checker.
- **V1-4** Farkas: three different programs. Lean `farkasCheckStmt` multiplies every coefficient
  and leaves `err` in register 1 (`AngelicCert.lean:904-932`); Rust Pancake text skips zeros and
  writes `err` to heap cell `m` (`target_a.rs:581-618`); Rust glue skips zeros and multiplies by
  `c as u64` (`angelic_cert.rs:455-487`). `farkas_twistRam_binary_sound` covers the first only.
- **V1-5** u256 add: Lean loads `a`, `b`, stores sum and carry (`AngelicCert.lean:317-339`); Rust
  Pancake text also loads an expected sum and returns a mismatch word at hard-coded offsets
  (`target_a.rs:508-555`); Rust glue compares against public outputs (`angelic_cert.rs:276-294`).
- **V1-6** Merkle verify: different memory shapes in Lean (`AngelicCert.lean:1301-1362`), Rust
  Pancake text (`target_a.rs:625-641`) and Rust glue (`angelic_cert.rs:556-569`).
- **V1-7** `angelic_cert.rs:7-9` says `U256ModWitnessGlue` is "proved sound by
  `AngelicCert.u256ModReduce_sound`"; that theorem is arithmetic on `U256` values
  (`AngelicCert.lean:235-249`), not a model of the circuit's 32-bit-half widening multiply
  (`angelic_cert.rs:204-260, 344-360`).
- **V1-8** App-glue: Lean lowers `GlueStmt` to `Step`s (`AppGlue.lean:213-238`); Rust compiles a
  different AST (with `MuxSelect`, slice-relative `Load/Store`, `Mul/Eq/Slt`, a DFA carrying a whole
  circuit; `G/src/lib.rs:113, 170-262`) directly to XOR-AND rows (`:905-1532`). No theorem covers
  the code that runs.
- **V1-9** Bundle hash wiring: `WiringSpec.Holds.callsWired` states hash calls over words through an
  abstract `H` (`ProgramBundle.lean:778-780`); SHA-256 padding, byte order, chaining and the BLAKE3
  flags/counter exist only in Rust (`bundle.rs:784-912`). `panzk/docs/SEMANTIC_ZKVM.md:963` lists
  link 12 ("the wiring's byte order, padding ...") as proved.
- **V1-10** `ProgramBundle.lean:36` cites `tooth_wiring_dropped_store_val_forges`, which does not
  exist (the file has `..._dropped_response_forges` `:1324` and `..._dropped_twist_forges` `:1356`).
- **V1-11** `SEMANTIC_ZKVM.md:187-208, 371, 395` cites `crates/dsig-spine`; the crate is `dsig-slab`.

### Bushel
- **B-1** Slot authority skips `no_wrap`: Lean builds a slot context only with
  `hnw : g.sliceHi < 2^64` (`CapGraph.lean:520-522`; `AuthCtx.no_wrap`, `Authmesh.lean:568`); Rust's
  `CallAuthority::Slot` takes the slot's grant as is (`bushel_host.rs:2471-2477`) and
  `CapTable::genesis` (`:5466-5475`) installs any holder-matching grant; `AuthCtx::slice_end` uses
  `wrapping_add` (`:579`). A genesis grant with `offset + cap > 2^64` yields a wrapped `ceil` word
  for the Lean tab circuit (`TabOp::args` `:797`). Soundness-relevant; inferred, not tested.
- **B-2** Peer exit: Lean `exitCell` requires `M.owner cell = g.holder` and ignores mask/scope
  (`Spec.lean:850-856`); Rust requires `owner == ctx.acts_for_self((b, i), PEER_EXIT_BIT)`
  (`bushel_host.rs:5264`), which admits delegates. `contestedPeerExit_unilateral_progress` is about
  the Lean rule.
- **B-3** Layout epoch: Lean `Nat` (`Meta.lean:107, 204-210`); Rust refuses at `u64::MAX`
  (`bushel_host.rs:982-985`).
- **B-4** Attenuation with a wrapping parent: Rust refuses (`:309-311`), Lean `Attenuates`
  (`Authmesh.lean:172-179`) has no such condition. Reachable only through B-1.
- **B-5** Capability log: Lean `stepLogged` commits the whole `CapSys`, no sequence number
  (`CapGraph.lean:601-605`); Rust journals per-node roots, consumes the sequence number on refused
  turns (`:5680-5689`), bounds slots at `2^14` (`:5310, 5552, 5575`).
- **B-6** Finality receipt source: Lean uses the anchor slot that froze (`Meta.lean:697-700`); Rust
  uses `snapshot.class.anchor_domain` (`:3931, :3953`), independent of the host's `home`. Inferred.
- Compared and equal: `covers`, `narrows`, `permits`, `discharges`, `amplified`, `actsForOn`,
  `judge`, `metaStep` gates, `migStep`, `tabDecode`, `tabArgs`, `tabCells`, `tabCellMap16/20`.

### Spines
- **S-1** Fork-choice tie-break: Rust compares `[u8; 50]` byte 0 first
  (`layerless_spine.rs:2088-2089`; also `hfhss/crates/dark-pouw/src/chain.rs:798-800`); Lean
  compares `tipHash.toNat` of a little-endian `Digest50` (`DpwtForkChoice.lean:858-861`), whose Rust
  mirror `cmp_digest50` scans from byte 49 (`dsig-field/src/keccak.rs:826-834`). The tie key also
  differs: Lean's `blockTip` (`DpwtForkChoice.lean:609-626`) vs Rust's
  `tip_digest_from(dpwt_block_hash, state)` (`layerless_spine.rs:2092-2109`). Consensus-relevant.
- **S-2** Empty mortal batches: Lean upserts an untouched bucket as `⟨exp, mortalGenesisRoot, 1⟩`
  (`SpineTransition.lean:655-690`); Rust accepts only `NftBatchProof::Empty` and never creates such a
  bucket (`layerless_spine.rs:3238-3245, 452-463`). Same block, different `mortal_ring`, different
  tip. Inferred from both sides; no test pins it.
- **S-3** Fee arithmetic: Lean `fakeExpAux` on unbounded `Nat` (`SpineTransition.lean:255-266`);
  Rust saturates in `u128` and clamps to `u64::MAX` (`layerless_spine.rs:904-931`).
- **S-4** Turn verification is stateful in Rust (bushel arms read and mutate a staged `BushelHost`
  in block order, `layerless_spine.rs:2754-3028`); Lean's `verifyTurn` is pure
  (`SpineTransition.lean:644-647`).
- **S-5** Cut elimination: Rust also matches each link's `(asset, amount)` against proven legs
  (`layerless_spine.rs:850-867`); Lean's `stepOk` checks only `ephemeralLinksOk`
  (`SpineTransition.lean:479-498, 695-704`); the leg-matching `cutEliminateBatch` (`:1763`) is not
  what `spineStep` calls.
- **S-6** Rust-only checks with no Lean counterpart: TCT capacity (`:3248-3250`), proof-profile
  pinning (`:2272-2278`), lattice-transport policy (`:2700-2736`), shared batch proof
  (`:3032-3058`), sheetpan cursor (`:3296-3299`).
- **S-7** Umem leaf types: Rust `SealCarrier` adds `regime` and `aux_witness_digest`
  (`prefix_umem.rs:255-260`) and `RwTwistPage` adds `twist_root` (`:287-291`); Lean
  `sealedRegion functor payloadCommit` and `rwTwistPage logWords pageCommit`
  (`PrefixUmem.lean:267, 275`).
- **S-8** `prefix_spine_d4.slbc` (the on-chain outbox rail): its SHA-256 is only a doc comment
  (`prefix_umem_circuit.rs:42-44`); the loader checks word counts (`:196-205`); no emitter command
  regenerates it (`PrefixSpineSlabEmit.emitMain` `:274-283` is not reachable from a `lean_exe`). The
  bytes match the comment today (checked 2026-12-09). The witness filler exists twice in Rust
  (`prefix_umem_circuit.rs:213-260`, `dreggference-wire/src/spine_outbox.rs:59-75, 266, 368-`).
- **S-9** Stale names: `SortedGapNftSlabEmit.lean` header points at
  `panzk-zkvm/src/sorted_gap_nft.rs` (moved to dsig-sheetpan, re-exported at `lib.rs:90-92`);
  `layerless_spine/snapshot.rs:1` says `DRGSPNS1`, its magic is `SPNSNAP2` (`:7`).

### Receipts, agents, floor
- **C-1** CommonsMind temperature: the Lean model requires `temperature = 0`
  (`CommonsMindModel.lean:19, 205, 214`); Rust forbids it (`commons_mind.rs:686-688`), and so does
  Veil (`veil/CommonsMind/CognitionAntiReroll.lean:12, 167, 289`). The Lean invariants are proved
  for the opposite rule.
- **C-2** Open-weights seed: Lean includes epoch and cortex (`CommonsMindModel.lean:172`); Rust
  deliberately excludes them (`commons_mind.rs:260-274`).
- **C-3** Dormancy: Lean switches substrate after `dormancyEras` (`CommonsMindModel.lean:260-262,
  403-405`, `dormancy_fallback_saves_mind` `:564`); Rust only hibernates (`commons_mind.rs:826-832`).
- **C-4** Agent resume: Rust rejects cumulative overspend and mismatched handoff slots
  (`agent_continuation.rs:960-984`); Lean checks only `debit ≤ cap` and its `Form` has no `spent`
  (`AgentContinuation.lean:45-53, 96`).
- **C-5** Agent accept/debit words: Lean fixes `accept = 1` (`:57-61, 92`); Rust uses a configurable
  `HolePredicate` (`co_receipt.rs:236-275`) and returns no delta when the debit is 0
  (`agent_continuation.rs:985-992`) where Lean returns `asset := some b.asset` (`:110`).
- **C-6** Co-receipt hole predicate: Rust adds `max_secondary_output` and `port_amount_hole_idx`
  (`co_receipt.rs:193-276`) beyond Lean's `coReceiptFillAcceptedB` (`CoReceipt.lean:157-158`).
- **C-7** Matcher fee: Lean models an extra half-turn (`CoReceipt.lean:801-821`); Rust treats the fee
  as an existing edge of the batch and checks the matcher appears nowhere else
  (`co_receipt.rs:1323-1331, 1389-1396`).
- **C-8** zkTLS session caveat: Lean pins a byte slice (`ZkTlsProvenance.lean:671-679`); Rust pins a
  JSON path plus optional request pins (`zktls_oracle.rs:216-234, 304-328`).
- **C-9** zkHOL widths: Lean `Nat` (`ZkHol/SubstMemo.lean:93-101`); Rust `u32`, and the deduct rule
  needs `cut = concl + 1` (`zkhol.rs:658-659`). Completeness only.
- **C-10** Membrane vk carries Rust-specialized `residual_outputs` beside the Lean `slbc_bytes`; nothing
  checks they describe the same circuit (`residual_membrane.rs:965-1008, 1145-1194`), and
  verification uses `residual_outputs.len()` as the output arity (`:1271-1276`).
- **C-11** The HOL upgrade-gate statement is authored in Rust (`floor_hol.rs:190-244`) with no theorem
  linking it to `ZkLean/UpgradeFloor.lean`.

## 5. Parallel ideas

Each row: the concept, the implementations, and what would have to be true to retire one. None
is a proposal to delete; several are research constructions with no caller that stay until the
condition holds.

1. **Machines (four program machines).** M1, M2, M3, V2.
   - M1 retires when `panzk-voleith/examples/slice.rs` and `target_a::verify_dual_target` run on
     M2's `slice_k4` and the slice teeth (`tests/slice.rs:141-340`) are re-expressed against M2.
     Its `Backend::Fp` SHA-256 (the F_p descriptor + BitZ demonstration) exists only in M1; keeping
     it is the owner's call.
   - M2 retires when the `.sexp` programs run as V2 books with the bundle teeth and the CakeML
     parity harness moved over, and `wiringSpec_sound`'s content (hash calls wired) is stated for
     V2's hash ports.
   - M3 retires as a *compiler* when Lean `AppGlue` lowers into V2 (or M2); VOLE-in-the-head can
     remain a backend choice for small circuits.
2. **Checker machines over write-once tables (three).** zkHOL (per-shape SLBC, arena + memo +
   steps, SelfShout reads), ZkLean (uniform row blocks over three tables), V2 (pointer links).
   Retire H when a V2 (or L) path proves the same `Deriv` statement with a Lean theorem about the
   emitted regions and the HOL floor has a Lean-authored statement; retire L only if V2 carries
   its tables with `zkLeanSlabCircuit_sat_implies_hasType` re-proved over the new emission.
3. **Region IRs (five in Lean, one in Rust).** dsig `PanCatenaWeld.Region` (the Pancake compiler's
   target), dsig `WRegion` (Catena target, with RAM/Shout/coproc effect ports), dsig
   `Hypergraph.Weld.Region`, `SemRegM` (gadget DSL with no IR semantics), `WordCompile.WordCircuit`
   (the common constraint format, not an IR), and Rust `pancake_catena_weld::Region`
   (`dsig-hypergraph/src/pancake_catena_weld.rs:867`).
4. **Backends of one `Region` (four).** Fp61 word descriptor, Fp61 bit descriptor, GF(2) gate rows,
   WPRG. Only the last two have Rust consumers in panzk.
5. **Pancake frontends (two).** The verified Lean compiler on sexp ASTs, and the unverified Rust
   parser + `pan_to_region` in `pancake_catena_weld.rs:225-760, 1672` with a 59-bit word discipline
   (`:66-69`) against Lean's exact 64-bit.
6. **Memory models.** crepLang finite map; fragment cells with per-access mux
   (`ToRegion.loadCells`, O(ncells)); Twist RAM events (`TwistRam`, mutable, time-ordered,
   FStmt-only); subword lowering; `WRegion.ramLoad/ramStore`; V2's lookup arena; and at the spine
   level `PrefixRadixUmem`, `SparseMerkleObject`, `SaltedSparseMerkleObject`, `CapNode`, Catena veil
   trees, two MMRs (TurboSHAKE `Digest50` in `mmr.rs`, Keccak-256 32 peaks in
   `dsig-solana-wire/src/mmr.rs`), `SortedGapTree` + `MortalNullifierRing`. At least four
   incompatible "Merkle node over `Digest50`" hash conventions, plus V2's 256-bit sponge records.
7. **Calls (three).** `CallInline` (acyclic, static); Rust `pan_to_region` inlining by its own rule;
   V2 dynamic calls with fuel descent and recursion.
8. **Loops (three).** Pancake `While` + clock; `FStmt.while bound` unrolled to `theta`; V2
   self-recursive regions charged per activation.
9. **Fuel / outcome / atomic revert (three).** Pancake clock + `TimeOut`; `TotalFuel.lean`
   (`ExecOutcome`, `settleRoot`, `word_compile_total_sound`); V2 status + `entryCircuit`. `TotalFuel`
   and the V2 entry circuit implement the same atomic root revert, neither referencing the other.
   Bushel's `ClockPad` buckets are a fourth form of the same idea (public fuel that leaks no branch).
10. **State / receipt chains (eight).** `LayerlessSpineHost`, `SheetpanCursor`, the dsig-sheetpan
    receipt chain, the DPWT chain, the `spined` journal, `UmemTimeline`, the on-chain outbox
    `SpineTip`, the Solana `StatementMmrAccumulator`; and inside Bushel three more hash chains
    (`bushel.log.chain`, `bushel.offspine.chain`, `VaultLedger::head`). Co-receipts, agent
    continuations and spine envelopes share one shape: consume a commitment, produce a
    commitment, cut intermediate links (`BoundaryLink` vs `EphemeralLink`).
11. **Row-constraint DSLs in Lean (three, plus SemRegM).** `ZkHol/SlabChk`, `ZkLean/SlabDsl`,
    `FutamuraSlabEmit`; each re-derives the carry-word comparison.
12. **Authority (three sources of `AuthGrant`).** Authmesh chains, folded `cap_fold` presentations,
    and `CapTable` slots.
13. **Tab escrow (four specs).** `Examples.tabStep`, the emitted `tab_step.wprog` and
    `tab_escrow.wprog`, `Qsag.Cred.TabAllowance`, `Dreggference.TabEscrow`.
14. **Floor certificates (three).** `CompiledFloor` (no Rust consumer), ZkLean floor, zkHOL floor.
15. **Small duplications.** `ShiftOp` evaluation in two Lean and four Rust places (`word_ops.rs`,
    `simd_jit` scalar/AVX2/NEON); the zero-copy parser four times; Merkle verify four times; SHA-256
    in C three times in `target_a.rs`; `Ram`/`BundleRam` and `twist_bytes`/`zk_twist_bytes` between M1
    and M2; three hand-written caveat digests with one pattern.

## 6. Who outside the crate depends on what

[R] `dreggference-node` uses `spined` (RPC client) and `bushel_host` wire types;
`dreggference-sdk` embeds `descriptors/prefix_spine_d4.slbc` (`spine_vault.rs:431`) and
`dreggference-wire` pins its VK digest; `dsig-solana-sbf` tests verify `artifacts/conservation_k4.wprog`;
`dsig-slab` tests pin `conservation_k4.wprog` bytes and list the transparent provers of `bundle.rs`,
`lib.rs`, `sem_vm.rs` as hazards; `dsig-sheetpan` hosts the sorted-gap NFT code and its Lean-emitted
circuits; `panzk-voleith`'s slice example uses M1. No keygate, aikwua, hfhss or dragons-breath
crate depends on `panzk-zkvm`. No wasm target uses it.
