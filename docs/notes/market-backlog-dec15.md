# Open review work

Each item retains its original review ID. Several items may share one underlying issue. Read the current caller before acting on a proposed check.

After the [second market cycle](market-cycle-dec15.md), 98 checks remain. The proof lane closed R041-2 by separating theorem parents from resource transitions in [63ffc422](theorem-parents.md). F002-1 moved to interruption testing after automated deposit reconciliation landed.

## Test (26)

| Lead | File | Remaining work |
|---|---|---|
| F002-1 · daemon | dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs | Confirm the new automatic recovery at each send, rename and sync cut across process death. The offline finalized-success, failure, expiry and stale-read controls pass. |
| R035-1 · arith | dsig-v2/crates/dsig-sheetpan/src/step.rs | Run with matched slab and truncate each indexed vector. |
| R035-2 · arith | dsig-v2/crates/dsig-sheetpan/src/step.rs | Compare witness and proof bytes on matched Sheetpan build. |
| R035-3 · arith | dsig-v2/crates/dsig-sheetpan/tests/permutation.rs | Run with saved two-block fixture and matching library. |
| R067-2 · arith | dsig-v2/crates/dsig-sheetpan/tests/counter_parent.rs | Run explicitly with DWW_COUNTER_PARENT in recursive test job. |
| R068-1 · arith | dsig-v2/crates/dsig-sheetpan/src/vm.rs | Compare dirty reused arena to fresh canonical witness across all bank shapes. |
| F024-1 · claims | docs/notes/fp-pcs.md | Add paired guest negative controls for each leaf alongside valid controls in the proof lane. |
| R049-3 · engine | dreggference/crates/dreggference-node/src/bonsai_engine.rs | Assign an integration runner with a pinned C++ worker binary, execute the named ignored test explicitly and report missing prerequisites as job failures. |
| R096-1 · evidence | docs/notes/portal-recursion.md | Feed the oversize case to the consuming host, require unchanged state, then validate an accepted staged effect once. The offline check only prices length. |
| R096-2 · evidence | docs/notes/portal-recursion.md | Fail after each external write and compare the authorized host balance, nonce, locked amount and watch on retry. |
| R096-3 · evidence | docs/notes/funded-inference.md | Recover using only durable controller state between authorization, callback persistence and acknowledgement. Require exactly one charge. |
| R106-2 · evidence | docs/notes/solana-payword-rpc.md | Inject process exits at durable write, send, response, confirm, cancel and close. Compare signature fees and the consumed nullifier. |
| R107-1 · evidence | docs/notes/native-witness-folds.md | Run differential projected and full execution with disabled fuel, effect-only dependencies and reordered legal partitions. |
| R127-1 · evidence | docs/notes/p3-wrapper.md | Swap two source wires, recompute all affected products, and require the final host state and certificate check to reject together. |
| S14-1 · flows | docs/notes/market-grants.md | Connect the private fixture outbox to a durable delegated transport and authenticated live QSAG host clock. Keep the delayed and missed delivery cases. |
| S14-2 · flows | docs/notes/authmesh-journeys.md | Join named controller recovery with an authoritative host submission journal and simulate loss after acceptance. Require no duplicate debit and permit later legitimate requests. |
| S14-3 · flows | docs/foundations/paid-resumption.md | Supply the name and grant history from an authenticated deployment and restore a live Lair waiter. The probe uses fixed inputs and does not resume a production parked form. |
| F013-2 · host | panzk/crates/panzk-zkvm/src/bushel_host.rs | Keep PQ quorum regression. Independent signing would need a separate test fixture. |
| R063-3 · pool | dreggference/crates/dreggference-wire/src/anon_pool.rs | Run that named test with matching compiled programs and retain replay refusal and worker balance assertions. |
| R081-1 · pool | panzk/crates/panzk-passkey-wasm/src/pool5.rs | Use an explicit SBF-pinned browser route only for corresponding pools and run a signed D12 host acceptance. |
| R058-2 · program | dreggference/crates/dreggference-sdk/tests/row_stage.rs | Supply signed fixture directories and current binaries on a release runner. Keep Chrome flows separate. |
| R077-1 · program | dreggference/crates/dreggference-sdk/tests/pool5_coreceipt_flash_litesvm.rs | Execute the gate with current SBF and pool5_coreceipt_flash_litesvm artifacts and require it in release automation. |
| R004-1 · sem | panzk/crates/panzk-zkvm/src/sem_vm.rs | Proof lane should reuse the eager shape check and exercise all component families with existing shape fixtures. |
| F015-2 · wire | dsig-v2/crates/dsig-solana-sbf/tests/svm_pq_zk_verifier.rs | Execute litesvm_sbfv3_benchmark5_dense_3793_rows_scratch_tail against the pinned SBF binary. |
| F015-3 · wire | dsig-v2/crates/dsig-solana-sbf/src/program.rs | Execute litesvm_prefunded_vk_stage_and_mmr_initialize_and_finalize against the pinned SBF binary. |
| R024-3 · wire | dsig-v2/crates/dsig-solana-wire/src/row_bank.rs | Keep the independent native bank comparison using real browser exports for both tiers. Those exports remain opt-in. |

## Prove (11)

| Lead | File | Remaining work |
|---|---|---|
| F028-1 · claims | docs/notes/upgrade-bridge.md | Share dispatch vectors across real Rust and Lean runs for both admitted code vectors including flags, failed calls and batch meter. Bind the digest to the executed table. |
| R105-1 · claims | docs/notes/CounterSheetpan.lean | Generate one shared corpus from real counter codec and check decoded states, pinned scope, 64-step boundary and overflow in both implementations. |
| R092-2 · delivery | aikwua/crates/aikwua-telemetry/src/state_chain.rs | Require a proof under explicit digest assumptions before pruning, or use an exact persistent authenticated set. Retain rejection of repeated digest and stale predecessor. |
| R084-1 · edges | panzk/docs/DRIFT_LEDGER.md | Introduce a distinct root-bound state mode across Lean entry emission, sem_vm decoding and callers. Require an authenticated input DAG and read correspondence for this mode, and test that changing only pre_root invalidates a successful state transition. Keep the existential mode out of state-transition claims. |
| R135-1 · evidence | docs/foundations/norm-batch.md | Redesign extraction and completeness jointly, specify retry accounting if allowed, and rerun the integer controls before repricing the proof. |
| R139-1 · evidence | docs/notes/hol-diamond.md | Prove guest verification of each local receipt against the constructed ordered imports and complete rank coverage. |
| R139-3 · evidence | docs/notes/rv64-boundary.md | Join the event digests and test omitted loads and overwritten regions with unchanged endpoint images. |
| R143-3 · evidence | docs/notes/carry-exact.md | Bind a real Rust trace to pre-challenge commitments, Boolean constraints and private equality, then differential-test honest and reordered inputs. |
| R095-3 · evm | dreggference/evm/test/DreggFiYieldAdapter.t.sol | Connect the shared body invariant to selector dispatch and the emitted artifact. The current statements do not establish exact error selectors or end-to-end state preservation. |
| R055-3 · row | dreggference/lean/Dreggference/Evm/Tactics.lean | Prove a selector-specific guard lemma for arbitrary starting frames with precise gas, memory and stack hypotheses. Concrete KATs do not imply that theorem. |
| R062-1 · row | dreggference/lean/Dreggference/Evm/PikkuFoldVerifier.lean | Prove an execution-to-decoded-guards result over actual calldata and connect the transcript, JL bound and commitment to the extraction inputs. |

## Measure (32)

| Lead | File | Remaining work |
|---|---|---|
| R012-2 · algebra | dsig-v2/crates/dsig-lattice-pcs/src/pikkufold.rs | Profile total dense peak on a high-memory host. The table formula excludes other buffers and does not certify peak RSS. |
| R054-3 · algebra | dsig-v2/crates/dsig-lattice-pcs/src/outer_lab_nostd.rs | Run both tiers at full deployed shape with per-crank SBF metering before claiming a 1.4M CU bound. |
| R061-2 · arith | dsig-v2/crates/dsig-binfield/src/pcs_uniform.rs | Compare bounded tiles and all-row rank, retaining rejection of overrank matrices. |
| R064-1 · arith | dsig-v2/crates/dsig-binfield/src/pcs_prefix.rs | Compare complete proof bytes and peak RSS before dispatching by public layout. |
| R073-2 · arith | dsig-v2/crates/dsig-slab/src/carried_public.rs | Isolate measured comparison in a single-test process with opcount enabled. |
| F024-3 · claims | docs/notes/fp-pcs.md | Run the documented warm HOL pair command and publish each phase from rss.jsonl with its book and profile. |
| F008-2 · daemon | dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs | Run discovery_v3_overlapping_spine_appends and measure remaining serialized confirmation time. |
| R030-3 · daemon | dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs | Measure reader tail latency under RPC confirmation stalls before implementing a single settlement writer. |
| R011-1 · engine | dreggference/crates/dreggference-node/src/bonsai_engine.rs | Measure steady-state memory across both eviction thresholds before designing a coordinated, versioned explicit release operation for both endpoints. |
| R106-3 · evidence | docs/notes/solana-payword-rpc.md | Require independent target transport evidence before selecting this route. Keep live activity outside the local wave. |
| R126-3 · evidence | docs/notes/nonlinear-confidential.md | Time all phases on one model before choosing a flush interval. |
| R127-2 · evidence | docs/notes/p3-wrapper.md | Use one complete direct proof fixture with framing, execution, payment and independently redeemed output before comparing full routes. |
| R135-2 · evidence | docs/foundations/norm-batch.md | Alternate the same witness rows in both paths, retain raw timing samples and independent setup costs, then report medians and tails. |
| R140-1 · evidence | docs/notes/solana-mldsa.md | Sweep independent key and sponsor pairs, record search costs and choose a defensible CU margin. |
| R143-2 · evidence | docs/notes/quarter-terminal.md | Measure a segmented implementation with authenticated continuation, peak gas and all framing costs. |
| S13-1 · evidence | docs/notes/solana-terminal.md | Collect paired seeds and exact serialized packets with bids, and report median and maximum bytes, CU and stage balances. |
| S13-2 · evidence | docs/notes/replay-costs.md | Measure pinned 2B end-to-end warm and cold trials under identical draws, including transport and audit. No model run here. |
| R148-1 · evm | dreggference/evm/foundry.toml | Run small calls under landing and isolate oversized suites before lowering the default. Compare per-transaction receipt gas separately from harness gas. |
| S09-1 · flows | docs/notes/paid-bonsai-windows.md | Run a pinned 2B lease with and without retry. Windowed proof, authorization and delivery on the same fixed continuation remain needed for comparative throughput. |
| S09-2 · flows | docs/notes/incremental-inference-sharing.md | Measure real prefill, same-model requests and decode on representative hardware before enabling a production tile. Retain width 32 and both range crossings. |
| R021-1 · lean | panzk/lean/PanZk/ZkLean/SharedCert.lean | Measure native two-advance workloads at 5k, 10k and 20k with retained versus uniquely held prefixes. Prove Array.toList simulation before substitution. |
| R021-2 · lean | panzk/lean/PanZk/ZkLean/SpineCut.lean | Instrument visits per block and goal across selection, quotienting and final acceptance, separating first use and reuse. |
| F018-2 · portal | panzk/crates/panzk-zkvm/src/anchor_powercall.rs | Compare no-burn and sparse-burn costs. Nonempty writes can still copy full validator and mirror. |
| R045-1 · portal | panzk/crates/panzk-zkvm/src/spined.rs | Measure allocation, retry fraction and query tails. Each staged write still pays for a deep copy. |
| R002-2 · runtime | panzk/crates/panzk-zkvm/src/layerless_spine.rs | Measure empty, singleton and rollover cases across ring occupancy. Use touched-bucket staging only after checking rollback parity. |
| R047-3 · runtime | panzk/crates/panzk-zkvm/src/layerless_spine.rs | Separate content-independent header checks from the final binding with a typed preflight, then measure rejected and valid workloads and retain the documented failure ordering. |
| R060-3 · runtime | panzk/repository/src/ApprovedUnion.sol | Run a local merge curve before setting a smaller chain-specific admission cap. Retain an early size guard and avoid pricing the protocol max as a single executable transaction. |
| F001-2 · sem | panzk/crates/panzk-zkvm/src/sem_vm.rs | Capture region, permutation and tiling advice at proof construction. Differential-test against collection, including the permutation case, and benchmark the real shard workload. |
| R060-1 · sem | panzk/crates/panzk-zkvm/src/sem_vm_query_tests.rs | Measure full C27 and T13 separately on the designated host. No full 27-bit run in this scoped wave. |
| R039-3 · wire | dsig-v2/crates/dsig-solana-wire/src/prover.rs | Measure peak heap at m=16 under one and two workers. The forced strategy regression checks output parity only. |
| R080-3 · wire | dsig-v2/crates/dsig-solana-wire/src/slbc.rs | Measure worst supported flat rows under SBF before deciding whether partial-row state is needed. No acceptance restriction introduced. |
| R086-1 · wire | dsig-v2/crates/dsig-field/src/keccak/simd.rs | Benchmark 4..7 and 12..15 on AVX-512 hardware. No wall-clock improvement claimed. |

## Design (28)

| Lead | File | Remaining work |
|---|---|---|
| R026-1 · arith | dsig-v2/crates/dsig-binfield/src/pcs.rs | Exercise remote drop then owner-thread drain and nested accelerator calls. |
| F024-2 · claims | docs/notes/authmesh-journeys.md | Restore requirements, consumed keys and settlement together with an independently pinned tip before enabling folded submission. |
| R003-1 · cli | dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs | Specify a cross-language signature binding the group and global roots and test distinct nonzero roots with the C++ producer. |
| F012-2 · daemon | dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs | Design a durable setup plan and per-step account postconditions. Verify restart after each step before enabling resume. |
| R106-1 · evidence | docs/notes/solana-payword-rpc.md | Use one signer with a shared authoritative book or disjoint funded limits and test simultaneous issue by two processes. |
| R107-2 · evidence | docs/notes/native-witness-folds.md | Export raw public counts for two books, compose before rounding, and compare sequential versus alternative schedules including new links. |
| R126-2 · evidence | docs/notes/payword-collection.md | Name the actual paid relay service and collector, verify startup mode and exercise a delayed final voucher past restart. |
| R139-2 · evidence | docs/notes/live-agent-upgrade.md | Run authenticated daemon reservation, parking, restart, upgrade and delivery twice, accepting one effect. |
| R140-2 · evidence | docs/notes/solana-mldsa.md | Implement a legacy-compatible staged prepared route and test cold, interrupted and closed-cache fallback. The calculator only evaluates the measured direct v1 routes. |
| S06-2 · evidence | docs/notes/live-agent-upgrade.md | Track one daemon restart and replay control with R139-2. |
| R121-2 · flows | docs/notes/dispute-market.md | Run the two local browser service branches. Decide whether cancellation may preempt a funded challenge and how to compensate work before changing the existing contract. |
| R014-3 · host | panzk/crates/panzk-zkvm/src/bushel_host.rs | Provision explicit anchor pins for direct mutations and migrate local fixtures. |
| R077-2 · human | dreggference/web/src/coreceipt.ts | Define a linked MMR capture and decode its separate account offsets, terms and statement before accepting that profile. |
| S08-1 · human | dreggference/web/scripts/rfq-wallet.mjs | Coordinate Solana and settlement wallet record design. Require owner, chain, vault, scope and commitment match after conductor restart and scan a fresh pinned snapshot before exit. |
| R065-1 · lean | panzk/lean/PanZk/Authmesh/Pool5JoinSplitAndPoiSlabEmit.lean | Integrate allocKeccakBankS and bankBlocks_sat, measure full aligned rows and check mkPoiPubIo and binding against native lowerer before adopting a different key. |
| R006-1 · mpc | hfhss/crates/bonsai-model/src/algebraic_mpc.rs | Design transcript-bound tiles retaining global OT indices, independent checks and sacrifice guarantees. Test at full width under a memory cap. |
| R007-1 · mpc | hfhss/crates/bonsai-model/src/algebraic_mpc.rs | Introduce a compact checked dot relation over shared operands. Verify FLIOP challenge, grouping and row equality before using tiled memory. |
| R070-3 · mpc | hfhss/crates/dark-pouw/src/single_server_fhe.rs | Add verifiable key-switch, rescale and bias transitions and wire the complete stack only after parity and transcript-cost tests. |
| S05-1 · operator | dreggference/crates/dreggference-sdk/src/pool_tab/row/market.rs | Run restart_keeps_ambiguous_signatures_charged_across_jobs. General non-fee advances and multi-device admission still require a shared durable authority. |
| F017-2 · pool | dreggference/crates/dreggference-wire/src/pool5.rs | Compile a D12 witness artifact and measure its proving and deployment budgets before advertising 8-to-1 D12 consolidation. |
| R063-1 · pool | dreggference/crates/dreggference-wire/src/anon_pool.rs | Persist a deployment-specific tier only with an agreed vault layout change. Keep explicit caller floor on resume. |
| F018-1 · portal | panzk/crates/panzk-zkvm/src/anchor_powercall.rs | Specify whether the host must maintain a cross-frame lock registry. Current exclusive borrow serializes local calls and the kernel still owns the statement binding. |
| R032-3 · portal | panzk/crates/panzk-zkvm/src/anchor_powercall.rs | Agree audit retention policy with recovery consumers. A fixed memory bound for indefinitely reusable synchronous keys needs external membership or expiring registration. |
| R048-2 · portal | panzk/crates/panzk-zktls/src/pqtlsn_bridge.rs | Bridge shares are 50 bytes, native shares 32. Establish a jointly endorsed mapping for the actual ordered keys and share roots before promising exact equality. |
| F010-3 · router | dreggference/crates/dreggference-sdk/src/dreggfi_router.rs | At daemon commit boundary persist an operation id and result together. On fresh packet and return ticket recover the same authorized result after failure. Test crash before and after commit and reply loss. |
| R047-1 · runtime | panzk/crates/panzk-zkvm/src/layerless_spine.rs | Expose a separate authenticated local receipt head or admit direct effects through checkpoints before a consumer uses the chain tip as a complete receipt snapshot. |
| R047-2 · runtime | panzk/crates/panzk-zkvm/src/layerless_spine.rs | Track unsettled exposure bytes and enforce funded admission or backpressure. Prune only after an authenticated replacement is available. |
| R043-2 · wire | dsig-v2/crates/dsig-solana-sbf/tests/svm_pq_zk_verifier.rs | Have the build job publish the digest together with revision, compiler and feature set and require that pin for CI runs. |

## Uncertain (1)

| Lead | File | Remaining work |
|---|---|---|
| F005-1 · sem | panzk/crates/panzk-zkvm/src/sem_vm.rs | Check the intended row-0 call graph invariant with the compiler owner and test nested call scheduling before changing interpreter semantics. |
