# Which work should the VM prove?

A RISC-V benchmark answers how efficiently we can prove ordinary compiled
programs. DreggOS also has programs whose natural instructions are policy
decisions, calls to capabilities and tensor operations. Run the same useful
computation through both paths and ask where each one spends time.

## Execution and evidence

| System | What runs | Where the work goes | What the verifier gets |
| --- | --- | --- | --- |
| [PanZK SemVM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs) | Lean emits a book of straight-line word regions. The prover groups activations by region. | Constraints on 64-bit words, pointer-linked call records with descending fuel, arena reads and effects. Unused regions can disappear. A fixed oblivious shape costs padding. | One statement about a book execution. The plain BinPcs, plain OuterLab71 and hiding paths are separate choices. The caller must bind any required input state. |
| [PanZK RV64](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs) | One such book acts as an interpreter. A separate region can run a statically lifted block. | The interpreted path pays for instruction semantics and guarded addressing. The example bundles a mutable Twist page and a mapped theorem object. | The composite verifier checks the book, program and page-table digest, RAM chain, settled result and linked theorem certificate. Its caller pins the program, initial a0 and RAM root, theorem environment, goal and proof profile. [Ordered event equality](../notes/rv64-boundary.md) remains open. |
| [Jolt, upstream snapshot](https://github.com/a16z/jolt/tree/7c5978b8b713a43b46f619ec639699e45f205697) | RV64IMAC with expanded instruction sequences. | [Shout](https://jolt.a16zcrypto.com/how/architecture/instruction_execution.html) for instruction lookups, [Twist](https://opencryptology.org/2025/105) for read-write consistency, [Spartan](https://jolt.a16zcrypto.com/how/architecture/r1cs_constraints.html) for the connecting constraints. | [Stage 8](https://jolt.a16zcrypto.com/how/architecture/opening-proof.html) discharges deferred openings. Dory allows linear combination of commitments. The [Akita backend](https://jolt.a16zcrypto.com/how/akita.html) groups independent objects at their own points. Its current implementation supports clear proofs. BlindFold hiding uses Dory. |
| [SP1 Hypercube v6.10.0](https://github.com/succinctlabs/sp1/releases/tag/v6.10.0) | [RV64IM build target](https://github.com/succinctlabs/sp1/blob/v6.10.0/crates/build/src/lib.rs), [machine components and precompiles](https://github.com/succinctlabs/sp1/blob/v6.10.0/crates/core/machine/src/riscv/mod.rs). | [Shard proof](https://github.com/succinctlabs/sp1/blob/v6.10.0/crates/hypercube/src/verifier/proof.rs) contains LogUp GKR, a zerocheck sumcheck and jagged evaluation proof. [BaseFold configuration](https://github.com/succinctlabs/sp1/blob/v6.10.0/crates/hypercube/src/verifier/config.rs) uses Poseidon2 and KoalaBear. | [Core, Compressed, Plonk and Groth16](https://github.com/succinctlabs/sp1/blob/v6.10.0/crates/verifier/src/proof.rs) are distinct. Core sends shard proofs. Compression adds recursion. BN254 wrappers change assumptions and add work. |

Checked 2026-12-15. Jolt's [release list](https://github.com/a16z/jolt/releases)
stops at v0.3.0-alpha from 2025. The comparison uses its newer source,
including [native batching](https://github.com/a16z/jolt/blob/7c5978b8b713a43b46f619ec639699e45f205697/crates/jolt-akita/src/native_batching.rs).
Quoting only the original [Jolt paper](https://opencryptology.org/2023/1217)
would miss the change in lookup and memory arguments. For SP1 the
[Jagged paper](https://opencryptology.org/2025/917) explains why committing
a stack of differently shaped tables together helps a hash-based verifier.

## Matched experiments

| Question | Common statement | Control and extra work to record |
| --- | --- | --- |
| How much does instruction execution cost? | Run an RV64IM integer loop with the same initial registers, unsigned overflow semantics, trip count and final register values. | Use fixed 32-bit encodings. Record the guest body separately from startup, I/O and halt. Compare the interpreter with Jolt and SP1 Core. Report actual dynamic instructions alongside internal cycles or rows. |
| How much does lifting buy? | Run the same arithmetic as one SemVM region. Check the same input and output words. | Compare with the interpreted loop on the same host. Report program-specific compilation and preprocessing separately. Prove correspondence to the chosen instruction bytes before calling the lifted execution RISC-V equivalent. |
| What does an authenticated OS operation cost? | Update one capability record, preserve its sibling and bind old and new roots. | Either include equivalent hashing, memory, theorem and authorization checks in every guest or report them as distinct additions. Count all proof components and the recovery data. |
| What does an inference layer cost? | Bind a fixed ternary weight matrix, input, exact accumulator widths, nonlinear lookup and output. | Compare scalar guest code, accelerators and a native tensor relation. A [Jolt Atlas](https://arxiv.org/abs/2602.17452) ONNX operation is a useful tensor comparator. An [encrypted projection](proof-design-map.md) adds a key-switch relation. |

One concrete trap is [`demoStaticBb`](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L1016).
Its eight operations include an ADDIW with immediate `0xffffffff80000001`
and XORI with `0x5a5a`. Both exceed a signed 12-bit immediate.
`liftRv64BasicBlock_refines_steps` relates a typed AST to `evalBbSteps`.
The AST takes 64-bit constants. For a directly encodable test choose
`-3` and `0x5a5` in every implementation. Alternatively expand the
constants and count the additional machine instructions. Commit the result
words themselves and account for the different PC increment.

No matched external benchmark was run here. Pin source, compiler flags,
workload, public data, privacy mode, security target, threads and device.
Record setup, trace, prove, serialize and verify time, peak memory and
transmitted bytes. Vary problem size to separate fixed costs from slope.
Report recursion and chain wrapping separately.

## Two experiments with a chance to change the slope

1. **Group final openings across execution, memory and theorem checks.**
   SemVM already groups work inside a book. On the [capability workload](../../panzk/docs/WORKLOADS.md),
   five openings used 692,976 of 896,856 measured bytes. Preserve the
   commitments' creation times and independent points. Try a clear grouped
   proof first, then account for masking, opening reuse and the link to
   each published root. Jolt's Akita implementation demonstrates the clear
   grouping interface. It gives no direct hiding reduction for our suite.
2. **Measure wasted padding for unequal invocation counts.** Track live
   words versus allocated words per region, mask bank and proof stage.
   [OpenVM's SWIRL](https://openvm.dev/swirl.pdf) uses different layouts
   for heterogeneous constraints and uniform proving stages. Compare its
   piecewise stacking idea against our existing ragged evaluations. The
   criterion is end-to-end savings after paying for the layout conversion
   and preserving the same publicly observable shape.
