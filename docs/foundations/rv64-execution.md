# What does the RV64 prover actually execute?

RV64 is a guest of [SemVM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs).
The [Lean program](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean)
compiles a ten-region book. The [Rust wrapper](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs)
loads that book, constructs witnesses and checks a bundle of three proofs.
The interpreter and a static compiler experiment share the same backend.

## Follow one call

1. The mini ELF loader takes the first executable load segment, packs
   two 32-bit instructions per word and requires the entry and text to
   start at slot 1. Slots 2, 3 and 4 hold a 16-word writable page, an
   eight-word certified read-only object and a callable portal. The
   [guarded translation specification](../../panzk/lean/PanZk/Zkvm/Rv64ImGptSpec.lean)
   distinguishes reading, writing, executing and invoking a capability.
2. Rust traces at most 64 instructions, recording hints for division,
   memory and calls. Region 0 boots the guest. Region 9 hashes the
   program and page-table metadata. Region 1 fetches through guarded
   translation, decodes, selects registers through multiplexers and
   carries 33 words between steps. Regions 2–7 handle bit operations,
   arithmetic and branches, multiplication and division, memory,
   portal invocation and the accelerator. The wrapper supplies 512 fuel.
3. The ELF fixture does four mapped loads, multiplies by 42,000,
   adds two terms, divides by 997 and stores and reloads the quotient.
   It calls a native multiplication and TurboSHAKE operation via JALR,
   takes a branch and halts via ECALL. Sixteen of 17 instructions execute.
   Only the stack store and load enter Twist. The host pads that stream
   to 16 cycles. Final a0 is 11624319814531945632.
4. SemVM batches activations by region, checks bit operations and
   multiplication, and links calls, arena reads and hashes. The verifier
   checks the RAM continuation, recomputes the settled root, checks SemVM
   and checks the mapped-object theorem against the expected environment,
   goal and shared 48-byte bus commitment. The [caller](../notes/rv64-boundary.md)
   supplies the starting RAM root and initial a0 alongside the program
   digest, environment, goal and profile. The test prepares those inputs
   before proving. These checks run side by side. No recursive compression
   is timed here.

The accepted guest subset includes LD, LW, LWU, LBU, SD, SW, SB, MUL,
MULHU, MULW, DIVU and REMU. Signed division, halfword loads, compressed
instructions and a general ELF runtime are outside this path. The
Standard128 hiding proof exposes its statement and padded trace shape.
The wrapper passes the initial guest a0 as public SemVM argument 1.
The certificate also exposes the final a0. Do not use that register
for a confidential prompt.

## Measurements

From the workspace root, run

```sh
DSIG_THREADS=2 cargo test --locked --offline -j2 -p panzk-zkvm --lib -- rv64im_gpt::tests --nocapture --test-threads=1
```

Apple M2 Max, optimized test libraries, three runs. Timings and sizes
are medians per column. Dynamic proving includes guest execution and
fixture setup. Timers exclude serialization and rejection controls.

| Standard128 case | Prove | Verify | Measured proof parts | Of which openings |
| --- | ---: | ---: | ---: | ---: |
| ELF, 16 executed instructions | 433.9 ms | 30.9 ms | 981,512 B | 686,408 B |
| Region 8, eight lifted operations | 43.30 ms | 5.31 ms | 166,008 B | 130,704 B |
| Same region 8, Compact20 | 189.00 ms | 5.06 ms | 107,288 B | 71,984 B |

The middle-sized ELF run comprised 336,552 B of SemVM, 364,608 B of
.zolean, 5,136 B of Twist, 70,464 B for its slab opening and 204,752 B
for two boundary openings. The opening column includes those three
openings plus one inside each of SemVM and .zolean. Totals exclude public
inputs, boundary claims, roots and outer framing.

Region 8 bypasses fetch, RAM, portals and the theorem certificate.
Its refinement theorem covers a ten-constructor straight-line AST under
circuit satisfaction and well-formed arena replies. The demo's XORI
immediate 0x5A5A exceeds the [signed 12-bit encoding](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html).
The ELF and region 8 rows therefore measure different work.

The two region 8 runs prove the same statement with inputs 5 and 3.
The Compact20 verifier also rejects a changed settled root. All 58,720 B
of median savings come from the opening. Both schedules spend 35,304 B
elsewhere. Compact20 expands the code domain to 2²³ base symbols and
trades 4.4× proving time for a 35.4% smaller proof. The dynamic test
reconstructs the ELF execution and checks its statement against the
certificate. Even its SemVM component alone exceeded the Compact20 limit
of 9,216 words for data and aligned masks (`TableSize`). The size win
applied only to the lifted fixture here.

Since December 17 the policy is `SemHidingPolicy::Compact`, with rows at
2¹⁹, 2²⁰ and 2²¹ bits (the 2²⁰ row is the Compact20 shape; the largest
holds 21,504 words), and the default schedule opens a table of up to 2²¹
bits at rate 1/64 instead of 1/8 ([what changed](../../panzk/docs/WORKLOADS.md#where-a-small-turns-proof-goes)).
The sizes and times in this section predate both.

## Can a larger compact schedule fit the interpreter?

Set `RV64_PROFILE_OPENINGS=1` on the test command above. This repeats
only the SemVM proof over the captured execution. It excludes the host
interpreter, .zolean, Twist, slab and boundary proofs from both timers.
It checks each schedule against the original public statement and then
changes the settled root to check rejection.

The tiled layout has 22 committed variables before masks. The 21-bit
tables are already too small. Neither 22-bit candidate fits the hiding
layout. A 23-bit table allows testing inverse rates 128 and 256 under a
2²⁵-symbol ceiling. The test uses Standard128, 18 grinding bits and the
query count computed by the Qrom128 parameter builder. The reduced
fiber encoder requires a single stage. The fold column gives the number
of variables eliminated in it. These are experimental parameters.

| Inverse rate | Fold | Queries | Prove | Verify | SemVM proof | Of which opening |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Default schedule | — | — | 152.67 ms | 10.31 ms | 342,256 B | 209,192 B |
| 128 | 6 | 74 | 367.79 ms | 13.95 ms | 295,608 B | 162,544 B |
| 128 | 7 | 74 | 356.80 ms | 13.03 ms | 288,440 B | 155,376 B |
| 256 | 6 | 65 | 645.47 ms | 12.71 ms | 289,968 B | 156,904 B |
| 256 | 7 | 65 | 549.47 ms | 11.87 ms | 279,968 B | 146,904 B |

These are three-run medians with fresh masks. The smallest candidate
saves 62,288 B, or 18.2% of the SemVM proof, at 3.6× the proving time.
Halving the code domain to 2²⁴ symbols with fold 7 gives back 8,472 B
and saves 193 ms of proving. Every schedule spends 133,064 B outside
the opening. The complete ELF bundle still uses the default schedule.

## Which experiment would settle the question?

* First check the join between the two memory views. SemVM commits a
  rolling event accumulator. [Twist](../../dsig-v2/crates/dsig-slab/src/twist.rs)
  verifies its own boundary claims. The wrapper passes no event accumulator
  to `verify_umem_chain`. The test feeds both provers the same trace.
  Establish equality of the ordered operations inside the proved relation
  before claiming full guest memory semantics. One shared table of timed
  events could feed both checks and avoid a separate opening.
* Use one legal instruction stream with a public input and output and no
  accelerator. Run the identical computation dynamically and as lifted
  blocks. Hold statement, memory, privacy and termination constant.
  Then vary loop trip count to separate setup from marginal proving cost.
  Compare against other VMs on the same arithmetic before timing each
  system's accelerated variant.
