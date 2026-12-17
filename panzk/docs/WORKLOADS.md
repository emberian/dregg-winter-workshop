# What does a SemVM proof pay for?

[SemVM](../crates/panzk-zkvm/src/sem_vm.rs) runs a book of regions emitted by
Lean. A region is a circuit over 64-bit words with ports for effects. Rust
evaluates it in stages and batches activations of the same region. Reads,
calls and returns need their own consistency checks. The prover commits a
shared table and proves the regions and links against it. The recipient needs
the expected book, public statement and verifier policy.

This saves the cost of proving a CPU interpreter at every instruction.
It works particularly well for repeated calls to the same few regions.
An application can still pay much more for statements about memory, authority
or prior history that are proved separately.

## Reproduce

From the repository root, using the optimized test profile, run

```sh
DSIG_THREADS=3 cargo test --profile test -p panzk-zkvm --test sem_vm_payment -- --test-threads=1 --nocapture
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example sem_vm_dreggos_profile
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example umem_turn_profile
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example zkml_layer_profile
```

These are local CPU measurements on December 14, 2026. Timings vary by load.
The seeded payment comparison uses test randomness. The two DreggOS profiles
use fresh randomness, so the Merkle path counts vary too.

## Spending from a checkpoint

The [payment book](../crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean)
debits 17 then 23, one unit fee each, moving the payer from 100 to 58 and the
fixed recipient from 0 to 40. The private checkpoint includes both balances,
a fee counter that doubles as the sequence and the owner secret. The verifier
checks the book's result against H(trusted checkpoint || claimed successor).
The [test](../crates/panzk-zkvm/tests/sem_vm_payment.rs) includes an execution
over another heap that passes ordinary execution verification and fails the
checkpoint check. The host must atomically replace the accepted checkpoint.
A counterparty still needs the information to use its resulting state.

| Standard128, one seeded run | Default proof | Compact20 proof |
| --- | ---: | ---: |
| First order | 154,720 B | 96,528 B |
| Second order | 156,496 B | 97,248 B |
| Both in one invocation | 156,536 B | 96,728 B |
| Joint proof generation | 45.74 ms | 135.20 ms |
| Joint decoding and verification | 5.13 ms | 5.47 ms |

Add a 32-byte successor per receipt plus the public order. One prover knows
both witnesses. No intermediate state is independently settled. The pair
adds just 440 B outside the opening relative to a single order. Compact20
uses 2²³ encoded symbols, reduced fibers and a distinct transcript. Select it
explicitly on both sides with the policy `SemHidingPolicy::Compact20`
when the data and masks fit 9,216 words. A proof cannot choose the schedule.
The default and oblivious paths retain their existing wire formats.

## Applications

* A [fill-policy decision](../crates/panzk-zkvm/examples/sem_vm_dreggos_profile.rs)
  took a median 60.54 ms to prove and 5.12 ms to verify over three warm runs.
  The median VM proof was 155,440 B. The policy assumes supplied facts.
  Checking it does not move funds or authenticate an external quote.
* A capability-ring push advanced the epoch from 5 to 6 and preserved a
  sibling in prefix memory. Median 377.74 ms to prove and 27.08 ms to verify.
  In one run the VM accounted for 202,952 B, the theorem certificate 414,992 B,
  Twist 5,136 B, RAM opening 71,328 B and two boundary openings 202,448 B.
  Five openings across these parts account for 692,976 of 896,856 B. This
  subtotal excludes framing, roots, claims and public inputs. It uses the
  [16-event artifact](DRIFT_LEDGER.md#capability-ring-book-and-source-observed-2026-12-14).
* The [small zkML adapter](../crates/panzk-zkvm/examples/zkml_layer_profile.rs)
  took a five-run warm median of 15.67 ms to prove and 0.36 ms to verify.
  A synthetic public 16×256 ternary projection plus eight six-bit nonlinear
  lookups cost 5,517 + 7,938 proof bytes. These are native transparent WHIR
  checks outside the VM. The timer excludes grant verification, Twist and host
  resumption. This tests neither full-model execution nor prompt binding.
  The [manual's larger experiment](../../docs/manual/ch13-verifiable-inference-and-zoda.typ)
  measures synthetic Bonsai-shaped matrices and a separate weight opening.

## Where can we remove an opening?

The [RAM control](../crates/panzk-zkvm/examples/umem_turn_profile.rs) runs the
same push sequence. Each row covers only memory proof components.

| Boundary policy | One push | Two | Four |
| --- | ---: | ---: | ---: |
| Independent, 16 words | 279,232 | 558,800 | 1,123,952 |
| Independent, 32 words | 338,672 | 671,808 | 1,351,200 |
| Linked, 32 words | 340,176 | 543,752 | 963,768 |
| Uninterrupted, 16 words | 280,144 | 282,064 | 280,256 |

The independent rows omit continuity. A shared boundary needs enough blinding
for two adjacent claims. The 16-word page fails the span check. Padding to
32 words permits a fair linked control. Fusion works only if nobody consumes
an intermediate checkpoint. Audit the whole application before counting
that saving against the full bundle.

## Where the interfaces show their history

1. A book gets two word arguments and one word result. The initial prototype
   packed two small amounts into a single word. We moved the counter to the
   already authenticated heap, freeing both arguments for full 64-bit amounts.
   Wider requests should use an authenticated input record. Widening every
   internal call would tax small computations too.
2. Heap pointers guarantee consistent contents. The native allocator's fresh
   addresses are a strategy, while the relation permits equal records to
   share a pointer. Programs that need object identity should commit a logical
   identifier. A stateful book also needs explicit input authentication.
3. The ordinary hiding proof reveals which regions ran and size classes of
   activations, arena, hashes and multiplications. Use a public oblivious
   envelope when those facts matter. Its padding is a real cost.
4. Static cross-region shifts require anchored chains. Multi-origin row-zero
   anchors are unsupported. Before generalizing, specify which logical call
   owns each first row. The guard enforces an invariant, so relaxing the
   check alone would be the wrong abstraction.

## Does the faster payment encoder transfer to SemVM?

On December 15 we alternated the pre-change test executable with a new
build of `two_payments_independent_or_shared` three times on Apple Silicon
with two threads. The shared book used the same fixed test seed. The
[FFT changes](../../docs/foundations/recursive-proof-budget.md#what-a-larger-evaluation-domain-really-buys)
apply directly to Compact20. The default schedule has less expansion.

| Paired payment | Proof only | Median prove before | Median prove after |
| --- | ---: | ---: | ---: |
| Default | 156,536 B | 54.0 ms | 52.4 ms |
| Compact20 | 96,728 B | 190.4 ms | 123.0 ms |

Compact20 decoding and verification took 5.62 ms before and 5.64 ms
after. The 32-byte successor is extra. All six payment tests passed.

## Checking a HOL4 library theorem

The [library test](../crates/panzk-zkvm/tests/zkhol_library_theorem.rs)
replays the nine vendored [HOL4 core-theory articles](../articles/hol4)
in theory order: 492 exports, 115,326 primitive inferences, 80 definitions
taken as axioms. It slices out one theorem's whole derivation, back to the
articles' imports and definitions, and proves it on `zkhol_semvm`. The
receiver holds a pinned theory root (names, strings and the ordered axiom
sequents) and builds the goal hash itself from the statement. The proof
does not show that the axioms hold or that the definitions are
conservative. The derivation stays hidden apart from its size class and
which regions ran.

| Theorem | Primitive steps | Arena / memo rows |
| --- | ---: | ---: |
| `boolTheory.IMP_ANTISYM_AX` | 565 | 1,205 / 2,119 |
| `optionTheory.OPTREL_eq` | 3,593 | 6,587 / 15,348 |
| `pairTheory.transitive_LEX` | 6,452 | 11,985 / 38,695 |
| `sumTheory.SUM_EQUIV` | 8,411 | 18,556 / 53,814 |

These derivations replay and pass `check_dag`. Proving them is pending: the
test's integrator gate on hbox has not run yet. Its prover and verifier
numbers, activations and peak memory will go here with the pinned theory roots.

`pairTheory.WF_LEX` (9,986 steps, 74,692 memo rows) checks natively. The book
cannot take it: `countsWord` packs the four table lengths into 16-bit fields.

## Checking a Lean kernel proof term

[Regime 1 of the zkLean benchmark](../crates/panzk-zkvm/examples/zklean_reproducible_bench.rs)
checks the proof term Lean's kernel exported for each theorem in the universal
`zklean_semvm` book. The verifier calls `verify_closed` with two values from
its own copy of the `.export`:

* the goal hash of the theorem's type as the file states it, every bound
  variable universal (for `u64_roundtrip`, the `∀ x : UInt64` statement);
* the environment root of the 2,116 `Init` declarations before the benchmark
  theorems: 7,682 Merkle leaves, root `d55962e0…`.

Every declaration under that root is taken by its stated type: definitions,
inductive types, recursors and the `Init` lemmas the proof cites are not
checked again. The theorem itself is not an entry of its own environment.

| Lean theorem | Facts (after ProofCompiler) | Activations | Arena cells | Sponge blocks | Proof | Prove | Verify |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ZkLeanBench.one_add_one` | 715 (708) | 5,906 | 18,036 | 1,284 | 763,760 B | 3.14 s | 46.1 ms |
| `ZkLeanBench.u64_roundtrip` | 25,085 (24,342) | 165,215 | 457,072 | 23,629 | 1,055,472 B | 46.2 s | 29.4 ms |

Standard128 hiding proofs under the Qrom128 target, fixed benchmark seeds.
Measured on hbox (i9-12900, 24 threads, all cores) on December 17, 2026:

```sh
cargo run --locked --profile test -p panzk-zkvm --example zklean_reproducible_bench -- --regime 1 --no-e80
```

The process peaked at 24,007 MiB. That run also proves `one_add_one` and the
reflective LRAT path for the same `u64_roundtrip` statement, so the peak is not
`u64_roundtrip` alone. On a 6 GB cap the process was stopped once
`u64_roundtrip` proving began. Executing the book natively took 1.3 s.

## Optimizing exported Lean derivations

The [private proof compiler](../crates/panzk-zkvm/src/proof_compiler.rs) rewrites
the derivation before SemVM execution. A scaffolding pass used to snapshot the
whole redirect table twice per fact. On a 64-bit host this requested
`16 × facts²` bytes of copying per pass, about 10 GB for the larger example.
Both walks now borrow the table. Between hash-consing and final pruning, level
and expression IDs are append-only. Each optimization round extends the metadata
of the previous prefix, hashing each node once. The fact traversals use bounded
premise buffers and reuse sub-DAG costs when no exact redirects occurred.

| Lean export | Input facts | Expressions | Before | After |
| --- | ---: | ---: | ---: | ---: |
| ZkLeanBench.one_add_one | 715 | 510 | 2.234 ms | 0.895 ms |
| ZkLeanBench.u64_roundtrip | 25,085 | 10,856 | 849.762 ms | 43.131 ms |

These are medians for `ProofCompiler::compile` alone on December 15, 2026.
A local comparison compiled the old (workshop `98bcd3fc`) and new compiler
sections together at opt-level 3 against the same library, alternating order
over nine pairs. The resulting witness debug representations agreed. Both
executions reproduced each export's goal hash. The timings exclude parsing,
derivation generation, execution and ZK proving. Run the existing benchmark
at each revision to inspect this stage separately.

```sh
DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example zklean_reproducible_bench -- --regime 1 --skip-prove
```
