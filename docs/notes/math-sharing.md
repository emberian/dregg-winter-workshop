# Sharing a private derivation across public conclusions

Eight prime-existence queries now have one checked, ordered HOL goal.
The proof builder can share typed terms, substitution results and actual
inferences. A verifier with the approved theory root rebuilds the goal from
the eight bounds. It receives one padded Everyday80 certificate. There is
no public list of cache hits or private premise indices.

## What was saved

The public fixture asks for primes at least 2026 through 2033, in order.
Each individual proof and the bundle specialize the same previously checked
unbounded-primes theorem from [the HOL library](math-hol.md). The imports
are identical. The eight existence claims do not require distinct primes.
These inputs measure common subproofs. They are not eight unrelated problems.

| Materialization | Steps | Term/type/list nodes | Memo rows |
|---|---:|---:|---:|
| Eight separate DAGs, sum | 168 | 880 | 608 |
| One arena, repeated specialization prefix | 166 | 381 | 336 |
| One arena and one specialization prefix | 124 | 381 | 336 |
| Same goal with two equality transports | 124 | 380 | 336 |

In the shared version the six-step prefix runs once. The eight instances
avoid 42 repeated inferences, while the package has its own introduction
steps. A repeated bound can reuse the entire prior instance. Repeating
2026 and 2027 four times took 46 steps, 224 nodes and 173 memos. Order
and multiplicity still enter the public goal.

| Everyday80 receipt | Produce | Decode and verify | Bytes |
|---|---:|---:|---:|
| Eight individual standard-class receipts, sum | 8.842 s | 122.915 ms | 3,644,856 |
| Shared prefix, transitivity | 3.483 s | 16.224 ms | 540,872 |
| Shared prefix, two equality transports | 3.391 s | 16.270 ms | 546,416 |
| Repeated prefix, transitivity | 3.532 s | 16.198 ms | 542,128 |

These are single local production runs including serialization, with a
five-check median per receipt on arm64 macOS, two workers. The total
for each alternative assumes it was chosen directly. Trying all three
bundle variants took 10.65 s including verification. Verification here
excludes loading the approved theory and constructing the requested goal.
The receipt is a complete serialized ZoleanCert. Randomized openings
can change its length. A separate shared transitivity run produced the
543,704-byte receipt saved with the research results.

The comparison includes batching, padding and a shared opening. The
repeated-prefix control isolates sharing of inference steps from the
other savings. Within one fixed envelope the last three timings are
close. A private optimization can create spare room for more work
without directly shrinking the current receipt. When evaluating a new
item price the union of missing dependencies, the cost of introducing
its conclusion, and whether that union still fits the public class.

## One target, ordinary inference rules

[Builder::bundle](../../panzk/crates/panzk-zkvm/src/zkhol/bundle.rs)
accepts a nonempty list of step handles with empty hypothesis lists.
Let t be the reflexive equality of the Boolean identity function.
For conclusions p₁ … pₖ construct

    (λf. f p₁ … pₖ) = (λf. f t … t)

where f takes k Boolean arguments and returns a Boolean. Deduction
antisymmetry derives each pᵢ = t. Congruence applies these to the same
function and abstraction closes the selector. No conjunction axiom is
needed. The builder compares the result to an independently constructed
bound term, rejecting capture. The ordinary HOL DAG checker and the
unchanged SemVM book check the actual proof.

The elimination test starts with only the tuple as a local axiom, applies
it to each of the three projections in a three-item example, and derives
each component by beta, equality and transport. The ordered goal builder
also distinguishes swaps, missing items and multiplicity. A fresh verifier
rejected the actual eight-item receipt with the first two bounds swapped,
the last one removed, or the last one replaced by a duplicate. The general
encoding argument has no separate machine-checked Rust refinement.

The [public example](../../panzk/crates/panzk-zkvm/examples/hol_library.rs)
pins the library root and eight symbol numbers. Cold replay checks those
pins against the pinned OpenTheory article and checks discharge of the
reused sequent relative to its imports. The warm path uses the pins directly.
It also builds the numeral independently of the proof builder. The verifier
must approve this theory. No certificate proves that the imported theory
is true. Loading a proof-supplied theory would change the claim.

## Two different incremental checks

* [HOL](../../panzk/lean/PanZk/ZkHol/Incremental.lean) proves that
  successful groups covering all step indices establish checkDag when
  they read one immutable DAG with a valid base. Group order and overlap
  do not matter. It also proves exact equality between checking an
  extended DAG and checking the old DAG plus the suffix. The Rust
  [CheckedDag](../../panzk/crates/panzk-zkvm/src/zkhol/incremental.rs)
  owns the frozen tables and checks suffixes in one or two pieces. A
  rejected suffix leaves the previous steps intact. This applies only
  while the term and memo tables, imports and previous steps are fixed.
  The [221-export replay](incremental-math-sharing.md) measures a median
  of 47 additional steps per export after base admission. The integrated
  example also replayed all seven articles in sections. One run checked
  the frozen base in 11.45 ms and all 66,220 steps in 1.47 ms. These are
  local DAG costs conditional on the article imports.
* [Lean](../../panzk/lean/PanZk/ZkLean/SharedCert.lean) carries a valid
  prefix of typed slots and a private list of root indices. Its public
  input is the ordered list of expected types. Every root must have empty
  context and match its own expected type. Theorems establish preservation
  of old slots, composition of successive checks and inhabitation of
  every requested type. The [test](../../panzk/lean/tests/SharedCert.lean)
  builds one polymorphic identity proof, specializes it twice, then requests
  the first result twice. It rejects a swapped pair, a truncated root list,
  an open-context result and a forward reference. This is a Lean checker,
  with list-based indexing. The ZK bundle measured above runs on HOL.

Neither result makes extending an already issued ZK proof free. Changing
the private table changes its commitment. The benchmark proves the whole
bundle once. A streaming prover would need an authenticated extension
relation, including old reads, immutability, validity of new rows and a
bound on what the sequence of updates reveals. A single checked bundle
also does not provide independent delivery of a component with all other
requested goals hidden.

## What to share next

A substitution result depends on the bindings visible in the source
term. Two larger environments may agree there even if the original memo
keys differ. The [support census](incremental-math-sharing.md) found
57,656 distinct active keys among 94,692 free-substitution rows. It also
found 209,457 incidences in the term support relation. Explicitly listing
the entire support at every node might lose the gain.

An alternative for investigation is to certify a **difference** between
environments. For one added binding, prove non-occurrence on the shared
subtree once. Reuse an earlier substitution result only with this
certificate and exact agreement on type, context, cutoff, operation and
source. Skip an entire branch if a verified summary rules out occurrence.
Otherwise pay for exact checks. A change to a binding shadowed by an
earlier one requires the actual lookup convention. The existing Lean
[free-variable summary](../../panzk/lean/PanZk/ZkLean/ClosureNbeAndPropErasure.lean)
provides a starting point. Its theorem does not automatically cover HOL
or every substitution operation.

For a hidden table, every consumer still owes a checked reference.
Keep row IDs, selected edges and repeat counts inside the proof.
Authenticate the public outputs and the admitted tables. Bind the
producer and consumer rows, enforce typed equality and earlier ranks,
and check lookup multiplicities even for repeated uses. Count the cost
of references and padding alongside the saved row computation. A
public cache of private term digests would expose equality across jobs.

## Disclosure and reproduction

The example uses a fixed public batch envelope across all three internal
derivations. The ordered bounds, pinned library, envelope and serialized
receipt are public. Host counters, search decisions and runtime are
diagnostics on public fixtures. Keep them private for a private workload.
The example does not establish hiding under adaptive selection or joint
hiding across multiple disclosures. It uses fresh randomness per proof.

```sh
export DSIG_THREADS=2
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --features lean-native --example hol_library
tool=target/debug/examples/hol_library
article="$HOME/dev/opentheory/data/theories/natural-prime-thm/natural-prime-thm.art"
out=$(mktemp -d)
set --
for n in 2026 2027 2028 2029 2030 2031 2032 2033; do
  set -- "$@" --prime-at-least "$n"
done
"$tool" "$@" --save "$out/eight.zolean" "$article"
"$tool" "$@" --verify "$out/eight.zolean"
"$tool" "$@" --verify "$out/eight.zolean" "$article"
"$tool" "$@" --compare --search "$article"
```

Omit the article only when verifying against a previously approved theory.
