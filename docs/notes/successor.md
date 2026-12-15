# What opening must the next guest accept?

[SemVmProgram::zk_successor](../../panzk/crates/panzk-zkvm/src/sem_vm/successor.rs)
answers this for any one standard hiding trace. Supply the registered
program with all its channels, the public statement, the trace shape and
the verifier's chosen profile. The calculation needs no proof, witness,
execution log, per-book lane indices or list of candidate widths.

```rust
let plan = program.zk_successor(statement, shape, profile)?;
plan.check_budget(eligible_routes)?;
```

Each `OpeningBudget` pairs a complete native PCS descriptor with the
maximum number of logical mask slots supported by that route. Select
eligible routes from local policy first. For instance, the two HOL
openings have the same width but serve different child positions.
A route for one child cannot grant another child extra bank capacity.
A width match alone also misses changes to the profile, query count,
encoding or fold schedule. Deriving the permitted descriptor or capacity
from the incoming receipt would make the check circular.

## Where the counts come from

1. Validate the hiding shape and build the verifier's tiled layout. The
   active regions, pointer families and field cuts come from the book.
2. Use the same layout for the [ordered hidden runs](guest-ordinals.md).
   The last slot endpoint gives the exact pre-batch count. This includes
   the minimum one slot for an otherwise empty run.
3. Pass that count to the [native uniform resolver](../../dsig-v2/crates/dsig-slab/src/zk.rs).
   For each candidate it includes two ClaimBatch masks per committed
   bit variable, reserves five words per mask, places the tiles around
   the bank and uniform blocks, and checks the bank index limit.
4. Read the selected opening from `plan.opening()`. The exact bank ranges
   and logical layout are available through `plan.placement()`. The
   remaining usable words after alignment come from `plan.slack_words()`.
   Free table words and spare guest bank rows have different units.

For an independently verified receipt, `plan.check_opening_shape(proof)`
compares its trace, hidden payloads, products, batch and fixed opening
dimensions with the plan. The verifier can bound merged Merkle paths
without knowing the challenges. For a tree of height h containing m
opened leaves and s supplied siblings, there are m + s − 1 parents.
At depth d from the root there are at least ⌈m / 2^(h−d)⌉ and at most
min(m, 2^d) parents. Later stages omit one symbol per previous fiber.
The shape check enforces those bounds and symbol counts. Only full
verification authenticates the actual sampled indices and equations.

## Scope of induction

This calculation establishes the opening and mask requirement for the
supplied trace. It does not bound the successor's duplex prefix or arena,
prove that all permitted executions stay in a closed set of shapes, or
install a schedule in the Lean guest. In particular, a smaller trace can
activate different pointer families. A proof of closure needs a reason
to cover every reachable shape, beyond checking a single maximal layout.
The [combined capacity experiment](guest-capacity.md) gives a useful
example of the distinction. Structural sparse query ordinals also retain
their separate cancellation assumption.

The library tests compare the plan with ordinary execution and the
authenticated opening of the static-read guest. They also exercise two
security profiles, a one-slot shortfall paired with a wrong descriptor,
a missing hidden run and a truncated opening.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm \
  --no-default-features --lib sem_vm::successor::tests -- --test-threads=1
```
