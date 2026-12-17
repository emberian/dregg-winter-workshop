# Registered transitions, recursive proofs and useful work

[The endpoint compiler](endpoint-recursion.md) now registers hash ports alongside the flat word system and consumes the final proof through Lair policy.

The [Sheetpan registration API](../../dsig-v2/crates/dsig-sheetpan/src/transition.rs)
accepts a flat WordAnd program, four state inputs, four state outputs and
a number of live transitions per block. The application chooses a relation.
The same key verifies each step and its predecessor. A fresh verifier
takes the registered program and ports, initial state, logical count,
expected endpoint and the final canonical SSP1 bytes. A successor also
needs the next block's witnesses. The proof contains both Merkle
canopies. There is no separate prover tip to retain.

The implementation is transparent. Advice is existential, and a proof
of reachability does not identify a particular sequence of messages.
The verifier must fix any intended commitment to external inputs in
the state transition. Sheetpan uses its fixed Classical128 parameters
and a length-dependent history bound. Hiding is a separate requirement.

## What the current programs exercise

The mixer, masked exchange and register permutation are synthetic
fixtures. They make branch selection and packing easy to check. A counter
alone could get by with arithmetic on its height. A registration instead
changes the parent verifier, including its evaluation of the registered
gates and its state links.

| Program | Logical steps | Last complete proof | Fresh verification |
|---|---:|---:|---:|
| Masked exchange, one per block | 2 | 525,960 B | 21.26 ms |
| Nonlinear mixer, three per block | 6 | 526,536 B | 25.60 ms |
| Nonlinear mixer, 64 per block | 128 | 527,688 B | 21.01 ms |
| 128-row permutation, 16 per block | 32 | 525,256 B | 21.13 ms |
| 2,048-row composed permutation, one per block | 2 | 524,120 B | 38.77 ms |

All examples used two blocks. The permutation packings reached the
same endpoints after 4,096 nonlinear rounds and used different keys.
Measurements are individual runs. Key construction is separate. Use
[transition capacity](transition-capacity.md) for the actual resource
limits and [the counter](recursive-counter.md) for the earlier rank
projection.

The public four-word state is 256 bits. A registration chooses the
smallest padded lane large enough for its words and equations, then
uses a prefix of the 4,096-word batch. All physical lanes satisfy the
relation. Only the live prefix participates in the state path. Smaller
programs can amortize the recursive prover by putting more steps in
the prefix. The SSA instruction banks can fill before the word table
does. The `capacity` command reports actual post-compilation usage.

## What changes when we repack a program?

[TransitionPacking](TransitionPacking.lean) proves both directions of
the relationship between source runs and padded chains at every supported
scale and positive block count. The reverse direction supplies padding
even when the relation is partial. It reuses a valid lane from the run.

If one registration implements 128 application rounds per lane and
uses 16 live lanes while another implements 2,048 rounds in one lane,
both describe the same reachable endpoints after equal block counts.
The theorem needs a two-way specification of each registered program.
The measured permutation runs above are examples. They do not discharge
that hypothesis for arbitrary inputs. A receipt remains specific to its key.

For soundness alone, a forward simulation suffices. Under the existing
lowering, fixed-log and count assumptions, `application_sound` derives
a run of exactly `rounds * steps` or retains the explicit collision and
bad-opening alternatives. `lake build WorkshopNotes` in `docs/` checks
the entire dependency path.

## Cost of moving evidence

The old prover treated five prior claims as dense weights over every
bit of the 32 MiB witness. Their fixed Boolean high coordinates select
segments. Evaluating just the occupied segments cuts the visited positions
from 1,342,177,280 to at most 84,672,512. Factoring each point into
two small equality tables replaces a 10 GiB temporary per dense
expansion. The persistent inner weight table is still 10 GiB.

| 128 mixer updates in two processes, plus fresh verification | Elapsed | Peak RSS |
|---|---:|---:|
| Factored segment weights | 84.14 s | 15.53 GiB |
| Also share the packed outer rounds | 26.25 s | 14.02 GiB |
| Also keep four inner rounds packed | 17.44 s | 11.54 GiB |

The last run proved the blocks in 8.53 and 8.37 seconds. Both
fixed-seed controls using three lanes reproduced the earlier receipts
byte for byte. Concurrent work affects wall time. The measurements used
warm two-worker local builds. Neither packed implementation shares
private masks between proofs.

## The control that matters for short histories

The [native replay control](../../panzk/crates/panzk-zkvm/examples/profile_transition_replay.rs)
runs the witness compiler and checks the generated rows and links. With
a warm key it averaged 16.04 µs for 64 mixer steps over 10,000 blocks
and 49.26 µs for 16 permutations over 1,000 blocks. Each trial carries
the previous output forward. This excludes data delivery and setup.

In this example replaying 128 updates takes about 32 µs, versus 21 ms
to verify the final receipt. Sending the 128 public advice words takes
1,024 bytes, versus 527,688 proof bytes. At constant rates, about
1,030 blocks of public advice match the receipt's bytes and about 1,310
blocks match the warm verification time. These are rough crossover
estimates for one specific task. A verifier may want a commitment to
the messages, availability of the trace, or privacy. The mixer statement
only establishes reachability.

## Where the assumptions are

The [Lean transition theorem](TransitionSheetpan.lean) turns all lanes
of each committed block plus the three sets of state links into an
exact run of the registered relation. It accounts for the header's
physical count, the logical count and padding. Its lowering hypotheses
still require the actual coprocessor claims to imply the compiled rows
and wiring, and the recursive parent linkage to hold.

The [fixed-log extraction interface](../../panzk/lean/PanZk/Zkvm/ScopedSheetpan.lean)
ties the witness to a matching commitment in the same log. The older
contract quantified over arbitrary logs after the commitment bundle
was fixed. A singleton log with a different key would make an honest
all-true bundle impossible under that premise. The revised theorem
retains the collision and bad-opening branches. It does not establish
that the deployed transcript refines the framed-XOF model.

## Reproduction

Run under the workspace build lock with two workers.

```sh
export DSIG_THREADS=2 CARGO_BUILD_JOBS=2
(cd docs && lake build WorkshopNotes)
cargo run --offline --locked -j2 --profile test -p panzk-zkvm --example profile_transition_replay
cargo test --locked -j2 -p dsig-sheetpan --test cycle -- mixer_cycle_from_anchored_tip --test-threads=1
cargo test --offline --locked -j2 -p dsig-sheetpan --test transition -- --test-threads=1
target/debug/examples/recursive_transition dsig-v2/crates/dsig-sheetpan/descriptors/transition_permutation.wprg 16 capacity
```

The [PanZK evaluator](../../panzk/crates/panzk-zkvm/src/word_ivc.rs)
uses the existing native witness compiler to fill intermediate words
from the four state words and explicit advice indices. A relation can
be provable from an externally supplied witness even when this
straight-line evaluator cannot solve it automatically.

## Remaining SemVM obligations

A WPRG row is only the arithmetic of a region. Calls, memory,
coprocessor effects, proof opening and bank terms all carry additional
obligations. Registering the word rows alone gives an estimate of gate
cost. It cannot certify an execution of that region. The
[opening experiment](fp-pcs.md), [bank checks](fp-bank.md) and
[fixed-point measurements](fixed-point-fusion.md) track those obligations.
The full hiding verifier must accept its own output shape, independently
derive the bank and query, and close the predecessor opening. A single
successful standalone opening check addresses only part of that test.

## Node admission and recovery

The optional [native node stream](../../panzk/crates/panzk-zkvm/src/spined/transition.rs)
registers the WPRG, number of logical lanes per block, initial state and
advice positions at genesis. Anyone may submit a valid extension.
The node reconstructs the latest block with the public advice and checks
its rows against the current local endpoint. Independently it verifies
the cumulative proof against the registered key, genesis, count and new
endpoint. A nondeterministic application may admit several paths between
two endpoints. Exact history identity needs an application commitment
to the messages and ordering in its state.

A record consists of the opcode, count, four words, public advice and
a 50-byte receipt digest. With 64 one-word advice values and 54 bytes
of journal framing the increment is 657 bytes. The node writes the
inactive proof file before appending and syncing the compact record.
Keep the journal and its two rotating `.ivc.0` and `.ivc.1` files
together. A snapshot can skip old host mutations. Application opening
replays its compact records and verifies the most recent receipt.
An identical retry at the tip is idempotent. A stale count, inconsistent
local transition, mismatched receipt or missing active proof is refused.

On loopback, two processes proved 64 mixer updates apiece. After each
submission the same request was retried, the daemon stopped without a
graceful shutdown, and the producer's witness and receipt files removed.
A new node exported the exact prior receipt. The second producer consumed
the exported bytes. A fresh verifier accepted the last receipt in
21.76 ms plus 61.36 ms for setup and refused it under the store key.
The two proof files measured 527,400 and 527,688 bytes. A second
test against the Cargo-built daemon used three updates per block and
169 journal bytes per acceptance. It rejected different advice, recovered
the current generation after a torn journal tail and an uncommitted
inactive file, and refused to open a damaged active generation. The native
node's checkpoint, consensus, nullifier, vault and Lair decisions remain
separate. This stream grants no permission to spend or change those facts.

```sh
# DIR holds 3-0.ssp and 3-1.ssp: two three-lane mixer blocks from the recursive_transition example.
DWW_SPINED_MIXER_DIR=DIR cargo test --locked -j2 -p panzk-zkvm --lib -- \
  spined::transition::tests::transition_tip_replays_across_snapshot_and_retry --test-threads=1
```

For the wire protocol see [spined.rs](../../panzk/crates/panzk-zkvm/src/spined.rs).
Use `panzk-spined --help` for registration, submission and export flags.

## Factoring priorities

1. The application occupies only 4,096 of 4,194,304 committed words.
   The 4,096-word budget buys one wide circuit or many linked narrow
   transitions. Repeated state updates can amortize the parent verifier.
   A full offline replay of a public four-row predicate costs far less
   than a fresh proof. Compression earns its cost when the recipient
   needs to avoid a long history or trust in the previous producer.
2. The 10 GiB inner weight table dominates residual memory. Each word
   has a bit profile and a word weight. Keeping these factors separate
   through six bit rounds would permit word folds over 2²² entries.
   This requires compatible contributions from every coprocessor,
   including the transcript, FFT and ring switch.
3. The native and recording SemVM paths now share the same ordered
   coprocessor declaration. Lean still has to derive the same schedule,
   shapes, query order and bank equations. The useful next compiler
   boundary is one description of an absorbed interval, its challenge
   sequence and its equations, consumed by both backends.
4. The node stream establishes application continuity. Real settlement
   needs a separately authorized effect. A Lair policy or Anchorcall
   must bind the accepted computation, account, request and consumption
   state. A watcher seeing a valid proof alone provides no finality.

### A concrete size threshold in hiding recursion

The compact PCS verifier reconstructs the five code indices of each
logical mask slot. This reduced the first predecessor opening layout
from 134,217,728 words to 16,777,216. In the opt-in 28-region composition,
the leaf opening ran inside the parent. The second receipt used 1,219,776
bytes and verified from the registered books in a fresh process.
The predecessor opening and provenance of the bank still matter.

The [path-independent envelope](recursive-shape.md) prices the largest
permitted merged climbs. Three nested opening proofs measured 972,744,
1,072,808 and 1,074,280 bytes. Their committed dimensions were 30, 30
and 30 bits. The first proof produced 10,087 mask slots. The next two
each produced 12,660, and another execution projected the same shape.
A cap of 10,240 would have fitted the first input and failed on the next.
The measured fixed envelope leaves just 140 masks and 30,742 words.
Adding the complete prefix, application and bank changes that recurrence.
Even the experimental leaf-only composition already needs 17,226 masks
at the second step. Closing the whole hiding verifier needs a different
allocation of work between those components. The public caps remain an
experiment; joint hiding of any shared reductions needs an argument.
