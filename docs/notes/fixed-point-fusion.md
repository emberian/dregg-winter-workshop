# Fixed-stride reductions in the recursive book

The [Lean book](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean) and
[arena builder](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
now use 12 regions. Regeneration changes the verifier book digest.
The serialized program shrinks from 189,909 to 181,097 bytes. These are program
bytes. The proof carries a digest of the program, so measure that separately.

A child has exactly one hidden ClaimBatch reduction per opening. The child
descriptor gives the final value's word offset and the first challenge offset.
Region 4 traverses exactly the plan's bit-variable count. Each round takes ten
absorbed words and advances one 18-word squeeze block. It uses the same rho
both to check the permuted code point and to reduce the quadratic message.
The last message ends at the value that enters the opening digest. The old
separately selectable sumcheck list and both copies of its routing table
are gone. The old list header is reserved zero.

For public matrix groups the RLC walk must end at the first round message.
The matrix sumcheck now checks each folded coordinate against the next squeeze
once, moving that check out of the loop over source claims. Each source still
contributes to the equality weight. For a singleton the book checks the source
point and value directly. There is no matrix round table.

The [slab verifier](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs) exports
the actual initial constant and tiling weight to Rust even if the opening value
is zero. Rust used to back-solve the weight from the final product. The book
checks the reduction against supplied endpoints. Deriving the initial claim,
weight and hidden bank residual **inside the book** remains open. The host
still checks child openings and Twist and derives the source matrix claims.
Checking local strides also does not prove the whole transcript parse or
authenticate a RAM shard's dictionary transition.

## Reproduction

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- zero_child_opening_retains_query_weight gigacircuit_sparse_ram_qrom148 --nocapture --test-threads=1
```

Set `DSIG_FP_EVERYDAY80=1` to prove and verify a second, standalone terminal
SemVM proof against the same execution. This adds an extra proof to the timed
fold. The demo must fail under the actual recursive profile. A whole-cone
budget of 80 still selects at least Standard128 in DagPcd. The slab maps
Everyday80 to Classical128 and it cannot simply replace that schedule.
The RAM fixture continues to require Qrom148 and a fresh verification process.

## Measurements on four RAM shards

One paired local run with two threads produced the following sizes. Opening
counts use `opening.byte_len()`, leaving the eight-byte length in the remainder.

| Same terminal execution | SemVM bytes | Opening | Remaining |
| --- | ---: | ---: | ---: |
| Everyday80 standalone | 789,712 | 381,144 | 408,568 |
| Qrom148 | 977,424 | 568,856 | 408,568 |

The standalone trial took 8.66 s to prove and 38.83 ms to verify with other
builds running. Its proof was rejected under Qrom148. The Qrom148 public
receipt added 6,224 bytes. An independent run without the extra terminal
trial took 14.93 s for the fold and 52.40 ms for the cold check including
registry construction. It produced a 985,424-byte receipt. Random openings
vary. The non-opening portion fell by 19,000 bytes relative to the 427,568
baseline. The regression also changes the first child's residual by one bit
and checks that the emitted book traps before proving.

## Second pass, transcript views

The final program is 174,722 bytes. Region 9 now reads four descriptor words
and addresses the existing absorbed singleton point (stride five) or folded
challenge squeezes (stride eighteen). The source equality calculation uses
that view directly. The earlier comparison against a fresh point copy is gone.

On the updated book the standard Arena section used 86,784 bytes. With
`DSIG_SHARED_ARENA=1` the experimental common rounds used 60,264 bytes.
The shared run measured 759,096 bytes for the extra Everyday80 proof and
951,104 bytes for the Qrom148 public receipt. See the
[paired accounting](../foundations/workshop-report-dec15.md). Keep this
experiment opt-in pending joint hiding analysis.

## Recursive source binding

The child matrix digest is now reconstructed in region 9 from the parent
fold's absorbed source points and values. Child descriptors no longer carry
an independently supplied four-word matrix digest. Each group has a cursor
and original source count per recursive child. Adjacent cursors share a cell.
A nonzero count consumes one source. A zero count skips that child in the
group. The last cursor covers the whole group when all children are recursive.
Mixed levels place recursive sources first and retain host-derived leaf sources.

This closes the recursive matrix handoff conditional on the transcript
addresses and child opening obligations. It does not close the parser,
derive leaf ragged claims in the book, or prove the child PCS opening.
The source count is hashed into the reconstructed child commitment.
Changing that count while retaining every child statement and parent fold
must trap in the emitted book.

SemVM now records the hidden verifier once and retains an owned continuation
for its PCS suffix. The continuation runs after transcript recording closes,
using the same challenges, commitment and folded bank query. A nested recorder
cannot be used with the current duplex tap cleanup. Twist still has its own
host verification and extraction. Final public matrix evaluations remain
host work.

The four static entry calls originally had only two widths unique among
pointer sites. Reusing region 9 for child reconstruction gives it another
incoming call. Static route counts therefore cannot be read as the number
of removable wide-link arguments.

No masking schedule changes in this pass. Shared Arena rounds remain opt-in
and require joint hiding analysis over all shared challenges and disclosures.

The scoped three-test run passed, including changed child multiplicity and
cursor traps and fresh-process receipt verification. On the four-shard
Qrom148 fixture the baseline receipt was 980,616 bytes with 567,296 opening
bytes. The new receipt was 987,696 bytes with 567,864 opening bytes and
6,224 bytes of public receipt overhead. Non-opening SemVM communication
increased from 407,096 to 413,608 bytes, including the eight-byte opening
length. The added obligation costs 6,512 fixed bytes. The earlier report's
407,088 convention excludes that length. Cold registry construction plus
verification took 51.58 ms. These runs use separate Arena rounds.
