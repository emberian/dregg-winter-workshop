# Fixed-stride reductions in the recursive book

The later [registered Sheetpan cycle](fixed-cycle.md) consumes a whole
projected child verifier with one reusable Step key and executes a
four-payment continuation. It is a separate circuit path. The 13-region
SemVM book measured here still has the child opening, Twist and transcript
grammar obligations stated below. No result from the cycle silently
discharges those book-specific checks.

For the original holographic query, compiling the matrix walk against
authenticated transcript views removes its separate matrix block
descriptors and repeated source-claim traffic. In the measured
four-shard Qrom148 comparison, Arena words fell from 273,462 to
188,992 and the non-opening SemVM portion fell by 3,208 bytes. The
complete receipts were 990,280 and 991,520 bytes because the second
randomized opening was 4,448 bytes larger. The host still verified the
child PCS openings and Twist transition and recorded full native duplex
blocks. Thus the fixed communication saving is real, while this book
alone did not remove the host verifier dependency.
On the later root run, host preflight took 0.79 ms, child verification
and recording took 83.49 ms including PCS, and matrix construction took
16.93 ms. The two child opening payloads read there totalled 904,192
bytes. These are one-run local timings with two workers, before parent
proving. They are an inventory of remaining host work, not an accepted
host premise for a recursive proof.

The current 13-region book derives the ClaimBatch starting value in its additional region. See the [sequential counter](portal-recursion.md) for the wire experiment and the later 13-region comparison below.

## Earlier 12-region measurement

The [Lean book](../../panzk/lean/PanZk/Zkvm/FixedPointSemVmVerifier.lean) and
[arena builder](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
used 12 regions at this point. Regeneration changes the verifier book digest.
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

SemVM records the hidden verifier once. The duplex recorder now restores
its parent exactly once, even during unwinding. Pausing it at the aligned
handoff lets the host immediately verify the PCS suffix on the same
transcript, commitment and bank query. This removes the previous owned
copy of every child opening. Twist still has its own host verification and
extraction. Final public matrix evaluations remain host work.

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

## Contracting leaf side queries

The hidden ragged verifier uses the same field challenge γ for wiring and
constants, drawn after all outer finals. Both public oracles have the three
sides A, B, C and a zero fourth side. Set x = γ/(1+γ). In characteristic
two, the multilinear selector at (x,x²) has coefficients
(1,γ,γ²,γ³)/(1+γ)³. One evaluation times (1+γ)³ thus gives the exact
linear combination A + γB + γ²C. The folded claim carries the unscaled
evaluation, which the ordinary matrix decider can check directly.
At γ = 1 we retain all three Boolean queries with no redraw.

This derivation uses the actual tapped challenge. The test compares the
scaled result against the independent transparent verifier with nonzero
constants on all three sides. The host still checks the hidden ragged
equations. A future book consumer must bind the challenge and apply the
scale when reconstructing those equations. No fresh mask or opening is
needed for this public matrix identity.

An isolated comparison on the same 13-region book used the induction
lane's separate-side control and the contracted version. Both RAM runs use Qrom148 and separate Arena reductions.

| Four shards | Separate sides | Contracted |
|---|---:|---:|
| Source claims per two-shard node | 36 | 12 |
| First pair Arena words | 108,018 | 104,518 |
| Second pair Arena words | 108,298 | 104,798 |
| Terminal recursive source claims | 12 | 12 |
| Terminal Arena words | 275,844 | 273,462 |
| Terminal SemVM outside opening payload | 418,392 B | 418,392 B |
| Opening payload | 568,488 B | 576,120 B |
| Public receipt | 993,112 B | 1,000,744 B |

Every terminal section except the randomized opening matched in size.
The recursive fold still consumes one root per matrix per child. The
smaller leaf transcript alone buys no fixed terminal wire savings here.
On the sequential counter the first receipt measured 667,800 versus
626,056 bytes and the fifth 913,472 versus 921,848. Each step reopened
the preceding receipt in another process. Single observations include
opening variability.

### Bank residual boundary

The Solana row verifier's fixed 578-slot schedule suggests a second use
for transcript views. In the slab recorder the two product equations are
`e·a + α + z` and `z·b + e·product + cross`, in that order. For a product
at index j in a run of p products the absorbed product, cross and opened
words start at `a_cross_off + 5*(j-p)`, `a_cross_off + 5*j` and
`a_cross_off + 5*(j+p)`. The α mask has no public send. Its coefficient
still enters the bank query. The same coefficient for each padded send
also multiplies the corresponding public word in the residual.

Region 5 currently checks slot totals and reads the seal challenge.
It still needs the two factor expressions, the exact order of zero checks
for each active family, and the bank opening that consumes the resulting
coefficients. SemVM's variable shapes prevent transplanting the 578-slot
schedule. The recorder and the Solana implementation agree on the local
product equations. This observation alone closes no additional obligation.

### Integrated check after inline PCS verification

Seven duplex tests and four PanZK tests passed on the 13-region book.
The sequential Qrom148 counter reopened across five processes and measured
625,768 bytes at bootstrap and 909,584 at step five. The four-shard RAM
receipt measured 990,280 bytes, including 6,232 public envelope bytes.
Registry construction and cold verification took 50.37 ms. The same
terminal execution produced 984,048 SemVM bytes under Qrom148 and 797,600
under standalone Everyday80. Opening payloads were 565,656 and 379,208
respectively, leaving 418,392 bytes in both. The Everyday80 proof failed
under the recursive profile as required.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dsig-field --lib -- duplex::tests
DSIG_THREADS=2 DSIG_FP_EVERYDAY80=1 cargo test --offline --locked -j2 -p panzk-zkvm --lib -- sequential_receipt_survives_prover_exit gigacircuit_sparse_ram_qrom148 ragged_points_follow_hidden_round_draws zero_child_opening_retains_query_weight --nocapture --test-threads=1
```

## Direct matrix transcript and projected draws

The current book keeps 13 regions. Region 1 has two callers. Entry supplies
a nonzero descriptor pointer for the child transcripts. Region 9 supplies
zero and starts a fresh, zero-state matrix transcript for a multi-source
group. Its first five words are the format word, context length and
`panzk-zkvm/fold-group/v1`. The matrix tag determines the header length.
Region 10 independently requires the source walk to end at the first
quadratic message.

The matrix walk absorbs the prefix in blocks of at most sixteen words,
drawing α on the last block even if it is full. Exactly n ten-word messages
follow, each drawing one ρ. The book checks these outputs at the addresses
used by the reduction and root digest. The final scalar has no later
challenge consumer. It enters the final equation and the root digest.
Singletons check their sole source directly and need no matrix draw.
No matrix block descriptors remain. The production path records the
prover's messages once. Tests compare with the native fold verifier and
change context, α, first ρ and the final-value offset independently.

Every current squeeze consumer addresses only the first five words.
Each output view now uses three aligned cells instead of nine. All 25
state words still pass between permutations. The child recorder retains
the complete native blocks on the host. New consumers of later lanes
must widen the view or derive the extra words directly.

This binds the matrix fold's local Fiat–Shamir schedule. It does not
authenticate the entire child transcript grammar or derive child PCS
verification. Two static entry candidates remain (widths 33 and 14).
Both widths are shared. The matrix caller now also needs width 38.
No hiding schedule changed.

On the same four-shard fixture, before and after the direct matrix walk:

| Terminal execution | Separate fold descriptors | Direct fold walk |
|---|---:|---:|
| Arena words | 273,462 | 188,992 |
| Arena link | 96,216 B | 86,336 B |
| Wide execution links | 71,872 B | 78,224 B |
| SemVM excluding opening payload | 418,392 B | 415,184 B |
| Qrom148 opening | 565,656 B | 570,104 B |
| Complete Qrom148 receipt | 990,280 B | 991,520 B |

The fixed portion fell by 3,208 bytes. Opening variability exceeded the
saving in this run. Standalone Everyday80 used 797,192 bytes including a
382,008-byte opening and was rejected under Qrom148. The five-process
counter reached 920,288 bytes at step five. Four tests passed, including
the cold RAM check at 50.71 ms with registry reconstruction.

## Child ClaimBatch challenge locations

Each child squeeze view now uses its sixth word for the end of the absorbed
interval, the duplex call ordinal, and that call's reset bit. Region 1
checks this word alongside the five challenge limbs. The entry compares
the child squeeze count against the actual replay. Matrix squeezes have a
separate schedule and retain a zero sixth word.

Region 3 takes the first round's squeeze index. It checks that γ and all
rounds lie in the child squeeze range and that γ's absorbed interval ends
at the first quadratic message. Region 4 checks that each ρ comes from
the next permutation call, with no reset, at exactly ten more absorbed
words. The checks add no squeeze cells. They close this local scheduling
obligation. The prefix before γ, child-to-snapshot association, coefficient
weights, bank residual, and the PCS verification still need separate
arguments.

Packing each child descriptor into one cell halves its routing table.
The low two flag bits carry reset and squeeze, with block length above
them. The other word holds the optional snapshot location.

On four RAM shards the terminal Arena fell from 188,992 to 167,450
words. The fixed SemVM portion grew by 80 bytes to 415,264. The complete
Qrom148 receipt measured 988,080 bytes, including 566,584 opening bytes.
The same execution produced 796,952 SemVM bytes under standalone
Everyday80, including 381,688 opening bytes. Four scoped tests passed.

## Entry calls with a known first row

Entry calls regions 1, 3 and 5 before any earlier call can reach those
regions. We lower these calls using SemVM's existing row-zero binding.
The group loop stays dynamic because the child walk can enter it before
entry asks for the parent matrix digest. The route census now considers
reachability from earlier entry calls. A later incoming pointer site
does not preclude the earlier positional binding.

| Terminal RAM receipt | Dynamic entry calls | Three row-zero bindings |
|---|---:|---:|
| Wide execution links | 78,304 B | 66,808 B |
| Positional links | 33,184 B | 41,608 B |
| SemVM excluding opening payload | 415,264 B | 412,192 B |
| Qrom148 opening payload | 566,584 B | 572,856 B |
| Complete Qrom148 receipt | 988,080 B | 991,280 B |

All six wide pointer widths survive because other callers use them.
Moving the three sites saves 3,072 bytes outside the randomized opening.
Relative to the first 13-region run before direct matrix and child
squeeze views, the fixed portion is 6,200 bytes smaller. A separate
Everyday80 proof of the same terminal execution used 794,264 bytes
including a 382,072-byte opening. It failed the Qrom148 verification
as expected. The cold Qrom148 check took 51.34 ms with registry setup.
The sequential Qrom148 counter passed five processes and reached
912,416 bytes at step five.

Measured host work at the root was 0.79 ms for public preflight,
83.49 ms for child SemVM verification and recording including PCS,
and 16.93 ms for matrix work including construction of the folds.
The two child opening payloads consumed by those host checks totalled
904,192 bytes, including ClaimBatch as well as PCS. At each two-leaf node Twist preflight took 24–26 ms,
child verification and recording took 61–66 ms including Twist
extraction, and matrix work took 17–19 ms. These timings are from one
local run with two workers, before proving the parent. The cold verifier
checks the final proof and public matrix claims. Independent verification
of every child opening and Twist transition still requires closing
those checks in the book or carrying verifiable evidence for them.
Shared Arena rounds remain an opt-in joint hiding experiment.

## Sequential prefix and bank handoff

The sequential replay now enforces alternating child starts and opening
snapshots. Snapshot word 25 carries the start and first-squeeze boundary.
The child row checks the protocol context and uniform-mode context, the
parameters and statement offsets, profile, root, run zero and entry segment.
It walks the coprocessor shape vectors [1,1,slots−1], checks their total
and connects the first entry claim constant to ClaimBatch.

Product seal challenges must occur at the end of their cross terms.
The folded bank challenge λ follows the final ClaimBatch value in the
next call, and its descriptor must name the same child opening snapshot.
These checks preserve the actual five-word absorbed final value.
The bank-aware opening checker is documented in [fp-pcs](fp-pcs.md).

A standalone SemDsl fixture now derives all 81 coefficients and the scalar
for the complete single-entry bank under both plain entry modes. This
covers its two zero equations, two product equations and ClaimBatch.
The full recursive child still has additional coprocessor families,
whose factors and zero equations must generate the same bank digest
consumed by the PCS verifier. The compressed tiling-weight walker checks
the field arithmetic on real child queries, while the logical query
points and placement remain host-derived.

The separately implemented [SCTR0001 counter](recursive-counter.md)
uses Sheetpan's existing recursive verifier and a formally justified
rank projection. Its five-process result measures an actual parent-proof
relation. General hiding SemVM induction remains the objective of these
components.

The integrated prefix/bank-boundary book passed the four existing scoped
checks, plus the standalone entry-bank and maximum-width weight tests.
The five-process SemVM counter receipts measured 627,816 / 847,392 /
923,120 / 911,944 / 918,800 bytes. Its committed variable count was 20
for the leaf and 25, 28, 29, 29 for successive predecessor shapes.
The four-shard Qrom148 receipt measured 990,520 bytes including 571,256
opening bytes and 6,232 envelope bytes. SemVM outside the opening used
413,032 bytes. Cold registry plus verification took 53.18 ms.
