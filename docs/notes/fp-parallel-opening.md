# Parallel child PCS inside the fixed-point book

16 December 2026. The registered production route verifies both q22
Qrom148 leaf PCS openings inside each first-level parent of the real
four-shard RAM fixture. The ordinary 13-region book remains available.

## Accepted production route

The 48-region Lean book and its q22 plan bytes are pinned under
`panzk/crates/panzk-zkvm/artifacts/sem_vm/fp_parallel_q22/`; `digests.txt`
records their exact lengths, SHA-256 hashes and the book's 48-byte SemVM
digest. The same directory retains both verifier-owned 21-run grammars
used during emission. The receiver selects that book and retains its digest before
receiving a proof. `FixedPointRegistration::from_book` checks the pin,
and the issuer hashes both plan files at registration and checks the
identical bytes when constructing advice. An absent or changed plan
fails rather than falling back to a native child PCS decision.

The book has two positional q22 verifier ranges, one per leaf. It
authenticates the verifier transcript and opening view, checks the
21-run grammar selected by the authenticated mask count, the exact
query ordinal `Q = 223`, every registered product-pair bank scale, and
the 22-round reverse ClaimBatch bank-tail relation. The RAM leaf also
has a following Twist descriptor; that descriptor is counted and pinned
separately from the 21 SemVM runs. Native diagnostics on the two leaf
shapes independently confirmed the per-run scales and final λ²²³.

A non-test Rust issuer produced a two-level parent from four real RAM
shards using `fold_leaves_into_closed_fixed_point_zk_registered`. A fresh
receiver process, given only its own book, retained digest, public
frontier and the latest receipt, accepted it. The full source tree
preflight was skipped on this registered route. The accepted bytes and
logs are in `/tmp/dww-fp-full-accept2.Udxc6mQ4/`.

| Complete local run | Ordinary 13-region book | Registered full-tail book |
| --- | ---: | ---: |
| Root receipt | 989,176 B | 1,072,304 B |
| Cold root verification | 54 ms | 53.5 ms |
| Registered issuer, four shards | — | 20.7 s |

The full-tail receipt is 83,128 B larger than the ordinary receipt.
An additional fresh checker using the pinned project artifact and a new
receiver book pin accepted the same 1,072,304-byte receipt in 61.0 ms.
These are complete randomized runs, not a component-level wire saving
measurement. The same non-test issuer with the earlier no-tail book
produced a 1,067,608 B control receipt that a fresh verifier accepted;
the sound full-tail book added 6,888 B to that control. The registered
issuer makes **zero native leaf PCS suffix
decisions** for its four q22 leaves. It still performs four native Twist
turn verifications, replays the four leaf SemVM coprocessor transcripts
and ClaimBatch proofs to construct authenticated advice, natively
verifies the two recursive child PCS openings at the root, and decides
their public matrix groups. The fresh receiver verifies the one top
SemVM proof and its terminal public matrix claims. It does not receive
or traverse the four child receipts.

This is a real recursive child subclaim, not yet a closed general
recursion theorem. `FixedPointLeafSound.Q22BookExtraction` remains the
weakest-precondition bridge from successful emitted-book execution to
the two checked child batch relations and frontier fields.
The q22 RAM leaves carry no Twist turn: the shard book's op rows are the
memory argument (`GigacircuitShardRegions.shardBook_sound`), and the
parallel book registers each leaf's own runs only. `FpTwistSource`
describes a leaf folded beside a turn; its extraction and the Twist
continuation/PCS soundness are open for that case.
Rust lowering, primitive opening soundness, the Fiat–Shamir good event
and full correlated hiding of the four child proofs, two parents and
root remain explicit assumptions or obligations. The two root-level
recursive child PCS checks are another concrete migration target.

## Earlier diagnostic that found the route

The q22 leaf has a `[5,2]` fold schedule and 190 PCS queries. Its
standalone opening book and a relocated one-child caller both accepted
the real proof. A two-child parent needs **two separate verifier region
ranges**, even when both children have the same width. The public
transcript table is addressed by the region's activation row. A single
range consumes rows 0–214 on child zero. Reusing it for child one starts
the child's local key at zero while the shared region is at row 215.
The emitter now assigns one range to each checked occurrence and refuses
an unmatched child index.

A private diagnostic book disabled only the q22 backward ClaimBatch pad
check. It accepted both child PCS openings inside each first-level
parent and completed the four-shard Qrom148 proof. The issuer called
`ClosedFixedPointRecursiveProver::prove_step_zk` directly with a freshly
altered child Merkle sibling, bypassing the convenience tree preflight.
That candidate trapped in the emitted book. The first-level parent
reported zero native child PCS decisions and two guest opening checks.

| Complete local run | Ordinary book | Diagnostic two-view book |
| --- | ---: | ---: |
| First-level receipt, first pair | 855,440 B | 1,678,984 B |
| First-level receipt, second pair | 855,664 B | 1,685,888 B |
| Root receipt | 989,176 B | 1,067,744 B |
| Cold root verification | 54 ms | 244 ms |

The opening paths are randomized, so one pair of complete receipts
does not isolate a fixed wire saving. The diagnostic moved four leaf
PCS suffix decisions into two first-level proofs. At the root, the two
recursive child PCS openings still receive native decisions. Twist,
child coprocessor replay, public matrix evaluation and the rest of the
SemVM transcript remain outside this inline PCS subclaim.

## Historical bank-tail blocker and repair

The diagnostic initially omitted the reverse ClaimBatch coefficient
recurrence and therefore could not authorize the PCS subclaim. The full
book first trapped because its parent row disabled the coprocessor
descriptor pointer read in parallel mode. After that read was enabled,
the registered grammar compared all 22 RAM child coprocessors with its
21 SemVM runs, overlooking the following Twist descriptor. The final
book authenticates that extra family-10 descriptor and retains the
complete bank-tail recurrence. The accepted production receipt above
uses this repaired relation. No host-supplied ClaimBatch weight or
offset was removed in this step.
