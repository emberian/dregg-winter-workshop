# One circuit for two registered settlement statements

The relay is a sizing experiment. It has one entry in addition to the
nine existing transparent verifier regions. Its registration consists
of two **descriptor names**, fixed in the program. The first must come
from the designated custody book and the second from the designated
custody span book with its fixed key registry. Anyone choosing a new
pair is choosing a new program and would need a new circuit commitment.

A closing has no vault statement of its own. In the second fixture the
deposit goes through a step proof, a closing and then the 19-region span
book. Its force-window run checks the registry, empty residual claims,
inbox and exits. The first fixture uses the full direct room. The relay
checks the selected proof and copies the same 32 public words in both
cases. Its two private result and remaining fuel words need not equal
those of its child.

## Repeat the comparison

In a build workspace with the emitted books and verifier registry of the
same revision, run the following from the repository root. Use a fresh
directory for the measurements. The output includes transparent proof
streams. The fixtures are deterministic and contain no user transactions.

```sh
(cd panzk/lean && lake build ssq-relay-emit panzk-verifier-emit)
export SSQ_RELAY_DIR="$PWD/target/relay-$(date +%s)"
cargo test --locked -p panzk-ledger --test settle_relay \
    registered_receipts_share_one_circuit -- --exact --ignored --nocapture
```

The test checks all 32 words against independently constructed frames,
runs each proof against swapped pins, changes a byte in each of the
transcript and the output record, and checks the measured activation
counts against the descriptors. It takes the larger count in each lane
before proving either run. The two resulting `lastproof.rows` files must
be byte-identical. Their statements and streams should differ.

To reconstruct the program from the two local recordings, point
`keys.txt` at the **same** registry used for the span book.

```sh
sem=panzk/crates/panzk-zkvm/artifacts/sem_vm
d="$SSQ_RELAY_DIR"
mkdir "$d/checked"
panzk/lean/.lake/build/bin/ssq-relay-emit --register \
  "$d/checked" "$d/room" "$d/span" $(cat "$sem/verifier/keys.txt")
cmp "$d/checked/solana_squared_relay.semstate" "$d/solana_squared_relay.semstate"
```

Registration recomputes each descriptor from its local recording, checks
the distributed bytes and their decoding, and checks the eight words naming
the intended book in the lowered segments. It computes the pins with the
word duplex. [RelayRegistry](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3RelayRegistry.lean)
proves that the executable calculation gives the name read by the verifier.
Keep the recordings trusted. Matching a book digest alone does not show
that an arbitrary verifier program implements that book's proof system.
On the measured pair, Lean and Rust produced the same 107,858-byte state
book. Swapping the input directories or changing the registry was refused.

To check the hashing cost of another recorded Common128 opening, use
`panzk/lean/.lake/build/bin/ssq-relay-emit --budget DIR` on the directory
containing `calls.txt` and `shape.txt`. This counts the actual call lengths
and canopy paths. The number excludes program rows and trailing exports.
Use `--rows DIR` only on a relay recording to compile the whole verifier
with the entry-9 projection. Budgeting alone cannot certify a circuit.

## What can fit

[LastProofBudget](../../panzk/lean/PanZk/Zkvm/LastProofBudget.lean)
derives the capacity inequality from the emitter's own `Hashing.ok`.
For a table with a nonempty opening, the last block of the last sponge
must fit. The program base, columns, transcript and tree rows are additive.
Saving a product cannot reduce the cost of a tree.

For the 25-variable direct opening with folds 6, 4, 3 and 29 queries,
the trees alone require 37,276 rows. Raising canopy depth from 5 to 6
costs 234 more, and depth 7 costs 40,240 rows in total. In each tree a
new level replaces 29 path nodes with 32 canopy nodes, then 64.
With even 1,047 transcript calls this layout already exceeds 65,536 rows
at zero program and column cost. This bound applies to this opening and
current table layout. The test also counts shared paths on the actual
draws. A merged verifier would still have to prove the routing of those
draws and the hashes of all leaves.

## Measured on 27 December 2026

The source and artifact base was `3941ec6f4` on dregg-burst-2, before
the full room added fee draws in `16edd465a8`. The test used the optimized
test profile and six Rayon threads on a shared machine. The closed deposit
used its measured span counts. It does not represent a maximum-size span.

| Quantity | Direct child | Closed deposit child | Relay of direct | Relay of closed deposit |
| --- | ---: | ---: | ---: | ---: |
| Binary proof bytes | 199,466 | 303,215 | 265,174 | 265,174 |
| Words absorbed | 18,355 | 16,904 | 12,026 | 12,026 |
| Duplex calls | 2,085 | 1,979 | 1,451 | 1,451 |
| Tree rows | 37,276 | 88,557 | 88,557 | 88,557 |
| All hashing rows with columns | 93,634 | 142,053 | 127,797 | 127,797 |
| Internal nodes if paths shared | 1,088 | 2,544 | 2,471 | 2,500 |
| Leaf permutations if paths shared | 261 | 715 | 712 | 715 |

The common room has 1,376,502 arena words. Its activations in order
are `1 16537 2085 3387 20 22714 104832 1700 3 1`. The 104,832 lanes are
the verifier's arithmetic, two gates per lane. The entry runs once.
A transcript permutation takes a 25-word state to a 25-word state.
It uses the in-place permutation port, distinct from the 8-in, 4-out
sponge. Zero entries in the separate sponge table do not make the
permutations free.

The direct and span verifier runs took 366 and 433 ms, including arena
construction. Proving those runs took 43.07 and 31.24 s respectively,
excluding child creation and subsequent verification. In the deposit
fixture, proving the closing took 49.42 s and proving the span took
28.66 s. The combined test took 430.74 s wall time and peaked at
7,857,676 KiB RSS.
That includes both child recordings, proving both relay runs and
compiling both circuits, before proving any LastProof.

The outer opening has 31 committed bit variables, folds 6, 4, 4, 4,
seven final variables, inverse rate 16, 55 queries, 24 grinding bits
and canopy depth 6. Its 88,557 tree rows exceed 65,536. The theorem
`relay_capacity` applies to any checked room with these sponges.
Even sharing every common path at the measured positions leaves
2,471 internal nodes plus 712 leaf permutations in the first run.
At 26 rows per permutation those already take at least 82,758 rows.
The current fixed-path verifier would also need a different check
of the merged traversal.

The emitter checked the programs, fixed words, public projection and
hashing layout of both recordings and wrote identical row files. There are 142,720
program rows and 127,797 hashing rows, followed by 996 rows of other
stream words. The total of 271,513 requires `k = 19`, with 9,369 rows
to save to fit `k = 18`. At the recorded transcript positions the
region check accounts for 61 calls, the permutation check for 508
and the adjacent links for 321. These counts are differences of call
cursors. The busy region is the gate evaluator, with a logical
segment of 31 variables. The relay entry's segment has 14.
Shrinking that entry leaves the large segment and opening intact.

A second emission moved the construction of `Hashing.spongeRows` out of
the per-sponge loops in `Hashing.ok` and `Hashing.placed` and reused
`H.kinds`. The compiled code had called the offsets builder inside each
loop over 2,892 sponges. The same recording then compiled and passed
the checks in 6.67 s, byte for byte equal to the baseline.

The separate compiler trial shared exported coordinates and paired
products. It produced 139,603 program rows, an aligned base of 139,648,
127,797 hashing rows and 792 trailing rows, or **268,237 rows** in all.
Each version produced the same bytes for the two different children.
The shared version misses a 262,144-row table by 6,093 rows.
Both versions still need 19 row bits. The SHA-256 digests below identify
these local row files. They are not vault circuit names.

| Compiler | SHA-256 of `lastproof.rows` |
| --- | --- |
| Baseline and cached offsets | `4dbe5d498498da009dc6f9448824c0b37432517ecb5fb3b4a19b18d4e40944fd` |
| Shared exports and cached offsets | `28c31a23bd314b20522cede740feb272ef17c45d0dbb7afc348528b574114c7f` |

## One-call capacity control

A separate run used `sample_lanes(15, 31000)` with 387 hashing rows.
The experimental driver selected `plan15` from
[Plan.lean](../../solana-lift/lean/SolanaLift/LastProof/Plan.lean)
and used the ordinary circuit commitment and verifier emitter. The
production list is unchanged. This control contains no custody verifier.

| Quantity | Uncut control |
| --- | ---: |
| CPU proving time on five threads | 12.528 s |
| Prover process peak RSS | 2,888,176 KiB |
| Fixed code and tree setup, excluded from proving | 1.822 s |
| Proof and statement | 162,314 B and 312 B |
| Payload chunks at 3,600 B | 46 |
| LiteSVM with a raised meter | 1,823,979 CU |
| LiteSVM at 1,400,000 CU | Compute budget exceeded |
| One changed proof byte under the raised meter | Rejected at 951,569 CU |

The chunk count divides the payload length by 3,600 and rounds up.
LiteSVM received the account directly. Sending upload transactions, the
vault's settlement instruction and GPU proving are outside this control.

## What the proof covers

[RelaySound](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3RelaySound.lean)
derives child verification from the emitted entry using `Fold.called_proof`.
[RelayTrace](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3RelayTrace.lean)
uses the 192-bit field rows of one extracted trace, its state entry, links,
real permutations and header bindings. [RelayReceipt](../../solana-lift/lean/SolanaLift/Whole/RelayReceipt.lean)
relates those words to the account a clean vault settlement consumed.
The possible failures remain explicit, including a collision involving
the actual descriptor read, the counted outer coins, and a broken opening.

These results assume registration of the intended child verifiers and
extraction of the stated trace. Inferring that trace from the binary
opening and proving the child ledger execution require additional
arguments. The receipt theorem uses a verifier that writes the state
account. In [Wired.verifier](../../solana-lift/lean/SolanaLift/LastProof/Wired.lean)
an uncut plan currently returns no such account. An uncut capacity run
alone cannot serve as a vault receipt.

The last step to the ledger is [RelayLedger](../../panzk/lean/PanZk/Zkvm/SolanaSquaredBook/SettleV3RelayLedger.lean).
For an accepted, correctly registered child, `receipt_ledger` separates
three outstanding cases from the kernel transition.

* `ChildGap` records the accepted streams at this program and these
  32 words with no successful execution at those words.
* `ClosingGap` records a specific custody span run without the required
  `Closing.Runs` for its checked child.
* `Broken` is the ledger's existing compression failure.

The positive case keeps the vault opening, inbox chain, exit tree, count,
total and approval conditions. Given the next deposits at the old inbox
cursor, it gives kernel actions, a valid successor state with the public
post-root, exactly the stated exits and the new cursor. Direct custody
uses the closed backend. The span backend retains the action count for
forced calls, including the refund rule. These failure alternatives are
real proof obligations. The reduction does not bound their probabilities.

[The vault composition](../../solana-lift/lean/SolanaLift/Whole/RelayLedger.lean)
uses the before and after roots and account bytes from the same clean
settlement. It retains the earlier trace and opening obligations as
well as both descriptor-collision alternatives.
