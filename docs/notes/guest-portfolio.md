# Four applications for a hiding SemVM journal

Start with a **q21, 188-query** opening route. It covers six of the eight
executions here, including three different application books. Pair the
Keccak payment and ChaCha fixtures to test heterogeneous registration.
They use identical PCS parameters but different hidden runs and statements.
Use the two sponge choices for the same payment as a negative test for a
registry keyed only by the book digest.

[Run the census](guest-portfolio.py) from the repository root. It links
[the fixture driver](guest-portfolio.rs) against an existing full debug
build, printing the selected library filenames to stderr. It does no Cargo
build. Pin a library with `--lib 48c0d544fb4189b9` to use the local build
measured below when available, or select another target with `--build`.

```sh
D=$(mktemp -d)
python3 docs/notes/guest-portfolio.py --save "$D/leaves" > "$D/census.tsv"
awk -F '\t' '$1=="plan" {print $3, $4}' "$D/census.tsv" | sort -un
```

The two columns are the width and PCS query arguments for
[FpPcs.lean](../../panzk/lean/PanZk/Zkvm/FpPcs.lean) after the destination
directory. The ordinary emitter can price the opening. Its transition mode
also requires a particular statement relation.

## One run under Qrom148

Every case executes, proves, decodes the serialized proof, verifies it and
rejects a one-bit mutation of the claimed settlement root. Proof lengths
vary with fresh randomness. Words count tiled data. Slots include the
`2 × width` ClaimBatch masks. Free words subtract data and the aligned
five-word mask bank from the selected plan's usable words.

| Execution | Width / PCS queries | Words | Slots | Free | Runs / claims / structural queries | Proof bytes |
|---|---|---:|---:|---:|---|---:|
| Single payment, Keccak | 21 / 188 | 2,616 | 643 | 6,344 | 7 / 15 / 60 | 161,104 |
| Two payments, Keccak | 21 / 188 | 2,631 | 654 | 6,329 | 7 / 15 / 60 | 161,896 |
| Single payment, TurboSHAKE | 21 / 188 | 1,416 | 636 | 7,544 | 7 / 15 / 60 | 161,704 |
| Two payments, TurboSHAKE | 21 / 188 | 1,431 | 647 | 7,529 | 7 / 15 / 60 | 161,936 |
| Defeasible fill admission | 21 / 188 | 1,244 | 669 | 7,460 | 7 / 15 / 60 | 163,552 |
| ChaCha20, 16 blocks | 21 / 188 | 6,680 | 718 | 1,768 | 6 / 15 / 63 | 161,576 |
| Merkle lookup, depth 32 | 22 / 190 | 15,163 | 824 | 9,157 | 7 / 17 / 75 | 213,304 |
| Merkle carried, depth 32 | 23 / 188 | 25,460 | 941 | 31,116 | 9 / 21 / 89 | 255,384 |

## What an application can consume

The original [transition mode](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
expects entry and arguments `(0, 0, 0)` and settlement
`TurboShake12(before || after)`. None of these statements passes that
entry rule. [Journal mode](semvm-journal.md) now wraps all eight without
granting authority to advance a checkpoint.

* **Payments** are the closest transition. The [book](../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean)
  spends 17 or 17 then 23, with a unit fee per payment. A zero debit and
  an overdraw on the second debit trap. The default book joins the two
  account digests with Keccak. Switching its effective sponge also changes
  the account digests, so the TurboSHAKE variant needs its own checkpoint.
  Its join matches the sequential verifier. Register the actual region
  and amounts and consume the authenticated prior checkpoint once.
* **Fill admission** checks the successful six-rule decision against the
  host fixed point and its salted bus commitment. A halt signal traps.
  The public arguments reveal the fact and window words. A consumer needs
  a link to the same fill and order for settlement.
* **ChaCha20** checks 1 KiB against the reference cipher. Corrupting the
  final expected word traps. The [root region](../../panzk/lean/PanZk/Zkvm/SemVmChaCha.lean)
  returns an XOR of the first ciphertext words. A particular stream
  requires a binding to key identity, nonces and data.
* **Merkle paths** compute the same independent root. The lookup book
  uses 32 dynamic hashes. The carried book uses aligned hashing in a
  33-activation chain rounded to 64 lanes. Prefer lookup at this depth.
  Membership of a specific key and value additionally requires fixing
  the leaf digest and path bits. The pointers alone identify arena cells.

## Replay format

Omit `--save` for stdout only. A fresh output directory gets
`portfolio.tsv` and four files per case. Load `.sembook` with
`SemVmProgram::from_lean_book_bytes`, then apply `.with_hash_kind` using
`.kind` (`Keccak256` or `TurboShake12`). Pin both from trusted registration.
The driver also checks rejection under the original mode whenever it
overrides the book's hash choice. The `.svz` is `SemVmZkProof::from_bytes`
input under Qrom148. The `.stmt` contains 15 little-endian u64 words in
SemVmStatement order, entry, arg0, arg1, fuel limit, four pre-root words,
ret0, fuel out, outcome (0), four settled-root words. All inputs are public
test fixtures.

The TSV has three row types, each followed by the case name.

* `plan` gives width, PCS queries and descriptor words.
* `case` gives book digest, hash mode, entry, arg0, arg1, activations,
  arena words, dynamic hashes, data words, width, total slots, free words,
  run count, claims, structural query count and encoded proof bytes.
* `run` gives family, tag, sends, products, claims, pre-seal checks and
  starting indices for slots, claims and queries. Add two queries per
  product for seals.

Run ranges come from [structural ordinals](guest-ordinals.md) on each
verified trace shape. The driver cross-checks every run's family and
mask size against the native layout. The journal registration uses a
verified reference to measure transcript offsets. The hidden recorder
can omit public zero checks. This fixture generator exercises native
leaves, and the journal harness consumes the saved files.
