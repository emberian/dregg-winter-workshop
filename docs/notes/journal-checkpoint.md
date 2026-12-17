# Resuming a checked application history

The [journal](semvm-journal.md) commits to successful statements. A
receiver that acts on them needs a current application state and an
interpretation of the registered program's output. The
[checkpoint proof](../../panzk/lean/PanZk/Zkvm/JournalCheckpoint.lean)
lets a receiver verify only the new suffix. The old history is a witness
to an invariant, so the receiver need not replay it.

## Receiver contract

The [Rust consumer](../../panzk/crates/panzk-zkvm/src/fp_checkpoint.rs)
chooses a registration and holds its current pin independently of the
checkpoint image. A 68-byte image encodes the 36-byte statement head
and a 32-byte application root. At genesis the head bytes are zero.
The Lean `Cursor` uses a 32-bit count, digest and state. An absent head
has count zero. The Rust decoder additionally enforces canonical bytes.

For each entry the receiver chooses the operation. Its `EndpointCall`
fixes the entry, arguments, fuel in and out, and return value. The
receiver reconstructs a successful statement using the retained state
as pre-root and the registered application sponge on the ordered pair
of retained and proposed states as settled root. The statement hash also
binds the book, sponge, channels and public trace shape. In Lean, take
`S` to include that entire statement input. The proposed state travels
separately.

| Check | Lean result |
|---|---|
| One up-front length and cone check | `preflight` supplies the bounds for every intermediate increment. `Guards.exact` rules out 32-bit wrap. |
| Extend a retained head | `Prepared.anchor` agrees with appending the suffix to the original [inductive history](../../panzk/lean/PanZk/Zkvm/JournalInduction.lean). |
| Split work across restarts | `Prepared.compose` and `Path.compose` concatenate adjacent parts while preserving their exact operation order. |
| Bound the registered history | `cone_count_limit` gives at most 524,288 statements under the current 2²⁰-node allowance, which charges two nodes per statement. This is an upper bound on count, with no guarantee that every intermediate shape fits. |
| Keep the original application's invariant | `Path.extendRun` extends an existing legal run by precisely the number of added entries. `resume` gives that result for the recursive route with explicit failure alternatives. |

## Two evidence paths

Both paths require `Realizes`. For every valid invocation matching the
requested operation, the registered program must have settled some
ordered pair of roots for which the operation is legal. This is a
program-specific proof obligation. It makes no assumption about the
post-state proposed by the supplier. For the
[payment book](../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean)
the arithmetic now follows from the emitted operations. The remaining
premise links the execution to the account inputs and hashed endpoints. The public pre-root alone cannot establish
the starting contents of the guest heap.

* **Native verification.** Given validity of each new leaf, `native_path`
  proves an operation-labelled path from the retained state to the new
  state or locates an alternative legal pair of roots hashing to the
  same settled digest. The validity assumption must be justified by
  native proof verification. This is the path used for live effects.
* **Recursive verification.** Given only the final receipt's acceptance
  for the computed head, `recover` walks backward over the suffix. It
  recovers acceptance of the previous head when present and validity
  for every new statement, or locates a failed local rule, statement
  collision or link collision. `recursive_path` additionally checks
  the endpoint interpretation. Each failure identifies a prefix of
  this suffix and the actual next entry. No global hash injectivity
  is assumed. Proving the local rule for concrete receipt bytes and
  bounding the failure probabilities remain open.

## Why a sibling cannot advance the same receiver twice

For the two payment statements from the same 100-unit balance, a
receiver that advances to the 82-unit state cannot verify the original
sibling against its new pre-root. `fork_refused` proves this when the
root changes. If both branches were verified in advance, the decisive
check is the final comparison of the current pin with the staged pin.
`Prepared.stale_pin` shows that a successful nonempty advance changes
the count even if the application state cycles. Reusing the original
pin then fails or exhibits two distinct positions with the same pin.
`commit_path` combines that check with native validity. A matching pin
gives the exact application path from the current registration and
position or a concrete pin or endpoint clash.

This argument assumes an independently retained current pin and a
single serialized decision on it. A pin binds the registration digest,
so linking that digest to an intended policy also requires binding of
the registration encoding and hash. The caller still has to authorize
the operation at commit time, apply the corresponding effect, and
persist the effect and new pin consistently. The proof models no storage
crashes, independent concurrent replicas or joint hiding guarantee.

## From the payment book to an arbitrary suffix

[PaymentCheckpoint.lean](../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentCheckpoint.lean)
imports the actual book definition. The single-call slice is 16 operations
after 12 prefix operations. The two-call slice is 32 operations after 10.
The operation lists agree by definitional equality. The proof evaluates
those slices with `SemVmRefine.estepX`, recovering every successful trap
condition and the exact three result slots. Changing a guard or the
operands invalidates that equality.

`Safe.exact` converts the guarded 64-bit arithmetic into three exact
natural-number equations. If the amount is A and the number of debits
is N, the payer loses A + N, the recipient gains A, and the fee counter
advances by N. `arithmetic` also proves positive individual amounts,
conservation and an intermediate state for the two-debit case. A single
journal entry can therefore cover two fees. This distinction matters
even when two histories reach the same final account.

`realizes` supplies the application premise for both `native_payments`
and `recursive_payments`. Given the resulting path and an opening of
the initial account, `aggregate` proves the same equations over any
mixture of the two entry points with one unchanged key, or exhibits
a boundary with two distinct account openings. This starting opening
is a proof witness. It need not be sent to a receiver.

The remaining `Extracts` premise requires the pinned operation and
validity to identify the account and key, successful entry into and
completion of the arithmetic slice, and settlement with the two account
hashes in order. In particular the caller must pin a zero second
argument for a single payment. The proof does not yet derive the read
prefix, hash suffix or the accepted trace from receipt bytes. The
account, pair and journal functions are parameters. No global hash
injectivity or joint hiding is assumed.

## Recheck

With warm Lean dependencies, use a private output directory from
`panzk/lean`. The main results pass `#assert_std_axioms`.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
D=$(mktemp -d)
mkdir -p "$D/PanZk/Zkvm"
lake env sh -ec '
T=../crates/panzk-zkvm/tests/sem_payment
lean -j2 --root="$T" -o "$1/PaymentBook.olean" "$T/PaymentBook.lean"
lean -j2 -o "$1/PanZk/Zkvm/JournalInduction.olean" PanZk/Zkvm/JournalInduction.lean
for rel in PanZk PanZk/Zkvm; do
  for file in "$PWD/.lake/build/lib/lean/$rel/"*; do
    name=${file##*/}
    case "$name" in JournalCheckpoint.*|JournalInduction.*) continue;; esac
    test -e "$1/$rel/$name" || ln -s "$file" "$1/$rel/"
  done
done
export LEAN_PATH="$1:$LEAN_PATH"
lean -j2 -o "$1/PanZk/Zkvm/JournalCheckpoint.olean" PanZk/Zkvm/JournalCheckpoint.lean
lean -j2 "$T/PaymentCheckpoint.lean"
' sh "$D"
```
