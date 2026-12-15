# What crosses a SemVM cut?

An intermediate balance can disappear from the statement while the proof
still commits to the computation that produced it. The verifier needs a
way to check that the next debit used that balance. Within one region a
wire suffices. Across regions a link can do the job. Across independently
accepted receipts the recipient needs an authenticated checkpoint.

## Count the openings

Each opening covers one committed table. We count Merkle paths and
fold rounds as parts of that opening. An application
hash such as a checkpoint or bus commitment is a separate quantity.

| Execution | Proofs checked | Trace openings | RAM snapshot openings | Intermediate checkpoints |
| --- | --- | ---: | ---: | ---: |
| Two payment receipts | Two SemVM | 2 | 0 | 1 |
| Same orders in one receipt | One SemVM | 1 | 0 | 0 |
| RV64 ELF fixture | SemVM, Twist continuation, .zolean | 3 | 2 | 0 |
| Linked RAM alone, N turns | N Twist continuations | N | N + 1 | N − 1 |
| Same RAM operations in one turn | One Twist continuation | 1 | 2 | 0 |

In the [payment book](../../panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean#L29-L55)
the payer goes from 100 through 82 to 58. Both amounts, 17 and 23,
incur a unit fee. The second transfer reads the first transfer's three
outputs directly. One or two transfers cost three logical hashes per
invocation, one for each endpoint and one for the ordered pair. Separate
receipts hash the middle state twice. The
[verifier](../../panzk/crates/panzk-zkvm/tests/sem_vm_payment.rs#L108-L146)
reconstructs the pair hash from its trusted predecessor and the receipt's
32-byte successor. SemVM's fallback `pre_root` alone does not authenticate
the starting heap. The pair is atomic, including on failure of debit two.

## Why one opening still contains so much data

[SemVM](../../panzk/crates/panzk-zkvm/src/sem_vm.rs#L4937-L5024)
commits once, runs the region, pointer, hash, wiring and optional channel
checks, then opens once. [Quarter JoinSplit](../../dreggference/crates/dreggference-wire/src/evm_joinsplit.rs#L170-L217)
uses the same slab API directly. Its rows, wiring and permutations
already share one commitment without passing through SemVM.

The [slab](../../dsig-v2/crates/dsig-slab/src/zk.rs#L644-L705)
reduces claims to one evaluation plus an optional folded mask-bank
query. The [two contractions](recursive-proof-budget.md#where-bilinear-compression-helps)
describe the terminal evaluation of the low coefficients. The
[BinPcs verifier](../../dsig-v2/crates/dsig-binfield/src/pcs.rs#L3075-L3196)
also absorbs the final polynomial before drawing tail challenges,
reconstructs sampled leaves to check their Merkle root, and tests the
folded samples against the polynomial. Those bytes authenticate the
answer to a query about one table. Removing a call boundary cannot
eliminate them. A different opening protocol would have to bind that
answer to the original table and preserve hiding.

## Where RV64 can actually lose an opening

The [ELF fixture](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1862-L1999)
loads four words or subwords from a certified object, stores the quotient
to stack cell 2 and reloads it. Only the last two operations enter Twist.
The [.zolean export](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1800-L1833)
matches one 48-byte mapped-object commitment. The [portal](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L659-L683)
calls region 7 inside the same book. Its second 48-byte commitment has
no separate proof consumer in this wrapper.

[Region 5](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L572-L641)
hashes the ordered RAM events, including load values supplied as hints.
[Boot](../../panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean#L844-L916)
reads both RAM roots from the arena and binds them alongside the final
event digest. The [wrapper](../../panzk/crates/panzk-zkvm/src/rv64im_gpt.rs#L1753-L1799)
checks those roots against Twist. It never asks Twist to establish the
same event digest. The host supplies matching traces, but the two checks
together leave equality of the ordered operations unproved. The caller
also has to pin the initial RAM root to use this as a continuation.

**Experiment.** Put [UmemTwistCo](../../dsig-v2/crates/dsig-slab/src/twist.rs#L293-L354)
in the SemVM slab. Keep the two endpoint openings, the theorem certificate
and the existing public event digest. Target four openings instead of five.

1. Carry a bounded event counter through the step chain. Start at zero,
   advance once per live event and emit two consecutive events for a
   subword store. Match `(index, kind, byte address, word)` to a dense
   prefix of cycle rows. A [multiset channel](../../dsig-v2/crates/dsig-slab/src/channel.rs#L1-L29)
   needs the constrained index to preserve order.
2. Wire those rows to [Twist columns](../../dsig-v2/crates/dsig-slab/src/twist.rs#L1-L19).
   Every cycle reads **and writes**. Require both addresses to equal the
   in-range cell index, bind reads to `rv`, stores to `wv`, and require
   `wv = rv` for reads and padding. The fixture's 14 padding cycles
   must have no effect. [Witness generation](../../dsig-v2/crates/dsig-twist/src/witness.rs#L62-L82)
   already does this for honest inputs.
3. Require rejection for a mismatched load, swapped events, a missing
   subword read and a state-changing padding cycle. Compare total bytes
   and time at the same hiding profile against the [ELF baseline](rv64-execution.md#measurements).
   A larger joint opening can consume the saving.

## When an epoch needs a checkpoint

The [RAM control](../../panzk/crates/panzk-zkvm/examples/umem_turn_profile.rs#L94-L136)
fuses four accepted pushes from epoch 5 to 9. Every increment still runs.
The [Lean step](../../panzk/lean/PanZk/Zkvm/PancakeSemVmWeld.lean#L2532-L2568)
specifies 64-bit addition on acceptance and unchanged memory on refusal.
It gives no unbounded freshness guarantee. The [16-event benchmark and
25-event Lean source](../../panzk/docs/DRIFT_LEDGER.md#capability-ring-book-and-source-observed-2026-12-14)
also differ. This control measures RAM alone.

If another party must resume from epoch 6, retain that cut. The
[chain](../../dsig-v2/crates/dsig-slab/src/twist.rs#L616-L715)
already opens each shared root once for both neighbors. The two claims
require enough blinding, which this control obtains by growing the page
from 16 to 32 words. If nobody consumes an intermediate epoch, a single
turn can omit the three interior roots and their openings.
