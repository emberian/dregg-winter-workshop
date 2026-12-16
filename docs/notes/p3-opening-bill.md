# What the folded opening costs on Osaka

The rate-8 transfer spent **5,178,617 gas executing the opening** and
931,876 on the standalone transaction and calldata. The ring switch,
its low weights, row folding and terminal equations account for 4,736,152
of that execution budget (91.5%). This is the work left on every row
after [sharing the wiring](p3-joint.md).

These are standalone calls to [P3NativePCS](../../dreggference/lean/Dreggference/Evm/P3NativePCS.lean)
on four public browser exports, with Lean kernels through `4b2a4bce6`.
The host derives the opening point from the public transcript. A real
payment also checks the AIR, binds that reading to the payment and
executes vault policy. A payment supplies a different transaction envelope
and derives the point internally. Adding this receipt to a payment bill
would count calldata and execution twice.

| Rate and packet | Opening bytes | Calldata floor | Intrinsic | Execution | Receipt |
|---|---:|---:|---:|---:|---:|
| 5 transfer | 67,264 | 2,703,940 | 1,094,176 | 6,245,676 | 7,339,852 |
| 5 withdrawal | 67,488 | 2,712,660 | 1,097,664 | 6,252,297 | 7,349,961 |
| 8 transfer | 57,088 | 2,298,190 | 931,876 | 5,178,617 | 6,110,493 |
| 8 withdrawal | 56,768 | 2,285,150 | 926,660 | 5,174,878 | 6,101,538 |

All receipts exceeded the floor. Execution is the receipt less ordinary
intrinsic gas. The five intervals below include the calling code between
successive gas readings. They sum to 87 gas less than the uninstrumented
execution on every packet.

| Rate and packet | Transcript | Ring | Merkle | Fold | Terminal |
|---|---:|---:|---:|---:|---:|
| 5 transfer | 248,981 | 1,709,024 | 495,213 | 2,190,711 | 1,601,660 |
| 5 withdrawal | 248,981 | 1,709,024 | 501,834 | 2,190,711 | 1,601,660 |
| 8 transfer | 247,541 | 1,709,024 | 420,716 | 1,609,518 | 1,191,731 |
| 8 withdrawal | 247,541 | 1,709,024 | 416,977 | 1,609,518 | 1,191,731 |

The transcript interval already includes **225,879** gas inside the
nested ring call that expands six coordinates into 64 weights.
The ordinary transaction trace puts only 29,787 gas outside the five
direct callees on the rate-8 transfer. Even removing this entire overhead
would save under 0.6% of execution.

## Where sharing can help

* Changing from 96 to 66 queried rows saves 581,193 in
  [folding](../../dreggference/lean/Dreggference/Evm/P3NativeFold.lean)
  and 409,929 in the [terminal](../../dreggference/lean/Dreggference/Evm/P3NativeConstraints.lean).
  The [ring](../../dreggference/lean/Dreggference/Evm/P3NativeRing.lean)
  and its nested weights stay flat. The fold already amortizes each of
  16 column weights over a tree's queries. Two different payments derive
  their own weights and selectors. Reusing one child's weights across
  payments would change the equation.
* Holding the wire and remaining intervals fixed, making both fold and
  terminal free still leaves 3,309,244 gas on the rate-8 transfer. Making
  both ring calls free instead leaves 4,175,590. These are subtraction
  experiments. Neither change alone gets this opening under 3M.
* For an incremental shared computation, test the ring weight first.
  The host's direct expression depends on just 17 high coordinates,
  eight ring draws and 17 fold coins. Compare a certified weight at those
  42 inputs against the folded advice path. Preserve tensor validation
  and the low weights used in Fiat–Shamir. The entire 1,709,024 ring
  interval is an upper bound on replaceable execution. A wiring-style
  degree bound cannot be copied over. Frobenius powers of a folded
  input do not commute with folding at arbitrary extension-field
  coefficients. Charge any extra orbit checks and input binding.
* For a 2–3M target, prioritize a certificate covering the full public
  child computation including hashing. Keeping the original rate-8
  transfer packet on chain already costs a [2,398,520 gas floor](p3-batch-boundary.md).
  The previously measured arithmetic projection alone uses 2,778,449
  execution gas before intrinsic gas. An outer proof should bind the
  ordered statements, individual transcript draws and authenticated
  query rows, and retain independently consumable effects and the direct
  fallback. Test two distinct public packets first, including substitution
  of one child's rows into the other. No such certificate is measured here.

## Replay

With the warm Jaune dependencies, Foundry and the public folded exports,
run from the repository root.

```sh
DSIG_THREADS=2 LEAN_NUM_THREADS=1 python3 -B \
  dreggference/scripts/p3_opening_bill.py /tmp/dww-direct-v2
```

The [replay](../../dreggference/scripts/p3_opening_bill.py) uses only
`program.bin`, `public.bin` and `proof.bin` in each
`export{5,8}/{transfer,withdraw}` directory. One Lean run emits both
profiles and both decision variants. A fresh loopback Anvil checks
deployed code against the emitted runtimes and traces ordinary receipts.
The host checks every stage's input and output, including all three
Merkle frontiers using loopback Keccak, all 192 ring embeddings by direct
evaluation, packed folds and coordinates, and unpaired terminal equations.
All four decisions returned one. Each refused changes to the value, ring
advice, first row and final sibling byte. These cases do not establish
protocol soundness or hiding.
