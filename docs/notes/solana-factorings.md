# Factoring the Solana verifier

## Original signed Everyday80 comparison

On one proof of a banked D12 JoinSplit the [streaming SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/compact.rs)
combined proof writes and SBF verifier work. The terminal receipt was
consumed by the ledger. These three figures stop at verification, using
the same 258,850 proof bytes, with no extra installs or negative tests.

| Layout | Stage B | Signed packets | Signed bytes | CU | Peak CU |
|---|---:|---:|---:|---:|---:|
| Full upload | 685,354 | 143 | 292,941 | 39,051,091 | 1,059,585 |
| 8 KiB head | 290,122 | 99 | 283,413 | 30,258,111 | 1,059,781 |
| 128 KiB head | 290,122 | 78 | 278,937 | 30,256,627 | 1,059,784 |

Both compact accounts cost 1,474,470,000 temporary lamports. The
128 KiB layout gets more overlap at this size because proof storage
already covers that head and the smaller scratch region. It pairs 53
writes with useful work. The 8 KiB layout pairs 38. Both take three
setup packets including the first crank and 62 further crank calls.
No tier or acceptance condition changed. The [exchange](solana-rfq.md)
uses the roomier layout on both independently generated proofs.

## Which multiplications disappear

In a flat WPRG each row has three lists of terms, specifying the two
inputs and result of a word AND. Let R(i) and W(j) be multilinear
equality weights at the row and word challenges. A side and operation
bucket receives the sum of R(i) W(j) over its incidences. In characteristic
two addition is XOR. Within a row we group all source terms going to
the same bucket before multiplying by R(i).

The [banked verifier](../../dsig-v2/crates/dsig-solana-wire/src/slab.rs)
also has repeated affine references. For stride 16s, split a word
address into a high part h and low four bits l. The exact identity

    sum_k I(k) W(16h + l + 16sk) = L(l) sum_k I(k) H(h + sk)

lets up to 16 adjacent references share one instance dot product.
At the boundaries we split the run or evaluate directly. The sparse
flat portion can reuse H and L. It keeps 256 tagged products instead
of expanding every word. A cache collision forces recomputation.
The compiler still needs the ordinary path for unrecognized shapes.

Once the row cursor passes a flat row, the writer can use its retired
table space. The fold cursor measures bucket slots and grants no new
row space. Repeated-block work keeps the last 512 bucket slots until
ring switching. The verifier constrains the append offset and ceiling.
The original scheduler waited for the entire proof before opening any leaves. The partial upload binds
a prefix, so retain the exact proof for restart. The SDK includes a
full-account prefix comparison. Closing an unfinished stage releases
rent and cannot recover fees already paid.

Run the signed tests with a matching v3 verifier and application, using
`DSIG_SOLANA_SBF_SO` and `DREGG_PROGRAM_SO` as in [the RFQ](solana-rfq.md).

```sh
DSIG_THREADS=2 cargo test -j2 --locked -p dreggference-sdk \
  --test pool5_payword102_and_relayer_litesvm -- --include-ignored \
  --nocapture --test-threads=1 joinsplit_d12_banked payword_d12 independent_rfq_d12
```

## Streaming tree openings during the upload

The compact Everyday80 planner reads the current tree, active query
count and consumed proof offset from the 168-byte stage header. It uses
the fixed BaseFold schedule in the proof prefix to bound the *whole*
next tree read. With n active queries, a binary level of width 2^i
has at most min(n, 2^i) occupied parents. Each takes at most one
unknown sibling. Sum this over parent levels and multiply by the
32-byte digest size. Add 80 bytes per active stage-zero opening, or at
most three 24-byte words per active inner fiber. Collisions and paired
siblings can only reduce this bound. The SDK schedules an opening
alongside a write only when the available prefix reaches that bound
or all remaining bytes have arrived.

The verifier itself never sees bytes beyond the confirmed write cursor.
It verifies the same paths and folds in order and requires the complete
declared payload before entering the last two trees. Keeping those
trees separate preserves the existing final crank and application
packet fusion. The D12 signed test forks from the first overlapped
tree write and runs the same proof through both schedules. It compares
the complete verified accounts, tests early-tail refusal and still
executes both independent private exits. Rebuild the SBF verifier
alongside the SDK before using this schedule.

### Signed Persvati comparison, 15 December 2026

The [short lease test](solana-short-close.md) uses the 128 KiB layout.
Each row compares one identical proof on two forks under the same SBFv3
binary. Figures stop at verification. The third row is an alternative
outcome of the same funded lease.

| Note | Old packets | Streaming packets | Signed bytes before → after | CU before → after | Streaming peak CU |
|---|---:|---:|---:|---:|---:|
| Worker 5,000 | 81 | 74 | 287,875 → 286,405 | 30,410,011 → 30,410,744 | 1,080,307 |
| Buyer 7,000 | 79 | 72 | 281,878 → 280,408 | 30,334,660 → 30,335,393 | 1,061,089 |
| Timeout 12,000 | 79 | 73 | 282,526 → 281,266 | 30,318,125 → 30,318,713 | 1,069,278 |

Add one signed Token-2022 consumption packet per exit. For the split,
that brings the two independent withdrawals from 162 to 148 packets,
saving 70,000 base-fee lamports while adding 1,466 CU. The peak signed
packet was 4,096 bytes. These figures exclude funding, key registration,
the separate public lease close and negative controls. Proof sizes vary.
Neither the 62 post-prefix cranks nor temporary stage balances changed.
Both split proofs reached the penultimate tree while still uploading.
The program refused an early crank with ERR_INCOMPLETE_UPLOAD and
preserved the entire prior account. The timeout proof completed upload
earlier. The signed RFQ, banked JoinSplit and PayWord tests also passed
the same-proof comparison.

## A common template across five flat programs

Run [scripts/solana-factor-wprg](../../scripts/solana-factor-wprg).
The offline experiment reads Lean's original compressed programs. For
each 25-row candidate it tests term equality, operation arguments,
five-lane wraparound and consecutive outputs. It retains constants
independently, including irregular round constants. An unmatched row
stays literal. The decoder rebuilds all original term offsets and
every byte of the circuit. A second check projects all 25 inputs onto
binary basis masks and compares the lane and column sums per operation.

| D12 key | Repeated rounds | Covered terms / all | WPRG B | gzip B | Factored B |
|---|---:|---:|---:|---:|---:|
| Fill | 276 | 234,600 / 236,941 | 1,705,546 | 250,754 | 38,772 |
| Consolidate | 1,380 | 1,173,000 / 1,188,454 | 8,586,640 | 1,250,956 | 223,391 |
| JoinSplit | 456 | 387,600 / 391,712 | 2,820,976 | 413,791 | 65,003 |
| PayWord | 456 | 387,600 / 391,104 | 2,810,056 | 412,288 | 58,921 |
| Spend | 420 | 357,000 / 360,927 | 2,600,410 | 381,263 | 61,310 |

One template suffices across all five files. The 25 left operands each
contain one lane and two rotated column sums drawn from the preceding
25 words. Within every group of five, B[j] reuses A[j+1] and C[j]
combines the output word with A[j-1]. Indices wrap within the group.
This also suggests a cheap execution plan. Form five column parities,
then contract the lane, row and rotation factors. The current flat
verifier already reuses the three sides and tiles contiguous outputs.
A new plan must beat that implementation on the same proofs, account
for carries where the 25-word stride crosses a tile and authenticate
the translation against the pinned key. The offline byte counts exclude
the key envelope and grant no reduction in measured SBF CU or rent.

The [browser row verifier](solana-row-compiler.md) factors binary
incidence matrices in a different way. Each pivot emits one rectangular
outer product of XOR sums. Applying the same idea on successive address
axes shares products across output buckets. That verifier uses GF320
in its public bank. The [P3 experiment](solana-p3.md) instead measures
the cost of authenticating samples of a committed public computation.
