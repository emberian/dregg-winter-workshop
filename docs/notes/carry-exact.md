# Private carries for the 320 row tests

[CarryExact.lean](../../dsig-v2/lean/Dsig/Crypto/CarryExact.lean) proves the
integer and batching steps of [row parity](row-parity.md). It starts with
Boolean mask rows and Boolean data. For each row let n be the number of
positions where the mask and data both have a one. The claim bit b is
public. The 19-bit carry c stays private.

* `exact_iff` proves that n = b + 2c in Ext5 precisely when b = n mod 2
  and c = ⌊n/2⌋. The 32 × 456 × 64 lab has at most 933,888 selected bits,
  which also covers the 875,520-bit example. Even a dishonest 19-bit
  carry gives b + 2c ≤ 1,048,575. Both sides embed injectively.
* `complete` constructs the honest equations and proves the combined
  equality at every challenge.
* `late_batch` fixes the data, all 320 masks, claims and carries. If one
  parity is false, at most 319 distinct Ext5 points η can satisfy the
  combined equation with weights 1, η, …, η³¹⁹. This uses
  [OuterWrap](../../dsig-v2/lean/Dsig/Crypto/OuterWrap.lean)'s equality
  between the weighted data inner product and the polynomial of counts.
* `points_spec` proves that the five-coordinate enumeration contains every
  Ext5 element exactly once and has length p61⁵. For a uniform draw from
  that full field, `full_draw` bounds the accepting fraction by
  ε = 319 / p61⁵, with p61 = 2,287,828,610,704,211,969.

## Standard128 with 20 bits of headroom

Use the full Ext5 draw. The interactive budget ε is about 296.626 bits.
If the round-by-round reduction applies with this error contribution,
[`qromEnvelopeAt 64 64 384`](../../dsig-v2/lean/Dsig/ConcreteSecurity/BinZkPlan.lean)
gives about 160.281 bits for the batch alone, with 2⁶⁴ queries, 64 rounds,
384-bit digests and no grinding credit. The kernel checks the exact brackets
in `qrom_headroom`.

| Quantity | Strict lower bound | Strict upper bound |
| --- | --- | --- |
| Interactive budget ε | 2⁻²⁹⁷ | 2⁻²⁹⁶ |
| QROM envelope at ε | 2⁻¹⁶¹ | 2⁻¹⁶⁰ |

This clears the 148-bit per-batch target. Summing 2²⁰ such envelopes costs
less than 2⁻¹⁴⁰. Even 2³² sum to less than 2⁻¹²⁸. These bounds exclude the
other protocol errors and assume the same conditional bound for each use.
The lower bounds describe the budgets, not an attack probability.
The earlier `standard128_budget` threshold of 2¹³⁷ points covers only
128 interactive bits. It does not support this QROM calculation.

## Protocol obligations

Bind the data before choosing the row weights. After those weights determine
the masks, bind the private carries before drawing η. The combined equality
is a predicate on witnesses. Sending its unmasked right side could disclose
the counts. A protocol still has to enforce that ordering and Booleanity,
prove the equality privately and account for its own soundness error. The
mask derivation, independence of the GF64 tests, and connection to the Rust
verifier remain outside this theorem.

Check from `dsig-v2/lean` with `lake env lean Dsig/Crypto/CarryExact.lean`
after building `Dsig.Crypto.OuterWrap` and `Dsig.ConcreteSecurity.BinZkPlan`.
