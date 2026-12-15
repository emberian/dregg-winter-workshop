# Private settlement at full strength

December 15 workshop. Keep Standard128 as the comparison baseline. Track
the work budget, composition count and primitive assumptions independently.
A low single-proof error under a bounded attacker does not guarantee
indefinite integrity or secrecy. In particular, a later checkpoint cannot
restore secrecy to an old ciphertext that has become readable.

## What a larger proof graph costs

[RowHeadroom.lean](../../dsig-v2/lean/Dsig/ConcreteSecurity/RowHeadroom.lean)
reuses the project's exact quantum random-oracle envelope and reproduces the
[56-query plan](../../dsig-v2/lean/Dsig/ConcreteSecurity/QuarterRowBound.lean)
by definitional equality. Allow 2^64 oracle queries and up to 64 challenge
rounds. For a union over 2^20 such openings, budget at most 2^-148 per
opening to keep this contribution at or below 2^-128. Other errors still
need their own allocations. Checkpointing alone does not reset the count.

| Domain | Samples | Pad columns | Degree | Multiplicity | Threshold | Conditional bits at least | Modeled partial bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^18 | 56 | 72 | 455 | 106 | 10973 | 128 | 60,753 |
| 2^17 | 72 | 88 | 471 | 4 | 8840 | 148 | 68,822 |
| 2^16 | 81 | 97 | 480 | 6 | 6077 | 148 | 70,876 |

Partial bytes count 40 times (degree + 1), 216 bytes per sample and expected
merged 48-byte siblings. For depth D and q samples use the sum of
2 occupied(i,q) − occupied(i+1,q) over i from 0 to D−1 in
[opening_budget.py](../../dreggference/scripts/opening_budget.py). The
envelope, not the byte estimates, was checked in Lean. This retains 384
payload columns and 16 surplus pad columns. Test full rank, actual
placement, masks and timing before accepting a new schedule.

Why shrink the domain? The exceptional-count term grows quadratically in
domain size. At the old degree and domain even multiplicity three, dropping
all other errors, misses 148 bits under this accounting. More queries alone
cannot cure that bound. A smaller domain increases sample bytes but reduces
encoding work and that exceptional count. This is a sufficient calculation
under the same assumptions as QuarterRowBound, not a lower bound on proofs.

A different experiment increases the attacker budget to 2^80 oracle
queries. Even setting the round error to zero, 384 and 400 digest bits
both miss 148 bits under this formula. 408 bits passes the digest term alone.
That calculation assumes an ideal digest. It does not assert a concrete
sponge with a longer output meets the model.

## How the experiments fit together

* [Auction escrow](order-lock.md) now has a checked local settlement and
  recovery model. Connect funded notes to outputs and prove a subsequent spend.
* [Policy cost](policy-spend.md) puts the existing fill book in the same
  proposed layout as a spend. The incremental cost estimate is 38,266 bytes.
* [Mask placement](no-y-masks.md) and [late carries](carry-exact.md)
  connect a synthetic hidden claim batch to exact integer constraints.
  A complete private two-stage proof and full spend replay remain outstanding.
* [Akita](akita-breakdown.md) and [Ring71](ring71-metric.md) isolate the
  terminal proof cost. The 71,082-byte specialized experiment is public.
* [EVM quotient](quotient-full.md) measures 4,423,561 gas for the full-width
  component. No whole payment receipt yet.
* [Epoch frontier](epoch-frontier.md) identifies operations that a validator
  must authenticate outside the block turn list. Test consumption along
  both branches separately from ancestor verification.
