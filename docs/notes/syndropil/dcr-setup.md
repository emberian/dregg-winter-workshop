# A sparse secret for the public-weight buyer

**Test the syndrome identity separately from the homomorphic scheme.** A buyer with local public weights can make both vectors in the [earlier mask](mask-preparation.md) sparse. Five small fields fit in one 31-bit word and require one worker scan. A 512-row table then projects to **16.33% of direct arithmetic**, down from 30.75%. This small example has an unacceptable chance of an empty secret in one field. Keep the [measured batched direct path](lpn-cost.md) as the baseline. The [full-trunk timing](#measured-follow-up-on-all-256-public-projections) found an almost twofold slowdown. No concrete privacy claim follows from the count.

## What comes from the paper

[Gupte, Ragavan and Vaikuntanathan, v2, Part I](https://hexagonmath.org/2612.02770) mask **bits of a Paillier decryption exponent**. Definition 6.4 and Lemma 6.5 (pp. 47–48) publish `y = Af + x` and recover each linear read as `ωᵀy − (Aᵀω)ᵀf`. The evaluator lacks f. For the nonlinear read it uses encrypted indicator monomials, with dictionary size `∏ᵣ Σⱼ₌₀…gᵣ binom(dᵣ,j)(r−1)ʲ` per transition (Lemma 6.3), probabilistic lifting and interpolation (§6.2), then gate evaluation (§7). The example template fails the parameter tests and takes the clear branch below roughly log₂ log₂ λ = 400 (Remark 8.3, p. 58). Closing the chain requires the extra circular assumption (§10). Even there, derived key bits need fresh lane coins for the given amplification proof (Remark 10.4).

Here the buyer **knows f** and wants only a linear projection. The masked read ends at Lemma 6.5. There are no encrypted monomials, Paillier operations, lift coins or autonomous nonlinear gates. Public H below plays the role of all the `Aᵀω` together. The paper's FHE theorem does not certify this adaptation.

## Choosing systematic coordinates

The syndrome reduction in Lemmas 9.1 and 9.3 (pp. 66–68) removes a dense LPN secret by multiplying by a public left kernel. Their parameters use 4n+1 samples and keep 4t ≤ 2n+1 rows. For projections, the following variant chooses a different sample count and an explicit basis. Write d for the **LPN dimension**, k for input width. Over one field, split d+k ordinary samples into

    b₀ = A₀s + h         b₁ = A₁s + e
    B = −A₁ A₀⁻¹         b₁ + B b₀ = e + B h.

Use an invertible d × d pivot block A₀. Conditional on it, independent uniform k × d rows A₁ make B uniform, independent of h and e. With independent uniform labels, the output is uniform even given B. A reduction can return an independent fair answer on singular pivots, losing the invertibility factor in distinguishing advantage. The actual buyer samples B directly. The two error vectors must have the joint law of independent errors on **one** ordinary LPN batch under the same secret.

This reasoning would use strong dense LPN (Assumption 4.8, p. 35) or a separate justification of amplification. It does not import the paper's full proof under Assumption 4.7. At each prime r use replacement noise (Definition 4.9), with probability 1/32 of a fresh uniform value including zero. The nonzero rate `pᵣ = (r−1)/(32r)` exceeds d^(−3/5) in the examples. Increasing that noise rate is possible by independent extra replacements (§9.1). These are arithmetic scenarios. Asymptotic hardness at sufficiently large dimensions gives no concrete margin here.

A public matrix B can be shared for a given k if the generator is independently pinned and uniform, or its generation separately justified. In a hybrid replacing one pad, every other pad can be simulated from the same public B with fresh errors, or drawn uniform. Charge the loss across all fields, disclosures and buyers. Use independent B across fields. Never share h or e across calls, even for different projections of the same width. Burn the pair before sending. The sorted sparse reads reveal support through addresses and timing. Keep them in private memory and hide variable execution time and failures from the worker. These costs are absent below.

## One scan for five residues

Take r in {61, 67, 71, 73, 79} and M = ∏r = 1,673,450,759. Pack independent residues by CRT. With row vectors and G = Bᵀ, for each public k × n matrix W compute once and then reuse

    H = GW mod M                         d × n
    pad = hG + e                         correction = hH + eW
    q = x + pad                          z = qW     (worker)
    answer = center_M(z − correction).

All products before centering are modulo M. Integer W is shared across the fields, so one ring product suffices. A coordinate is active if any component is nonzero, giving packed density `1 − ∏ᵣ(1−pᵣ) = 0.144808`. The [signed-byte scan](../../../scripts/epoch27/scan_fast.rs) has room for M at four digits. A direct integer sum for W fits i64 even at k = 17,408. Products with G or H require wide or periodically reduced sums.

The [public bound](../epoch27.md) 697,866,057 lies below ⌊M/2⌋ = 836,725,379. Check canonical replies first, unmask locally, **verify the centered candidate against private x and trusted W in M31 before any use**. Every possible coordinate error has magnitude ≤ 1,534,591,436 < 2³¹−1. Four independent secret M31 probes therefore retain the first-fixed-error bound from [stock](../../../scripts/epoch27/stock.rs) with the same retirement rules. A probe over the composite ring misses an error M/61 with probability 1/61. Use a trusted local setup or authenticate and verify H separately before reuse. A bad cache can cause input-dependent failures even if final verification prevents wrong outputs.

## Whole-trunk cost

Use X = 2,162,688, Y = 3,899,392, S = 24,326,963,200 for total input, output and coefficient counts. The expected nine-position buyer cost is `9 × 0.144808 × (S + d(X+Y))` to displayed precision. Each packed ring multiply-add counts once. Both cases still pay 31.70 billion eW terms.

| d | G across widths | H | Public setup terms dS | Buyer terms | Fraction of direct |
|---:|---:|---:|---:|---:|---:|
| 512 | 58.72 MB | 7.99 GB | 12.46 trillion | 35.75 billion | 16.33% |
| 4,096 | 469.76 MB | 63.89 GB | 99.64 trillion | 64.07 billion | 29.26% |

Add 6.27 GB packed W, scales, checks and scratch. Packing, noise generation, cache traffic and verification are extra. At d = 512 the chance that h is zero modulo 61 is `(1−p₆₁)^512 ≈ 1.14×10⁻⁷`. In that event q equals x modulo 61 on every untouched coordinate. Across nine positions and five fields the expected number of empty field vectors is 0.00127. At d = 4,096 it is 2.59×10⁻⁵². Passing this diagnostic alone says nothing about other low-weight cases. Conditioning on fixed weight would need a new justification.

Run `python3 -B scripts/epoch27/syndropil/dcr_setup.py`. The executable checked 1,458 real and 486 uniform scalar-pivot cases over F₃. Nine adaptive toy rows matched direct signed products and all 45 independent field recomputations. Four-probe checks rejected nine single-field reply changes. The shape counts use [plan.py](../../../scripts/epoch27/plan.py). The following CPU experiment times packed errors, two sparse wide products and eW against direct batched stock across all 64 layers. The previous eW alone cost about one direct pass, so reducing its 39.40 billion terms to 31.70 billion leaves little room for the other two products.

## Measured follow-up on all 256 public projections

[CPU benchmark](../../../scripts/epoch27/dcr_cost.rs) · [Three trials](dcr-cost.json) · [Shared sparse kernel](../../../scripts/epoch27/sparse_rows.rs)

The arithmetic saving **did not become a speedup**. At d = 512 the median
paired sparse/direct ratio was **1.988**. Even the sparse product with W
alone cost 3.078 seconds, versus 2.677 for the entire batched direct method.
This is the small dimension already excluded as a private setting above.
The comparison prices preprocessing offline, with no real private requests.

| Per nine-position stock, 256 matrices | Median seconds |
|---|---:|
| Direct uniform draws | 0.438 |
| Direct batched product | 2.232 |
| **Direct total** | **2.677** |
| Sparse replacement draws and CRT | 0.479 |
| hG + e | 0.661 |
| hH | 1.083 |
| eW and addition | 3.078 |
| **Sparse total** | **5.282** |

Each statistic is a median over three measurements, so stage medians
need not sum to the median total. Both methods used the same composite
modulus and the same 5/1/1/1/1 row schedule. Direct scans used packed
trit planes with AVX-512 VNNI. Each sparse product read selected rows
of a 64-column trit layout. The two wide products read 256-column tiles
and reduced the accumulator every six products. The order alternated
by pass, projection and repetition. The two methods each receive fresh
draws. After every timed comparison an independent dense scan of the
actual sparse pad verified the entire correction. All 6,912 rows and
105,283,584 output coordinates agreed.

Persvati, Ryzen AI 9 HX PRO 370, six logical CPUs. Constructing H with
the batched kernel took another 106.95 s in aggregate. We held one
projection and its part of H at a time, then ran all three trials on that
projection. This favors retention of local working data and avoids a
multi-gigabyte persistent table. Weight loading, layout conversion,
generator setup, the independent correctness scan, verification, hiding
support access, encryption and actual inference are outside the two
totals. No conclusion about device-side GPU speed or full-service time
follows from these measurements.

Use the release libraries and model index from [the 27B build](../../../scripts/epoch27/build).
The machine needs x86-64 AVX-512BW and AVX-512VNNI. The benchmark
writes no masks or keys to disk.

```sh
export SWARM_MEM_MAX=8G RAYON_NUM_THREADS=6
lib=${CARGO_TARGET_DIR:-target}/release
swarm-build taskset -c 0-5 rustc +1.99.1 --edition=2021 -O \
  -C target-cpu=native -C overflow-checks=yes -L dependency="$lib/deps" \
  --extern dark_pouw="$lib/libdark_pouw.rlib" \
  --extern bonsai_model="$lib/libbonsai_model.rlib" \
  scripts/epoch27/dcr_cost.rs -o "$OUT/dcr_cost"
swarm-build taskset -c 0-5 "$OUT/dcr_cost" "$MODEL" "$INDEX"
```

Each period line is cumulative. The last line must report 16 periods.
The six durations per repetition follow the columns in the JSON. This
experiment has no wall-time break-even even before charging H setup.
