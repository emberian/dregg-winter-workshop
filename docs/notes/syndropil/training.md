# Can training make the same greedy decisions easier to certify?

**Yes on an enumerable character model.** At a fixed eight solver steps, a new readout raises certified coverage on held-out WikiText-2 from **13.61% to 42.87%** while preserving the teacher's greedy choice at every possible history. Doubling every weight and bias gives exactly the original 13.61%. Dropping the agreement requirement lets coverage reach 69.59% but changes 155 of 729 decisions. This is a test of training objectives. For this tiny domain, a registered table of 729 single-byte winners suffices.

[Experiment](../../../scripts/epoch27/syndropil/training.py) · [Counts](training.json) · [Equilibrium bound](../equilibrium-gap.md) · [Research contract](brief.md)

## A fixed operator, a learned readout

Use the last two characters as the entire state, over space and lowercase a–z in that order. Sum two frozen position-specific random embeddings with entries from −16 through 16. The resulting vector b feeds four independent width-eight ReLU equilibria with the same skew perturbation of 2I as in the [integer control](../../../scripts/epoch27/equilibrium_gap.py). Concatenate their unique solutions into x*. The 27 scores are W(x*/8) + a. Train only the readout and round its 891 parameters to multiples of 1/512 before evaluating. Greedy ties go to the lowest ID. Append the winner and drop the older character. There is no hidden cache or sampling.

The solver starts at zero and uses projected steps of size 1/8 with two fractional bits, rounding ties up. For its nonnegative proposal y in quarter ticks, the checker forms

    h = [4y − My + 4b]₊
    D = ‖h‖² − 8⟨4b,y⟩
    c = h/128                 R = √D/128.

The [gap argument](../equilibrium-gap.md) puts both x*/8 and the proposal in feature units inside the ball of radius R around c. Evaluate the scores at c. For the proposed winner t and every rival j, require a **positive** margin m and

    m² > R² ‖W_t − W_j‖².

The test uses integer products after clearing denominators. Norms exclude the bias. A separate oracle enumerates active sets with rational inverses and checks complementarity. All 729 contexts are tested, including abstentions, and every certificate agrees with the exact unique winner of its own head. An abstention requires a fallback. At eight steps, taking the teacher's approximate argmax without a check would be wrong on 12.31% of test positions.

## What the student learns

First minimize next-character cross entropy on the train split. Fix that quantized teacher. Initialize each student from it and minimize the train-frequency-weighted KL from the teacher at x*, plus λ times

    softplus(5(1.15 − u))/5
    u = min over j ≠ t of m_tj(c) / (R ‖W_t − W_j‖).

Here t is the exact **teacher** winner. This applies [Tsuzuku, Sato and Sugiyama's pairwise margin condition, Proposition 2](https://arxiv.org/pdf/1802.04034#page=3) to a solver's per-input uncertainty ball. The ratio includes the derivative of the row distance. Positive rescaling leaves it invariant. The code checks the auxiliary gradient is orthogonal to the scale direction. The raw-margin control uses denominator one. The mean-radius control replaces R by its training-weighted average during training alone. All heads face the same per-input test.

For the **projected** students, every fifth update also takes four sweeps toward the teacher's decision halfspaces at all 729 exact contexts. Each correction moves two rows equally in opposite directions along the augmented feature vector. The target margin includes one quantization step times the feature's 1-norm to accommodate rounding. After 80 final sweeps, exhaustive integer comparison of the quantized winners establishes agreement. The optimizer itself offers no guarantee of convergence.

## Held-out results

Test scores weight each context by its occurrences among 1,173,149 next characters. “Certified” measures agreement with the exact model for that row. “Teacher” compares exact greedy IDs. “Accuracy” compares with the text. Bits per character use the full softmax at the exact state.

| Head | Steps | Certified | Teacher | Accuracy | Bits/char | Parameter norm |
|---|---:|---:|---:|---:|---:|---:|
| Teacher | 8 | 13.61% | 100% | 29.12% | 3.440 | 22.02 |
| Teacher × 2 | 8 | 13.61% | 100% | 29.12% | 3.999 | 44.03 |
| Raw margin, λ=.3 | 8 | 31.20% | 96.14% | 29.01% | 3.481 | 22.64 |
| Mean radius, λ=.3 | 8 | 59.70% | 95.17% | 29.16% | 3.479 | 19.28 |
| Local radius, λ=.3 | 8 | 62.28% | 95.91% | 29.23% | 3.475 | 19.42 |
| Local radius, λ=1 | 8 | 69.59% | 95.25% | 29.07% | 3.511 | 19.04 |
| Projected, λ=.3 | 8 | 35.96% | 100% | 29.12% | 3.466 | 20.53 |
| Projected, λ=1 | 8 | 42.87% | 100% | 29.12% | 3.487 | 20.48 |
| Teacher | 16 | 53.04% | 100% | 29.12% | 3.440 | 22.02 |
| Projected, λ=1 | 16 | 84.43% | 100% | 29.12% | 3.487 | 20.48 |
| Unigram prior | 8 | 100% | 35.90% | 16.96% | 4.122 | 21.76 |

At λ=.3, the local radius adds 2.58 percentage points over the mean-radius control. Most of the improvement survives with a common radius. At λ=.1 the mean-radius control wins narrowly. The loss scales differ between raw and normalized margins. See the [full sweep](training.json). The unigram head always picks space. A count-based trigram using the same history gets **36.37% accuracy**, beating all learned heads. Tiny accuracy differences here are descriptive, from one embedding seed.

For the projected students, exact agreement extends inductively to every greedy continuation because the full successor state is determined by the old context and the winner. The probability law changes. To measure whole answers, start at each test context and feed back the model's own choices for 64 draws, using the exact winner on abstention. At 16 steps, the teacher certifies all 64 draws for 0% of starts and the λ=1 projected head for **73.12%**. These paths visit just **5.97 distinct contexts on average**. Cycles dominate this statistic.

On the first 1,024 non-overlapping windows of 64 observed contexts, the median numerical rank of the input differences from each window's first input is 32. Consecutive exact supports change by a median 15 coordinates. The [transport idea](../../../scripts/epoch27/syndropil/equilibrium_design.py) needs feasibility. Of 64,512 shifts x₀* + M⁻¹(bᵢ−b₀), only 580 were nonnegative, precisely the repeated contexts.

## Cost and limits

The clear solver takes eight or sixteen block-diagonal matrix applications. Given y, checking needs one more application, one head pass and 26 rival tests. The proposal fits 32 unsigned bytes here. The two embedding tables occupy 1,728 signed bytes, the head 1,782 bytes at int16, and 351 registered squared row distances 1,404 bytes at uint32. A direct exact fallback could instead send 32 int32 numerators over the fixed denominator 31,570 and check complementarity with one matrix application. Counting solver iterations alone cannot establish a speedup.

All values are local and clear. A plain verifier reading y and the model learns both. A private service would have to bind the embeddings, operator, teacher, substitute head, equivalence check, input, decoding rule and consecutive contexts before accepting witness-dependent claims. An authenticated hidden computation would also have to enforce ranges, model lookups, the fallback and every connection. No proof sizes, network rounds or confidential timings were measured. Equivalence by enumeration stops being practical as history grows. A more discriminating next test would hold out entire histories and require a structural proof of equivalence or register the student as its own model.

## Reproduce

Use the two raw parquet files for train and test from [WikiText-2 at the pinned revision](https://huggingface.co/datasets/Salesforce/wikitext/tree/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1) ([Merity et al.](https://arxiv.org/abs/1609.07843)). The script checks both hashes and reads the local snapshot by default. Pass the directory containing the files as the optional argument.

```sh
python3 -B scripts/epoch27/syndropil/training.py
```

Join text rows with spaces, lowercase, replace runs outside a–z by a single space, then trim. Train on 9,939,509 positions. Counts aggregate identical contexts. The λ=.3 comparison was explored on validation before test. The projected variant was added after the unconstrained test. Python 3.13.12, NumPy 2.5.0 and PyArrow 24.0.0 took about 4.7 seconds for the whole local experiment with numerical libraries limited to one thread. The training trajectory uses floating point and can depend on the platform.
