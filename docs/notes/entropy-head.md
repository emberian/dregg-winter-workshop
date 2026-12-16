# Which token bounds survive Gumbel sampling?

[Measured results](epoch27-entropy-head.json) · [Probe](../../scripts/epoch27/entropy_head.rs) · [Summary](../../scripts/epoch27/entropy_head.py)

The [1,024-cluster geometric index](../../scripts/epoch27/cluster_head.rs) ruled out **zero tokens in all 648 cases**. Giving those same clusters their actual maximum logits reduced individual survivors to 150 on average at temperature 1 and nine at temperature 4. Computing the actual maxima already needs all the logits. This is an upper-bound diagnostic. It separates two questions. Does the clustering itself prevent pruning? Can we get tight enough bounds cheaply?

## A prediction from the score envelope

Fix real logits z, a positive temperature T and upper bounds U chosen independently of the sampling randomness. Assume ideal independent continuous standard Gumbels G for the following derivation. Set p = softmax(z/T), δ = U − z. Visit tokens by descending upper key Uᵢ + T Gᵢ and stop when the remaining keys lose to the best exact score. This analysis charges the winning token too. It assumes upper bounds only.

Token i is visited exactly when its shifted upper beats every other shifted true score. Substitute Uᵢ for zᵢ in the race, leaving all other logits unchanged. Since exp(−G) is a unit exponential, the smallest independent exponential clock wins in proportion to its rate, as in [Maddison's treatment of Gumbel processes](https://www.cs.toronto.edu/~cmaddis/pubs/maddison_ppmontecarlo.pdf#page=23). It follows that

    Pr(visit i) = exp(Uᵢ/T) / [exp(Uᵢ/T) + ∑_{j≠i} exp(zⱼ/T)]
                = pᵢ exp(δᵢ/T) / [1 + pᵢ (exp(δᵢ/T) − 1)].

Summing gives the expected number of openings, with no independence required between visits. It is bounded by ∑ pᵢ exp(δᵢ/T) and hence by exp(max δᵢ/T). This suggests an objective for fitting cheaper envelopes to a calibration population. Penalize excessive upper mass, including large errors on individually improbable tokens. Keep a separate proof that the upper bound is valid on every input.

Flat logits with common slack d give exactly N / [1 + (N−1) exp(−d/T)] expected visits. With tight bounds the expected count is one at maximal entropy. With a single global bound equal to the maximum logit, the expected count lies between N p_max / (1+p_max) and N p_max. A concentrated distribution can force a large scan when one high logit raises the bounds of many alternatives.

If one triggered token requires scanning a whole group C sharing an upper cap U_C, the group is visited when its best shifted upper beats every exact shifted score outside C. Its probability is

    |C| exp(U_C/T) / [|C| exp(U_C/T) + ∑_{j∉C} exp(zⱼ/T)].

Multiply by |C| before summing to charge row dots. Refining individual tokens within a group can matter even with excellent caps.

## Whole-model inputs, fixed prefixes

All 72 [portable 27B readout inputs](epoch27-teacher-exact.json) remain fixed to three greedy trajectories. The seed is the repeated byte 07 or 00, with step numbering restarted at each prompt. Each row has one greedy case and four temperatures × two seeds. Every winner matched the workshop's [finite DRGVTOK2 sampler](certified-sample.md). Finite random words and binary64 additions differ from the ideal race used for predictions. Exact ties use lower token ID. The code counts the upper keys at least as good as the exact winner, equivalent to the stopping rule without a full sort. It also checks the winner selected on those survivors. This measures counts, not runtimes.

The following numbers hold the static weight-derived partition fixed and substitute the maximum true logit of each group as an oracle cap. Entropy uses natural logarithms. Maximum entropy for this vocabulary is 12.42 nats.

| T | Mean entropy | Individual rows | Ideal prediction | Whole-group rows | Ideal prediction |
|---:|---:|---:|---:|---:|---:|
| 0.5 | 0.176 | 144.13 | 130.41 | 456.52 | 429.76 |
| 1 | 0.434 | 149.96 | 139.32 | 1,091.40 | 973.18 |
| 2 | 5.235 | 113.56 | 111.30 | 4,784.22 | 4,681.44 |
| 4 | 12.231 | 9.04 | 8.34 | 1,959.96 | 1,835.80 |

At T=1 the geometric cap's softmax-weighted mean slack was 99.16 logits. Substituting perfect group maxima lowered it to 0.005. Tight caps for groups of consecutive token IDs gave 146.65 individual visits. Sorting by each query's true logits first and grouping nearby ranks gave 118.26. Both controls require knowledge of the full scores. Two seeds reused across three prompts are descriptive, with no independent population or calibration claim.

## Margin versus entropy

Spearman rank correlations over 72 rows for the 07 seed use average ranks for ties. The clean margin is the gap between the best two original logits. The shifted margin uses the actual seeded scores. The [dense and energy counts](certified-sample.md) include two-sided interval reasoning and can avoid even the winner's exact dot. The oracle arm uses upper caps only. Correlations are undefined for the constant full scan of the geometric index.

| Bounds | T | Entropy | Clean margin | Shifted margin |
|---|---:|---:|---:|---:|
| Dense | 1 | +0.643 | −0.707 | −0.748 |
| Group energy, 32 | 1 | +0.742 | −0.653 | −0.702 |
| Static groups, oracle caps | 1 | +0.144 | −0.132 | −0.338 |
| Dense | 4 | +0.088 | −0.090 | −0.929 |
| Group energy, 32 | 4 | −0.089 | −0.182 | −0.418 |
| Static groups, oracle caps | 4 | −0.057 | −0.176 | −0.596 |

At T=1 the coffee fixture's clean near tie at draw 20 had a gap of 0.00853. The seed moved it to 0.221 and changed the winner. The smallest shifted gap, 0.00236 on ice draw 11, arose from a clean gap of 0.501. These predictors require scores unavailable until after evaluation. They diagnose behavior and cannot authorize pruning on their own.

## Trust and reproduction

A provider allowed to shrink a single cluster's cap can hide the strongest competitor. Setting that cap low enough to lose to the best outside token changed the accepted result on all 144 positive-temperature T=1 tests despite exact evaluation of survivors. Bind cluster membership, model weights, geometry, rounding and seed independently. Validate that the bounds apply to the correct authenticated prefix. Secret-dependent visits, especially requested row IDs, can also leak information.

In a private directory with the earlier capture, `p.i32`, and `sample.csv` from [certified sampling](certified-sample.md), use the same node and BLAKE3 rlibs. Run the geometric index export with the default sketch mode. The JSON includes hashes for the measured cluster assets.

```sh
set -e
umask 077
export SWARM_MEM_MAX=14G
swarm-build taskset -c 14-15 ./cluster_head "$model" p.i32 --export <capture
swarm-build taskset -c 14-15 rustc +1.99.1 --edition=2021 -O -C target-cpu=native \
  -L dependency="$deps" --extern dreggference_node="$node" --extern blake3="$blake" \
  "$s/entropy_head.rs" -o entropy_head
swarm-build taskset -c 14-15 ./entropy_head >oracle.csv
swarm-build taskset -c 14-15 ./entropy_head ids.u16 bounds.f32 >static.csv
python3 -B "$s/entropy_head.py" oracle.csv static.csv sample.csv >report.json
```
