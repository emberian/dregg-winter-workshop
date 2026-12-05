# Picard / Anderson depth collapse for the dark forward pass

## The proposal

The 3-party engine evaluates layer `l + 1` only after every communication round of layer `l` has finished. One
Bonsai 27B Gated-DeltaNet layer takes about 1,600 exchange rounds in `bonsai27b_full_layer0_3proc`
(`validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`, summed stage `rounds`), so the sequential round count
of a token is `L * r_layer`. The proposal reads the residual stack `y_l = y_{l-1} + D_l(y_{l-1})` as one fixed-point
equation over the whole trajectory `Y = (y_1 .. y_L)` and solves it by Picard iteration, optionally with Anderson
acceleration and a warm start from the previous token's trajectory. Each iteration evaluates all `L` layers at once,
so it costs one layer's rounds, and `K` iterations cost `K * r_layer` rounds and `K * L` layer evaluations. The
proposal claims `K <= 6` reaches the sequential greedy token at 64 layers, and names `K > 14` as the kill.

## What the experiment tests, and how that differs from the proposal

`spikes/picard_depth.py` runs decode steps of current open dense decoders in f32 on CPU. The prompt's KV cache is
built exactly. Each new token's trajectory is then solved by iteration, and two things are recorded:

1. **Convergence with an exact cache.** Per iteration `k`: the greedy token against the sequential one, the KL
   divergence of the next-token distribution, the trajectory error `||Y_k - Y*|| / ||Y*||` and the fixed-point
   residual `||G(Y_k) - Y_k||`, which a deployment could compute.
2. **Quality at a fixed `K` with the cache the iteration writes.** Every token uses exactly `K` sweeps, and the
   K/V it appends is the one from its last sweep, as a deployment would do. Measured: teacher-forced perplexity on
   held-out text against exact, and the greedy-agreement length of free generation against exact.

A fixed `K` is the deployable form. A data-dependent stopping rule needs a secret comparison per iteration, and the
opened stop bit leaks the iteration count. The adaptive count is recorded only as an oracle lower bound.

The maps compared:

* **Jacobi**: `y_l <- F_l(y_{l-1})`, with every layer reading the previous iterate. This is the proposal's
  `H <- T(H)`.
* **Prefix** (Parareal with the identity as coarse propagator): `y_l <- y_0 + sum_{j <= l} D_j(y_{j-1})`, with the
  same `L` parallel layer evaluations per sweep. The prefix sum is linear, so it is local in the dark engine
  (0 rounds), and every layer's update reaches all later layers in the same sweep instead of one layer per sweep.
* **Anderson(m)** on either map. In MPC its mixing coefficients are a function of secret residuals: `m(m+1)/2`
  inner products (one multiplication round) and an `m x m` solve (a reciprocal, many rounds). Both go into the
  round account.

Starts: **cold** (`y_l = y_0`), **warm** (the previous token's trajectory), and **warm-shift** (previous trajectory
plus the change in embedding).

Both maps are exact by causality after at most `L` sweeps: sweep `k` fixes layers `1..k`. Any gain is therefore the
gap between when the *token* settles and `L`.

## Strongest variant of the idea not tested in the first run

* Parareal with a real coarse propagator: a cheap model of each layer, such as a low-rank or early-exit layer, or a
  distilled shallow net predicting `y_l`. The prefix map is Parareal with the crudest coarse propagator.
* Training or fine-tuning the model to contract under Picard. The proposal does not ask for this, but it is the
  natural strengthening if frozen models settle slowly.
* Speculative pipelines that commit a token early and verify later (layer-skip self-speculation). These change the
  question from "rounds per token" to "rounds per accepted token".

## What refutes it, decided before running

On a given model with `L` layers:

* **Survives:** some deployable fixed `K <= L / 4` with teacher-forced perplexity within 1% of exact, and greedy
  agreement under teacher forcing of at least 99%.
* **Killed for that model and those maps:** no `K <= L / 2` meets that bar, cold or warm, with or without Anderson.
* In between: report the curve, then try the untested variants above before concluding anything.

Any conclusion is stated at the scope of the models, maps and starts measured.

## Model choice

Qwen3.5 and Bonsai are excluded by the brief. The models run here are Qwen3-4B (Qwen, April 2025: dense GQA,
per-head QK RMSNorm, SwiGLU, 36 layers) and SmolLM3-3B (Hugging Face, July 2025: Llama-style GQA, NoPE in every
fourth layer, 36 layers, ungated). Both are current dense decoders from different families and training data, with
the same depth, so `K / L` compares directly. Both fit in f32 on the 32-core EPYC build host. A 64-layer model (the proposal's depth) is
65 GB in bf16 and would take the build host's disk from 82% to over 90%. It is deferred until the 36-layer curve says whether
depth scaling is the question that matters.

## Results

### 1. Depth iteration with an exact cache (`--mode converge`)

Setup: 4 prompts (prose, code, arithmetic, physics) x 8 greedy decode steps = 32 steps per model, f32 on CPU.
The layer evaluation reproduces the Hugging Face logits to `1.2e-6` (SmolLM3) and `7.6e-7` (Qwen3) relative. Each
cell is the fraction of the 32 steps whose greedy token after `k` sweeps equals the sequential one. `L = 36`.
Commit `5409dd7`; raw per-step records are in the JSON results.

SmolLM3-3B-Base:

| variant | k=4 | 6 | 9 | 12 | 15 | 18 | 21 | 24 | 27 | 30 | 36 | mean k at which the token settles |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| jacobi cold | 0.00 | 0.00 | 0.00 | 0.03 | 0.00 | 0.19 | 0.19 | 0.12 | 0.25 | 0.31 | 1.00 | 32.4 |
| jacobi warm | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 1.00 | 36.0 |
| prefix cold | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.09 | 0.16 | 0.41 | 0.72 | 1.00 | 1.00 | 26.6 |
| prefix warm | 0.00 | 0.00 | 0.03 | 0.00 | 0.06 | 0.00 | 0.19 | 0.38 | 0.84 | 1.00 | 1.00 | 25.8 |
| prefix shift | 0.00 | 0.03 | 0.00 | 0.00 | 0.00 | 0.09 | 0.12 | 0.44 | 0.88 | 1.00 | 1.00 | 26.3 |
| prefix cold + Anderson(4) | 0.00 | 0.03 | 0.06 | 0.06 | 0.38 | 0.50 | 0.69 | 0.81 | 0.81 | 0.88 | 0.97 | never (22.8 over the steps that settle) |
| prefix warm + Anderson(4) | 0.00 | 0.38 | 0.50 | 0.78 | 0.88 | 0.81 | 0.75 | 0.84 | 0.88 | 0.88 | 0.94 | never (17.3) |
| jacobi warm + Anderson(4) | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | never |

Qwen3-4B-Base:

| variant | k=4 | 6 | 9 | 12 | 15 | 18 | 21 | 24 | 27 | 30 | 36 | mean settle k |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| jacobi cold | 0.03 | 0.03 | 0.06 | 0.00 | 0.12 | 0.06 | 0.12 | 0.03 | 0.12 | 0.16 | 1.00 | 35.9 |
| jacobi warm | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 1.00 | 36.0 |
| prefix cold | 0.03 | 0.00 | 0.06 | 0.00 | 0.09 | 0.12 | 0.28 | 0.69 | 0.88 | 0.97 | 1.00 | 25.3 |
| prefix warm | 0.16 | 0.00 | 0.00 | 0.03 | 0.16 | 0.09 | 0.53 | 0.69 | 0.94 | 1.00 | 1.00 | 24.2 |
| prefix shift | 0.12 | 0.06 | 0.00 | 0.06 | 0.12 | 0.19 | 0.47 | 0.69 | 0.94 | 1.00 | 1.00 | 23.9 |
| prefix cold + Anderson(4) | 0.06 | 0.09 | 0.22 | 0.19 | 0.38 | 0.44 | 0.53 | 0.75 | 0.78 | 0.84 | 0.81 | never |
| prefix warm + Anderson(4) | 0.00 | 0.03 | 0.06 | 0.31 | 0.56 | 0.84 | 0.88 | 0.88 | 0.94 | 0.94 | 0.97 | never |
| jacobi warm + Anderson(4) | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | 0.00 | never |

Readings:

* Jacobi from the previous token's trajectory cannot be right before sweep `L`: it carries the new token's
  embedding one layer per sweep, so until sweep `L` the last layer still reads the previous token's state and
  predicts the token that was just generated. The proposal's `H <- T(H)` warm-started from the previous token's
  trajectory is this map.
* Prefix sums carry each layer's update to every later layer in the same sweep. On both models the token is right
  on about half the steps at sweep 21-24 and on all of them by sweep 30: a saving of about 6 of 36 sweeps.
* Plain Anderson mixing gets earlier hits (Qwen3 warm: 0.84 at sweep 18; SmolLM3 warm: 0.78 at sweep 12) but never
  settles. It mixes older iterates whose head layers were still wrong into layers the plain map had already made
  exact, so even at sweep 36 it is wrong on 3-19% of steps.
* On these two models and maps, the proposal's 48-hour kill (`K > 14` Anderson-accelerated iterations to match
  sequential greedy) is met: no variant matches on every step by sweep 14. This says nothing yet about the variants
  in the next sections.
