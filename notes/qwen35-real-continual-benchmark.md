# Real `Qwen/Qwen3.5-0.8B-Base` Continual-Memory Epoch over 3-Custodian `C_127^(7)` `TM-HSS`

Code: [`benches/src/qwen35_bridge.rs`](../benches/src/qwen35_bridge.rs) (checkpoint reader, tokenizer, frozen forward,
addressing, custodian orchestration, epoch proof, experiment) and
[`benches/src/bin/qwen35_dark_continual.rs`](../benches/src/bin/qwen35_dark_continual.rs) (driver). The JSON reader, `safetensors`
reader (positional `pread`) and byte-level BPE are currently written in-crate. The community `safetensors`
and `tokenizers` crates are fine to use instead, and the tokenizer limits in section 6 are a reason to.

```sh
QWEN35_SNAPSHOT_DIR=<hf-cache>/models--Qwen--Qwen3.5-0.8B-Base/snapshots/<rev> \
  cargo run --release --manifest-path benches/Cargo.toml --bin qwen35_dark_continual
# flags: --model-dir <snapshot> --layer <0|1|2> --heads <1|2|4|8|16> --seed <u64> --tau <cos> --dump-features <file>
```

Tag: **reported**. The run was on an Apple M2 Max (12 threads), macOS 27.2, `rustc 1.98.0-nightly`, snapshot revision
`dc7cdfe2` (a snapshot not in this repository's history), while other workloads shared the machine, and its output is not archived under `validation/results/`.
Timings below are from the final run; the run before it on the same code is given in parentheses where it differed, as
an indication of the spread. Target: the driver writes a JSON result file, the run is archived under
`validation/results/`, and later versions of this epoch are compared against it. The bit-exactness, recall and
unlearning results are also pinned by the checkpoint test (section 5), which re-checks them on every run.

## 1. What runs where

| Stage | Side | Data it sees |
| :--- | :--- | :--- |
| BPE tokenization (`tokenizer.json`: 248,044-entry BPE vocab + 22 added tokens, max id 248,065) | **frozen, client, plaintext** | text |
| `BF16` embedding rows (`[248320, 1024]`), GDN blocks 0 and 1 in full (zero-centred RMSNorm, `in_proj_{qkv,z,a,b}`, causal conv1d + SiLU, recurrent gated delta rule, gated RMSNorm, `out_proj`, SwiGLU MLP), layer-2 mixer inputs `(q, k, v)` for 16 heads x 128 | **frozen, client, plaintext `f32` over `BF16` weights** | token ids |
| Addressing: real `k_t` -> unit key `e_row` (directory or LSH, section 3) | **public schedule** | keys (public in this protocol) |
| RLWE `C_127^(7)` encryption of `k_t`, `q_t`; 3-way `F_p61` sharing of `v_t` | **client** | `k`, `q`, `v` |
| `p_t = S_{t-1}^T k_t` contraction + `Po2 -> F_p61` rounding, `u_t = v_t - p_t`, Riesel-61 lift, rank-1 Beaver dual-share update, `y_t = S_t^T q_t` | **plastic, 3 custodians, `Z_q` shares only (`q = 2^27 p61`)** | ciphertexts, shares, public `k`, `alpha`, `beta` |
| Correlations (`2 x 128` dkop pads, `128` lift pads, one `128 x 4608` Beaver outer product per head per step) | **dealer (offline)** | fresh per head-step, moved into the step by value, so none can be used twice |
| Reverse-time adjoint + `B61Ext5` sumcheck over the opened trajectory | **prover / verifier** | opened `p_t`, `u_t`, `y_t`, `S_0`, `S_T` |

The frozen path was checked once against HF `transformers 5.24.1` / `torch 2.15.0` in `float32`, on all 28 tokens of the
three episodes (1,344 head-vectors per layer across `q`, `k`, `v`):

| Feature layer | max abs error | max abs value | min cosine |
| :---: | :---: | :---: | :---: |
| 0 | `8.6e-6` | 5.204 | 0.99999976 |
| 1 | `4.2e-6` | 3.178 | 0.99999982 |
| 2 | `7.4e-6` | 4.114 | 0.99999976 |

Token ids for the three episodes and a mixed-punctuation string equal HF `tokenizers` exactly. The checkpoint test pins
both: the token ids, and eight layer-2 `k`/`v` values from the HF run to `2e-5`.

## 2. Episodes, steps, and what is checked

| Episode | Text | Tokens |
| :---: | :--- | :--- |
| A | `Project Aurora vault code is 7391` | `Project, ␣Aurora, ␣vault, ␣code, ␣is, ␣, 7, 3, 9, 1` (10) |
| B | `Temporary override token is 4826` | `Temporary, ␣override, ␣token, ␣is, ␣, 4, 8, 2, 6` (9) |
| C | `Primary relay port is 9042` | `Primary, ␣relay, ␣port, ␣is, ␣, 9, 0, 4, 2` (9) |

Each episode runs through its own frozen forward pass. Each next-token association `k(token t) -> v(token t+1)` is one
write: 25 writes in all. The recall probes for an episode are its last 4 associations, the transitions into the 4 answer
digits. One 64-step epoch (`T = 64`, all 16 heads) runs entirely through the custodians:

`25 writes (beta = 1)` -> `12 post-adapt probes (beta = 0)` -> `8 unlearn writes of v = 0 at B's rows` -> `12 post-unlearn
probes` -> `7 idle steps (beta = 0, k = q = v = 0)`.

Probe addresses are resolved once, after adaptation, from each cue's real key. The same addresses are read at baseline
and after unlearning, so the post-unlearn readouts measure what the secret state holds at the rows that answered each
cue, not whether a directory entry still exists. The baseline probes are read-only readouts (contraction + rounding, no
update) against `S_0 = 0`.

Every one of the 64 steps is checked against a plaintext integer run of the same recurrence: opened `p_t`, `u_t` and
`y_t` are bit-exact on every step, and the opened final `S` is bit-exact too. `128 * max|S| < 2^25` holds on every step
(`max |v| = 4.114`, `v` scale `2^12`, `max |S| = 16,852`).

## 3. Why unit keys, and the two addressing modes

The custodian step is the integer delta rule `S_t = alpha S_{t-1} + beta k (v - S_{t-1}^T k)^T`, with no division
anywhere. Along `k`, the readout after the update is `beta n v + (alpha - beta n) p` with `n = k.k`. So the rule
overwrites exactly, and keeps `S` bounded, only when `alpha = beta n = 1`, that is, for unit integer keys `+-e_i`. Any
fixed-point real key has `n = K^2 >> 1`, which multiplies the state's scale by about `K^2` per step and leaves the
`2^25` rounding window within a few steps. The test `integer_delta_rule_overwrites_exactly_only_for_unit_keys` pins this
(`k = e_3` overwrites exactly, `k = 2 e_3` does not). The real gates (`mean beta = 0.4906`, `mean exp(g) = 0.7685` at
layer 2) are computed and reported, but the plastic memory runs `alpha = 1`, `beta in {0, 1}`. The construction that
admits a real-valued `beta` and decay is a secure truncation of the dual-share state after each update; this protocol
does not have one yet, and it is the target that lifts the unit-key restriction.

A real key therefore picks a row (128 per head, so at most 128 distinct cues per head):

- **LSH**: stateless cross-polytope hash, `argmax_i |(R k)_i|` with its sign, where `R` is three rounds of random-sign
  Walsh-Hadamard.
- **Directory (`tau = 0.99`)**: a public per-head table of stored real keys. A write whose key has cosine `>= tau` with a
  stored key reuses that row; otherwise it takes the lowest free row. A cue reads the row of its best-matching key if
  that cosine is `>= tau`; a stream query `q_t` reads its best match (hard attention). Unlearning frees the rows it
  zeroes.

The custodians already receive `k_t` in plaintext (it multiplies their local `s(Y) * beta k` update), so neither mode
exposes more key data. Queries stay encrypted: `ct_q` hides which row a probe reads.

## 4. Results (16 heads, `seed = 0xdca6b0d064a99b41`)

### (a)-(c) Cost per step, all 16 heads (wall-clock, 12 threads)

| Stage | Reported |
| :--- | :--- |
| Load: `tokenizer.json` parse / `safetensors` header / GDN blocks 0..=2 weights (`BF16` -> `f32`) | 189.8 / 1.1 / 53.7 ms |
| (a) tokenize, per episode | 0.009-0.049 ms |
| (a) frozen forward (embedding + 2 GDN blocks + layer-2 mixer), per episode | 22.6-44.3 ms |
| Enrollment `S_0 = 0`, 16 heads | 1,854-2,198 ms |
| (b) client encryption (`ct_k` + `ct_q` + `v` shares), write steps | mean 33.8-34.2 ms (25.2-31.1) |
| (c) custodians `p_t` + Riesel lift + Beaver update + `y_t`, write steps | mean 97.6 ms LSH / 142.4 ms directory (90.4 / 79.7); min 78.2 / 80.7 ms |
| (c) custodians, all 64 steps | mean 122.1 / 139.4 ms (89.4 / 86.0) |
| Dealer correlations, per step (offline) | mean 20.4-23.8 ms (16.2-17.5) |
| Baseline read-only probe (enc / custodians) | 18.1-20.9 / 9.4-10.8 ms |

### (d)-(e) Recall and unlearning, directory addressing (feature layer 2)

`head-cos` = mean over probes and heads of `cos(y_h, v_h)` against the float `v`. `concat-cos` = cosine over the
concatenation of all probes and heads. `top-1` = the 16-head readout is closest to its own target among all 25 written
values. `preservation` = `cos(y_post-unlearn, y_post-adapt)`.

| Episode | Baseline `S_0` | Post-adapt head-cos / concat-cos / top-1 | Post-unlearn head-cos / concat-cos / top-1 | Preservation |
| :---: | :---: | :---: | :---: | :---: |
| A | 0 / 0 / 0/4 | 0.999753 / 0.998372 / 4/4 | 0.999753 / 0.998372 / 4/4 | **1.000000** |
| B (forgotten) | 0 / 0 / 0/4 | 0.999998 / 1.000000 / 4/4 | 0 / 0 / 0/4 | 0 |
| C | 0 / 0 / 0/4 | 0.999998 / 1.000000 / 4/4 | 0.999998 / 1.000000 / 4/4 | **1.000000** |

- Episode B residual after unlearning: `||y|| / ||v|| = 0` exactly; projection on B's targets `= 0`. 128 rows zeroed
  (8 writes x 16 heads).
- The unlearned state equals a plaintext Train(A + C) run (the same writes with B left out) on **2048 / 2048 rows**,
  bit for bit.
- One cross-episode row match out of 400 head-writes. In head 4, C's `"0" -> "4"` key has cosine 0.9911 with A's
  `"3" -> "9"` key, so it took that row. That is why A's post-adapt concat-cos is 0.998372 and not 1. The counterfactual
  run contains the same overwrite, so unlearning B leaves it unchanged. `tau` was not tuned to remove it.
- The 1.0 recalls are exact-cue recall (the probe cue is the stored context), limited only by `2^12` value quantization.
  Paraphrased cues were not tested.

### Addressing and feature-layer comparison (same code and episodes)

| Configuration | Max cross-write key cos | Cross-episode overwrites / 400 | Post-adapt concat-cos A / B / C | B residual after unlearn | Preservation A / C | Unlearned == Train(A+C) rows |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Layer 2, directory `tau = 0.99` | 0.9911 | 1 | 0.998 / 1.000 / 1.000 | **0** | **1.000 / 1.000** | **2048 / 2048** |
| Layer 2, LSH | 0.9911 | 121 (161 overwrites) | 0.893 / 0.867 / 0.980 | 0.760 | 0.974 / 1.000 | 2034 / 2048 |
| Layer 0, directory `tau = 0.99` | 0.9995 | 30 | 0.999 / 0.998 / 1.000 | 0.404 | 0.932 / 1.000 | 2044 / 2048 |
| Layer 0, LSH | 0.9995 | 116 (164 overwrites) | 0.869 / 0.874 / 0.868 | 0.700 | 0.784 / 1.000 | 2036 / 2048 |

Layer-0 keys depend almost entirely on the current token. The conv window covers 4 tokens and nothing else mixes
context, so the `␣` before each answer has nearly the same key in all three episodes (cosine up to 0.9995). Those cues
are indistinguishable at layer 0, B's writes land on A's rows and C's on B's, and no unlearning rule can separate them.
Two full GDN blocks below layer 2 separate the contexts. LSH spreads anisotropic real keys poorly: 161 of 400 head-writes
land on an occupied row, against about 35 expected for a uniform hash of 25 keys into 128 rows. In every configuration, every row
that differs from Train(A + C) is a row B had overwritten (`differ == explained`).

### (f) `B61Ext5` reverse-time adjoint epoch proof (opened 16-head trajectory, `T = 64`)

| | Reported |
| :--- | :--- |
| Prover (16 per-head adjoint scans + 10-round sumcheck over 1,024 rank-1 pairs) | 8.854 ms (7.614) |
| Verifier (16 per-head forward-terminal + reverse-time adjoint scans + sumcheck with factor-table MLE check) | 7.974 ms (4.127) |
| Proof size (claimed sum + 3 evals x 10 rounds + final `f`, `g`; 40 B each) | **1,320 B** |
| Honest trajectory | accepted |
| `#falsifier`: custodian 1's share of `y_t` at the first probe step, coordinate 5, `+1` | rejected |
| `#falsifier`: custodian 2's share of one `S_T^T` entry `+1` (both CRT coordinates) | rejected |
| `#falsifier`: one sumcheck round evaluation `+1` | rejected |

The verifier reads the opened trajectory (`k`, `v`, `q`, `p`, `u`, `y` for all 64 steps, and `S_0`, `S_T`) and recomputes
the factor tables. It is therefore an `O(T d)`-per-head consistency check of the executed recurrence under random
`B61Ext5` challenges, not a succinct argument over committed data. The challenges come from the run's seed.

## 5. Tests and their teeth

`cargo test --release --manifest-path benches/Cargo.toml` runs 7 tests in 6.0 s. They cover JSON parsing and rejection,
the pre-tokenizer split against HF, LSH orthogonality, the unit-key delta-rule property, 4 custodian steps on one head
bit-exact against plaintext including an unlearning write, and `real_qwen35_checkpoint_continual_memory`. The last one
uses `QWEN35_SNAPSHOT_DIR`, or the standard HF hub cache if that is unset, and is skipped with a printed note only when
neither has the snapshot. It asserts:

- the HF token ids and the HF layer-2 fixture values,
- on a 2-head epoch: proof acceptance plus all three teeth, post-adapt recall `> 0.99`, B residual `< 1e-3`, A/C
  preservation `> 0.99`, and `differ == explained` against Train(A + C).

Plants that turn this test red at the expected assertion:

- dropping the MLP residual (the layer-2 `k` fixture fails),
- taking the worst-ranked BPE merge instead of the best (the token ids fail),
- disabling the unlearning writes (the B residual fails).

`cargo clippy --manifest-path benches/Cargo.toml --all-targets -- -D warnings` is clean.

## 6. Limits, and the constructions that remove them

- **Tokenizer.** ASCII input only. NFC and the Unicode classes of the pre-tokenizer regex are not implemented, so
  non-ASCII input and added-token strings are rejected rather than approximated. The regex string in
  `tokenizer.json` is checked verbatim at load. Target: full `tokenizer.json` semantics, most directly through the
  community `tokenizers` crate, checked against HF token ids on non-ASCII text as the ASCII ids are now.
- **Frozen depth.** Features come from layer 2 at most, because layer 3 is full attention and the frozen forward
  implements only the GDN blocks. Target: the full-attention block in the frozen forward, so features can come
  from any layer.
- **Plastic memory.** Unit keys only, `alpha = 1`, `beta in {0, 1}`, at most 128 rows per head; the real `beta_t`
  and `exp(g_t)` are not applied. Target: a secure truncation of the dual-share state (section 3), which admits the
  real gates and real-valued keys.
- **Randomness.** All crypto randomness (RLWE masks and errors, shares, correlations) comes from the crate's
  `SplitMix64`, seeded per run. It is reproducible, not cryptographically secure. Target: a seeded cryptographic
  XOF for every mask, share and correlation, keeping reproducibility from the seed.
- **Process model.** All three custodians run in one process, on threads. The multi-process version of the same
  step lives in `validation/`. Target: this epoch, real checkpoint and all, run on the three-process custodians.
- **Archive.** No result file (see the tag at the top). Target: an archived JSON under `validation/results/`.
