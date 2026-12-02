# Secret weights: 2-of-3 replicated shares, one batched Freivalds check

Lane `rss-weights`. Code: `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rss.rs` (protocol),
`crates/dark-pouw/src/bin/rss_weights_3proc.rs` (product bench and deviation suite), `layer.rs` / `model.rs` /
`bonsai27b_full_layer0_3proc.rs` (`--mode s`, the Bonsai 27B layer 0 with secret weights). Lean:
`lean/Hfhss/RssWeights.lean`.

Before this, every custodian (and the Mode B miner) read every weight of the model. In mode s no custodian reads
the projections, the dense `a`/`b` maps, the norm weights or the conv taps; only `A_log` and `dt_bias` (96 scalars,
see "Open") are still public.

## Construction

Security model: three custodians, at most one corrupt, actively malicious, security with abort (the model of
`mpc.rs`). The model owner (the client process here) is honest towards its own weights and deals them once.

1. **Dealing** (setup, once). `W = W_0 + W_1 + W_2` over `Fp61`, `W_0`, `W_1` expanded from two fresh owner seeds,
   `W_2 = W - W_0 - W_1` explicit. Custodian `p` receives `W_p` and `W_{p+1}` (custodian 0 two seeds, custodians 1
   and 2 one seed and `W_2`) and keeps `W_p` and `S_p = W_p + W_{p+1}`. Any two shares are uniform and independent,
   so one custodian's weight view is uniform whatever `W` is (computationally: two shares are PRG output).
   For the ternary projections the owner folds the public Hadamard rotation into the weight,
   `W_eff[j] = signs * H(W_int[j])`, so `x W_eff^T = gemm(rotate(x))` exactly and the signs are secret too
   (`IntProj::folded`, unit test `folded_weight_times_x_equals_gemm_of_rotated_x`).
2. **Product** (`Party::rss_matmul`), activation `X` in the existing authenticated 3-way sharing:
   - each custodian adds a zero sharing `F(s_{p,p+1}) - F(s_{p+2,p})` to its value share and sends `X'_p` to
     `p - 1`. Custodian `p` sees `X'_{p+1}`, masked by `F(s_{p+1,p+2})`, which it does not hold. Without the zero
     sharing a pair-held activation (one share `0`) would arrive whole;
   - locally `Z_p = X'_p S_p^T + X'_{p+1} W_p^T`: the nine cross terms once each, `sum_p Z_p = X W^T`;
   - a second zero sharing, then `auth3` of `Z_p` (one round, `t n` elements).
   Online traffic per custodian and product: `t (k + n)` elements, nothing in `n k`. Nothing here is checked: a
   corrupt custodian can forward a wrong share, compute with a wrong weight copy or authenticate a wrong `Z_p`, and
   the authenticated output is then `X W^T + E` for an `E` of its choice.
3. **Check** (`RssBatch::verify`), one per batch of products, before anything computed from them is opened. The
   batch's coin is committed before its first product and revealed after its last output is authenticated
   (`coin_commit` / `coin_reveal`, so it is independent of every `E`); it gives `s_j` (`t`) and `r_j` (`n_j`) per
   product. Every custodian forms the authenticated `s_j^T X_j` and `W_j^T r_j` locally; the MAC of a replicated
   share is local (`Delta_{p+2} W_p + Delta_{p+1} S_p` over `p` sums to `Delta W`). Both vectors are re-randomized
   (value and MAC) and handed to the Beaver pair of dealer 0, one sacrificed Beaver inner product gives
   `sum_j s_j^T X_j W_j^T r_j`, and the zero test checks it against the linear `sum_j s_j^T Z_j r_j`; then the MAC
   streams are flushed. The tested value is `-sum_j s_j^T E_j r_j`.
4. **Secret vectors** (norm weights, conv taps): `Party::rss_au` turns a `1 x k` replicated share into
   authenticated 3-way shares locally (same MAC formula, then a fresh zero sharing on value and MAC), and the
   existing `mul_map` multiplies. Every product is the same field value as the public path's.

In the layer (mode s), the four projection stages (`qkv`, `z`, `a`, `b`; `out_proj`; `gate`, `up`; `down`) are
one batch each, so a wrong product aborts before the conv or any spline reads it.

### Who learns what

- Custodian `p`: `W_p`, `W_{p+1}` (uniform pair); the forwarded `X'_{p+1}` (masked); the `auth3` openings
  (masked by `rho`); the coin (public); in the check, the hand-offs from dealer 0 (re-randomized), the Beaver
  openings (dealt masks) and the zero test's MAC share (re-randomized). Lean: `rss_full_view_same_law`, under the
  stated assumption that those masks are independent and uniform.
- A corrupt custodian can abort. Whether it aborts depends on its own deviation and the coin, not on the inputs.
- The client (input owner, model owner) sees what the enclosing protocol opens to it.

### A leak found and fixed in this lane (cd64856)

The first version of the check (7ee5127) handed custodian 0's value and MAC shares of `W^T r` to custodian 1 in
clear (`to_pair`). Custodian 0's MAC share is `m_0 = Delta_2 v_0 + Delta_1 (v_0 + W_1^T r)` with `v_0 = W_0^T r`,
and custodian 1 holds `Delta_2`, `W_1` and `r`, so every entry gives `Delta_1 = (m_0 - Delta_2 v_0) /
(v_0 + W_1^T r)`: custodian 1's missing key part, hence the whole MAC key. The suite's `rss_curious` row runs this
computation on the bytes custodian 1 actually receives and compares its candidate with the `Delta_1` the client
learns at the end. With the old hand-off (`--weaken rss_mask`) the candidate equals `Delta_1`. With the
re-randomized hand-off (`Party::rss_handoff`) it does not.

The same pattern may affect the existing `to_pair` (layer.rs, `to_pair(&qkn, D0)`): reported to hfhss-malicious,
not changed here.

## Proved (lean/Hfhss/RssWeights.lean)

- `rss_product_sum` (scalar), `rss_matmul_sum_masked` (matrices): the three local products, with both zero
  sharings exactly as `rss_matmul` adds them, sum to `(sum X)(sum W)^T`; `rss_matmul_sum` is the unmasked core.
- `rss_weight_mac_sum`: the local weight MAC sums to `Delta W`. `rss_weight_copy_residual`: a custodian using
  `W_0 + delta` in its value and MAC shares of the weight leaves the MAC residual `-Delta_0 delta` (the MAC half
  of the `rss_weight_copy` row; that row's zero test also sees a value residual, because the other holder of `W_0`
  multiplies by the dealt copy).
- `rss_view_bijective`, `rss_view_same_law`, `rss_full_view_same_law`: one custodian's view (weight shares,
  forwarded share, the check's hand-offs) is a bijective image of the randomness, for every value of the secrets.
- `freivalds_batch_count`: if `D != 0`, at most `2 p^(T+N-1)` coins `(s, r)` of `GF(p)^(T+N)` satisfy
  `s^T D r = 0`; `freivalds_batch_sound_ratProb` (`<= 2/p`), `freivalds_batch_fp61` (`p61`, with
  `p61_isPrime`), `freivalds_batch_zero_accepts_all` (completeness), `freivalds_batch_rejects_example`.

Which link of the chain this closes: the check's acceptance probability for a wrong batch, `<= 2/p61` over the
coin, plus the existing `mac_stream_forgery_fp61` (`<= 1/p61`) for the zero test's MAC. Not mechanized: the
correspondence between `rss.rs`'s per-product `(s_j, r_j)` and the single `(s, r)` of the theorem (block-diagonal
`D = diag(E_j)`, coin coordinates in a fixed permuted order), and the masks' independence assumed by the view
theorems.

## Tested

`rss_weights_3proc` (three custodian processes, exact INT8 products, client checks every entry and the output
MAC). Suite, each row against the real checker and against the weakened one:

| row | deviating custodian | real checker | weakened |
|---|---|---|---|
| `rss_local` | 1: shifts one entry of its local product | rejects by check | `freivalds` off: wrong Y, client MAC passes |
| `rss_forward` | 2: shifts its forwarded activation share | rejects by check | `freivalds` off: wrong Y, client MAC passes |
| `rss_weight_copy` | 0: wrong weight copy in its product terms and its check | rejects (zero test: value `s^T X'_2 delta r` and MAC residual `-Delta_0 delta`) | `freivalds` off: wrong Y, client MAC passes |
| `rss_weight_copy_product` | 2: wrong copy in the product only | rejects (zero test's value) | `freivalds` off: wrong Y, client MAC passes |
| `rss_check_wr` | 2: shifts its share of `W^T r` inside the check | rejects by check | (none: no check, no deviation) |
| `rss_curious` | 1, honest but curious | key candidate misses `Delta_1` | `rss_mask` off: candidate equals `Delta_1` |

On the real Bonsai layer 0 (mode s, 2 tokens, i9_12900, 5f89964): `--deviate rss_local:1` aborts at the
`linear_gdn_in` batch's flush (MAC-stream comparison), and with `:freivalds` completes (the `2^8` shift at `2^37`
does not move the output measurably: cos 0.999999); `--deviate rss_vec_copy:1` (wrong copy of the secret
`ln_in` share) aborts at the first opening that uses it (`rmsnorm_in`), and with `:mac` completes.

Unit tests: the fold identity; dealt shares sum to `W` and co-holders agree; malformed weight messages refused;
the lazily reduced kernel exact at `p61 - 1` and against one `fp61_mul` per term at a ragged token count.

## Measured

`validation/results/rss_weights_3proc_i9_12900.json`, i9_12900 (i9-12900, 24 threads), 88e2a9f, three custodian processes
x 8 threads, `-C target-cpu=native`. **The box was at load 120-142 throughout** (other tenants' aux jobs), so
the milliseconds below are upper bounds under contention, not a quiet-box measurement. Bytes and rounds do not
depend on load.

| products (T, K, N) | weights | products ms | check ms | online sent / custodian | rounds |
|---|---|---|---|---|---|
| 16, 5120, qkv+z+a+b | 84.4 M | 2872 | 968 | 6.0 MB | 13-16 |
| 16, 6144, out | 31.5 M | 1687 | 503 | 2.4 MB | 7-10 |
| 16, 5120, gate+up | 178 M | 5941 | 1263 | 6.7 MB | 10-11 |
| 16, 17408, down | 89.1 M | 3657 | 818 | 5.7 MB | 7-10 |
| 48, 5120, gate+up | 178 M | 13535 | 1348 | 19.6 MB | 10-11 |
| 1, 5120, gate+up | 178 M | 1191 | 1582 | 0.7 MB | 10-11 |
| 16, 1024, Qwen3.5-0.8B gate+up | 7.3 M | 547 | 105 | 1.4 MB | 10-11 |
| 16, 3584, Qwen3.5-0.8B down | 3.7 M | 274 | 115 | 1.2 MB | 7-10 |

Online traffic follows `t (k + n)` per product: gate+up at T=16 moves 6.7 MB per custodian for 178 M weights,
where Beaver-masking the weights per call would move them (8 bytes each). The check costs one coin, two
hand-offs, one inner product of length `sum k` and one zero test per batch; at T=1 it dominates (1.6 s against
1.2 s of products) because `W^T r` is a full pass over both weight shares.

All six suite rows pass on i9_12900 (`suite` in the JSON).

**Full layer 0, real Bonsai weights, 2 tokens** (`validation/results/bonsai27b_layer0_mode_{a,s}_t2_i9_12900.json`,
5f89964, 4 threads per custodian, i9_12900 at load 21-40, one run each, back to back):

| | mode a (public weights) | mode s (secret weights) |
|---|---|---|
| cos(y, f64 reference) | 0.9999989 | 0.9999994 |
| wall / online wall | 22.5 s / 21.8 s | 65.9 s / 44.8 s |
| setup (secret weights received and expanded) | | 8.7 s per custodian |
| projection stages (qkv/z/a/b, out, gate/up, down) | 0.14 + 0.55 + 0.25 + 0.14 s | 0.88 + 1.33 + 1.88 + 0.79 s |
| online bytes sent per custodian, whole layer | 573.0 MB | 574.3 MB |
| offline bytes sent per custodian | 548.0 MB | 719.6 MB |

Secret weights add almost nothing to the online traffic; the offline growth is the conv taps' Beaver
correlations (one product per token, channel and tap). The timings are not a clean comparison: stages that do not
touch any weight (gated norm 3.3 vs 6.0 s) moved by the same factor between the two runs, so load explains much of
the online-wall difference. The 48-token runs (the 44.8 s epyc_milan baseline's configuration) were stopped by SIGTERM
after 16 and 9 minutes on the loaded box and are not reported. A quiet-box 48-token comparison is still open.

## Open

- `A_log`, `dt_bias` (2 x 48 scalars) are public in mode s: they are inside the per-head gate spline tables
  `-exp(A) softplus(a + dt)`. Moving them out means a public `softplus` spline on `a + dt` and a secret per-head
  scale, which changes the decay stage's range argument (`layer.rs`, the `dlt` window). Not done.
- Qwen: mode s is wired into the Bonsai 3-process layer only. The Qwen dark path
  (`qwen35_dark_pouw_e2e.rs`) is a different, single-process construction; the bench measures the secret products
  at Qwen3.5-0.8B MLP shapes, not a Qwen layer.
- GPU (RX 6750 XT): not built. `gemm2_nt` is CPU only. On RDNA2 a `61 x 61`-bit product is four 32-bit
  multiplies plus a reduction. One custodian's shares of one Bonsai layer are 6.1 GB, so the three custodians'
  shares (18 GB) do not fit the card's 12 GB together.
- The suite's deviations are single-entry `2^8` shifts. A deviation that depends on the data or on the coin
  is covered by the proof (the coin is revealed after `E` is fixed), not by a test.
