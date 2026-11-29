# Malicious-custodian checks on the 3-process `Ternary Bonsai 2.5 27B` layer-0 path

Code: `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc{.rs,/mpc.rs,/layer.rs}`.
Results: `validation/results/bonsai27b_3proc_malicious_suite.json` and `validation/results/bonsai27b_3proc_mac_overhead.json`.
Lean: `lean/Hfhss/AuthenticatedShares.lean`.

## 1. Threat model and what is checked

Three custodian OS processes, at most one actively malicious, security with abort. The dealer role of each call rotates (`call mod 3`) or is fixed per routine.

Every `Fp61` wire carries a MAC share. The key `Delta = Delta_0 + Delta_1 + Delta_2` is replicated: `Delta_i` is drawn from the pair seed of custodians `i + 1` and `i + 2`, so custodian `p` knows every part except `Delta_p`.

| Step class | How it is covered |
|---|---|
| Linear maps: ternary projections, Hadamard rotations, conv1d, dense `a`/`b`, row sums, column scales, gathers, prefix sums, residual adds | Same map on value and MAC shares (local, 0 bytes); public constants through `Party::add_const` |
| `RMSNorm` / L2-norm squares, Beaver products, row-broadcast products, Newton steps | Dealer-MAC'd tuples; the openings `e`, `f` are MAC-checked; each tuple is sacrificed against `(alpha', alpha' beta)` (squares: `(alpha', alpha alpha')`) |
| Gram / `QK` matrix products, gated-delta-rule forward substitution | MAC-checked `E`, `F`, `F_t` openings; triangular and matrix products are sacrificed |
| Truncations, rescales, spline inputs | The opening `z = x + u` is MAC-checked against the dealt MAC of `u` |
| Truncation and spline outputs | Re-authenticated as pair-held shares (`auth_open_pair`, one round; folded into the `F_t` opening inside the forward substitution) |
| Client input | 3-way authentication (`auth3`) before the block |
| Output to the client | The client receives the MAC shares and both copies of every `Delta_i`, and accepts `y` only if the copies agree and `sum m = Delta sum y` |
| Spline keys (malicious dealer) | One-hot sketch check (unchanged, `vec_spline3pc`) |

Checks are batched. Every opening appends `m - k w` (or its negation) to a per-pair stream. At each of the 17 stage boundaries the two custodians of each pair compare `TurboSHAKE128` digests of their streams, which costs one round per stage.

Soundness error, with the corrupt custodian's value error `eps` and MAC error `eps'`:

- MAC check: at most one value of the missing key part accepts any stream that has an entry with `(eps, eps') != (0, 0)`. That is `<= 1/p61 = 2^-61` per check (`mac_stream_forgery_le_one`, `mac_stream_forgery_fp61`), plus `2^-128` for a digest collision. The union over the 17 stage checks is `< 2^-56`.
- Sacrifice: a tuple with `gamma = alpha beta + delta`, `delta != 0`, passes with probability `<= 2/p61` per call (`sacrifice_t_le_one`, `sacrifice_tau_le_one`).
- One-hot: `<= (2K - 2)/p61` per spline batch (`one_hot_sketch_soundness`).

## 2. Malicious-custodian suite (`--suite`, 4 tokens, real processes)

Each class is run twice. The first run uses the real checks. The second disables the check that targets the class (`--weaken mac` or `--weaken sacrifice`). The second run confirms that the deviation fired and records its effect on the output, measured as `max |dy|` against an honest run. Honest run-to-run noise is `max |dy| = 4.7e-2`. The injected error is `2^48` in field units.

| Class | Deviation | Real checker | Weakened checker | `max \|dy\|` (weakened) |
|---|---|---|---|---:|
| `input_auth` | wrong masked share while authenticating the client input | rejects | accepts | `1.5e-2` |
| `linear` | error on own share of `qkv` after the local projection | rejects | accepts | `7.1e-2` |
| `square_out` | error on own Beaver-square output share | rejects | accepts | `1.0e6` |
| `mul_open` | wrong share of `e = x - alpha` | rejects | accepts | `6.3e-2` |
| `mul_out` | error on own Beaver output share | rejects | accepts | `2.7e-2` |
| `mul_triple` | dealer: `gamma + delta` with a consistent MAC | rejects (sacrifice) | accepts | `1.4e-2` |
| `mac_corr` | dealer: wrong MAC correction | rejects | accepts | `3.8e-2` (MAC only) |
| `to_pair` | dealer: wrong share handed to the pair | rejects | accepts | `1.0e6` |
| `matmul_open` | wrong share of `E = X - A` | rejects | accepts | `1.0e6` |
| `gdn_open` | wrong share of `F_t` | rejects | accepts | `1.0e6` |
| `unwrap_open` | dealer: wrong input share into `z = x + u` | rejects | accepts | `2.0e6` |
| `reauth` | wrong masked share while re-authenticating a nonlinear output | rejects | accepts | `3.0e-2` |
| `output` | wrong output share to the client | rejects (client) | accepts | `1.7e7` |
| **`trunc_w` (open)** | wrong ring re-share message inside a truncation | **accepts** | n/a | `1.0e6` |
| **`spline_eval` (open)** | error on own spline output share before re-authentication | **accepts** | n/a | `3.4e-2` |

The tooth is the fact that the real checker rejects a deviation that the weakened checker accepts. Several output deltas are below honest noise because a `2^48` error at a `2^48`-scaled intermediate is one unit of the represented value, and saturating nonlinearities absorb it. The rejection does not depend on the size of the output effect.

## 3. Honest overhead (48 tokens, 2 threads per process, same shared laptop, back-to-back runs)

| | Before (2012d40) | After (f2691bd) | Ratio |
|---|---:|---:|---:|
| Wall-clock (mean of 2 runs) | `19.23 s` | `26.65 s` | `1.39` |
| Per token | `401 ms` | `555 ms` | |
| Peer bytes (all custodians) | `1.80 GB` | `2.50 GB` | `1.39` |
| Per token | `37.6 MB` | `52.2 MB` | |
| Online bytes | `443 MB` | `826 MB` | `1.86` |
| Offline (dealer) bytes | `1.36 GB` | `1.68 GB` | `1.23` |
| Online rounds (max custodian) | `722` | `911` | `1.26` |
| `cos(y, f64)` | `0.9999986` | `0.999999` | |

The online bytes grow most. The causes are the dealer's MAC shares in every `d -> a` hand-off, the `rho` sacrifice openings, the forwarded `z` share in every unwrap, and re-authentication. The 189 extra rounds are one re-authentication round per nonlinear call plus one digest round per stage. The load average from other jobs was 20–30 during all four runs, so the wall-clock values are comparable to each other but not to the build-box figure of `13.7 s` in `bonsai27b_full_layer0_3proc.json`.

## 4. Not covered (open)

- **Nonlinear-gate internals.** The ring-side part of truncation and spline gates is not authenticated. This covers the dealer's `(r_lo, bit)` correction words, the `Z_{2^m}` re-share message, the spline's masked ring opening and local evaluation, and the binding of the `DPF` point and payload to the mask (the one-hot check proves shape only). A deviation there yields a consistently MAC'd wrong value. The suite's `trunc_w` and `spline_eval` runs show that the real checker accepts it.
- **Range proofs.** No range proof is implemented. Every truncation assumes `|v| < 2^val_bits` and every spline assumes its input window, and neither assumption is checked at runtime.
- **Mode B encryption and decryption** run on unauthenticated values (`trunc_plain`, `trunc_mod`). Their output is re-authenticated with `auth3`.
- **Trace openings** to the client (`--trace`) are unauthenticated debug output.
