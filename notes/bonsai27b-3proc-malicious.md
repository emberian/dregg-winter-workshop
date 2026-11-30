# Malicious-custodian checks on the 3-process `Ternary Bonsai 2.5 27B` layer-0 path

Code: `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc{.rs,/mpc.rs,/vgates.rs,/layer.rs,/modeb.rs}`.
Results: `validation/results/bonsai27b_3proc_malicious_suite.json` (default correlations), `validation/results/bonsai27b_3proc_malicious_suite_dealer_free.json` (`--dealer-free`), `validation/results/bonsai27b_3proc_mac_overhead.json`.
Lean: `lean/Hfhss/AuthenticatedShares.lean` (MACs, sacrifice), `lean/Hfhss/VerifiedGates.lean` (truncation, range and polynomial checks).

## 1. Threat model and what is checked

Three custodian OS processes, at most one actively malicious, security with abort. Each call has a dealer (`call mod 3`, or fixed per routine) and two evaluators.

Every `Fp61` wire carries a MAC share under a replicated key `Delta = Delta_0 + Delta_1 + Delta_2`. `Delta_i` comes from the pair seed of custodians `i + 1` and `i + 2`, so custodian `p` knows every part except `Delta_p`.

| Step class | How it is covered |
|---|---|
| Linear maps: ternary projections, Hadamard rotations, conv1d, dense `a`/`b`, row sums, column scales, gathers, prefix sums, residual adds | Same map on value and MAC shares (local, 0 bytes); public constants through `Party::add_const` |
| Squares, Beaver products, row-broadcast products, Gram/`QK` matrix products, gated-delta-rule forward substitution | Dealer-MAC'd tuples, MAC-checked openings (`e`, `f`, `E`, `F`, `F_t`), every tuple sacrificed |
| Truncations and rescales (every one in the block, including the `SiLU(gate) * up` rescale) | `trunc_v`: field-linear truncation under two dealers; carry check `delta^3 = delta` on the difference; range check of the output |
| Spline gates (`SiLU`, sigmoid, decay gates, `exp`, `rsqrt` seeds) | `spline_v`: input truncated by `trunc_v`, MAC-checked opening `z = t + u`, public `hat = z mod 2^R`, MAC-carrying `DPF` payload, two dealers, difference range-checked against the table's adjacent-bucket discrepancy |
| Input preconditions of every truncation, spline input windows | Range checks (`Party::range_check`), see section 2 |
| Mode B (`out_proj` outsourced) | Limbs `X` verified and range-checked; exact authenticated decryption; Freivalds zero test `Y r = X (W_int r)` per row with coin-tossed `r`; message-window range check; final rescale verified |
| Client input | Masked input: the custodians authenticate a random `[rho]` (one contribution each), send its value and MAC shares to the client, and receive the public `x0 - rho`; `[x0] = [rho] + (x0 - rho)`. The client checks the `rho` MACs at the end, next to the output MACs |
| Output to the client | The client receives the MAC shares and both copies of every `Delta_i`, and accepts `y` only if the copies agree and `sum m = Delta sum y` |

Checks are batched. Every opening and every zero test appends a MAC residual to a per-pair stream. At each of the 17 stage boundaries the two custodians of each pair exchange `TurboSHAKE128` digests of their streams. Each digest names its sender and receiver (`H(me, peer, stream)`, compared against `H(peer, me, own stream)`). The first version hashed the same bytes on both sides, so a rushing custodian could wait for its peer's digest and send it back; that passed every MAC check without any key part (tooth `echo_mul_open`, fixed in 4a530d7).

## 1a. Who knows what, per protocol step

Custodians `0, 1, 2`; in each call the dealer is `d` and the evaluators are `a = d + 1`, `b = d + 2`. `seed(i, j)` is known to `i` and `j` only, `own(p)` to `p` only. The MAC key is `Delta = Delta_0 + Delta_1 + Delta_2`, where `Delta_i` is drawn from `seed(i + 1, i + 2)`, so custodian `p` knows every part except `Delta_p` and nobody knows `Delta`. In every call, `d` knows `Delta_a, Delta_b`, `a` knows `Delta_d, Delta_b`, and `b` knows `Delta_d, Delta_a`.

- **Setup.** The lower id of each pair samples `seed(i, j)` and sends it to the other. Both know it; the third custodian does not.
- **Client input** (masked). The client knows `x0` and sends only `t`. Each custodian `p` draws `rho_p` from `own(p)`, and `auth3` authenticates `rho = rho_0 + rho_1 + rho_2`: custodian `p` sends `rho_p - rho'_p` (`rho'_p` from `seed(p, p + 2)`) to `p + 1`. Each custodian sends its value and MAC shares of `rho` to the client, which learns `rho` and sends the public `x0 - rho` to all three. No custodian holds a share of `x0` it could replace, and none learns `x0`, because `rho` is unknown to each of them. The client checks the `rho` MACs with `Delta` at the end.
- **Linear maps.** Local; nobody learns anything.
- **Beaver products** (`mul_map`, `square`, `matmul_pair`, `gdn_forward_sub`).
  - `d` samples and knows the whole tuple `(alpha, beta, gamma)` and its MAC corrections. `a` knows its shares from `seed(d, a)`; `b` knows its shares from `seed(d, b)` plus `d`'s corrections.
  - `d` hands its own input shares (value and MAC) to `a`; `a` learns `d`'s share, never the value.
  - `a` and `b` open `e = x - alpha`, `f = y - beta`, which each sees but which `alpha`, `beta` hide from them. `d` sees no opening.
  - The sacrifice coins `t`, `tau` come from `seed(a, b)`, so the dealer whose tuple they check does not know them.
- **Field-linear truncation** (`trunc_lin`).
  - `d` samples `u` from `own(d)` and knows `u`, `F_lo`, `F_hi`.
  - `a` and `b` get additive shares and MAC shares of all three, and `d` sends its share of `x` to both.
  - `a` and `b` open `z = x + u`, which hides `x` because neither knows `u`. `d` does not see `z`.
- **Second dealer run.** The same with dealer `d + 1`: custodian `d` is now an evaluator and sees `z' = x + u'`, where `u'` is unknown to it.
- **Carry check** (`poly_check`, roots `{-1, 0, 1}`). Dealer `d + 2`, which dealt neither truncation run, knows its power tuple `(alpha, ..., alpha^3)`. Its pair opens `e = delta - alpha`, hidden by `alpha`.
- **Range check.** A truncation under two dealers, then a power tuple from the third, sacrificed against a second tuple with a coin from its evaluator pair's seed.
- **Verified spline.**
  - The dealer of each run knows `u`, `r = u mod 2^R` and both `DPF` keys, including the MAC half `(Delta_a + Delta_b) beta` of the payload; it learns `Delta_a + Delta_b` from its own two key parts.
  - The evaluators see `z = t + u`, hence the public `hat`, and their own `DPF` output shares.
  - Under `--dealer-free` the keys come from the distributed generation instead (`notes/dealer-free-3custodian.md`).
- **MAC check flush.**
  - Each side of a pair knows only its own residual stream; the pair exchanges `TurboSHAKE128` digests of those streams.
  - Forging needs the missing key part: for `a` that is `Delta_a`, held by `d` and `b`; for `b` it is `Delta_b`.
- **Output.** The client receives the output shares, the MAC shares, and each `Delta_i` from both of its holders. So the client learns `Delta` after the run; no custodian ever does.
- **Mode B.** Keys, body shares, settlement and partial decryptions follow the checked Q5 path of `notes/fhe-active-3custodian.md`.
  - The Freivalds probes come from a commit-then-reveal coin toss of all three custodians; each knows only its own seed until the reveal, which happens after the decryption is fixed.
  - The miner sees only ciphertexts and its own product.

The known gap in this table is the selective failure in the verified truncation (section 5). The dealer of the first run knows its own `F_lo`, `F_hi`, so it can bias them. Whether the carry check then aborts depends on the low bits of `x`, which nobody else is supposed to learn.

## 2. Verified nonlinear gates (`vgates.rs`)

**Field-linear truncation.** For `|x| < 2^vb`, the evaluators open `z = x + u` with `u` uniform in `Fp61`. The dealer's share goes to both evaluators and its MAC share to one of them. The opening is MAC-checked. The output is

`floor((z + 2^vb + half) / 2^s) - 2^(vb - s) - F`,

with `F` the dealt authenticated floor of the mask, `F_lo` or `F_hi` depending on the public test `z + 2^vb < H`. It equals `floor((x + half)/2^s) + c` with a carry `c in {0, 1}` (`trunc_lin_exact`). It is a public constant minus a dealt authenticated value, so an evaluator can deviate only in the opening. No ring re-share or other unauthenticated message is left.

**Two dealers.** Every truncation runs under dealers `d` and `d + 1`. A corrupt custodian deals at most one run and is an evaluator in the other, where the honest dealer makes the output correct. The difference must satisfy `delta^3 = delta`. This is checked with a power tuple from custodian `d + 2`, which needs no sacrifice: if that custodian is corrupt, both runs are honest and `delta` is in `{-1, 0, 1}` whatever the data. A corrupt custodian can therefore move a truncated value by at most one unit beyond the honest carry.

Splines also run under two dealers. Each run evaluates bucket `b` or `b + 1` of the input, depending on its own mask, so the outputs are checked to differ by at most the table's adjacent-bucket discrepancy `dmax`. `dmax` is computed from the coefficients by bounding the difference polynomial on the overlap. A corrupt dealer can move a spline output by about `3 dmax` at most (values per table in section 5). A wrong payload, a blended or non-one-hot key, or a wrong `DPF` point is caught by this comparison whenever its effect on the output exceeds that tolerance; a point one bucket off is inside it by design. This binds point and payload to the mask up to that tolerance, which the one-hot check alone did not.

**Polynomial checks.** `prod_r (x - r) = 0` is checked with an authenticated power tuple `(alpha, ..., alpha^K)`. The pair opens `e = x - alpha` (MAC-checked), and the polynomial is a public linear combination of the tuple. "Must vanish" is a MAC-only zero test, with no value bytes. If a value can fail honestly (range checks), the tuple is sacrificed against a second tuple: `t^j alpha^j - (rho + alpha')^j = 0` with `rho = t alpha - alpha'`. Lean tooth `tooth_range_tuple_sacrifice`: a dealer's bad `alpha^3` makes the range polynomial vanish at the out-of-range value `7`, and the sacrifice relation rejects it.

**Range checks.** `range_check(w, k)` computes the verified floor `y = floor(w / 2^(k-1))` and checks `y in {0, 1, 2}`. Accepting proves `w in [-2^k, 2^(k+1))` (`range_check_sound`). This also holds when `w` lies outside the truncation domain, because there the honest run's output is `>= 3` or `<= -2` (`range_out_of_domain_hi`, `_lo`). Honest values in `[0, 2^k)` always pass.
- Every verified truncation range-checks its output with `k = vb - s + 2`. That proves the input bound `|x| < 2^(vb + 3)`, i.e. the stated precondition up to 3 bits of slack, which keeps every truncation inside its exact domain.
- For a message window `|m| <= W`, `range_check(m + W, k)` with `2^k > 2W` proves `m in [-W - 2^k, 2^(k+1) - W)`.

**Decay window.** The decay factors are `exp(dlt)` for sums `dlt` of up to `t - 1` negative gates, which nothing bounds. They are computed as `exp(dlt / 8)^8`: the `exp` table on `[-1023.5, 0.5)`, then three verified squarings. A range check on `dlt` accepts honest values in `(-4092, 4)` and proves `dlt > -8188` for anything it accepts, so an out-of-window sum aborts instead of wrapping. Each gate is above `-64` (its spline's output range), so the check accepts every honest run up to 64 tokens; longer prompts abort there. The upper side is not checked by this range check. It follows from the verified gate splines: each gate is within `3 dmax_g + 2^-19` of a table value `< 0`, so `dlt < 4` for any `t` below `10^4`. The squarings use `vb = 56`, exact for every `dlt < 4`. Before 5c4217c and 7040500 such a sum wrapped silently to a wrong bucket on which both dealer runs agreed.

**Soundness errors** (corrupt custodian's value error `eps`, MAC error `eps'`):
- MAC stream check: at most one value of the missing key part accepts a stream with an entry `(eps, eps') != (0, 0)`. That is `<= 2^-61` per check (`mac_stream_forgery_fp61`), plus `2^-128` for a digest collision, and `< 2^-56` over the 17 stage checks.
- Sacrifice: `<= 2/p61` per tuple (`sacrifice_t_le_one`, `sacrifice_tau_le_one`, `power_sacrifice_eq`).
- Two-dealer comparisons: no probability involved beyond the MAC and sacrifice errors. The bounded slack (one unit per truncation, about `3 dmax` per spline) is deterministic.
- Honest abort: a spline opening `z` that lands below `2 bnd` (probability `2 bnd / p61` per gate, `bnd` the input bound) aborts.

## 3. Malicious-custodian suite (`--suite`, real processes)

Each class runs twice. The first run uses the real checks. The second disables the check that targets the class (`--weaken`, comma-separated: `mac`, `sacrifice`, `dual`, `range`, `freivalds`, `digest`). `mac` switches off only the MAC check of openings; zero tests, polynomial checks and sacrifice relations have their own flags. The weakened run confirms the deviation fired, and the `trunc_dealer` deviation lands in the run whose output is kept. The tooth is "real checker rejects, weakened checker accepts". The injected error is `2^8` in field units, small enough that an unrelated downstream range check does not reject the weakened run. Results below are at 2 tokens with default correlations (`bonsai27b_3proc_malicious_suite.json`).

| Class | Deviation | Weakened | Real | Weakened |
|---|---|---|---|---|
| `input_auth` | wrong masked share while authenticating the input mask `rho` | `mac` | rejects | accepts |
| `input_rho` | custodian reports a wrong `rho` share to the client (shifts the input) | `mac` | rejects (client) | accepts |
| `echo_mul_open` | wrong share of `e`, then waits for its peers' MAC-check digests and echoes them back | `digest` (old unlabelled digest) | rejects | accepts |
| `linear` | error on own share of `qkv` after the local projection | `mac` | rejects | accepts |
| `square_out` | error on own Beaver-square output share | `mac` | rejects | accepts |
| `mul_open` | wrong share of `e = x - alpha` | `mac` | rejects | accepts |
| `mul_out` | error on own Beaver output share | `mac` | rejects | accepts |
| `mul_triple` | dealer: `gamma + delta` with a consistent MAC | `sacrifice` | rejects | accepts |
| `mac_corr` | dealer: wrong MAC correction | `mac` | rejects | accepts |
| `to_pair` | dealer: wrong share handed to the pair | `mac` | rejects | accepts |
| `matmul_open` | wrong share of `E = X - A` | `mac` | rejects | accepts |
| `gdn_open` | wrong share of `F_t` | `mac` | rejects | accepts |
| `trunc_open` | wrong share of `z = x + u` in a truncation | `mac` | rejects | accepts |
| `trunc_dealer` | truncation dealer deals wrong floors with consistent MACs | `dual` | rejects | accepts |
| `bias_and_hide` | first truncation dealer adds 2 to its floors, then, as lead evaluator of the carry check, adds 2 to its share of `e` so the cube residual vanishes | `mac` | rejects | accepts |
| `spline_open` | wrong share of `z = t + u` in a spline | `mac` | rejects | accepts |
| `spline_dealer` | spline dealer adds `2^20` to the payload's constant term (consistent MAC half) | `dual` | rejects | accepts |
| `spline_eval` | error on own spline output share | `mac` | rejects | accepts |
| `output` | wrong output share to the client | `mac` | rejects (client) | accepts |
| `input_scale_16` | honest client input scaled by 16 (out of calibration) | `range,dual` | rejects | accepts (cos `0.01`) |
| `modeb_body` | Mode B: `+2^20` on one entry of an LWE body share | `freivalds` | rejects | accepts |
| `modeb_dec` | Mode B: `+16 Delta` on one entry of a decryption share | `freivalds` | rejects | accepts |
| `carry_tuple` | Mode B: carry-polynomial dealer deals `alpha^2 + delta` (consistent MAC) | `freivalds,range,dual` | rejects | accepts |

The out-of-calibration input is rejected by the truncation range checks alone and by the spline window checks alone, and accepted only with both off.

The previous version's two gap witnesses no longer exist as attacks:
- The wrong ring re-share message inside a truncation (`trunc_w`) has no counterpart, because the field-linear truncation sends no such message. Its closest analogues are a wrong opening share (`trunc_open`) and wrong dealt floors (`trunc_dealer`), both rejected.
- An error on a spline output share (`spline_eval`) is now rejected, because the payload carries the MAC.

`--suite --dealer-free` reruns every class with the dealer-free spline correlations (`notes/dealer-free-3custodian.md`) and adds three helper deviations. Results are in `bonsai27b_3proc_malicious_suite_dealer_free.json` (2 tokens, binary at e97cb8d). 22 classes have their tooth:
- every custodian class except `spline_dealer`;
- `dkg_product` and `dkg_ole` (wrong mask-bit product and payload-OLE shares from the helper; caught by the generation's sacrifice, not by the dual check);
- `dkg_pad` (wrong OT pad; caught by the dual check);
- the out-of-calibration input.

**`spline_dealer` is not applicable under `--dealer-free`.** No custodian deals spline keys in that mode (the helper of the distributed generation does, covered by the `dkg_*` classes), so the deviation cannot fire and the suite records it as N/A. The earlier "fires at call 10" reruns were not in dealer-free mode: `--deviate` dropped the `--dealer-free` flag (fixed in 0a044d0).

## 4. Honest overhead

Idle 32-core build box, 48 tokens, Mode A, 3 custodian processes x 8 threads, two runs each (load average about 10). Source: `validation/results/bonsai27b_3proc_mac_overhead.json` (`idle_build_box_48_tokens`).

| | Semi-honest (2012d40) | MAC layer (4a194e3) | Verified gates (1bab473) | Verified, no precondition range checks | Verified, `--dealer-free` |
|---|---:|---:|---:|---:|---:|
| Wall-clock (mean of 2) | `16.2 s` | `24.5 s` | `56.2 s` | `42.5 s` | `420.7 s` |
| Ratio | `1.00` | `1.51` | `3.46` | `2.62` | `25.9` |
| Peer bytes | `1.80 GB` | `2.50 GB` | `10.87 GB` | `7.13 GB` | `44.7 GB` |
| Ratio | `1.00` | `1.39` | `6.03` | `3.95` | `24.8` |
| Online rounds (max custodian) | `722` | `911` | `1,660` | `875` | `1,660` |

Per element, a verified truncation costs two field-linear runs plus a cube-sized tuple, and its precondition range check costs as much again; a verified spline doubles the `DPF` keys and adds a discrepancy range check. The precondition range checks are about a third of the bytes and most of the extra rounds. They protect against out-of-calibration data, not against a corrupt custodian. The dealer-free column is dominated by the distributed key generation (`notes/dealer-free-3custodian.md`). A loaded-laptop run at 8 tokens with the same ratios is also in the JSON.

## 5. Not covered (open)

- **Mode B** is now checked end to end, not step by step. The conversion to `Z_Q5`, the body shares and the decryption shares run on values. The exact authenticated decryption (carry recovered through the `{1, 2, 3}` / `{-3, -2, -1}` separation, `carry_classes`) feeds a Freivalds zero test `Y r_j = X (W_int r_j)` per row for two independent probes. The `r_j` come from a commit-then-reveal coin toss and `W_int` is public to the custodians, so any deviation passes with probability `<= 1/p61^2` per row (suite rows `modeb_body`, `modeb_dec`, `carry_tuple`). What it does not give is *privacy* against a deviating custodian beyond security with abort: whether the run aborts can depend on the data in the unauthenticated conversion steps, so a selective abort may leak about one bit per run.
- **Selective failure in the verified truncation (open, found by an independent review).** A corrupt first dealer can add 1 to both dealt floors with consistent MACs. The carry check `delta^3 = delta` then aborts exactly when the two runs' carries are `(0, 1)`, and the carries depend on the discarded low bits of the secret against each dealer's mask. So the abort decision can depend on the data. Because an abort ends the run and checks are batched per stage, a run leaks at most whether it aborted and at which of the 17 stage checks (about 5.2 bits). An exact truncation would remove it: compare the public low part of `z` with the dealer's low mask (a comparison gate, `O(s)` per element per run, roughly 13 GB more at 48 tokens). Sharing one low mask between the two runs does not work, since every custodian evaluates at least one of them. Not implemented.
- **Bounded adversarial slack.** A corrupt custodian can move each truncated value by one unit beyond the honest carry, and each spline output by about `3 dmax`. `dmax` per table (output units): `exp` `1.5e-3` (smooth `exp(x)` on `[-1023.5, 0.5)` since 0a044d0; the earlier `exp(min(x, 0.5))` had `4.8e-2` from its kink), `rsqrt` seeds `5.8e-2` / `1.0e-2` / `2.6e-3` / `1.8e-3`, `silu64` `3.0e-3`, sigmoid and decay gates `<= 1.6e-4`, `silu16` `5.1e-5`. The large `rsqrt` values come from the kink bucket of `rsqrt(max(w, W/64))`; that slack is absorbed by the Newton steps that follow each seed. The range proofs carry the slack stated in section 2.
- **Trace openings** to the client (`--trace`) are unauthenticated debug output.
