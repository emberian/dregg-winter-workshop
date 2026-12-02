# Wrap-free truncation over `p61 * m61` with pair-seeded masks

Code: `crates/dark-nonlin/src/rns_trunc.rs` (arithmetic), `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rnsgates.rs` (the three-custodian gate, `Party::trunc_rns`, `Party::range_check_rns`).
Lean: `lean/Hfhss/RnsTruncation.lean`.
Source of the idea: Gemini reply #11, Q1 (scratch `ideas/raw/gemini-11-reply-to-letter-4.md`).

## 1. Construction

`M = p61 * m61`, `p61 = 2^61 - 2^54 + 1` (today's field), `m61 = 2^61 - 1`, `M ~ 2^121.99`. A value lives in two planes, `x mod p61` and `x mod m61`, each with its own MAC under its own replicated key (`Delta_i` and `Delta'_i` from the pair seed of the two custodians other than `i`).

Each custodian pair `{a, b}` expands, per element and call, a 128-bit word from its seed; the low `K = 119` bits give `w in [0, 2^K)`, the mask `r_ab = w - 2^(s-1)` and the quotient `q_ab = floor(w / 2^s)`, so `r_ab = 2^s q_ab + rho_ab` with `rho_ab in [-2^(s-1), 2^(s-1))`. Both members compute the same values with no message.

A value both members of a pair know is authenticated for free: the lower id holds the value; the MAC shares are `(Delta_j + Delta_k) s` at `i`, `Delta_i s` at `j`, `0` at `k`. A member that uses another value leaves a MAC error that is a nonzero multiple of its own missing key part.

The gate: `[xhat] = [x] + [r_01] + [r_12] + [r_20]` locally; the call's dealer `d` hands its shares over padded and its two evaluators open `xhat` in both planes in one round, MAC-checked per plane, with the opened values in the pair's digest stream. They lift `xhat` by CRT and output `[y] = floor((xhat + 2^(s-1)) / 2^s) - [q_01] - [q_12] - [q_20]` in both planes.

Departures from Gemini's sketch, and why:
- **K = 119, not 118.** Gemini's `2^48 / 2^118 = 2^-70` takes `|x - x'| <= 2^48`; for signed `|x| < 2^48` the difference reaches `2^49`. `K = 119` still satisfies `2^vb + 3 * 2^K <= M / 2` for every `vb <= 58` (Lean `wrap_free_deployed`), and `K = 120` does not (`wrap_free_fails_at_120`).
- **Centered lift.** Signed masks make `xhat` negative for some inputs; the custodians take the CRT representative in `(-M/2, M/2]`, which equals the integer because `|xhat| < M/2`.
- **The mean error is `-2^-s` output units, not 0.** One `rho` averages the rounding exactly; the other two have mean `-1/2` each (test `mean_error_is_minus_two_to_the_minus_s`, exhaustive at `s = 3`).
- **The openings are MAC-checked, not only hash-compared.** In this path every value is a 3-way additive authenticated share, not a replicated share, so no component of `xhat` is held by two parties. A lying sender is caught by the MAC check of its plane; the opened values in the digest stream catch a dealer that sends different hand-overs to the two evaluators (section 3).

## 2. What is proved (Lean, `RnsTruncation.lean`, core Lean, 0.66 GB single file)

| Theorem | Statement |
|---|---|
| `pair_mask_parts` | `w in [0, 2^K)`, `r = w - h`, `q = w / d` (`d = 2h`) give `r = d q + rho`, `rho in [-h, h)`, `0 <= q` |
| `xhat_wrap_free` | `|x| < 2^vb`, three masks in `[-h, 2^K - h)`, `h <= 2^K`, `2 (2^vb + 3 2^K) <= M` give `-M < 2 xhat < M` |
| `wrap_free_deployed`, `wrap_free_fails_at_120` | the hypothesis holds at `K = 119` for all `vb <= 58`; fails at `K = 120`, `vb = 48` |
| `opening_determines` | equal residues mod `p61` and `m61` inside `(-M/2, M/2)` force equality (kernel-checked Bezout identity) |
| `trunc_output`, `trunc_error_bound`, `trunc_sound` | the output is `floor((x + sum rho + h) / d)` and `-2d < d y - x < 2d`, composed from the words |
| `l1_shift`, `opening_stat_dist` | the law of one custodian's view of `xhat` (one missing mask, uniform on `2^K` integers) for `x`, `x'` has `l1` distance exactly `2 min(|x - x'|, 2^K)` (units `2^-K`), hence below `2 * 2^(vb+1)` |
| `opening_stat_dist_deployed` | at `K = 119`, `vb <= 48`: `2^70 * l1 < 2 * 2^119`, i.e. statistical distance `< 2^-70` |
| `opening_stat_dist_attained` | the distance is exactly `(2^vb - 1) / 2^K` for inputs `0` and `2^vb - 1` (the bound is not a constant) |
| `crt_gap` | an integer in `(-M/2, M/2)` that is `0` mod `p61` and `delta != 0` mod `m61`, `|delta| <= 4`, has size `>= 2^119` |
| `range_rns_sound` | `range_check_rns` accepting forces the output to be one integer in `{0..3}` and `w` congruent mod `M` to an integer in `[-3 2^k + 3, 4 2^k)`, for any `w` |

Over a run the per-opening bounds add up (union bound): `Party::rns_stat_dist` accumulates `n 2^(vb + 1 - 119)` per call. About `8.5 M` openings at 48 tokens give `2^-47` if every one has `vb = 48`; an opening at `vb = 58` costs `2^-60` alone, so a run where most truncations had `vb = 58` would reach about `2^-37`, below the repo's `2^-40` target. The real figure needs the call mix of the two-plane pipeline (open, section 6).

The privacy statement covers a custodian's whole view of one gate. The dealer `d` receives nothing. An evaluator receives the dealer's padded hand-over and the other evaluator's half (uniform pads and masked values whose sum is `xhat`), and computes its output shares from `xhat` and its own seeds (`cpub` from `xhat`, the `q_ab` from its seeds). So its view is a function of its seeds and `xhat`, and `opening_stat_dist` bounds it. Composition across gates is the usual one: each later opening is masked by fresh pair masks.

## 3. Malicious security

- **No dealer.** Every mask comes from a pair that contains an honest custodian, so a corrupt custodian cannot choose any mask. `trunc_x`'s bounded adversarial slack (a corrupt dealer picks the error `e` through its mask) does not exist here. The error is a function of the three pairs' remainders only.
- **A pair member using a different `r_ab`** (as value holder or as MAC-term holder): the MAC error is `Delta_i (r' - r)` in each plane, caught at the opening with probability `1 - 1/p` per plane (`mac_stream_forgery_fp61`). Test `rejects_deviations_that_the_weakened_checker_accepts`: rejected by the real checker; with `--weaken mac` accepted, and the output leaves the honest two-unit band when the value holder deviates (MAC-term holder: accepted with the output unchanged).
- **A lying sender in either plane** (`rns_open`, `rns_open_q`): the plane's MAC check rejects; weakened, the two planes lift to a garbage integer and the output moves.
- **Dealer equivocation** (different hand-overs to the two evaluators, MAC residuals cancelled with `Delta_a`): rejected by the opened values in the stream; without them (`no_open_echo`) the output's next MAC-checked opening still rejects, because the evaluators' public parts differ. Test `rejects_dealer_equivocation_on_the_opened_values`.
- **What the range checks still need.** The truncation itself needs none: for any authenticated input with `|x| < M/2 - 3 * 2^119` the output is within two units of `x / 2^s`. An input beyond its calibrated `vb` costs privacy (the bound with its real size: `2^(log2|x| + 1 - 119)`, still `2^-40` at `|x| < 2^78`), never correctness. Range checks remain where a later gate has a window precondition (spline input windows, the decay window) and, new here, to bind the two planes of any value a custodian *deals*: a value whose planes disagree is a CRT mix, at least `2^68` in size for any plane difference up to `2^20` (and `>= 2^119.2` for the range check's own roots), so `range_check_rns` rejects it for any `k <= 56`. Test `range_check_rns_accepts_range_and_rejects_outside_and_mixed_planes` (honest values in `[0, 2^k)` accepted; `4 2^k`, `-3 2^k` and beyond, `2^100`, `-2^90`, and three plane-mixed values rejected on every run).

## 4. Measured cost per element

`rns_cost_per_element` (three custodians in threads, 1000 elements, `vb = 24`, `s = 10`, at 7476912, on the build box):

| Gate | Bytes per element (all custodians) | Online rounds | Offline bytes |
|---|---:|---:|---:|
| `trunc_rns` | `80.1` | 2 (one opening, one flush) | 0 |
| `trunc_v` (bit-dealt `trunc_x` + its range check, today's default) | `9,976.4` | 6 | most of it |
| `trunc_x` alone (range check off) | `4,920.2` | 3 | |

The unit most of the block is made of, a Beaver product followed by a truncation (`product_then_truncation_cost_per_element`, 1000 elements, `vb = 40`, `s = 10`, at 05d1259): `mul` + `trunc_v` `10,096.5` bytes and 8 rounds per element; `mul_map2` + `trunc_rns` `320.2` bytes and 4 rounds (`31.5x` fewer bytes). The two-plane product itself costs about twice the one-plane product (`~240` against `~120` bytes), as expected.

Protocol ideal of `trunc_rns`: 10 words per element (dealer hand-over: value and MAC share to `a`, value to `b`, in each plane; the evaluators' halves, one per plane each way), 80 bytes; the measured `80.1` is that plus the flush digests. Gemini's `16 B` per element assumes a replicated sharing in which each component of `xhat` is already held by two custodians and no MAC is sent; with this path's 3-way additive MAC'd shares the dealer's share has to be handed over. A replicated layout would bring the opening to about 4 words.

## 5. Amdahl decomposition of the 48-token Bonsai baseline (from the existing run, not a new measurement)

`validation/results/bonsai27b_3proc_bit_truncation_overhead.json` (5bd73db, 48 tokens, Mode A, dual splines): `97.64 GB`, `bit_checked_elements = 18,794,784` per custodian. At that commit `trunc_x` ran once for each `trunc_v` element and once more inside its range check, and once per spline dual-check range check (`1,684,704` gates). So about `8.55 M` `trunc_v` elements and `10.2 M` range-checked elements: `8.55 M * 9,976 + 1.68 M * 5,056 ~ 93.8 GB` of the `97.64 GB` is truncation and range checks. With those at zero the run would move about `3.8 GB`: the Amdahl gate passes by a factor of about 25.

Gemini's `3.93 MB` counts only `5,120` `down_proj` truncations per token (`245,760` at 48 tokens). The path truncates about `8.5 M` elements at 48 tokens (every rescale in the block, the GDN forward substitution's per-step rescales, the spline inputs), 35 times more, at 80 bytes each rather than 16: about `0.7 GB` of truncation openings, not `4 MB`.

## 6. What it takes to make it the default (open)

`trunc_rns` needs its input in both planes, and nothing lifts an `Fp61` value to `M` cheaply: a lift is itself the wrap computation the bit-dealt truncation pays for (pair masks inside `p61` are either wrapping or `2^-11`-private, Gemini's Version A/B). So the default needs the whole Mode A block in two planes:

- every primitive over both planes: Beaver products with sacrifice (`mul_map2` done, tested exact beyond `p61`, bad triple and wrong opening share rejected), `mul_rows`, `to_pair`, `matmul_pair`, `gdn_forward_sub`, `auth3`, the client input mask, `open_to_client`, the output MACs (straight ports: `Z_M = F_p61 x F_m61`, a product tuple or MAC check is one per plane);
- the linear layers (ternary GEMM, Hadamard rotations, conv1d, dense `a`/`b`, row sums, column scales, the decay prefix sums) in the second field;
- **splines**, which are the crux. A spline's output is a `DPF` payload evaluation; it must come out in both planes. Two ways:
  1. the bit-dealt spline over both planes: the 61 mask bits and the payload dealt in both planes, binding checks per plane, and the output's planes bound together by a `range_check_rns` on the output. Estimated `~12 KB` per gate against `6.2 KB` today (the bits are dealt twice);
  2. a pair-seeded spline, **built** (section 7): the spline's own opening is `trunc_rns`'s, the evaluators read the key at `cpub - x_min - q_ab`, and the dealer keys at `-(q_da + q_db)`. The carry of the low parts is bound exactly by `F + 1` dealt bits per plane (not by `range_check_rns`, whose `[-3 2^k + 3, 4 2^k)` is too loose), the point check stays quadratic with a hint bit (the cubic is built as the alternative). Measured `5,696` bytes per element in both planes, against `6,192` for today's one-plane `spline_v` on an input already in ticks and `16,169` when `spline_v` first truncates.

Cost model for 48 tokens with the counts above (to be replaced by a measurement): truncations `~0.7 GB`; the non-truncation remainder `~3.8 GB` doubled to `~7.6 GB`; splines (`1.68 M` gates) `~20 GB` with option 1, `~9.6 GB` with option 2 at its measured `5.7 KB` per gate (the 256-bucket tables' keys are `32` bytes longer per evaluator than the test table's, their `F = 14` needs two bits fewer). Against `96.3 GB` today: about `3.4x` with option 1, about `5.4x` with option 2. The bytes left are then the splines and the doubled products, not the truncations; most of option 2's spline bytes are its carry bits (section 7).

Not done in this lane so far, each visibly open:
- the two-plane pipeline and therefore any in-place measurement on the Bonsai block or on `sarvam_moe_3proc` (nothing outside the tests calls `trunc_rns`);
- the bit-dealt two-plane spline (option 1) is not built; option 2 is (section 7), and nothing outside its tests calls it yet;
- the `--trunc-bits` flag that would keep today's truncation for comparison;
- `sarvam_moe_3proc/gates.rs` relies on `trunc_v`'s error being in `{-1, 0, 1}` (its comparison reads `y_obs in {y, y - 1}`); `trunc_rns`'s error is in `(-2, 2)`, so that gate's argument has to be redone before it can switch.

## 7. The pair-seeded two-plane spline (option 2 of section 6, built)

Code: `Party::spline_v2`, `Party::spline_to_v2`, `Party::spline_rns` in `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rnsspline.rs`; the two-plane key `dark_nonlin::vdpf2`. Lean: `lean/Hfhss/RnsSpline.lean` (core Lean, imports `RnsTruncation` only, 0.5 GB, 1 s).

### Construction

Table: `K = 2^k` buckets of `h = 2^F` ticks, ring `N = 2^R`, `R = k + F`. Input `v / 2^in_frac`, `|v| < 2^vb`, shift `s = in_frac - tick_frac`.

1. **Opening.** As `trunc_rns`: each pair expands `w` (`K_mask = 119` bits, label `rns/mask`, the call's index); `s >= 1`: `r = w - 2^(s-1)`, `q = floor(w / 2^s)`; `s = 0`: `r = q = w`. The dealer `d`'s evaluators open `xhat = v + r_01 + r_12 + r_20` in both planes (MAC-checked, CRT lift) and take `cpub = floor((xhat + 2^(s-1)) / 2^s)` (`s = 0`: `xhat`). `cpub = t + q_01 + q_12 + q_20` with `t` the truncation `trunc_rns` would output (`s = 0`: `t = v` exactly). The table input is `tr = t - x_min_ticks`.
2. **Key.** `A = q_da mod N`, `B = q_db mod N` (the dealer knows both; `a` knows `A`, `b` knows `B`; uniform since `119 - s >= R + 1`). `S = A_low + B_low < 2^(F+1)`, carry `c = floor(S / h)`, `r_low = S mod h`, `r' = A_top + B_top + c in [0, 2K)`. The dealer deals a `vdpf2` key for `alpha = -r' mod K` with payload `(1, r_low, r_low^2)` and MAC half `(Delta_a + Delta_b)` times it, in each plane.
3. **Read.** Evaluators: `hat = (cpub - x_min_ticks - q_ab) mod N = (tr + A + B) mod N` (`hat_from_opening`), then exactly `spline_x`'s evaluation, per plane (plane `q` uses the integer coefficients, the centered lift of the `Fp61` ones, mod `m61`). For `tr = b h + o` this reads bucket `(b + beta) mod K` at offset `o - h beta`, `beta = [o + r_low >= h]` (`eval_point`); in the window `p_b(o)` or `p_(b+1)(o - h)` (`eval_point_window`); with `F = 0` exactly bucket `tr` (`one_tick_exact`). The recombination is an integer identity (`recombine_deg2`), so both planes hold the same integer.

### Binding

- **Carry, exactly (design point 1).** The dealer deals the `F + 1` bits of `S` in both planes (pair-held by `a`, `b`, dealt MACs). Checks per plane: `b^2 = b`, and the zero test `sum_(i <= F) 2^i b_i - (A_low + B_low) = 0` against the free pair values. In each plane the bits are integer bits (`bit_of_square`, modulo a prime) and the sum is below `2^(F+1)`, so the zero test is an integer equation (`carry_plane_sum`, needs `2^(F+2) <= p`; the gate asserts `F + 2 <= 58`), and a binary representation is unique: both planes hold the same bits, `b_F = c` and `sum_(i < F) 2^i b_i = r_low` exactly (`carry_bits_exact`, `carry_planes_agree`). A CRT idempotent carry (`0` mod `p61`, `1` mod `m61`) is a bit in each plane but not the representation of `S` in one of them, so that plane's zero test rejects it. `range_check_rns` is not used: its `[-3 2^k + 3, 4 2^k)` cannot separate `r_low` from `r_low +- 2^F`.
- **Point.** Quadratic with a dealt hint bit `c2` (honestly `[r' >= K]`): `(I + r_top)(I + r_top - K) = 0` per plane, `r_top = A_top + B_top + c - K c2`. For any bit `c2`, in either plane, `I + r_top` is an integer in `[-K, 3K)` and the product is below `6 K^2 < p`, so it forces `K | I + A_top + B_top + c` (`point_check_hint`; `point_check_hint_complete` for the honest hint). So `c2` needs no binding beyond its bit check: it is a hint, both values give the same conclusion, and it can even differ between planes. The cubic `(I + r')(I + r' - K)(I + r' - 2K) = 0` (`point_check_cubic`) is built as `PointCheck::Cubic` through `poly_check2` (sacrificed tuples). It cannot use the unsacrificed tuple gate: a corrupt tuple dealer's errors in `alpha^2`, `alpha^3` enter the cubic's residual as `3 e delta_2 + delta_3` with `e = (I + r') - alpha`, which depends on the masks `A`, `B` that hide the input (a selective failure). The degree-2 residual error is the constant `delta_2`.
- **The rest, per plane**, as `spline_x`: MAC-half check, one-hot sketch, support, unit, payload `gamma_1 (C_1 - r_low) + s^2 (C_2 - r_low^2)` with `r_low` from the bits. All of them are batched over the call (subsection *Batched checks* below); the single zero test's hand-over is padded (`zero_test2`; the unpadded `zero_test` hands an evaluator its missing key part when the dealer's share is a bare constant term, test `zero_test2_hand_over_does_not_reveal_a_key_part` shows the raw hand-over doing so).
- **Data independence (design point 3).** Every checked value is a function of the dealer's key and dealt values, the pair values, the tuples and the evaluator pair's challenges; the key's check forms do not depend on `hat`. Openings are MAC-checked whatever their values.

### Window (design point 2)

Precondition kept: `tr in [0, N - h)` (what `sup_error` covers). Outside it the output is a table evaluation of `tr mod N` (bucket `K` wraps to `0`), no abort. Improved against `spline_x`: the borrow is `[o + r_low >= h]` for a pair-seeded `r_low` no custodian chooses (a corrupt `spline_x` dealer forces the borrow with `r_low = 2^F - 1`), and there is no field-wrap tick (`hat` comes from the exact integer `cpub`). With `s > 0` the table input `t` is within two units of `v / 2^s` (as `trunc_rns`), with `s = 0` it is `v`.

### Privacy (design point 4)

The dealer receives no opening: only padded hand-overs and openings of uniformly masked values (`dealer_view_l1`: distance `0`). An evaluator receives the opening of `xhat` (one pair mask missing), its key share (computationally hiding, fixed-key AES), and values each masked by a fresh uniform element of its plane it does not hold (`X + rho`, `e = x - alpha`, hand-overs). `pad_uniform`, `pads_law_indep`: such a vector's law does not depend on the secrets; `evaluator_view_l1`: the view's `l1` distance is `xhat`'s times the pads' mass, so the statistical distance is `xhat`'s, `< 2^(vb + 1 - 119)` (`evaluator_view_deployed`: `< 2^-60` for `vb <= 58`; every Bonsai spline site has `val_bits <= 55`). `cpub` and `hat` are functions of `xhat` and the evaluator's own seeds, so `A + B` is never revealed beyond what `cpub` already masks. `Party::rns_stat_dist` accumulates `n 2^(vb + 1 - 119)` per call.

### Tests (three custodians in threads; `cargo test --release --bin bonsai27b_full_layer0_3proc rnsspline`)

- `honest_outputs_are_the_predicted_table_value_in_both_planes`: both point checks, shift 0 and 4, flat and steep inputs and window edges: 192 outputs, each exactly the table value the pair masks predict (the CRT lift of the two opened planes is that integer, MACs consistent), about a quarter of them the `b + 1` case.
- `one_tick_tables_are_read_exactly`: `sarvam`'s one-tick integer table, shift 0 (`f(v)`) and 9 (`f(t)`).
- `bonsai_block_tables_are_exact_in_window`: silu64 (conv, `z`), silu16, sigmoid, three gate tables with `tab_of`, exp (4096 buckets), the four `rsqrt_wide` seed tables, at the layer's `in_frac`/`val_bits` (shifts 11 to 34), and `spline_to_v2` at the conv site.
- `rejects_deviations_that_the_weakened_checker_accepts`: nine deviations (point one bucket off; wrong carry with consistent key and payload; payload `r_low + 1`; MAC half `+ 1`; blended key; dealer keying with `q_da + 2^F`; evaluator shifting by `q_ab + 2^F`; plane-mixed carry; plane-mixed payload), six trials of all-steep and six of all-flat inputs each: the real checker aborts all of them; the weakened checker accepts all, and every steep output differs from the exact honest one (out of the honest band in every trial for all but the wrong carry, which lands in the band when its shift and the input's borrow cancel and two buckets away otherwise; the MAC-half error keeps the value and breaks the output's MAC).
- `cubic_point_check_rejects_the_shifted_point_and_a_bad_tuple`, `rejects_a_bad_square_tuple_on_every_input`, `zero_test2_hand_over_does_not_reveal_a_key_part`; `vdpf2` unit tests in `dark-nonlin`.

### Batched checks (second round)

Code: `Party::batch_zero2`, `batch_open`, the batched MAC-half opening in `spline_rns`, `vdpf2`'s `leaf_bits`. Lean: `RnsSpline.lean` section 5.

- **One zero test per call.** Every check of a call is a `w_k = lin_k + sum_(tgt_j = k) coef_j x_j^2` that is zero in an honest run. The custodians test `Z = sum_k gamma_k w_k` with one single-element zero test per plane. The squares use a mask `alpha_j` per squared value dealt by `d + 2` (shares from seeds, one MAC-correction word per plane); the evaluators `d` and `d + 1` open `e_j = x_j - alpha_j` (MAC-checked per element), and `d + 2`, who knows the coins, deals the one combined term `s = sum_j omega_j alpha_j^2` (`omega_j = gamma_(tgt_j) coef_j`), so `sum_j omega_j x_j^2 = sum_j omega_j (e_j^2 + 2 e_j alpha_j) + s` (`batch_square_identity`) is linear in shares. The coins come from `seed(d + 1, d + 2)`; `d + 1` sends `d` their seed inside the opening round of `e`, when `d` has fixed its key, its dealt values and its half of `e` (that half is MAC-checked per element, so a rushing `d` that sees the coin first gains nothing). A nonzero `w` then passes with probability `<= 1 / p` per plane (`coin_at_most_one`, `batch_coin_count`; `< 2^-60`, `batch_coin_deployed`). A corrupt `d + 2` knows the coins from the start, but its key dealer is honest, and its only levers are `s` (a constant shift of `Z`: `batch_dealer_shift`) and its MAC words (per-element MAC checks): aborts that depend on nothing. A corrupt `d + 1` knows the coins early too and cannot move any `w_k` without a MAC error; a wrong coin seed sent to `d` only makes the test fail.
- **Why the squares stay degree 2 and one opening per squared value.** Higher-degree checks (base-4 digits, the cubic point check) would need `e`-dependent combinations of `alpha^2, alpha^3, ...` that `d + 2` cannot form without seeing `e` (which would reveal `x`); and an inner-product relation `<gamma o b, b - 1>` on additive shares opens two masked vectors, twice the openings. So each squared value still costs an opening; the batching removes the per-value tuple words and zero-test words.
- **Bits opened in 3 words per plane.** The dealt bits are seeded at `d + 2` (from `seed(d, d + 2)`) and corrected at `d + 1`, so `d`, the opening's lead, computes `d + 2`'s value share of every bit itself; `d + 2` hands over only its MAC share (`batch_open`). `d` learns nothing new (it dealt the bits).
- **One MAC-half opening per call**: `sum_i gamma'_i X_i + rho` per plane, `gamma'` from `seed(d + 1, d + 2)`, one dealt `rho` per plane per call.
- **One-slot key leaves.** `vdpf2` takes the slots per leaf as a parameter; a leaf correction costs `8 S (4 l)` bytes, a tree level `16`, so `S = 1` is the smallest key for the spline's `4 l`-word payload: `8 + 16 k + 32 l` bytes per evaluator (`232` at `k = 8`, `l = 3`, against `856` with eight slots). The evaluation does the same AES work. With one slot the planes' points cannot differ inside a key; the blended-key and plane-mixed-carry deviations, which move a point inside a leaf, are tested on eight-slot keys, and a two-point key (the sibling leaf takes the correction) on one-slot keys.
- **Degree-0 key for one-tick tables.** At `F = 0` the offset is `0`, so the key carries the payload `(1)`, no carry bits are dealt (`S = 0`) and the support and payload tests vanish.

### Measured cost

`spline_v2_cost_on_block_tables` (1000 elements per call, three custodians; the exact itemization `gate_bytes` is asserted to add up to the measured bytes less a per-call constant of under 1 KB). Before: 3ebded8 (i9_12900-aux job `69608859729e70`); after: 13023e4 (job `69609018529bb6`). Five online rounds before and after (incl. flush).

| Table (sites) | Bytes per gate before | after | Ratio | After, itemized: keys / bits / opening / square MAC words / square openings |
|---|---:|---:|---:|---|
| `quad256`: silu64 (conv, `z`), silu16, sigmoid, gate tables with `tab_of`, rsqrt seeds | `5,408.3` | `2,560.4` | `2.11x` | `464 / 512 / 80 / 336 / 1,168` |
| `exp` (4,096 buckets, `F = 10`) | `4,832.3` | `2,304.4` | `2.10x` | `592 / 384 / 80 / 272 / 976` |
| one-tick (`F = 0`, degree 1, 4,096 buckets) | `2,432.3` | `832.4` | `2.92x` | `464 / 32 / 80 / 48 / 208` |

Before, the `quad256` gate was keys `1,712`, bits and `rho` `544`, opening `80`, MAC-half `32`, square tuples `1,008`, square openings `1,680`, zero test `352`. What is left is mostly openings: the input's (`80`) and one per squared value (16 bits at 3 words per plane, 5 other values at 5).

`spline_v2_cost_per_element` (the 64-bucket degree-2 `F = 16` test table of the first round, against today's one-plane `spline_v` on the same custodians):

| Gate | First round | Now | Rounds |
|---|---:|---:|---:|
| `spline_v` (bit-dealt, one plane), input in ticks | `6,192.3` | `6,192.3` | 6 |
| `spline_v2` (two planes, hint), same input | `5,696.3` | `2,688.4` | 5 |
| `spline_rns` cubic (two planes), same input | `5,648.3` | `2,768.5` | 6 |
| `spline_v`, input `2^4` finer (its `trunc_v` first) | `16,168.6` | `16,168.6` | 11 |
| `spline_v2`, same input | `5,696.3` | `2,688.4` | 5 |

The cubic variant now costs more than the hint (its `poly_check2` keeps per-element sacrificed tuples, which the batch cannot absorb); it stays built as the alternative.

### Open

- Nothing outside the tests calls `spline_v2` yet (`rns-port` is wiring the two-plane block).
- `m61 = 2^61 - 1` is not proved prime in Lean, so `bit_of_square` and the one-hot sketch soundness (`one_hot_sketch_soundness`, generic over `FinFieldSpec`) are instantiated for `p61` only; plane `q` relies on the (classical) primality of `m61`.
- Each squared value still costs one masked opening (section 7, *Batched checks*); the remaining per-gate bytes are those openings, the bits' dealing and the keys. The other key forms' square-dealer shares are computable by `d` too (it holds both keys), at the price of a second `EvalFull` at `d`; not built.
- The privacy theorem models the pads as independent uniform field elements and the key share as simulatable; the latter is the computational `DPF` assumption, outside the statistical statement.

## 8. Measured in place (two planes against `--trunc-bits`, same binary, same box)

Bytes are exact (sums over the three custodians, online + offline). Rounds are the max custodian's. Wall times are from dispatcher timing jobs on reserved cores.

### Sarvam-30B MoE layer 1 (`sarvam_moe_3proc`, whole layer: router, top-k, shared and routed experts, splines on `spline_v2`)

`validation/results/sarvam_moe_rns_overhead.json` (f2f40b1, timing job). PIR and ORAM strategies have no two-plane construction yet and refuse without `--trunc-bits`.

| T | Strategy | Fp61 (bit-dealt) | Rounds | Two planes | Rounds | Bytes ratio | max abs err Fp61 / Zm | Client MAC |
|---:|---|---:|---:|---:|---:|---:|---|---|
| 8 | `leaky` | 3,686.8 MB | 1,201 | 467.9 MB | 655 | 7.88x | 1.1e-4 / 6.5e-5 | ok / ok |
| 8 | `dlsn` | 3,716.2 MB | 1,211 | 526.6 MB | 667 | 7.06x | 7.3e-5 / 1.6e-4 | ok / ok |
| 8 | `union` | 3,697.7 MB | 1,223 | 488.4 MB | 675 | 7.57x | 3.2e-5 / 7.8e-5 | ok / ok |
| 8 | `stub` | 917.4 MB | 1,164 | 123.5 MB | 640 | 7.43x | (stub) | ok / ok |
| 1 | `leaky` | 460.9 MB | 1,201 | 58.5 MB | 655 | 7.88x | 1.5e-5 / 7.1e-6 | ok / ok |
| 1 | `dlsn` | 464.6 MB | 1,211 | 65.8 MB | 667 | 7.06x | 8.8e-6 / 1.7e-5 | ok / ok |
| 1 | `union` | 462.3 MB | 1,223 | 60.1 MB | 675 | 7.69x | 1.2e-5 / 6.6e-6 | ok / ok |

`Party::rns_stat_dist` (union bound over the run's openings) is `5.9e-16` at T = 8.

Per stage, `dlsn`, T = 8: `dlsn_swiglu` 2,769.0 MB to 343.7 MB (8.1x), `shared` 379.1 to 55.3 (6.9x), `output` 326.9 to 2.6 (125x: its truncation and range check), `router_topk` 178.5 to 56.3 (3.2x; rounds 743 to 491), `router_sigmoid` 26.8 to 6.5 (4.1x). The purely linear stages (`dlsn_scatter`, `dlsn_select`, `input`) double (0.5x), as two planes must. What is left in the two-plane layer is splines and doubled products, not truncations.

### Ternary Bonsai 2.5 27B layer 0, Mode A, 8 tokens

`validation/results/bonsai27b_3proc_rns_overhead_t8.json` (9d50862, timing job). `--trunc-bits` and `--fp61-generic` (the ring-generic block at R = Fp61) have identical bytes in every stage. Output against the f64 reference: cos `0.9999992` (bits), `0.9999992` (two planes); max abs error `0.065` and `0.049`. Client MAC ok in all three runs. The two-plane run had `--trace` on (named intermediates opened to the client), which only adds bytes to it.

Total: 15,243.5 MB and 1,109 stage rounds (bit-dealt) against 1,694.9 MB and 384 (two planes): **9.0x fewer bytes, 2.9x fewer rounds**. Wall 82.3 s against 10.6 s.

| Stage | Bits MB | Rounds | Two planes MB | Rounds | Ratio |
|---|---:|---:|---:|---:|---:|
| `silu_mlp` | 6,445.1 | 27 | 820.0 | 9 | 7.9x |
| `gated_norm` | 2,482.4 | 384 | 312.7 | 131 | 7.9x |
| `silu_conv` | 2,147.0 | 16 | 449.6 | 6 | 4.8x |
| `gdn_forward_sub` | 984.5 | 55 | 17.8 | 19 | 55.3x |
| `rmsnorm_post` | 824.6 | 75 | 19.7 | 26 | 41.8x |
| `gdn_mix` | 535.0 | 26 | 14.7 | 10 | 36.4x |
| `l2norm_qk` | 465.3 | 364 | 18.2 | 123 | 25.6x |
| `rmsnorm_in` | 415.9 | 70 | 16.4 | 25 | 25.3x |
| `out_proj` | 408.6 | 6 | 3.3 | 2 | 124.7x |
| `residual_out` | 408.6 | 6 | 3.3 | 2 | 124.7x |
| `decay_exp` | 82.7 | 40 | 8.4 | 15 | 9.9x |
| `gdn_gram` | 22.7 | 9 | 4.7 | 5 | 4.8x |
| `gates_beta_g` | 20.1 | 30 | 4.2 | 10 | 4.8x |
| `input_auth` | 1.0 | 1 | 2.0 | 1 | 0.5x |
| `setup` | 0.0 | 0 | 0.0 | 0 | 1.0x |

### Ternary Bonsai 2.5 27B layer 0, Mode A, 48 tokens (the baseline's shape)

`validation/results/bonsai27b_3proc_rns_overhead_t48.json` (274c33c, timing job on 8 reserved cores). The `--trunc-bits` run reproduces the baseline: 96,313.3 MB (the bit-dealt-spline baseline in `notes/bonsai27b-3proc-malicious.md` is 96.30 GB). Two planes: **10,523.3 MB, 9.15x fewer bytes**; 1,349 -> 464 stage rounds (2.9x); wall 501.9 s -> 68.5 s (7.3x). Output against the f64 reference: cos `0.9999992` / `0.9999991`, max abs error `0.047` / `0.060`; client MAC ok in both; `rns_stat_dist` `4.7e-13`.

| Stage | Bits MB | Rounds | Two planes MB | Rounds | Ratio |
|---|---:|---:|---:|---:|---:|
| `silu_mlp` | 38,670.8 | 27 | 4,919.9 | 9 | 7.9x |
| `gated_norm` | 14,894.2 | 384 | 1,876.3 | 131 | 7.9x |
| `silu_conv` | 12,881.8 | 16 | 2,697.5 | 6 | 4.8x |
| `gdn_forward_sub` | 5,914.2 | 295 | 121.5 | 99 | 48.7x |
| `rmsnorm_post` | 4,947.4 | 75 | 118.3 | 26 | 41.8x |
| `gdn_mix` | 4,603.6 | 26 | 131.7 | 10 | 34.9x |
| `decay_exp` | 3,333.1 | 40 | 337.9 | 15 | 9.9x |
| `l2norm_qk` | 2,791.8 | 364 | 108.9 | 123 | 25.6x |
| `rmsnorm_in` | 2,495.7 | 70 | 98.7 | 25 | 25.3x |
| `out_proj` | 2,451.7 | 6 | 19.7 | 2 | 124.7x |
| `residual_out` | 2,451.7 | 6 | 19.7 | 2 | 124.7x |
| `gdn_gram` | 750.6 | 9 | 36.2 | 5 | 20.7x |
| `gates_beta_g` | 120.8 | 30 | 25.3 | 10 | 4.8x |
| `input_auth` | 5.9 | 1 | 11.8 | 1 | 0.5x |
| `setup` | 0.0 | 0 | 0.0 | 0 | 1.0x |

Where the 10.5 GB goes: `silu_mlp` 4.92 GB and `silu_conv` 2.70 GB and `gated_norm` 1.88 GB, i.e. the splines (`spline_v2`'s carry bits, square tuples and zero tests, section 7) and the doubled products. The truncations themselves are now a small share; the next lever is the spline's check batching (section 9). Batched since: next subsection.


### Ternary Bonsai 2.5 27B layer 0, Mode A, 48 tokens, with `spline_v2`'s batched checks

`validation/results/bonsai27b_3proc_rns_overhead_t48_spline_batched.json` (13023e4, timing job on 8 reserved cores, same binary for both runs, same box as the run above). `--trunc-bits` again 96,313.3 MB (identical: it does not use `spline_v2`). Two planes: **5,742.5 MB**, against 10,523.3 MB before the batching (**1.83x**) and **16.77x** fewer bytes than `--trunc-bits` (was 9.15x). Stage rounds 464, unchanged. Wall 68.4 s (`--trunc-bits` 497.0 s). Output against the f64 reference: cos `0.9999992`, max abs error `0.053`; client MAC ok.

| Stage | Bits MB | Rounds | Two planes before MB | Two planes now MB | Rounds | Ratio to bits |
|---|---:|---:|---:|---:|---:|---:|
| `silu_mlp` | 38,670.8 | 27 | 4,919.9 | 2,540.2 | 9 | 15.2x |
| `silu_conv` | 12,881.8 | 16 | 2,697.5 | 1,297.6 | 6 | 9.9x |
| `gated_norm` | 14,894.2 | 384 | 1,876.3 | 1,029.8 | 131 | 14.5x |
| `decay_exp` | 3,333.1 | 40 | 337.9 | 201.0 | 15 | 16.6x |
| `gdn_mix` | 4,603.6 | 26 | 131.7 | 131.7 | 10 | 34.9x |
| `gdn_forward_sub` | 5,914.2 | 295 | 121.5 | 121.5 | 99 | 48.7x |
| `rmsnorm_post` | 4,947.4 | 75 | 118.3 | 118.2 | 26 | 41.9x |
| `l2norm_qk` | 2,791.8 | 364 | 108.9 | 104.6 | 123 | 26.7x |
| `rmsnorm_in` | 2,495.7 | 70 | 98.7 | 98.5 | 25 | 25.3x |
| `gdn_gram` | 750.6 | 9 | 36.2 | 36.2 | 5 | 20.7x |
| `out_proj` | 2,451.7 | 6 | 19.7 | 19.7 | 2 | 124.7x |
| `residual_out` | 2,451.7 | 6 | 19.7 | 19.7 | 2 | 124.7x |
| `gates_beta_g` | 120.8 | 30 | 25.3 | 12.2 | 10 | 9.9x |
| `input_auth` | 5.9 | 1 | 11.8 | 11.8 | 1 | 0.5x |

The spline stages roughly halve, as the per-gate measurement predicts (`2.11x` on the `quad256` tables, section 7); the rest is the two-plane products and the stages' truncations. The same run showed that the driver's two-plane malicious-dealer test (`rs_blend` on custodian 0) no longer fired on one-slot keys (`ACCEPTED (check failed to fire)`); fixed in fe820c0 (on one-slot keys `rs_blend` is the two-point key), which does not change any byte count above.

## 9. The degree-0 spline proposal (Gemini reply #13, Q4), checked against `spline_v2`

The proposal claims about 764 B per one-tick ReLU or degree-0 `exp` gate against `spline_v2`'s 5,696 B. Item by item:

- *Masks expanded from the dealer's pair seed with each evaluator, in range by construction*: this is already `spline_v2`'s construction (`A = q_da`, `B = q_db`, section 7).
- *The DPF index read linearly from the verified one-hot*: already `spline_v2`'s point check (`I = sum_i i u_i`).
- *One carry bit instead of F + 2*: at `F = 0` `spline_v2` first dealt `F + 1 = 1` bit of `S` plus the hint bit `c2`; it now deals the hint alone (`S = 0` there). The `F + 2` bits cost about 3.2 KB only at the 16-fraction-bit test table the 5,696 B was measured on (18 of its 23 squared values are those bits). The 764 B and 5,696 B figures are for different tables, so the ratio between them is not a measurement of the proposal.
- *Degree-0 payload*: the key size scales with the payload length `l`; a one-tick table now uses `l = 1` whatever its degree (only the constant column is read), and the keys have one slot per leaf: `8 + 16 k + 32 l` bytes per evaluator.
- *Bit squares and zero tests batched across the layer* (one coin-combined zero test per call, the bits checked with one sacrificed inner-product relation instead of one square each): the zero tests are batched per call (one element per call, so batching across calls would save nothing more), the squares are batched into one dealt term with one MAC word per value; the inner-product relation would open two masked vectors and is not built (section 7, *Batched checks*). Built and measured: `quad256` gates `5,408 -> 2,560` bytes, `exp` `4,832 -> 2,304`, one-tick `2,432 -> 832` (section 7).
- *764 B per one-tick gate*: the one-tick gate now measures `832` B, of which `464` are the two evaluators' keys for a 4,096-bucket domain and `80` the input opening.
## 10. Plaintext comparator

`validation/results/bonsai27b_plaintext_baseline.json`. The same model in cleartext: `Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf` (sha256 `e0fc5f3d...a431`) under stock llama.cpp from the fork the earlier figures used (`llama-dark-pouw` `f1222757e`, no hook, `-march=native`). The prompt is the 48 ids that `bonsai27b_full_layer0_3proc` feeds (`model.rs` `PROMPT` through `chat_render(None, ..)`, no BOS; llama.cpp's tokenizer gives the same ids). Prefill is one 48-token batch. Decode is the 31 single-token steps after it, plain greedy (`validation/llama_greedy_ids.cpp`: argmax over the logit row, no sampler, 3 repetitions after a warm-up). `llama-completion` and `llama-bench` agree with it within 3%. MTP is `llama-speculative-simple --spec-type draft-mtp --spec-draft-n-max 3`, the earlier figure's setting. All wall times come from reserved-core dispatcher timing jobs.

### What the 470x and 250x measured

`notes/bonsai27b-mtp-dark-gpu.md` section 4, lines 96-101 and 115-116; `validation/results/bonsai27b_mtp_dark_gpu.json` (`stock_ar_vk`, `stock_mtp_vk`, `dark_mtp_pad16`).
- **Dark system.** The Dark-PoUW mul_mat hook delegates only the `PTQ1_0` matmuls. Norms, attention, Gated-DeltaNet recurrences, the MTP block and sampling ran in cleartext llama.cpp CPU ops at the client (`-ngl 0 -t 16`).
- **Comparator.** Stock llama.cpp with every layer on the RX 6750 XT (`-ngl 99 -dev Vulkan0`) on the same i9-12900 box: 69.7 ms/token plain over 63 runs, and 67 tokens in 4.19 s with MTP.
- **Conditions.** The prompt was the raw 14-token Fibonacci line (`-no-cnv`). The run used the default thread count under `taskset -c 0-15`, detached rather than in a reserved-core job, with `VK_DRIVER_FILES` unset.
- **What the ratio compares.** It sets a CPU-plus-GPU system with a cleartext client against a GPU-resident plaintext run.
- **Same-box CPU ratio.** The same note has stock CPU on that box at 399.9 ms/token (`-t 16`), so the hook path was 82x the same box's CPU plaintext.

### Measured

| Box, cores | Configuration | Prefill, 48 tokens | Decode, plain | Decode, MTP | MTP acceptance |
|---|---|---:|---:|---:|---:|
| EPYC-Milan, 8 reserved cores | CPU, 8 threads | 8.24 s | 246 ms/token | 308 ms/token | 59% |
| EPYC-Milan, 14 reserved cores (the per-job maximum) | CPU, 14 threads | 4.81 s | 179 ms/token | 194 ms/token | 59% |
| i9-12900 + RX 6750 XT | Vulkan, Mesa RADV, `-ngl 99` | 0.61 s | 26.3 ms/token | 26.5 ms/token | 59% |
| i9-12900 + RX 6750 XT | Vulkan, AMDVLK (the default ICD), `-ngl 99` | 0.61 s | 69.3 ms/token | 74.8 ms/token | 59% |

- **Greedy reference.** The continuation's 32 ids are the same in every row and repetition: `760, 1156, 369, 9859, 883, 264, 11316, 421, ...` ("The user is asking about a sentence that is split into three "shares" ..."). They are in the result file.
- **The ids come from the GGUF.** The dark binary loads the MLX 2-bit safetensors of the same model, so the first argmax should agree, and later near-ties may part.
- **MTP does not pay in plaintext here.** At 59% acceptance on this chat prompt, three drafts per step, the host-loop schedule is slower than plain decode on the CPU and level on the GPU.
  - MTP numbers are medians over the undisturbed runs: 4 at 14 cores, 3 of 4 at 8 cores. The fourth 8-core run had a 20 s prefill and is listed in the file, not used.
  - `LLAMA_MTP_CHAIN=1` aborts in this build (`qwen35.cpp:974`).
  - The dark path's MTP gain (2.09x in the note) comes from its per-call fixed cost, which plaintext does not have.
- **16 threads on 14 cores is invalid.** That run was oversubscribed: 344 ms/token. It is in the file as invalid.
- **No i9 CPU numbers.** The dispatcher's timing-core picker gives that box one core: it keeps only the top-MHz cores, and only P-cores 4 and 5 report 5100 MHz. So there are no reserved-core i9 CPU numbers. Its 8-thread job ran on one core (1.14 s/token) and is kept as not a result. The GPU rows ran with one reserved CPU core under a box load of 12. With every layer on the GPU, that core only drives the graph.

### Which ratio to quote

- **For the fully dark model, the honest ratio is against the EPYC 8-core CPU row.**
  - The fully dark model is all three custodians and every operation under MPC, on the box the dark runs use.
  - That row is the same box and the same 8 reserved cores as the dark timing jobs: three custodian processes with `--threads 8` share those 8 cores. The comparison is at equal hardware; threads beyond the core count add no compute.
  - Both sides compute on the CPU, with the same model weights and the same 48-token prompt.
  - Prefill: dark wall for 48 tokens over 8.24 s. Decode: dark seconds per token over 246 ms.
  - The 14-core row is the box's best plaintext. Use it when the dark run is given 14 cores.
- **GPU rows: only the earlier style of comparison.** They answer what the earlier figure answered: how far the dark system is from the fastest stock inference available on the hardware. They do not measure the cost of darkness, because the dark side does not use that GPU for the same work.
  - The two drivers differ by 2.6x in decode on the same card.
  - The 470x comparator ran on AMDVLK, not on Mesa RADV as the note's machine line says. Rerunning the earlier figure's own stock commands (Fibonacci prompt, `-n 64`, `VK_DRIVER_FILES` unset) shows why: the default ICD is AMDVLK, it decodes at 68.3 ms/token (the note had 69.7), and it reproduces the earlier MTP draft counts exactly (59 drafted, 47 accepted).
  - Under RADV, the same prompt gives 25.4 ms/token plain and 15.4 ms/token with MTP (91% acceptance). The hook path's 32.8 s and 15.7 s are then 1,290x plain and 1,020x with MTP, not 470x and 250x.
  - The driver check is a reserved-core job with one CPU core, and the result file's `driver_check` has its numbers.
- **Where the fully dark model stands today, as a projection only.**
  - Layer 0's two-plane 48-token block is 68.5 s of wall (section 8, 8 reserved cores).
  - The plaintext model's whole 64-layer prefill on the same cores is 8.24 s, about 0.13 s per layer if the layers cost alike.
  - That is about 530x per layer for prefill.
  - This is arithmetic on two measurements, not an end-to-end ratio. The 16 attention layers, the embeddings, the head and the token loop are not in it. No dark decode step has been measured.
