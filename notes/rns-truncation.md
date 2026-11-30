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
  2. a pair-seeded spline: the spline input is a `trunc_rns` output, whose opening `cpub = y + q_01 + q_12 + q_20` is already public. The dealer `d` knows `q_da`, `q_db` and keys its `DPF` at `-(q_da + q_db) mod 2^R`; the evaluators know `q_ab` and evaluate at `cpub - q_ab`. The dealer deals one carry (`r_low = A_low + B_low - 2^F c`), bound by `range_check_rns(r_low, F)`, which also fixes `c`; the point check becomes cubic (`r_top' = A_top + B_top + c` in `[0, 2 K)`). No mask bits, no second opening. Not designed further or proved.

Cost model for 48 tokens with the counts above (to be replaced by a measurement): truncations `~0.7 GB`; the non-truncation remainder `~3.8 GB` doubled to `~7.6 GB`; splines (`1.68 M` gates) `~20 GB` with option 1 or a few GB with option 2. Against `96.3 GB` today: about `3.4x` with option 1, about `8-10x` with option 2. The bytes left are then the splines and the doubled products, not the truncations.

Not done in this lane so far, each visibly open:
- the two-plane pipeline and therefore any in-place measurement on the Bonsai block or on `sarvam_moe_3proc` (nothing outside the tests calls `trunc_rns`);
- the two-plane spline (either option);
- the `--trunc-bits` flag that would keep today's truncation for comparison;
- `sarvam_moe_3proc/gates.rs` relies on `trunc_v`'s error being in `{-1, 0, 1}` (its comparison reads `y_obs in {y, y - 1}`); `trunc_rns`'s error is in `(-2, 2)`, so that gate's argument has to be redone before it can switch.
