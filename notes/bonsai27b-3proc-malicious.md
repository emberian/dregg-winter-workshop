# Malicious-custodian checks on the 3-process `Ternary Bonsai 2.5 27B` layer-0 path

Code: `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc{.rs,/mpc.rs,/vgates.rs,/layer.rs,/modeb.rs}`.
Results: `validation/results/bonsai27b_3proc_malicious_suite.json` (default correlations), `validation/results/bonsai27b_3proc_malicious_suite_dealer_free.json` (`--dealer-free`), `validation/results/bonsai27b_3proc_mac_overhead.json`.
Lean: `lean/Hfhss/AuthenticatedShares.lean` (MACs, sacrifice), `lean/Hfhss/BitTruncation.lean` (bit-dealt truncation, its range check, the bit check), `lean/Hfhss/VerifiedGates.lean` (old two-dealer truncation, range and polynomial checks).

## 1. Threat model and what is checked

Three custodian OS processes, at most one actively malicious, security with abort. Each call has a dealer (`call mod 3`, or fixed per routine) and two evaluators.

Every `Fp61` wire carries a MAC share under a replicated key `Delta = Delta_0 + Delta_1 + Delta_2`. `Delta_i` comes from the pair seed of custodians `i + 1` and `i + 2`, so custodian `p` knows every part except `Delta_p`.

| Step class | How it is covered |
|---|---|
| Linear maps: ternary projections, Hadamard rotations, conv1d, dense `a`/`b`, row sums, column scales, gathers, prefix sums, residual adds | Same map on value and MAC shares (local, 0 bytes); public constants through `Party::add_const` |
| Squares, Beaver products, row-broadcast products, Gram/`QK` matrix products, gated-delta-rule forward substitution | Dealer-MAC'd tuples, MAC-checked openings (`e`, `f`, `E`, `F`, `F_t`), every tuple sacrificed |
| Truncations and rescales (every one in the block, including the `SiLU(gate) * up` rescale) | `trunc_v` -> `trunc_x`: one run on a mask whose 61 bits are dealt authenticated and checked `b^2 = b`; range check of the output. `--trunc-dual`: the old two-dealer construction with a carry check |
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
- **Bit-dealt truncation** (`trunc_x`, default).
  - `d` samples `u` from `own(d)` and knows `u` and its 61 bits.
  - `a` gets its bit shares and MAC bases from `seed(d, a)`; `b` gets its value and MAC corrections from `d`. Nothing else is dealt: the mask and the floor are linear in the same bits.
  - `d` sends its share of `x` to both evaluators; `a` and `b` open `z = x + u`, which hides `x` because neither knows `u`. `d` does not see `z`.
- **Bit check** (`poly_check`, roots `{0, 1}`, no sacrifice). Custodian `d + 2` (one of the bit holders, not the bit dealer) deals the power tuple `(alpha, alpha^2)` and hands its bit shares to the other two (`d` and `d + 1`), who open `e = b - alpha`, hidden by `alpha`. The bits depend only on `d`'s randomness, never on `x`.
- **Old construction** (`--trunc-dual`). `trunc_lin` under `d` (who knows `u`, `F_lo`, `F_hi`) and again under `d + 1` (where `d` is an evaluator and sees `z' = x + u'`), then the carry check `delta^3 = delta` with a power tuple from `d + 2`.
- **Range check.** A bit-dealt truncation of `w + 1`, then a power tuple from the third custodian, sacrificed against a second tuple with a coin from its evaluator pair's seed.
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

The truncation's selective failure (the old first dealer biases its own `F_lo`, `F_hi`, and whether the carry check aborts then depends on the low bits of `x`) is closed by the bit-dealt truncation: the floor is no longer a separate dealt value, and no check compares two runs. The spline dual check keeps a selective failure of the same kind (section 5).

## 2. Verified nonlinear gates (`vgates.rs`)

**Bit-dealt truncation** (`trunc_x`, the default). For `|x| < 2^vb` (`vb <= 58`), `V = x + 2^vb < 2^59`. The dealer samples `u` uniform in `[0, p)` (`p = 2^61 - 2^54 + 1`) and deals its 61 bits `b_0..b_60` as authenticated values. The evaluators open `z = x + u` (MAC-checked) and set `z' = z + 2^vb`. With `w = b_60 [z' < 2^60]` and `Q = (p - 1)/2^s` (an integer for `s <= 54`, since `p = 1 mod 2^s`), the output is

`floor((z' + half) / 2^s) - 2^(vb - s) - (F_hi - Q w)`,  `F_hi = sum_(i >= s) 2^(i - s) b_i`,

a public constant minus an authenticated linear function of the bits. It equals `floor((x + half)/2^s) + e` with `e in {0, 1}`, or `e in {-1, 0}` when `2^s` divides `x + half` (the wrapped floor is one too high when the low part of `u` is 0).
- `bit_unwrap`: the wrap count is `w` for every 61-bit `u`, including the values `>= p` a corrupt dealer can deal, because `V < 2^59`.
- `bit_floor_error`: the error statement holds for every opening `z` and either branch, relative to the integer `z' - (u - p w)`, which is congruent to `V`; `bit_trunc_exact` is the in-domain case; `bit_floor_error_tight` is an instance of `e = -1`.
- The bits are checked `b^2 = b` with a power tuple from the third custodian, batched over the call. For any tuple `(alpha, alpha_2)` the residual is `(b^2 - b) + (alpha_2 - alpha^2)` (`bit_check_residual`): a bad tuple aborts whatever `b` is, and a non-bit from a corrupt dealer aborts whatever `x` is. An evaluator's deviation in an opening is caught by its MAC check whatever the values are.

No check of the construction involves `x` except through MAC-checked openings, so no abort depends on the data. A corrupt dealer's only freedom is the choice of a 61-bit mask, and every such mask is one the formula is exact for; it moves `e` within the range above (the same range honest masks produce), and there is no floor to bias apart from the mask. Tooth `selective_failure_tooth` (below).

**Old construction** (`--trunc-dual`). `trunc_lin` deals `F_lo = floor((u - p [u > H]) / 2^s)` and `F_hi = floor(u / 2^s)` (`H = (p - 1)/2`) separately from `u`, and the output `floor((z' + half)/2^s) - 2^(vb - s) - (z' < H ? F_lo : F_hi)` is `floor((x + half)/2^s) + c`, `c in {0, 1}` (`trunc_lin_exact`). Because the floors are separate dealt values, it runs under dealers `d` and `d + 1` and checks `delta^3 = delta` on the difference with a tuple from `d + 2`. A corrupt first dealer that adds 1 to both floors makes that check abort exactly when the carries are `(0, 1)`, which depends on the low bits of `x`.

**Tooth `selective_failure_tooth`** (`cargo test --bin bonsai27b_full_layer0_3proc selective_failure_tooth`, three custodians in threads over a temp-dir mesh, single-element truncations at `vb = 20`, `s = 8`, inputs with low part `L = 2^(s-1)` and `L = 0`):

| Construction, deviation | Abort rate, `L = 2^(s-1)` | Abort rate, `L = 0` |
|---|---:|---:|
| old, first dealer adds 1 to both floors (`floor_bias`) | `0.233` (1200 runs) | `0` (1200 runs) |
| new, honest (output range check on, six inputs incl. `+-(2^vb - 1)`, floor and rounding) | `0` | `0` |
| new, dealer deals the non-bit `b_0 + 2^(s+8)` (`bit_dealer`) | `1` | `1` |
| new, bit-check dealer deals `alpha^2 + delta` (`bit_tuple`) | `1` | `1` |
| new, dealer adds 1 to `b_s` (`bit_shift`, the old floor bias) | `0.463` | `0.493` |
| new, dealer flips `b_s` (`bit_flip`, another valid mask) | `0` | `0` |
| new, dealer deals `u = 2^61 - 2^s` (`bit_lowzero`) or `u = 2^61 - 1 >= p` (`bit_allones`) | `0` | `0` |

The `bit_shift` rate is the dealer's own bit `b_s` (the shift is a non-bit exactly when `b_s = 1`), the same for both inputs. Honest errors stay in the stated range, with `P[e = 1] = 0.527` at `L = 2^(s-1)` and `0` at `L = 0`; Both forced masks always wrap, so the error is a fixed function of `r = (x + half) mod 2^s`, asserted on every run in floor and rounding mode: `-[r = 0]` for `bit_lowzero` (the `e = -1` case, including the bottom of the domain with the range check on) and `[r >= 2]` for `bit_allones`. With the bit check off, `bit_dealer` moves every output by `2^8` and nothing aborts, and `bit_tuple` never aborts.

Splines also run under two dealers. Each run evaluates bucket `b` or `b + 1` of the input, depending on its own mask, so the outputs are checked to differ by at most the table's adjacent-bucket discrepancy `dmax`. `dmax` is computed from the coefficients by bounding the difference polynomial on the overlap. A corrupt dealer can move a spline output by at most the proven tolerance interval: with `k = ceil(log2(2 dmax + 1))`, `range_check(delta + dmax, k)` accepts only `delta in [-dmax - 2^(k-1) - 1, 2^(k+1) - dmax - 1)`, i.e. up to about `2 dmax` below and `7 dmax` above (values of `dmax` per table in section 5). A wrong payload, a blended or non-one-hot key, or a wrong `DPF` point is caught by this comparison whenever its effect on the output exceeds that tolerance; a point one bucket off is inside it by design. This binds point and payload to the mask up to that tolerance, which the one-hot check alone did not.

**Polynomial checks.** `prod_r (x - r) = 0` is checked with an authenticated power tuple `(alpha, ..., alpha^K)`. The pair opens `e = x - alpha` (MAC-checked), and the polynomial is a public linear combination of the tuple. "Must vanish" is a MAC-only zero test, with no value bytes. If a value can fail honestly (range checks), the tuple is sacrificed against a second tuple: `t^j alpha^j - (rho + alpha')^j = 0` with `rho = t alpha - alpha'`. Lean tooth `tooth_range_tuple_sacrifice`: a dealer's bad `alpha^3` makes the range polynomial vanish at the out-of-range value `7`, and the sacrifice relation rejects it.

**Range checks.** `range_check(w, k)` computes the bit-dealt `y = floor((w + 1) / 2^(k-j)) + e` (`j = 1`, or `2` at `k = 56` so that `s <= 54`) and checks `y in {0, ..., 2^j}` with a sacrificed tuple. Honest values in `[0, 2^k)` always pass, whatever the dealer's mask (`bit_range_complete`: `e = -1` needs `2^(k-j) | w + 1`, where the floor is at least 1). Accepting proves `w in [-2^(k-j) - 1, (2^j + 2) 2^(k-j) - 1)` for any field value `w` (`bit_range_sound`, with `bit_range_no_alias` for the field reduction of the output): the floor-error identity holds for the integer `z' - (u - p w)` congruent to `w + 1 + 2^58`, in or out of the truncation domain, so no separate out-of-domain lemma is needed. Its abort on an in-range value is therefore data-independent too. For a value in the slack zone (above the honest range, inside the proven interval) accepting already depends on the value, and a corrupt truncation dealer can move the threshold inside that zone through its mask (`range_check(w, 4)`: the mask `u = 7` accepts `w = 15` and rejects `w = 16`, `u = 0` accepts both). Only data that violates a calibrated precondition reaches the zone; values that satisfy the precondition never do (a truncation's honest output range is about half of its range check's). Under `--trunc-dual`: `floor(w / 2^(k-1))` by two dealers, proven interval `[-2^k, 2^(k+1))` (`range_check_sound`, `range_out_of_domain_hi`, `_lo`).
- Every verified truncation range-checks its output with `k = vb - s + 2` (honest outputs `round(x / 2^s) + e + 2^(vb - s)` lie in `[0, 2^(vb - s + 2))`, since `e = -1` needs `2^s | x + half`). That proves the input bound `|x| < 2^(vb + 3)`, i.e. the stated precondition up to 3 bits of slack, which keeps every truncation inside its exact domain.
- Mode B's carry recovery (`carry_classes_bits`): the first truncation's input is never a multiple of `Delta`, so its error is in `{0, 1}`; the second's `-1` lands on a multiple of `d`, where the classes `{1, 2, 3}` and `{-3, -2, -1}` still separate.
- For a message window `|m| <= W`, `range_check(m + W, k)` with `2^k > 2W` proves `m in [-W - 2^k, 2^(k+1) - W)`.

**Decay window.** The decay factors are `exp(dlt)` for sums `dlt` of up to `t - 1` negative gates, which nothing bounds. They are computed as `exp(dlt / 8)^8`: the `exp` table on `[-1023.5, 0.5)`, then three verified squarings. A range check on `dlt` accepts honest values in `(-4092, 4)` and proves `dlt > -8188` for anything it accepts, so an out-of-window sum aborts instead of wrapping. Each gate is above `-64` (its spline's output range), so the check accepts every honest run up to 64 tokens; longer prompts abort there. The upper side is not checked by this range check. It follows from the verified gate splines: each gate is within `7 dmax_g + 2^-19` of a table value `< 0` (the spline tolerance interval above), so `dlt < (t - 1)(7 dmax_g + 2^-19) < 4` for any `t` below about 3,500 (`dmax_g <= 1.6e-4`). The squarings use `vb = 56`, exact for every `dlt < 4`. Before 5c4217c and 7040500 such a sum wrapped silently to a wrong bucket on which both dealer runs agreed.

**Soundness errors** (corrupt custodian's value error `eps`, MAC error `eps'`):
- MAC stream check: at most one value of the missing key part accepts a stream with an entry `(eps, eps') != (0, 0)`. That is `<= 2^-61` per check (`mac_stream_forgery_fp61`), plus `2^-128` for a digest collision, and `< 2^-56` over the 17 stage checks.
- Sacrifice: `<= 2/p61` per tuple (`sacrifice_t_le_one`, `sacrifice_tau_le_one`, `power_sacrifice_eq`).
- Bit check and spline dual comparisons: no probability involved beyond the MAC errors. The bounded slack (a truncation error in `{-1, 0, 1}` chosen through the mask, per spline at most the proven tolerance interval: with `k = ceil(log2(2 dmax + 1))`, `range_check(delta + dmax, k)` accepts only `delta in [-dmax - 2^(k-1) - 1, 2^(k+1) - dmax - 1)`, i.e. up to about `2 dmax` below and `7 dmax` above) is deterministic.
- Honest abort: a spline opening `z` that lands below `2 bnd` (probability `2 bnd / p61` per gate, `bnd` the input bound) aborts.

## 3. Malicious-custodian suite (`--suite`, real processes)

Each class runs twice. The first run uses the real checks. The second disables the check that targets the class (`--weaken`, comma-separated: `mac`, `sacrifice`, `dual`, `bits`, `range`, `freivalds`, `digest`). `mac` switches off only the MAC check of openings; zero tests, polynomial checks and sacrifice relations have their own flags, and a weakened bit or carry check runs the same protocol and skips only its zero test, so a tuple dealer's deviation still fires. The weakened run confirms the deviation fired, and the truncation dealer deviations land in the run whose output is kept. The tooth is "real checker rejects, weakened checker accepts". The injected error is `2^8` in field units, small enough that an unrelated downstream range check does not reject the weakened run. Classes marked *dual* target the old truncation and run under `--trunc-dual`; every other class runs under the default bit-dealt truncation. Results below are at 2 tokens with default correlations (`bonsai27b_3proc_malicious_suite.json`, binary at 5bd73db, every class has its tooth).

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
| `bit_dealer` | truncation dealer deals the non-bit `b_0 + 2^(s+8)` (consistent MAC), which moves the output by `2^8` | `bits` | rejects | accepts |
| `bit_tuple` | bit-check tuple dealer deals `alpha^2 + delta` (consistent MAC) | `bits` | rejects | accepts |
| `trunc_dealer` (*dual*) | truncation dealer deals wrong floors with consistent MACs | `dual` | rejects | accepts |
| `bias_and_hide` (*dual*) | first truncation dealer adds 2 to its floors, then, as lead evaluator of the carry check, adds 2 to its share of `e` so the cube residual vanishes | `mac` | rejects | accepts |
| `cube_tuple` (*dual*) | carry-check tuple dealer deals `alpha^2 + delta` (consistent MAC) | `dual` | rejects | accepts |
| `spline_open` | wrong share of `z = t + u` in a spline | `mac` | rejects | accepts |
| `spline_dealer` | spline dealer adds `2^20` to the payload's constant term (consistent MAC half) | `dual` | rejects | accepts |
| `spline_eval` | error on own spline output share | `mac` | rejects | accepts |
| `output` | wrong output share to the client | `mac` | rejects (client) | accepts |
| `input_scale_16` | honest client input scaled by 16 (out of calibration) | `range,dual` | rejects | accepts (cos `0.01`) |
| `modeb_body` | Mode B: `+2^20` on one entry of an LWE body share | `fingerprint,freivalds,range` | rejects | accepts |
| `modeb_dec` | Mode B: `+16 Delta` on one entry of a decryption share | `fingerprint,freivalds` | rejects | accepts |
| `carry_tuple` | Mode B: carry-polynomial dealer deals `alpha^2 + delta` (consistent MAC) | `freivalds,range,dual` | rejects | accepts |

The out-of-calibration input is rejected by the truncation range checks alone and by the spline window checks alone, and accepted only with both off.

One more class is a deviation the construction is not meant to catch: `bit_flip` (the truncation dealer flips `b_s`, i.e. deals another valid mask). The real checker accepts it, the deviation fired, and `max |dy|` against an honest run is `1.35e-2`, below the honest run-to-run `2.73e-2` (row `harmless`).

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

**Bit-dealt truncation** (5bd73db, same binary for both columns, runs interleaved, release with `-C target-cpu=native`; the box was loaded by other jobs when the first run started, load average 32-42, so the wall ratio is indicative and the bytes and rounds are exact). Source: `validation/results/bonsai27b_3proc_bit_truncation_overhead.json`.

| 48 tokens, Mode A | Two-dealer (`--trunc-dual`) | Bit-dealt (default) | Ratio |
|---|---:|---:|---:|
| Wall-clock (runs) | `54.9 s`, `45.5 s` | `549.9 s`, `504.6 s` | `10.5` |
| Peer bytes | `9.98 GB` (online `3.22`, offline `6.76`) | `97.64 GB` (online `47.58`, offline `50.06`) | `9.8` |
| Online rounds (max custodian) | `1,689` | `1,351` | `0.80` |
| `cos(y, ref)` | `0.999999` | `0.999999` | |

Honest Mode B at 8 tokens (eccc275, one run each): the Freivalds test and the client's MAC check accept under the bit-dealt truncation (`cos 0.999977`); `19.37 GB` and `97.1 s` against `1.91 GB` and `12.7 s`.

The two-dealer column is below the `10.87 GB` above because a polynomial check without a sacrifice no longer deals or opens the unused second tuple. Per element (`trunc_cost_per_element`, a 1000-element call): a bit-dealt `trunc_v` with its range check moves `9,976` bytes against `649`, a range check alone `5,056` against `392`. The cost is the 61 dealt bits per element: their value and MAC corrections, the square tuple and its MAC corrections, the check dealer handing its bit shares over, and the opening of `e = b - alpha`, about eight field elements per bit. The rounds go down because one run and one bit check replace two runs and a carry check. The bit check does not depend on the input and could move to preprocessing, which would leave the online bytes per truncation at the opening of `z`. Ways to cut the bytes, none implemented: a holder of the bits could hand over only a masked MAC term instead of its shares (about a fifth less), and a distributed zero-knowledge proof over the shared bits would make the check sublinear in their number.

## 5. Not covered (open)

- **Mode B** is now checked end to end, not step by step. The conversion to `Z_Q5`, the body shares and the decryption shares run on values. The exact authenticated decryption (carry recovered through the `{1, 2, 3}` / `{-3, -2, -1}` separation, `carry_classes`; `carry_classes_bits` with the bit-dealt truncation's error) feeds a Freivalds zero test `Y r_j = X (W_int r_j)` per row for two independent probes. The `r_j` come from a commit-then-reveal coin toss and `W_int` is public to the custodians, so any deviation passes with probability `<= 1/p61^2` per row (suite rows `modeb_body`, `modeb_dec`, `carry_tuple`). What it does not give is *privacy* against a deviating custodian beyond security with abort: whether the run aborts can depend on the data in the unauthenticated conversion steps, so a selective abort may leak about one bit per run. With the bit-dealt truncation a corrupt truncation dealer adds one more such point: at a noise value outside the plan's bound (residue `0` modulo `Delta`, which the `2^-64` failure budget excludes), a mask chosen for `e = -1` makes the carry recovery read a class outside its nodes, and Freivalds aborts. Inside the bound the classes hold (`carry_classes_bits`) and the wrap decode reads `w` (`wrap_decode_window_bits`).
- **Selective failure in the verified truncation: closed for truncations and range checks, open for splines.**
  - *Closed (63796b2).* The old two-dealer truncation had it: a corrupt first dealer adds 1 to both dealt floors with consistent MACs, and the carry check `delta^3 = delta` then aborts exactly when the carries are `(0, 1)`, which depends on the discarded low bits of the secret (tooth `selective_failure_tooth`: abort rate `0.233` at low part `2^(s-1)`, `0` at low part `0`). The bit-dealt truncation has no such check. Its aborts come from MAC checks and from the bit check, whose residual does not involve the data, and a corrupt dealer's only freedom is a valid mask (section 2). The range checks are built on it, so their aborts on in-range values are data-independent too; on values that violate a calibrated precondition and land in a range check's slack zone, a corrupt dealer can still choose the threshold within the slack (section 2), as the two-dealer construction allowed as well. Every truncation and range check in the block, in Mode B and in the spline inputs uses it by default; `--trunc-dual` restores the old construction for comparison only.
  - *Cost.* About `9.8x` the peer bytes and `10.5x` the wall-clock of the two-dealer construction at 48 tokens (`97.6 GB` against `10.0 GB`, `527 s` against `50 s`, section 4), with fewer rounds.
  - *Open: the spline dual check.* `spline_v` still runs every spline under two dealers and range-checks `y_1 - y_2` against `dmax`. Whether the two runs evaluate the same bucket or adjacent ones depends on the input against each dealer's mask, so a corrupt dealer that shifts its run's output by close to the tolerance makes the check's abort depend on the data, the same kind of leak. A run leaks at most whether it aborted and at which of the 17 stage checks (about 5.2 bits). Not closed by this change.
- **Bounded adversarial slack.** A corrupt truncation dealer picks the error `e in {-1, 0, 1}` of each truncated value through its mask (the range honest masks produce; under `--trunc-dual`, one unit beyond the honest carry). The choice can be systematic: the mask `u = 2^s - 1` gives `e = 1`, a `+1` bias, whenever `x + half` is not a multiple of `2^s`, i.e. on almost every value that dealer truncates; and a corrupt custodian moves each spline output by at most the proven tolerance interval: with `k = ceil(log2(2 dmax + 1))`, `range_check(delta + dmax, k)` accepts only `delta in [-dmax - 2^(k-1) - 1, 2^(k+1) - dmax - 1)`, i.e. up to about `2 dmax` below and `7 dmax` above. `dmax` per table (output units): `exp` `1.5e-3` (smooth `exp(x)` on `[-1023.5, 0.5)` since 0a044d0; the earlier `exp(min(x, 0.5))` had `4.8e-2` from its kink), `rsqrt` seeds `5.8e-2` / `1.0e-2` / `2.6e-3` / `1.8e-3`, `silu64` `3.0e-3`, sigmoid and decay gates `<= 1.6e-4`, `silu16` `5.1e-5`. The large `rsqrt` values come from the kink bucket of `rsqrt(max(w, W/64))`; that slack is absorbed by the Newton steps that follow each seed. The range proofs carry the slack stated in section 2.
- **Trace openings** to the client (`--trace`) are unauthenticated debug output.
