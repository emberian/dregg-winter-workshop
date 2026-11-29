# Active security for the threshold Matrix-LWE side of the 3-custodian mesh

Code:
- `crates/dark-pouw/src/coheld5/`: pair-derived keys, co-held components, fingerprint checks, `Checked<T>`.
- `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/coheld5.rs`: the Mode B wiring in the 3-process Bonsai layer.
- `crates/dark-fhe-active/`: a standalone harness with client and miner (`fhe_active_3proc`), and the bench. It also holds the keygen proof (`wf.rs`), which the protocol no longer uses.

Lean: `lean/Hfhss/ActiveFhe.lean`.

Results:
- `validation/results/bonsai27b_3proc_modeb_active_suite.json` (Mode B)
- `validation/results/fhe_active_malicious_suite.json` (standalone)
- `validation/results/fhe_active_bench.json` and `fhe_active_bench_bb2.json`

Scheme: `Q5 = 251 * 241 * 239 * 233 * 229`, `d_LWE = 2048`, as in `dark_pouw::bonsai_ternary_pouw`. Threat model: three custodians, at most one malicious, security with abort. The miner is untrusted too.

## 1. What the semi-honest path allowed

A custodian could use any key share, publish any body share `B_p = A S_p + Delta x_p + e_p` and feed any decryption share into the joint rounding. Checking the decrypted value does not repair this. A shift below `Delta / 2` is accepted or rejected depending on where the phase lands, i.e. on the secret noise. So the verifier's decision leaks it: the selective-failure pattern of ePrint 2026/3039 (`postcheck_depends_on_noise`, measured in section 4).

## 2. Trust model

Key secrecy is now **honest-majority**. In the semi-honest key generation each custodian drew its share from its own seed, so recovering the key took all three. Now any **two colluding custodians together know every key component, and hence the whole key `S`**: they can decrypt every ciphertext under it. Against one corrupt custodian nothing is lost. Its unknown part of the key has the same distribution as in the semi-honest scheme, and so does its unknown part of the noise (below). The Core-SVP estimate in `bonsai_ternary_pouw` therefore still applies. Pair seeds come from the pair's channel: the lower id samples and sends, a key exchange in a deployment. Co-holding is what lets the checks run with no proof and no extra round. A deployment that needs key secrecy against two colluding custodians needs the independent-key design with a well-formedness proof (section 6).

## 3. Protocol (Mode B)

**Keys by construction.** `S_p = T_{p,next} + T_{p,prev}`, where `T_{p,c}` is ternary (`+-1` w.p. `1/6` each) and expanded by `p` and `c` from their pair seed. The share is short whatever `p` does, because each co-holder computes its own component. No key-generation round or proof is needed. A corrupt custodian's unknown part of `S` is `T_{i,j} + T_{j,i}`, the same distribution as `S_i + S_j` before.

**Per-batch components.** These come from pair seeds and are bound to the batch, which a counter makes unique per key.
- Noise: `e_p = e_{p,next} + e_{p,prev}`, each component `+-1` w.p. `1/8` (variance `1/4`). The ciphertext noise therefore has variance `3/2` and `|e| <= 6`. A corrupt custodian's unknown part has variance `1/2`, as before.
- The uniform decryption mask `rho_p`.
- The pads that re-randomise message shares.

Every value the `Q5` side feeds into decryption is fixed by public data or by data two custodians know. Each is checked before anything noise-bearing is computed:

1. **Message components.** The `trunc_mod` shares of the activation limbs are re-randomised with pair pads, and `p` sends its share to `next(p)`. So `X = X_01 + X_12 + X_20 mod Q5`, each `X_{p,next}` known to two custodians and range-checked by the receiver. The three are authenticated with no communication: `i` holds `v` with MAC `(D_j + D_k) v`, and `j` holds MAC `D_i v`. A lying holder leaves a MAC error in the key part it does not know (`known_auth_forgery_le_one`, `known_auth_mac_only_rejected`). Then `sum X_ij - X` must lie in `{0, Q5, 2 Q5, 3 Q5}` (sacrificed degree-4 tuple) against the authenticated `X` (`msg_component_check`, `msg_components_sum`). This happens before any body share exists.
2. **Body shares** go to both peers as well as to the miner. Each co-holder forms its half of the tag `B_p eta` from its fingerprint `T eta` and its components. They exchange halves and accept iff the tag matches. Only checked shares (`Checked<BodyShare>`) form the ciphertext.
3. **Miner.** It returns `Y5` together with the lift `Z`, and every custodian runs the public settlement `settle_q5_lift` on the ciphertext it assembled itself. Only a `Settled` product is decrypted.
4. **Partial decryptions** `d_p = -A U_p + rho_p` are published and checked the same way against `T W xi`: the direct linear check of 2026/3039, with the hint `S_p W` in the role of the database.
5. **Phase.** `V = Y5 + offset + d_0 + d_1 + d_2` is public. The pair masks `M_ij = rho_i^(j) + rho_j^(i)` are pair-known, and `z = (V - M_01 mod Q5) - M_12 - M_20 + 2 Q5 = P + w Q5` with `w in {0, 1, 2}` (`phase_wrap`). The message window leaves a gap above the phase (`P < Q5/2 + 2 Delta`). So `w = y / 3` for `y` = one verified truncation of `z + 107374182400` by `2^38`, whatever its carry (`wrap_decode_window`), read off by a sacrificed degree-8 polynomial. The MAC streams are compared right after this step. The exact decryption of `modeb.rs` (verified floor, carry, Freivalds against the authenticated `X`, message-window range check) then runs on the authenticated `P`.

Nothing in steps 1 to 5 is a value a single custodian alone knows. Each check's outcome is a function of the deviation only: the fingerprint residual is `e key` (`fingerprint_residual_indep`), a nonzero `e` passes with probability at most `229^-8 < 2^-62` (`fingerprint_tau8_forgery_f229`, `crt5_nonzero`), and the MAC and root checks are algebraic in the error. Freivalds after decryption stays as defence in depth.

**Body masks.** Owner `p` publishes `B_p + pi_p - pi_{next(p)}`, with `pi_p` uniform from the pair `{p, prev(p)}`. The masks cancel in the ciphertext. Without them, `next(p)` knows the message component of `B_p` and could strip `B_p` to `A T_{p,prev} + e_{p,prev}`: a Matrix-LWE sample of a key component it does not hold, with one noise component, weaker than the ciphertext itself. (This was found in review.) With them, every published body share carries a uniform mask from a pair the viewer is not in.

**What each custodian sees.**
- One re-randomised message component of `prev`, which is uniform to it.
- Every body share and every partial decryption. Each is masked by a component it does not hold (`pi` for bodies, `rho` for partial decryptions).
- The other co-holder's fingerprint halves. These equal the published tag minus its own half, so they add nothing.
- `V`, which is uniform to it, because it lacks the mask of the pair it is not in.
- Masked openings inside the verified gates.

The phase is never opened, so the decryption noise `E W` stays hidden and Mode B needs no flooding.

## 4. Results

### Mode B suite (`bonsai27b_full_layer0_3proc --suite-modeb`, real processes, 2 tokens, real layer-0 weights)

Honest: `cos(y, f64) = 0.99998`, about `11.5 s` per run on 2 threads per process. That is in line with the unchecked Mode B run on the same laptop (`29.5 s` under heavier load), but the two are not back-to-back measurements.

| Deviation (party) | Real checker | Disabled in weakened run | Weakened |
|---|---|---|---|
| key share off by one coordinate, used in body and hint (custodian 1) | rejects (body fingerprint) | fingerprint | accepts |
| message component off by one, sent and encrypted (1) | rejects (message check) | msg, freivalds, range | accepts, wrong output |
| `+2^20` on one body-share entry (1) | rejects (body fingerprint) | fingerprint, freivalds, range | accepts |
| product off by one in one entry, honest lift (miner) | rejects (settlement) | settle | accepts |
| `+16 Delta` on one partial-decryption entry (1) | rejects (partial fingerprint) | fingerprint, freivalds | accepts, wrong output |

**Selective-failure probe.** The probe shifts one partial-decryption entry by `k Delta / 8`. The real checker rejects every shift before decryption. With the fingerprint check off, the checks after decryption (Freivalds and the message window, both on) accept:

| `k` | accepted |
|---|---:|
| 2 | 8/8 |
| 3 | 3/8 |
| 4 | 0/8 |

The decoder sees only noise plus shift, so this ramp is its acceptance as a function of the noise of that entry. The MPC truncations' probabilistic carries spread the boundary over about `Delta / 4`. The acceptance probability falls by about `4 / Delta` per unit of phase, so a deviation placed mid-ramp leaks a soft bias of order `8 sigma / Delta` between noise values `sigma` apart. That is small, but not zero. The fingerprint check removes it.

### Standalone suite (`fhe_active_3proc --suite`, `K = N = 256`, `T = 2`)

Custodian 1 (or the miner) deviates.

| Deviation | Rejected by | Disabled check | Weakened |
|---|---|---|---|
| wrong key share | 0, 2 (body fingerprint) | fingerprint | accepts, exact product |
| wrong body share | 0, 2 (body fingerprint) | fingerprint | accepts, off by up to 6 |
| wrong miner product (`+3 Delta`) | 0, 1, 2 (settlement) | settle | accepts, off by 3 |
| wrong partial decryption (`+3 Delta`) | 0, 2 (partial fingerprint) | fingerprint | accepts, off by 3 |
| replayed partial decryption | 0, 2 (stale) | freshness | accepts, off by up to `1.8e7` |

This harness releases the phase to the client and is not a private decryption. See section 5.

### Costs (`K = 6144`, `N = 5120`, `T = 96`)

| | laptop, 2 threads | bb2, 32 threads |
|---|---:|---:|
| fingerprints per co-held component | `164 KB` | |
| co-holder: body-share check | `15.7 ms` | `3.5 ms` |
| co-holder: partial-decryption check | `3.4 ms` | `1.6 ms` |
| bytes per half | `3,840 B` | |

The bb2 figures were taken under a load average of about 18 from other jobs.

## 5. Flooding and what the client learns

Statistical smudging is impossible inside `Q5`. Hiding a noise bound `tau` to `2^-40` needs flood terms `B >= 2^40 tau`. Exact rounding with six of them needs `4 (6 B + tau) < Delta <= Q5`. Together these force `tau = 0` (`smudging_infeasible`). A single uniform flood term shifted by `t` moves exactly `t` of its `2B + 1` points (`uniform_shift_count`), so its statistical distance is `t / (2B + 1)`.

- **Mode B** opens nothing noise-bearing and uses no flooding (section 3).
- **The standalone harness** opens the phase `Delta X W + E W + sum phi` to the client, with six flood terms uniform in `[-2^10, 2^10]`. The client therefore learns `E W` blurred by noise of standard deviation about `2^10.5`. With its own `X` it gets noisy linear equations in `A S W`. That is not hidden. The harness exists to test the checks, and decryption to a client should go through the MPC rounding and output MACs, as the Bonsai pipeline does.

## 6. The keygen well-formedness proof (`dark-fhe-active/src/wf.rs`)

The 3-custodian protocol no longer needs it (section 3). It remains the right tool for a custodian whose key share nobody else co-holds, i.e. key secrecy against two colluding custodians. Its status:

- **Size.** `518,700 B` at `K = 6144`, against a `64 KiB` target and about `10 MiB` in ePrint 2026/3042. It is proved in `19.2 s` (2 laptop threads) or `7.3 s` (32 threads, bb2) and verified in `0.29` to `0.38 s`. 58% of the bytes are the PCS's rank-12 commitments (26 per opening, `5,856 B` each). Those figures went to the `dsig-compress` lane, which is reworking commitment size in `dsig-lattice-pcs`; this proof will be rebuilt on its result rather than duplicated here. Not done.
- **Zero-knowledge: not done.** The PCS is binding only. The proof exposes 99 witness-dependent extension-field elements, and the PCS openings expose folded combinations of the committed key (the LaBRADOR final witness). Masking those needs a hiding commitment and a masked final opening (rejection sampling) inside the PCS. It is not implemented, and the proof is not zero-knowledge.
- **Soundness of the sumchecks and the PCS opening** is not formalised. `wf_extract_nowrap` states what an accepted opening implies.

## 7. Open

- **Mode B wiring is not committed yet.** It touches `modeb.rs`, `mpc.rs` and the main `.rs`, which carry the malicious-security lane's uncommitted Freivalds hunks. It waits for that lane.
- **Selective failure inside the verified gates (MPC side, reported to that lane).** This affects the wrap decode of step 5 too. `trunc_v` returns the first dealer's run and only checks `delta^3 = delta` against the second. A first dealer that adds 1 to both floor parts (MACs consistent) makes the residual `c1 - c2 - 1`, which aborts exactly when `c1 = 0, c2 = 1`. Both carries depend on the input's low bits, so the abort probability depends on the phase. The fix belongs in `trunc_v` (an exact check of both runs).
  - A truncation dealer that tampers only `F_lo` (not `F_hi`) changes the output iff the opened `z' < H`. Knowing its mask `u`, it thereby chooses a threshold on the secret `x`, so the dual check's abort leaks one comparison bit.
  - The `trunc_mod` unwrap dealer has the same shape. It feeds the message components, so a data-dependent error there makes the message check abort data-dependently.
  - `poly_eval` without sacrifice (the decryption carry in `modeb.rs`) lets a tuple dealer make the error vanish on chosen inputs.
  - The wrap decode here uses a sacrificed tuple.
- **Fingerprint keys** are per key and weight, not per batch. Each decryption is an independent `229^-8` forgery attempt against the same key. A deployment that retries after an abort should re-derive them.
- **Message shares** come from `trunc_mod`, which is not authenticated internally. The message check pins its output to the authenticated limbs, but see the selective-failure item above.
