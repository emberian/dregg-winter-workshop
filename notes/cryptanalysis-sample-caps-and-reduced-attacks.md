# Attacks run on the shipped samplers, and the per-key sample caps they forced

Two attacks were run at reduced dimension on the secret and error distributions the shipped samplers
draw: Arora-Ge linearisation (`validation/attacks/arora_ge_reduced.py`) and primal uSVP by progressive BKZ
(`validation/attacks/primal_usvp_reduced.py`, summarised by `analyse_primal.py`). The distributions are the
ones each view leaves the attacker: TM-HSS (uniform ternary `s`, bit-minus-bit `e`), one or two Tier-1
shares (`P(+-1) = 1/9`, the L1 filter mapped to the same standard-score window), one or two compact-MLWE
shares (`P(+-1) = 1/6`), per-party noise `P(+-1) = 1/8`.

## Arora-Ge: the threat-model rows were below 128 because no key counted its samples

With known plaintext, every ciphertext entry is an LWE sample, and an error with support `{-k..k}` gives a
degree `D = 2k + 1` equation. Linearisation recovers `s` from `C(n + D, D)` samples. The reduced runs
(`validation/results/attacks/arora_ge_reduced.jsonl`, 72 runs, `q = 1021`) recover `s` in 34 of 36 runs
at the monomial count plus 8 samples (two compact-MLWE `n = 8` runs reached rank 160 and 163 of 164) and in
none of 36 at 90 % of it, for `D = 3` and `D = 5`. The estimator's sample count is the threshold.

Known plaintext is available to a custodian: weights are public, so the activations (and the TM-HSS `k`,
`q`) of a public prompt prefix are computable. Before this work:

| row | best attack | samples needed | cap per key |
|---|---|---|---|
| TM-HSS `n = 4608` (deployed) | Arora-Ge `2^80.4` | `2^33.9` | none |
| Tier-1 pt6, one corrupt | Arora-Ge `2^116.0` | `2^49.0` | none |
| Tier-1 pt6, single key | not modelled (`D = 3`: `2^73.3`) | `2^30.9` | none |
| compact-MLWE / Bonsai-5, one corrupt | Arora-Ge `2^114`-`2^118` (as reported) | `2^48`-`2^50` | `2^16` (ignored by the estimator) |

Construction changes:

- `validation/src/custody.rs`: `sample_subring_secret` returns a `TmClientSecret`; the uncapped connector
  is private; every call is charged `d` rows against `TM_SECRET_ROW_CAP = 2^24` and the crossing call is
  refused before sampling.
- `crates/dark-pouw/src/subring_ct_pt.rs`: `PT6_SINGLE_KEY_ROW_CAP = 2^24` on `SeededPt6ActCt::encrypt`
  (charged on the key passed in, a custodian share included) and `PT6_JOINT_KEY_ROW_CAP = 2^40` on the
  3-custodian encryption; key fields are private, so a counter cannot be reset or a key copied into a
  fresh, uncounted one.
- `validation/concrete_lattice_estimator.py`: below a set's cap, Arora-Ge is charged as XL, the smallest
  degree `D` at which `cap * C(n + D - deg, D - deg)` products reach the `C(n + D, D)` monomials
  (independence assumed, which favours the attacker).

After:

| row | XL degree at the cap | XL `omega = 2.37` | best attack now |
|---|---|---|---|
| TM-HSS `n = 4608`, cap `2^24` | 20 | `2^432` | ordered dual hybrid `2^146.6` |
| Tier-1 one corrupt, cap `2^40` | 12 | `2^249` | ordered dual hybrid `2^128.1` |
| Tier-1 single key, cap `2^24` | 11 | `2^231` | ordered dual hybrid `2^130.0` |
| compact-MLWE `n = 2560` one corrupt, cap `2^16` | 315 | `2^3385` | ordered dual hybrid `2^149.9` |

Controls: `connector_refuses_the_call_that_crosses_the_row_cap`,
`row_cap_is_below_the_arora_ge_and_xl_thresholds` (custody.rs), `pt6_encryptions_stop_at_the_key_row_cap`
(single key, joint key, share used as a single key), `pt6_caps_are_below_the_arora_ge_and_xl_thresholds`.

## Primal uSVP at reduced dimension

`q = 1021`, `n` from 100 to 130, the `m` minimising the estimator's GSA criterion, scaled Kannan embedding,
progressive BKZ 2.0 from block size 3 with 1 or 4 tours per block size, 5 trials per point
(`validation/results/attacks/primal_usvp_reduced_tours{1,4}.jsonl`, summary `primal_usvp_reduced_summary.json`).
180 of the 200 runs had finished when this was written; the rest are 4-tour runs at `n = 130`. Points with a
predicted block size of at least 25 (below that, LLL and luck dominate):

| view | n | predicted β | median β, 1 tour | median β, 4 tours (trials) |
|---|---|---|---|---|
| cmlwe_1c | 110 | 35 | 43 | 26 (5) |
| cmlwe_1c | 120 | 46 | 52 | 48 (5) |
| cmlwe_1c | 130 | 57 | 55.5 | running |
| cmlwe_2c | 120 | 31 | 39 | 29 (5) |
| cmlwe_2c | 130 | 42 | 51 | running |
| tier1_1c | 110 | 29 | 44 | 33 (5) |
| tier1_1c | 120 | 41 | 47 | 44 (5) |
| tier1_1c | 130 | 53 | 54 | 47.5 (2) |
| tier1_2c | 120 | 25 | 33 | 24 (5) |
| tier1_2c | 130 | 41 | 47 | 41 (5) |
| tmhss | 110 | 35 | 46 | 28 (5) |
| tmhss | 120 | 46 | 51 | 47 (5) |
| tmhss | 130 | 57 | 56.5 | 53.5 (2) |

Least-squares fit of the gap (median minus prediction) against the prediction, over those points: with 4
tours `+0.05 -0.042 beta_pred` (11 points), with 1 tour
`+22.08 -0.383 beta_pred` (13 points). With 4 tours the median
success point is between 9 block sizes before and 3 after the estimator's prediction (the earliest:
`cmlwe_1c` and `tmhss` at `n = 110`, predicted 35, measured 26 and 28); at the largest predictions (53-57)
it is 3.5-5.5 block sizes early (2 finished trials each). The
sparse Tier-1 share with its L1 filter, the share sums and the compact-MLWE shares behave like the plain
ternary TM-HSS secret: nothing in these distributions makes the primal attack cheaper than the model
says. Read at face value at shipped sizes, a 5-block-size gap is `0.292 * 5 = 1.5` bits off the primal
numbers (a 9-block-size gap, 2.6 bits); no row's best attack is primal, and the Tier-1 one-corrupt primal estimate (`2^131.7`) would stay
above 128. A fit over block sizes 25-57 does not license extrapolating its slope to block sizes near 450.
The prediction on the exact integer-weighted basis the harness reduced (`beta_pred_lattice`) differs from
the model's by at most one block size.

## Open

- Tier-1 pt6 against two colluding custodians: one honest share, `D = 3`, linearisation at `2^30.9`
  entries, `2^73.3`. Any cap that keeps it above 128 (`<= 2^26`) is below one maximum-size batch's worth of
  headroom for the joint key. Outside the one-corrupt threat model, not closed.
- `benches/src/lib.rs` `TmSubringCt::encrypt` (used by `benches/src/qwen35_bridge.rs` under a long-lived
  client key) is a second TM-HSS encryptor: it is not charged against the row cap, and it draws its
  randomness from `SplitMix64`, not a cryptographic generator. It needs the same treatment as the
  validation connector.
- The pt6 row counters are per secret within a process (`row_ledger`); a key re-derived from its seed in a
  new process starts from zero. The count has to be stored with the seed for the caps to hold across
  restarts.
- The ordered dual hybrid, the best attack on every capped row, was not run; only primal uSVP and
  Arora-Ge were. Tier-1 one corrupt keeps a 0.1-bit margin over 128 on that estimate.
- The XL count assumes independent products. Gröbner-basis algorithms with a better constant would lower
  the XL figures; at the caps above they have hundreds of bits of margin.
