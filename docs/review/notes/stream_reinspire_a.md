# stream_reinspire.rs lines 1-4400 (original numbering; file gained +21 lines at ~810 mid-review, line numbers below are CURRENT)

Read every line 1..~4416 plus ntt_q_simd.rs scalar kernels (Shoup lazy, fold64, accumulate, decrypt_round_shift, encrypt_slot_center).

## Findings (ranked)
1. [low-med, CONFIRMED] Noise-free s*a / phase buffers not zeroized: encrypt `mask` (2907) = s*a_b exact; decrypt_verified `phase` (3048) = s*A1 + tau_-1(s)*A2 exact. Both linear-solvable for s. Only s_hat/s_rev zeroized. Also noise_seed copies, FieldStream states, noise_buf.
2. [low-med, CONFIRMED] lp.max_rows never enforced (encrypt 2879, verify_and_decrypt 2943): rows can exceed the budget window() unions over.
3. [low-med, CONFIRMED] check_ranges (1040) does not tie msg_abs_max*Delta + noise_bound < q/2, nor col_l1/l2 stats; delta_bits 29..=54 accepted but encrypt kernels assert <=28 (ntt_q_simd.rs:625,642) and u in [0,4q) breaks when |x|*2^d >= ~q (d>=51).
4. [low, CONFIRMED] measured_noise_max (2975) pub decrypt of unverified response.
5. [low, CONFIRMED] module doc 44-47 stale: aux field is #[cfg(test)]; exact_bound_ok only gates derive/validate.
6. [low, SUSPECTED] noise model treats digests D as independent of server-chosen W/seed.
7. [low] verify_row binds layer/params/k/n_cols only, not lp.digest/seed/w_digest.
8. [low] validate() omits n power-of-two/range; from_bytes(n=0) panics at chunks_exact(0).
9. [low] check_window(&[i8]) ignores trailing partial row (no len%k check unlike i16 twin); x_abs_max casts col_l1_max u64->i64.

## Sound
reduce_u128_q, mulq, red_q, subq, negq, center_q bounds checked numerically; pack_bits/unpack_bits canonical; Merkle/receipt framing; digit cut; u128/limb29 accumulators (<=2^128 / 64*(2^29-1)^2<2^64); pack_row_group run sizing; probes secret/uniform/independent; verify_and_decrypt ordering; window() numbers (n=2048:Delta=2^28 total 8.4e7<1.34e8; n=4096: total 1.14e8<1.34e8).
