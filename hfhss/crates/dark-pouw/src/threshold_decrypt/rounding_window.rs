//! The rounding window of `mpc_round_authenticated_phase`, on its edges: for which noise `e` a phase `Delta m + e`
//! comes out as `m`.
//!
//! The documentation promises `|e| <= Delta / 4`. Take a phase with its offset in `[0, H]`, as the wrap stage requires,
//! and `d = Delta / 8`. The truncation gives `t = 8 (m + m_bias + 1) + c`, `c = floor((e + A) / d)`, where `A` comes from
//! the pair masks and ranges over `[-d, 2 d - 3]`. So the window that holds for every mask is
//! `-3 Delta / 8 <= e <= Delta / 4 + 2` (symmetric only at `Delta = 16`), and the result is wrong for every mask from
//! `5 Delta / 8` up (one too high at that point) and from `-3 Delta / 4 + 2` down (one too low at that point). In between it
//! depends on the masks.
//!
//! The first test runs the real round, three custodians over in-process sockets ([`networked_round_phase_shares_3pc`]),
//! with the full offset (`quarter_offset == false`, `+ 4`) that hint decryption uses.
//! `subring_ct_pt::worstcase_noise_tests` runs it with the quarter offset, just below `Delta / 4`. The masks are drawn fresh
//! in every run, so each edge is repeated. The second test is a cleartext model with chosen extreme masks, for the one step
//! past each end that a run with random masks cannot pin.

use super::*;
use dark_nonlin::rns_trunc::{pair_mask, trunc_reference};

fn splitmix(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Each edge runs this many times, so that an error which needs particular masks has more chances to show.
const REPEATS: usize = 16;

/// `(m, e, expected)` for one parameter set: the documented noise at both ends of the message window, the exact window's
/// ends at `m = 0`, and the nearest noise that is wrong for every mask.
fn edge_cases(msg_min: i64, msg_max: i64, delta: i128) -> Vec<(i64, i128, i64)> {
    let quarter = delta / 4;
    let mut cases = Vec::new();
    for m in [msg_min, msg_max] {
        cases.extend([(m, -quarter, m), (m, quarter, m)]);
    }
    cases.extend([
        (0, -quarter, 0),
        (0, quarter, 0),
        (0, -3 * delta / 8, 0),
        (0, quarter + 2, 0),
        (0, 5 * delta / 8, 1),
        (0, -3 * delta / 4 + 2, -1),
    ]);
    cases.into_iter().flat_map(|c| std::iter::repeat_n(c, REPEATS)).collect()
}

/// Run the real three-custodian round on the phases `Delta m + e + params.offset()` and return the opened messages.
fn round_real(params: &ThresholdDecryptParams, cases: &[(i64, i128, i64)]) -> Vec<i64> {
    let q = params.q as i128;
    let mut seed = 0x51d3_7a1e;
    let mut shares = [Vec::new(), Vec::new(), Vec::new()];
    for &(m, e, _) in cases {
        let x = params.delta() as i128 * m as i128 + e + params.offset() as i128;
        assert!(0 <= x && x <= params.h as i128, "case m {m} e {e}: x {x} outside [0, H]");
        let (s1, s2) = ((splitmix(&mut seed) % params.q) as i128, (splitmix(&mut seed) % params.q) as i128);
        for (share, s) in shares.iter_mut().zip([(x - s1 - s2).rem_euclid(q), s1, s2]) {
            share.push(s as u64);
        }
    }
    let out = networked_round_phase_shares_3pc(params, [&shares[0], &shares[1], &shares[2]], false, &[0x3c; 32])
        .expect("honest round completes");
    out.iter()
        .map(|s| {
            let v = fp61_add(fp61_add(s[0], s[1]), s[2]);
            if v > P61 / 2 { -((P61 - v) as i64) } else { v as i64 }
        })
        .collect()
}

#[test]
fn real_round_full_offset_on_the_window_edges() {
    for params in [
        ThresholdDecryptParams::pt6(),
        ThresholdDecryptParams::q5(18, 500_000).unwrap(),
        ThresholdDecryptParams::new(Q_PT6, 40, 10).unwrap(),
    ] {
        let cases = edge_cases(params.msg_min(), params.msg_max(), params.delta() as i128);
        let got = round_real(&params, &cases);
        assert_eq!(got.len(), cases.len(), "one output per phase");
        for (&(m, e, want), got) in cases.iter().zip(got) {
            assert_eq!(got, want, "delta_bits {} m {m} e {e}", params.delta_bits);
        }
    }
}

/// Cleartext model, not the custodians' code: the same truncation and `+ 4` with chosen mask words. With the all-zero
/// and all-one words the window ends are exact under every combination, and one step past each end is wrong, which
/// random masks show only now and then.
#[test]
fn model_window_ends_are_exact_with_extreme_masks() {
    for params in [ThresholdDecryptParams::new(1001, 4, 3).unwrap(), ThresholdDecryptParams::pt6()] {
        let tp = RnsTruncParams::deployed(params.value_bits, params.delta_bits - 3);
        let delta = params.delta() as i128;
        let round = |e: i128, words: [u128; 3]| {
            let x = params.offset() as i128 + e;
            let t = trunc_reference(x, &words.map(|w| pair_mask(w, &tp)), &tp);
            (t + 4).div_euclid(8) - (params.m_bias as i128 + 1)
        };
        let (lo, hi) = (-3 * delta / 8, delta / 4 + 2);
        for k in 0..8u32 {
            let words = [0, 1, 2].map(|i| if k >> i & 1 == 1 { u128::MAX } else { 0 });
            assert_eq!((round(lo, words), round(hi, words)), (0, 0), "words {words:?}");
        }
        assert_eq!(round(lo - 1, [0; 3]), -1, "one step below, the lowest masks");
        assert_eq!(round(hi + 1, [u128::MAX; 3]), 1, "one step above, the highest masks");
    }
}
