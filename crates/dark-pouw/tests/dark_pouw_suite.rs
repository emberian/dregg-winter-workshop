// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Comprehensive algebraic, adversarial `#tooth`, CBOR, and end-to-end FHE/RLWE tests for `dark-pouw`.

use dark_pouw::cbor::{decode_deterministic, CborError, CborVal};
use dark_pouw::cheater::*;
use dark_pouw::crt::{Crt, U192};
use dark_pouw::field::{is_invertible, is_prime_u32, NUM_PLANES, PRIMES18};
use dark_pouw::pouw::*;
use dark_pouw::proof_freivalds::*;
use dark_pouw::ring_fhe::{keygen_filtered, RingCtx, SeededActCt, KEYGEN_MAX_L1};
use dark_pouw::subring_ct_pt::{keygen_pt6, SeededPt6ActCt, SubringPt6Ctx, DELTA_PT6};
use dark_pouw::xof::Ts;
use dark_pouw::{crt_mod_p61, primes18, slice_planes};
use hfhss_benches::{add_p61, B61Ext5, SplitMix64, P61};

#[test]
fn rfc9861_turboshake256_and_prime_moduli() {
    let d = Ts::new(0x1F).digest();
    let hex: String = d.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db");
    for &p in &PRIMES18 {
        assert!(is_prime_u32(p) && p < 256);
    }
}

#[test]
fn crt18_covers_8192_and_tooth_crt17_fails_1024() {
    let crt = Crt::new();
    let mut rng = SplitMix64::new(17);
    for _ in 0..500 {
        let x = ((rng.next_u128() >> 2) as i128) - (1i128 << 125);
        let res: [u32; NUM_PLANES] = std::array::from_fn(|t| x.rem_euclid(PRIMES18[t] as i128) as u32);
        assert_eq!(crt.to_mod_p61(&res) as i128, x.rem_euclid(P61 as i128));
    }
    let h = (P61 - 1) / 2;
    let sq = (h as u128) * (h as u128);
    assert!(U192([sq as u64, (sq >> 64) as u64, 0]).mul_small_add(8192, 0) < crt.half);
    // #tooth: 17 primes fail centered bound even at K = 1024!
    let mut m17 = U192([1, 0, 0]);
    for &p in &PRIMES18[..17] {
        m17 = m17.mul_small_add(p as u64, 0);
    }
    let need1024 = U192([sq as u64, (sq >> 64) as u64, 0]).mul_small_add(2 * 1024, 0);
    assert!(m17 < need1024);
}

#[test]
fn honest_equals_bare_and_stacked_cheater_matches_naive_zero_bit_for_bit() {
    let d = Dims { m: 64, k: 96, n: 128, r: 32 };
    let crt = Crt::new();
    let mut rng = SplitMix64::new(29);
    let a: Vec<u64> = (0..d.m * d.k).map(|_| rng.next_p61()).collect();
    let b: Vec<u64> = (0..d.k * d.n).map(|_| rng.next_p61()).collect();
    let job = Job::commit(d, primes18(), slice_planes(&a, &crt), slice_planes(&b, &crt));
    let h = Header { sigma: [9u8; 32], eta: 42, root: job.root() };
    let f = job.primes[0];
    for l in 0..d.k / d.r {
        assert!(is_invertible(&noise_block(&h, 0, Kind::ER, l, &f, d.r), d.r, &f));
        assert!(is_invertible(&noise_block(&h, 0, Kind::FL, l, &f, d.r), d.r, &f));
    }
    for tm in [TranscriptMode::ProductTile, TranscriptMode::RunningSum] {
        for dm in [DigestMode::TurboShake256, DigestMode::ArxFold] {
            let (c_hon, st_hon, _) = solve_plane_honest(&job, &h, 0, tm, dm, u64::MAX / 4, true);
            assert_eq!(c_hon, bare_plane(&job, 0));
            assert_eq!(st_hon.subtiles as usize, d.transcript_subtiles());
            let st_naive = solve_plane_naive_zero(&d, &f, &h, 0, tm, dm, u64::MAX / 4);
            let st_stack = solve_plane_stacked_cheater(&d, &f, &h, 0, tm, dm, u64::MAX / 4, true);
            // Exact ticket-stream equivalence between naive A=B=0 and stacked-H_{i,l} cheater!
            assert_eq!(st_naive, st_stack, "mismatch at tm={tm:?} dm={dm:?}");
        }
    }
}

#[test]
fn winning_tile_proof_deterministic_cbor_and_teeth() {
    let d = Dims { m: 128, k: 128, n: 128, r: 64 };
    let crt = Crt::new();
    let mut rng = SplitMix64::new(77);
    let a: Vec<u64> = (0..d.m * d.k).map(|_| rng.next_p61()).collect();
    let b: Vec<u64> = (0..d.k * d.n).map(|_| rng.next_p61()).collect();
    let job = Job::commit(d, primes18(), slice_planes(&a, &crt), slice_planes(&b, &crt));
    let h = Header { sigma: [0x5au8; 32], eta: 7, root: job.root() };
    let (_, st, _) = solve_plane_honest(&job, &h, 2, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true);
    let (bi, bl, bj, su, sv) = st.best_at;
    let pf = prove_winning_tile(&job, &h, 2, bi as usize, bl as usize, bj as usize, su as usize, sv as usize);
    let cbor = pf.to_deterministic_cbor();
    assert!(cbor.len() < 20 * 1024, "proof CBOR {} B >= 20 KiB", cbor.len());
    let decoded = WinningTileProof::from_deterministic_cbor(&cbor).expect("canonical CBOR valid");
    assert_eq!(pf, decoded);
    let target = st.best + 1;
    assert!(verify_winning_tile(&h, &d, &job.primes, &decoded, DigestMode::TurboShake256, target));
    assert!(!verify_winning_tile(&h, &d, &job.primes, &decoded, DigestMode::TurboShake256, st.best));

    // #tooth 1: tampered Merkle strip rejected
    let mut bad_strip = decoded.clone();
    bad_strip.a_strip[0] = (bad_strip.a_strip[0] + 1) % 157;
    assert!(!verify_winning_tile(&h, &d, &job.primes, &bad_strip, DigestMode::TurboShake256, target));

    // #tooth 2: tampered B61Ext5 sumcheck evaluation rejected
    let mut bad_sc = decoded.clone();
    bad_sc.sumcheck.round_evals[0][1] = bad_sc.sumcheck.round_evals[0][1].add(B61Ext5::ONE);
    assert!(!verify_winning_tile(&h, &d, &job.primes, &bad_sc, DigestMode::TurboShake256, target));

    // #tooth 3: tampered quotient `q_sub` rejected
    let mut bad_q = decoded.clone();
    bad_q.q_sub[0] += 1;
    assert!(!verify_winning_tile(&h, &d, &job.primes, &bad_q, DigestMode::TurboShake256, target));

    // #tooth 4: RFC 8949 §4.2 non-minimal integer (`0x18 0x05` for `5`) & unsorted map keys rejected!
    assert_eq!(decode_deterministic(&[0x18, 0x05]), Err(CborError::NonMinimalInteger));
    assert_eq!(decode_deterministic(&[0x9f, 0x01, 0xff]), Err(CborError::IndefiniteLengthForbidden));
    let bad_map = [0xa2, 0x61, b'b', 0x01, 0x61, b'a', 0x02]; // {"b":1, "a":2} out of order!
    assert_eq!(decode_deterministic(&bad_map), Err(CborError::UnsortedOrDuplicateMapKeys));
    let _ = CborVal::Uint(0);
}

#[test]
fn end_to_end_tier1_6plane_subring_ct_pt_and_tier2_18plane_rlwe() {
    let mut rng = SplitMix64::new(123);
    // Tier-1: 6-Plane C_127^(7)[Y]/(Y^128+1) RNS Subring RLWE (`ct x pub W`, exact INT8 x INT8!)
    let ctx_pt6 = SubringPt6Ctx::new();
    let sk_pt6 = keygen_pt6(&ctx_pt6, b"pt6-test");
    let (b_tok, k, n, r) = (64usize, 128usize, 96usize, 32usize);
    let m_int8: Vec<i8> = (0..b_tok * k).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let w_int8: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let ct_pt6 = SeededPt6ActCt::encrypt(&ctx_pt6, &sk_pt6, &m_int8, b_tok, k, [0x11u8; 32]);
    assert!(ct_pt6.wan_bytes() * 30 < ct_pt6.unseeded_wan_bytes(), "seeded upload >30x smaller at B_tok=64");
    let (a_planes6, rows_pad) = ct_pt6.expand_6planes(r);
    let primes6 = ctx_pt6.primes_vec();
    let w_planes6: Vec<Vec<u8>> = primes6.iter().map(|f| w_int8.iter().map(|&w| f.from_i64(w as i64) as u8).collect()).collect();
    let job6 = Job::commit(Dims { m: rows_pad, k, n, r }, primes6, a_planes6, w_planes6);
    let h6 = Header { sigma: [0x22u8; 32], eta: 1, root: job6.root() };
    let outs6: Vec<Vec<u32>> = (0..6)
        .map(|t| solve_plane_honest(&job6, &h6, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true).0)
        .collect();
    let (got_pt6, err_pt6) = ct_pt6.decrypt_6planes(&ctx_pt6, &sk_pt6, &outs6, rows_pad, n);
    assert!(err_pt6 < DELTA_PT6 / 2, "noise {err_pt6} >= DELTA/2");
    for i in 0..b_tok {
        for j in 0..n {
            let want: i64 = (0..k).map(|l| (m_int8[i * k + l] as i64) * (w_int8[l * n + j] as i64)).sum();
            assert_eq!(got_pt6[i * n + j], want);
        }
    }

    // Tier-2: 18-Plane C_127^(7) Seeded-`a` RLWE (`Q = p61`) + B61Ext5 Public Freivalds
    let ctx = RingCtx::new();
    let crt = Crt::new();
    let sk = keygen_filtered(&ctx, b"rlwe-test");
    assert!(sk.l1_norm <= KEYGEN_MAX_L1);
    let (bt, kr, nr) = (64usize, 64usize, 64usize);
    let m_act: Vec<i64> = (0..bt * kr).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let w_q_i64: Vec<i64> = (0..kr * nr).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let ct_rlwe = SeededActCt::encrypt(&ctx, &sk, &m_act, bt, kr, 1u64 << 30, [0x33u8; 32]);
    let (x_q, rpad) = ct_rlwe.expand_stacked(32);
    let w_q: Vec<u64> = w_q_i64.iter().map(|&w| w.rem_euclid(P61 as i64) as u64).collect();
    let job18 = Job::commit(Dims { m: rpad, k: kr, n: nr, r: 32 }, primes18(), slice_planes(&x_q, &crt), slice_planes(&w_q, &crt));
    let h18 = Header { sigma: [0x44u8; 32], eta: 3, root: job18.root() };
    let outs18: Vec<Vec<u32>> = (0..NUM_PLANES)
        .map(|t| solve_plane_honest(&job18, &h18, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true).0)
        .collect();
    let c_q = crt_mod_p61(&outs18, &crt);
    assert!(freivalds_mod_p61_ext5(&x_q, &w_q, &c_q, rpad, kr, nr, &job18.root()));
    let mut bad_cq = c_q.clone();
    bad_cq[5] = add_p61(bad_cq[5], 1);
    assert!(!freivalds_mod_p61_ext5(&x_q, &w_q, &bad_cq, rpad, kr, nr, &job18.root()));
    let (dec, max_err) = ct_rlwe.decrypt(&ctx, &sk, &c_q, rpad, nr);
    assert!(max_err < (1u64 << 29));
    for i in 0..bt {
        for j in 0..nr {
            let want: i64 = (0..kr).map(|l| m_act[i * kr + l] * w_q_i64[l * nr + j]).sum();
            assert_eq!(dec[i * nr + j], want);
        }
    }
}
