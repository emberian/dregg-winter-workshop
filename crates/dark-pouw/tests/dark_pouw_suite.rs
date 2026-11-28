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
    let ct_pt6 = SeededPt6ActCt::encrypt(&ctx_pt6, &sk_pt6, &m_int8, b_tok, k, [0x11u8; 32], [0x12u8; 32]);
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
    let ct_rlwe = SeededActCt::encrypt(&ctx, &sk, &m_act, bt, kr, 1u64 << 30, [0x33u8; 32], [0x34u8; 32]);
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

#[test]
fn bug1_rlwe_secret_noise_seed_e_hidden_and_fresh_across_encryptions() {
    let ctx6 = SubringPt6Ctx::new();
    let sk6 = keygen_pt6(&ctx6, b"bug1-pt6");
    let msg: Vec<i8> = (0..16 * 32).map(|i| ((i * 7) % 251) as i16 as i8).collect();
    let seed_a = [0xAAu8; 32];
    let seed_e1 = [0x51u8; 32];
    let seed_e2 = [0x52u8; 32];
    let ct1 = SeededPt6ActCt::encrypt(&ctx6, &sk6, &msg, 16, 32, seed_a, seed_e1);
    let ct2 = SeededPt6ActCt::encrypt(&ctx6, &sk6, &msg, 16, 32, seed_a, seed_e2);

    // Serialize ct1 raw bytes (`seed_a || b_body_le`) and verify `seed_e1` never appears!
    let mut raw = Vec::new();
    raw.extend_from_slice(&ct1.seed_a);
    for &v in &ct1.b_body {
        raw.extend_from_slice(&v.to_le_bytes()[..6]);
    }
    assert!(!raw.windows(32).any(|w| w == seed_e1), "secret seed_e leaked into ciphertext bytes!");
    assert_eq!(ct1.seed_a, ct2.seed_a);
    assert_ne!(ct1.b_body, ct2.b_body, "distinct seed_e must produce distinct RLWE ciphertexts!");

    // Difference `ct1.b_body - ct2.b_body mod Q_PT6` is strictly bounded ternary difference `e1 - e2 in [-2, 2]`!
    let q = dark_pouw::subring_ct_pt::Q_PT6;
    let mut non_zero_diffs = 0usize;
    for (&b1, &b2) in ct1.b_body.iter().zip(&ct2.b_body) {
        let diff = (b1 + q - b2) % q;
        let signed = if diff > q / 2 { (diff as i64) - (q as i64) } else { diff as i64 };
        assert!((-2..=2).contains(&signed), "unexpected diff {signed} outside [-2, 2]");
        if signed != 0 {
            non_zero_diffs += 1;
        }
    }
    assert!(non_zero_diffs > 100, "noise difference had too few non-zero entries: {non_zero_diffs}");
}

#[test]
fn bug2_freivalds_full_matrix_hash_rejects_non_stride_planted_fault() {
    // 64 x 64 = 4096 entries -> old buggy `step_by(4096 / 256 = 16)` only hashed indices `0, 16, 32, ...`!
    let (m, k, n) = (64usize, 64usize, 64usize);
    let mut rng = SplitMix64::new(0xBEEF);
    let a_q: Vec<u64> = (0..m * k).map(|_| rng.next_u64() % 1000).collect();
    let b_q: Vec<u64> = (0..k * n).map(|_| rng.next_u64() % 1000).collect();
    let mut c_q = vec![0u64; m * n];
    for i in 0..m {
        for j in 0..n {
            let s: u128 = (0..k).map(|l| (a_q[i * k + l] as u128) * (b_q[l * n + j] as u128)).sum();
            c_q[i * n + j] = (s % (P61 as u128)) as u64;
        }
    }
    let ctx_bind = [0x7Cu8; 32];
    assert!(freivalds_mod_p61_ext5(&a_q, &b_q, &c_q, m, k, n, &ctx_bind));

    // Plant single fault at non-stride index `idx = 1` (`1 % 16 != 0`) -> MUST be rejected!
    let mut bad = c_q.clone();
    bad[1] = add_p61(bad[1], 1);
    assert!(!freivalds_mod_p61_ext5(&a_q, &b_q, &bad, m, k, n, &ctx_bind));
}

#[test]
fn custodian_3pc_threshold_rlwe_encrypt_and_distributed_decrypt_to_shares() {
    use dark_pouw::subring_ct_pt::keygen_pt6_3custodian;
    let mut rng = SplitMix64::new(2026);
    let ctx = SubringPt6Ctx::new();
    let sk_sh = keygen_pt6_3custodian(&ctx, b"3pc-custodians");
    let (b_tok, k, n, r) = (16usize, 128usize, 128usize, 32usize);

    let m_clear: Vec<i64> = (0..b_tok * k).map(|_| ((rng.next_u64() % 511) as i64) - 255).collect();
    let m_shares: Vec<[i64; 3]> = m_clear
        .iter()
        .map(|&v| {
            let s0 = ((rng.next_u64() >> 20) as i64) - (1i64 << 43);
            let s1 = ((rng.next_u64() >> 20) as i64) - (1i64 << 43);
            [s0, s1, v - s0 - s1]
        })
        .collect();
    let w_int8: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();

    let ct = SeededPt6ActCt::encrypt_3custodian_shares(
        &ctx,
        &sk_sh,
        &m_shares,
        b_tok,
        k,
        [0x31u8; 32],
        &[[0x41u8; 32], [0x42u8; 32], [0x43u8; 32]],
    );
    let (a_pl6, rows_pad) = ct.expand_6planes(r);
    let primes6 = ctx.primes_vec();
    let w_pl6: Vec<Vec<u8>> = primes6.iter().map(|f| w_int8.iter().map(|&w| f.from_i64(w as i64) as u8).collect()).collect();
    let job = Job::commit(Dims { m: rows_pad, k, n, r }, primes6, a_pl6, w_pl6);
    let h = Header { sigma: [0x66u8; 32], eta: 9, root: job.root() };
    let outs6: Vec<Vec<u32>> = (0..6)
        .map(|t| solve_plane_honest(&job, &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true).0)
        .collect();

    let dec_shares = ct.distributed_decrypt_6planes_3pc(&ctx, &sk_sh, &outs6, rows_pad, n, &[0x77u8; 32]);
    for i in 0..b_tok {
        for j in 0..n {
            let sh = dec_shares[i * n + j];
            // Single custodian share is masked; 3-share sum equals exact integer dot product mod P61!
            let sum_p61 = add_p61(add_p61(sh[0], sh[1]), sh[2]);
            let got = if sum_p61 > P61 / 2 { (sum_p61 as i64) - (P61 as i64) } else { sum_p61 as i64 };
            let want: i64 = (0..k).map(|l| m_clear[i * k + l] * (w_int8[l * n + j] as i64)).sum();
            assert_eq!(got, want, "3PC distributed decrypt mismatch at ({i},{j})");
        }
    }
}

#[test]
fn compact_mlwe_precomputed_hints_and_associative_tile_sumcheck_e2e() {
    use dark_pouw::compact_mlwe::{CompactMlweActCt, CompactMlweKeyShare, CompactWeightHint};
    use hfhss_benches::eval_mle_ext5;

    // 1. Verify `eq_basis_ext5` matches `eval_mle_ext5` identically across random tables!
    let mut rng = SplitMix64::new(0x1337);
    let chals: Vec<B61Ext5> = (0..7).map(|_| B61Ext5(std::array::from_fn(|_| rng.next_p61()))).collect();
    let table: Vec<B61Ext5> = (0..128).map(|_| B61Ext5(std::array::from_fn(|_| rng.next_p61()))).collect();
    let w = eq_basis_ext5(&chals);
    let via_eq = table.iter().zip(&w).fold(B61Ext5::ZERO, |acc, (&t, &wk)| acc.add(t.mul(wk)));
    assert_eq!(via_eq, eval_mle_ext5(&table, &chals));

    // 2. Verify CompactMlwe `T`-row download (`40` rows vs `2432` -> >50x smaller!) & bit-exact 3PC distributed decrypt!
    let (t_tok, k, n, r) = (40usize, 128usize, 128usize, 64usize);
    let ctx = SubringPt6Ctx::new();
    let sk_sh = CompactMlweKeyShare::keygen_3custodian(k, b"cmlwe-test");
    let w_int8: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let hints = CompactWeightHint::precompute_3custodian(&sk_sh, &w_int8, k, n);

    let m_clear: Vec<i64> = (0..t_tok * k).map(|_| ((rng.next_u64() % 1023) as i64) - 511).collect();
    let m_shares: Vec<[i64; 3]> = m_clear
        .iter()
        .map(|&v| {
            let (s0, s1) = ((rng.next_u64() as i64) >> 24, (rng.next_u64() as i64) >> 24);
            [s0, s1, v - s0 - s1]
        })
        .collect();

    let ct = CompactMlweActCt::encrypt_3custodian_shares(
        &sk_sh, &m_shares, t_tok, k, [0x17u8; 32], &[[0x27u8; 32], [0x28u8; 32], [0x29u8; 32]],
    );
    assert!(ct.wan_download_6p_bytes(n) * 58 < 6 * 2432 * n, "download must shrink >58x at T=40!");

    let primes6 = ctx.primes_vec();
    let (b_planes6, _, m_pad) = ct.expand_planes_for_miner(r, &primes6);
    let w_planes6: Vec<Vec<u8>> = primes6.iter().map(|f| w_int8.iter().map(|&w| f.from_i64(w as i64) as u8).collect()).collect();
    let job = Job::commit(Dims { m: m_pad, k, n, r }, primes6.clone(), b_planes6, w_planes6);
    let hdr = Header { sigma: [0x88u8; 32], eta: 1, root: job.root() };

    let mut outs6_active = Vec::with_capacity(6);
    for t in 0..6 {
        let (c_full, st, _) = solve_plane_honest(&job, &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true);
        if t == 0 {
            let (bi, bl, bj, su, sv) = st.best_at;
            let pf = prove_winning_tile(&job, &hdr, 0, bi as usize, bl as usize, bj as usize, su as usize, sv as usize);
            assert!(verify_winning_tile(&hdr, &job.dims, &primes6, &pf, DigestMode::TurboShake256, st.best + 1));
        }
        // Miner transmits ONLY the `t_tok` active rows; trailing `m_pad - t_tok` rows are identically zero!
        assert!(c_full[t_tok * n..].iter().all(|&x| x == 0));
        outs6_active.push(c_full[..t_tok * n].to_vec());
    }

    let dec_shares = ct.distributed_decrypt_active_rows_3pc(&ctx, &hints, &outs6_active, n, &[0x99u8; 32]);
    for i in 0..t_tok {
        for j in 0..n {
            let sh = dec_shares[i * n + j];
            let sum_p61 = add_p61(add_p61(sh[0], sh[1]), sh[2]);
            let got = if sum_p61 > P61 / 2 { (sum_p61 as i64) - (P61 as i64) } else { sum_p61 as i64 };
            let want: i64 = (0..k).map(|l| m_clear[i * k + l] * (w_int8[l * n + j] as i64)).sum();
            assert_eq!(got, want, "CompactMlwe 3PC decrypt mismatch at ({i},{j})");
        }
    }
}
