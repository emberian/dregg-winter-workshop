// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Comprehensive algebraic, adversarial `#falsifier`, CBOR, and end-to-end FHE/RLWE tests for `dark-pouw`.

use dark_pouw::cbor::{decode_deterministic, CborError, CborVal};
use dark_pouw::cheater::*;
use dark_pouw::crt::{Crt, U192};
use dark_pouw::field::{is_invertible, is_prime_u32, NUM_PLANES, PRIMES18};
use dark_pouw::pouw::*;
use dark_pouw::proof_freivalds::*;
use dark_pouw::compact_mlwe::{
    expand_a_matrix, noise_stream, sample_noise, CompactMlweActCt, CompactMlweKey, CompactWeightHint, D_LWE, SAMPLE_CAP,
};
use dark_pouw::ring_fhe::{keygen_filtered, RingCtx, SeededActCt, KEYGEN_MAX_L1};
use dark_pouw::subring_ct_pt::{
    assert_dec_noise_budget, dec_noise_tail_log2, keygen_pt6, keygen_pt6_3custodian, SeededPt6ActCt, SubringPt6Ctx,
    DEC_FAIL_LOG2_MAX, JointRoundParams, DEC_MSG_MAX, DEC_MSG_MIN, DELTA_PT6, PRIMES6_PT, Q_PT6, RING_N_PT,
};
use dark_pouw::xof::{ds, Digest, SeedSource, Ts};
use dark_pouw::{crt_mod_p61, primes18, slice_planes};
use hfhss_benches::{add_p61, SplitMix64, P61};

const OS: SeedSource<'static> = SeedSource::OsEntropy;

fn centered_q(v: u64) -> i64 {
    if v > Q_PT6 / 2 { (v as i64) - (Q_PT6 as i64) } else { v as i64 }
}

fn sum_shares_p61(sh: [u64; 3]) -> i64 {
    let s = add_p61(add_p61(sh[0], sh[1]), sh[2]);
    if s > P61 / 2 { (s as i64) - (P61 as i64) } else { s as i64 }
}

fn random_shares(rng: &mut SplitMix64, v: i64) -> [i64; 3] {
    let (s0, s1) = ((rng.next_u64() as i64) >> 24, (rng.next_u64() as i64) >> 24);
    [s0, s1, v - s0 - s1]
}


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
fn crt18_covers_8192_and_rejects_crt17_fails_1024() {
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
    // #falsifier: 17 primes fail centered bound even at K = 1024!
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

/// A job of `M = 48` rows at `r = 32` has a short last row tile (16 rows). Its transcript is the full-tile one restricted
/// to the job's rows: `E_L` is the row-major prefix of the padded job's, the honest product is exact, the stacked
/// cheater still matches the naive zero miner, and its proofs verify under its own dims only.
#[test]
fn short_last_row_tile_transcript_product_cheater_and_proof() {
    let d = Dims { m: 48, k: 96, n: 128, r: 32 };
    let d_pad = Dims { m: 64, ..d };
    assert_eq!((d.row_tiles(), d.rows_in_tile(1), d.strips_in_tile(1)), (2, 16, 1));
    let crt = Crt::new();
    let mut rng = SplitMix64::new(91);
    let a: Vec<u64> = (0..d.m * d.k).map(|_| rng.next_p61()).collect();
    let b: Vec<u64> = (0..d.k * d.n).map(|_| rng.next_p61()).collect();
    let job = Job::commit(d, primes18(), slice_planes(&a, &crt), slice_planes(&b, &crt));
    let h = Header { sigma: [3u8; 32], eta: 5, root: job.root() };
    let f = job.primes[0];
    // E_L of the 48-row job is the first 48 rows of the 64-row job's under the same header.
    let (nz, nz_pad) = (dark_pouw::pouw::sample_noise(&h, 0, &d, &f), dark_pouw::pouw::sample_noise(&h, 0, &d_pad, &f));
    assert_eq!(nz.el.len(), d.m * d.r);
    assert_eq!(nz.el[..], nz_pad.el[..d.m * d.r]);
    assert_eq!((nz.er, nz.fl, nz.fr), (nz_pad.er, nz_pad.fl, nz_pad.fr));
    for tm in [TranscriptMode::ProductTile, TranscriptMode::RunningSum] {
        let (c, st, _) = solve_plane_honest(&job, &h, 0, tm, DigestMode::TurboShake256, u64::MAX / 4, true);
        assert_eq!(c, bare_plane(&job, 0));
        assert_eq!(st.subtiles as usize, d.transcript_subtiles());
        assert_eq!(st.subtiles, 3 * 3 * 8);
        let naive = solve_plane_naive_zero(&d, &f, &h, 0, tm, DigestMode::TurboShake256, u64::MAX / 4);
        let stack = solve_plane_stacked_cheater(&d, &f, &h, 0, tm, DigestMode::TurboShake256, u64::MAX / 4, true);
        assert_eq!(naive, stack);
    }
    // A proof for a sub-tile of the short row tile verifies under the job's dims and not under the padded dims.
    let target = u64::MAX;
    let pf = prove_winning_tile(&job, &h, 1, 1, 2, 3, 0, 1);
    assert!(verify_winning_tile(&h, &d, &job.primes, &pf, DigestMode::TurboShake256, target));
    assert!(!verify_winning_tile(&h, &d_pad, &job.primes, &pf, DigestMode::TurboShake256, target));
    // #falsifier: a sub-tile row past the job's rows (su = 1 in the 16-row tile) is out of range.
    let mut past = pf.clone();
    past.su = 1;
    assert!(!verify_winning_tile(&h, &d, &job.primes, &past, DigestMode::TurboShake256, target));
}

#[test]
fn winning_tile_strip_opening_deterministic_cbor_and_teeth() {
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
    assert_eq!(cbor.len() < 2 * 16 * d.r + 256 + 64 * 32, true, "proof CBOR {} B is not an O(r) strip opening", cbor.len());
    let decoded = WinningTileProof::from_deterministic_cbor(&cbor).expect("canonical CBOR valid");
    assert_eq!(pf, decoded);
    let target = st.best + 1;
    assert!(verify_winning_tile(&h, &d, &job.primes, &decoded, DigestMode::TurboShake256, target));
    assert!(!verify_winning_tile(&h, &d, &job.primes, &decoded, DigestMode::TurboShake256, st.best));

    // #falsifier 1: tampered Merkle strip rejected
    let mut bad_strip = decoded.clone();
    bad_strip.a_strip[0] = (bad_strip.a_strip[0] + 1) % 157;
    assert!(!verify_winning_tile(&h, &d, &job.primes, &bad_strip, DigestMode::TurboShake256, target));

    // #falsifier 2: a claimed sub-tile that disagrees with the recomputed strip product is rejected even when the
    // ticket check is disabled (`target = u64::MAX`), so the exact integer relation is what bites.
    assert!(verify_winning_tile(&h, &d, &job.primes, &decoded, DigestMode::TurboShake256, u64::MAX));
    let p2 = job.primes[2].p as u8;
    let mut bad_m = decoded.clone();
    bad_m.m_sub[37] = (bad_m.m_sub[37] + 1) % p2;
    assert!(!verify_winning_tile(&h, &d, &job.primes, &bad_m, DigestMode::TurboShake256, u64::MAX));

    // #falsifier 3: the exact-arithmetic guard is a release-mode check
    assert!(tile_arith_fits(251, 512) && !tile_arith_fits(251, 1 << 34));

    // #falsifier 4: RFC 8949 §4.2 non-minimal integer (`0x18 0x05` for `5`) & unsorted map keys rejected!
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
    let sk_pt6 = keygen_pt6(&ctx_pt6, &SeedSource::FixedForBenchmark(b"pt6-test"));
    let (b_tok, k, n, r) = (64usize, 128usize, 96usize, 32usize);
    let m_int8: Vec<i8> = (0..b_tok * k).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let w_int8: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let ct_pt6 = SeededPt6ActCt::encrypt(&ctx_pt6, &sk_pt6, &m_int8, b_tok, k, &OS).unwrap();
    assert!(ct_pt6.wan_bytes() * 30 < ct_pt6.unseeded_wan_bytes(), "seeded upload >30x smaller at B_tok=64");
    let (a_planes6, rows_pad) = ct_pt6.expand_6planes(r);
    let primes6 = ctx_pt6.primes_vec();
    let w_planes6: Vec<Vec<u8>> = primes6.iter().map(|f| w_int8.iter().map(|&w| f.from_i64(w as i64) as u8).collect()).collect();
    let job6 = Job::commit(Dims { m: rows_pad, k, n, r }, primes6, a_planes6, w_planes6);
    let h6 = Header { sigma: [0x22u8; 32], eta: 1, root: job6.root() };
    let outs6: Vec<Vec<u32>> = (0..6)
        .map(|t| solve_plane_honest(&job6, &h6, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true).0)
        .collect();
    let settled6 = settle_stacked_pt6(&ct_pt6, &w_int8, rows_pad, n, &job6.root(), &outs6);
    let (got_pt6, err_pt6) = ct_pt6.decrypt_6planes(&ctx_pt6, &sk_pt6, &settled6, &w_int8).expect("own token");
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
    let sk = keygen_filtered(&ctx, &SeedSource::FixedForBenchmark(b"rlwe-test"));
    assert!(sk.l1_norm <= KEYGEN_MAX_L1);
    let (bt, kr, nr) = (64usize, 64usize, 64usize);
    let m_act: Vec<i64> = (0..bt * kr).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let w_q_i64: Vec<i64> = (0..kr * nr).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let ct_rlwe = SeededActCt::encrypt(&ctx, &sk, &m_act, bt, kr, 1u64 << 30, &OS);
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
    let w_i8: Vec<i8> = w_q_i64.iter().map(|&v| v as i8).collect();
    assert!(settle_gemm_mod_p61(&x_q, &w_i8, &bad_cq, rpad, kr, nr, &job18.root()).is_none());
    let settled18 = settle_gemm_mod_p61(&x_q, &w_i8, &c_q, rpad, kr, nr, &job18.root()).expect("honest product settles");
    let (dec, max_err) = ct_rlwe.decrypt(&ctx, &sk, &settled18, &w_i8).expect("own token");
    assert!(max_err < (1u64 << 29));
    for i in 0..bt {
        for j in 0..nr {
            let want: i64 = (0..kr).map(|l| m_act[i * kr + l] * w_q_i64[l * nr + j]).sum();
            assert_eq!(dec[i * nr + j], want);
        }
    }
}

/// Every way to derive a ternary-ish noise stream from public data only: both XOF domains, with the public
/// `seed_a` in the secret-seed slot or with the slot dropped.
fn public_only_streams(label: &[u8], party: Option<u32>, seed_a: &Digest, batch: u64, idx: u32) -> Vec<dark_pouw::xof::FieldStream> {
    let mut out = Vec::new();
    for dom in [ds::NOISE, ds::KEYGEN] {
        for key in [Some(seed_a), None] {
            let mut h = Ts::new(dom);
            if let Some(k) = key {
                h.absorb(k);
            }
            h.absorb(label);
            if let Some(p) = party {
                h.absorb_u32(p);
            }
            h.absorb(seed_a).absorb_u64(batch).absorb_u32(idx);
            out.push(h.reader());
        }
    }
    out
}

#[test]
fn freshness_rejects_pt6_noise_not_recomputable_and_default_encryptions_differ() {
    let ctx6 = SubringPt6Ctx::new();
    let sk6 = keygen_pt6(&ctx6, &SeedSource::FixedForBenchmark(b"fresh-pt6"));
    let (b_tok, k) = (16usize, 8usize);
    let msg: Vec<i8> = (0..b_tok * k).map(|i| ((i * 7) % 251) as i16 as i8).collect();

    // Real noise `e = b + s a - Delta m` for every column, then every public-only recomputation of it.
    let real_noise = |ct: &SeededPt6ActCt| -> Vec<Vec<i64>> {
        ct.a_cols()
            .iter()
            .enumerate()
            .map(|(col, a_col)| {
                let sa = ctx6.mul_mod_qpt6(sk6.s_eval(), a_col);
                (0..b_tok)
                    .map(|row| {
                        let ph = (ct.b_body[row * k + col] as i128 + sa[row] as i128 - (msg[row * k + col] as i128) * DELTA_PT6 as i128)
                            .rem_euclid(Q_PT6 as i128) as u64;
                        centered_q(ph)
                    })
                    .collect()
            })
            .collect()
    };
    let ternary = |st: &mut dark_pouw::xof::FieldStream| (st.next_mod(3) as i64) - 1;
    let recompute = |ct: &SeededPt6ActCt, seed_e: Option<&Digest>| -> Vec<Vec<Vec<i64>>> {
        (0..k)
            .map(|col| {
                let mut streams = public_only_streams(b"pt6_e_col", None, &ct.seed_a, ct.batch, col as u32);
                if let Some(se) = seed_e {
                    let mut h = Ts::new(ds::NOISE);
                    h.absorb(se).absorb(b"pt6_e_col").absorb(&ct.seed_a).absorb_u64(ct.batch).absorb_u32(col as u32);
                    streams = vec![h.reader()];
                }
                streams.into_iter().map(|mut st| (0..b_tok).map(|_| ternary(&mut st)).collect()).collect()
            })
            .collect()
    };

    // Control: with a benchmark seed the noise IS public, and the recomputation reproduces it exactly.
    let bench = SeedSource::FixedForBenchmark(b"published-benchmark-seed");
    let ct_fixed = SeededPt6ActCt::encrypt(&ctx6, &sk6, &msg, b_tok, k, &bench).unwrap();
    let e_fixed = real_noise(&ct_fixed);
    let seed_e_pub = bench.draw(b"pt6/seed_e");
    for col in 0..k {
        assert_eq!(recompute(&ct_fixed, Some(&seed_e_pub))[col][0], e_fixed[col], "control recomputation must match");
    }

    // #falsifier (a): under OS entropy no public-only derivation reproduces the noise.
    let ct = SeededPt6ActCt::encrypt(&ctx6, &sk6, &msg, b_tok, k, &OS).unwrap();
    let e = real_noise(&ct);
    assert!(e.iter().flatten().all(|v| (-1..=1).contains(v)));
    for (col, cands) in recompute(&ct, None).iter().enumerate() {
        for cand in cands {
            assert_ne!(cand, &e[col], "noise of column {col} recomputable from public inputs");
        }
    }

    // #falsifier (b): two default encryptions with caller-identical arguments differ (seed_a and noise).
    let ct2 = SeededPt6ActCt::encrypt(&ctx6, &sk6, &msg, b_tok, k, &OS).unwrap();
    assert_ne!(ct.seed_a, ct2.seed_a);
    assert_ne!(ct.b_body, ct2.b_body);
    assert!(ct2.batch > ct.batch);
    // Same fixed seed, same key: the batch counter still separates them.
    let ct_fixed2 = SeededPt6ActCt::encrypt(&ctx6, &sk6, &msg, b_tok, k, &bench).unwrap();
    assert_eq!(ct_fixed.seed_a, ct_fixed2.seed_a);
    assert_ne!(ct_fixed.b_body, ct_fixed2.b_body);
    // Reproducible only when deliberately asked for: fresh key, same benchmark seeds, same call sequence.
    let sk6b = keygen_pt6(&ctx6, &SeedSource::FixedForBenchmark(b"fresh-pt6"));
    let ct_rep = SeededPt6ActCt::encrypt(&ctx6, &sk6b, &msg, b_tok, k, &bench).unwrap();
    assert_eq!(ct_rep.b_body, ct_fixed.b_body);
}

#[test]
fn freshness_rejects_compact_mlwe_noise_not_recomputable_default_differs_and_sample_cap() {
    let (t_tok, k) = (8usize, 16usize);
    let key = CompactMlweKey::keygen_3custodian(k, &SeedSource::FixedForBenchmark(b"fresh-cmlwe"));
    let mut rng = SplitMix64::new(5);
    let x: Vec<i64> = (0..t_tok * k).map(|_| ((rng.next_u64() % 2047) as i64) - 1023).collect();
    let m_sh: Vec<[i64; 3]> = x.iter().map(|&v| random_shares(&mut rng, v)).collect();

    // Real `E = B - A S - Delta X` with `S = S_0 + S_1 + S_2`.
    let real_noise = |ct: &CompactMlweActCt| -> Vec<i64> {
        let a = expand_a_matrix(&ct.seed_a, ct.batch, t_tok, D_LWE);
        (0..t_tok * k)
            .map(|idx| {
                let (t, col) = (idx / k, idx % k);
                let mut as_ = 0i128;
                for d in 0..D_LWE {
                    let s: i128 = key.shares.iter().map(|sh| sh.s_flat[d * k + col] as i128).sum();
                    as_ += (a[t * D_LWE + d] as i128) * s;
                }
                centered_q((ct.b_body[idx] as i128 - as_ - (x[idx] as i128) * DELTA_PT6 as i128).rem_euclid(Q_PT6 as i128) as u64)
            })
            .collect()
    };
    let recompute = |ct: &CompactMlweActCt, seeds_e: Option<[Digest; 3]>| -> Vec<Vec<i64>> {
        let n_cand = if seeds_e.is_some() { 1 } else { 4 };
        let mut cands = vec![vec![0i64; t_tok * k]; n_cand];
        for t in 0..t_tok {
            for p in 0..3 {
                let streams = match seeds_e {
                    Some(se) => vec![noise_stream(&se[p], p, &ct.seed_a, ct.batch, t)],
                    None => public_only_streams(b"cmlwe_3pc_e", Some(p as u32), &ct.seed_a, ct.batch, t as u32),
                };
                for (c, mut st) in streams.into_iter().enumerate() {
                    for col in 0..k {
                        cands[c][t * k + col] += sample_noise(&mut st);
                    }
                }
            }
        }
        cands
    };

    let bench = SeedSource::FixedForBenchmark(b"published-cmlwe-seed");
    let ct_fixed = key.encrypt_3custodian_shares(&m_sh, t_tok, &bench).unwrap();
    assert_eq!(recompute(&ct_fixed, Some(bench.draw3(b"cmlwe/seed_e")))[0], real_noise(&ct_fixed), "control recomputation must match");

    // #falsifier (a)
    let ct = key.encrypt_3custodian_shares(&m_sh, t_tok, &OS).unwrap();
    let e = real_noise(&ct);
    assert!(e.iter().all(|v| (-3..=3).contains(v)) && e.iter().any(|&v| v != 0));
    for cand in recompute(&ct, None) {
        assert_ne!(cand, e, "Compact-MLWE noise recomputable from public inputs");
    }

    // #falsifier (b)
    let ct2 = key.encrypt_3custodian_shares(&m_sh, t_tok, &OS).unwrap();
    assert_ne!(ct.seed_a, ct2.seed_a);
    assert_ne!(ct.b_body, ct2.b_body);
    let ct_fixed2 = key.encrypt_3custodian_shares(&m_sh, t_tok, &bench).unwrap();
    assert_ne!(ct_fixed.b_body, ct_fixed2.b_body, "batch counter must separate fixed-seed encryptions under one key");

    // #falsifier (c): the per-key sample cap is enforced before any work and does not consume budget on refusal.
    let used = key.rows_used();
    assert_eq!(used, 4 * t_tok as u64);
    let over = (SAMPLE_CAP - used + 1) as usize;
    let big = vec![[0i64; 3]; over * k];
    let err = key.encrypt_3custodian_shares(&big, over, &OS).err().expect("sample cap must reject");
    assert_eq!((err.requested_rows, err.rows_used, err.cap), (over as u64, used, SAMPLE_CAP));
    assert_eq!(key.rows_used(), used);
    assert!(key.encrypt_3custodian_shares(&m_sh, t_tok, &OS).is_ok());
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
fn f1_integer_settlement_rejects_p61_shift_and_out_of_range_tooth() {
    // Centered ciphertext-like `A` (`|a| <= (Q_PT6 - 1) / 2`) times `INT8` `W`, exact over `Z`.
    let (m, k, n) = (48usize, 256usize, 32usize);
    let a_abs_max = Q_PT6 / 2;
    let mut rng = SplitMix64::new(0xF1);
    let a: Vec<i64> = (0..m * k).map(|_| centered_q(rng.next_u64() % Q_PT6)).collect();
    let w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let x: Vec<i128> = (0..m * n)
        .map(|idx| (0..k).map(|l| (a[(idx / n) * k + l] as i128) * (w[l * n + idx % n] as i128)).sum())
        .collect();
    let ctx_bind = [0xC4u8; 32];
    let bound = integer_gemm_bound(k, a_abs_max).unwrap();
    assert!(settle_integer_gemm(&a, &w, &x, m, k, n, a_abs_max, &ctx_bind).is_some());

    let res = |v: &[i64], p: u64| v.iter().map(|&z| z.rem_euclid(p as i64) as u64).collect::<Vec<u64>>();
    let res8 = |v: &[i8], p: u64| v.iter().map(|&z| (z as i64).rem_euclid(p as i64) as u64).collect::<Vec<u64>>();
    let res128 = |v: &[i128], p: u64| v.iter().map(|&z| z.rem_euclid(p as i128) as u64).collect::<Vec<u64>>();
    let (a_p, w_p, a_m, w_m) = (res(&a, P61), res8(&w, P61), res(&a, M61), res8(&w, M61));

    // #falsifier F1: `X + p61` at a non-stride entry stays inside the range bound and is invisible modulo `p61`:
    // the old single-prime settlement accepts it, the dual-prime integer settlement rejects it.
    let mut forged = x.clone();
    let idx = 1usize;
    forged[idx] += if forged[idx] > 0 { -(P61 as i128) } else { P61 as i128 };
    assert!(forged[idx].unsigned_abs() <= bound);
    assert!(freivalds_mod_p61_ext5(&a_p, &w_p, &res128(&forged, P61), m, k, n, &ctx_bind), "old check must accept");
    assert!(settle_integer_gemm(&a, &w, &forged, m, k, n, a_abs_max, &ctx_bind).is_none(), "integer settlement must reject");
    // The forged phase differs modulo `Q_PT6`, i.e. it would decrypt to a different message.
    assert_ne!(forged[idx].rem_euclid(Q_PT6 as i128), x[idx].rem_euclid(Q_PT6 as i128));

    // #falsifier range: `X + p61 * M61` agrees with the honest product modulo BOTH primes, so only the range
    // check can catch it.
    let mut wide = x.clone();
    wide[idx] += (P61 as i128) * (M61 as i128);
    assert!(freivalds_mod_p61_ext5(&a_p, &w_p, &res128(&wide, P61), m, k, n, &ctx_bind));
    assert!(freivalds_mod_m61_x3(&a_m, &w_m, &res128(&wide, M61), m, k, n, &ctx_bind));
    assert!(wide[idx].unsigned_abs() > bound);
    assert!(settle_integer_gemm(&a, &w, &wide, m, k, n, a_abs_max, &ctx_bind).is_none(), "range check must reject");

    // Inputs outside the declared domains are refused too.
    let mut a_bad = a.clone();
    a_bad[0] = a_abs_max as i64 + 1;
    assert!(settle_integer_gemm(&a_bad, &w, &x, m, k, n, a_abs_max, &ctx_bind).is_none());
    let mut w_bad = w.clone();
    w_bad[0] = i8::MIN;
    assert!(settle_integer_gemm(&a, &w_bad, &x, m, k, n, a_abs_max, &ctx_bind).is_none());
}

#[test]
fn custodian_3pc_threshold_rlwe_encrypt_and_distributed_decrypt_to_shares() {
    let mut rng = SplitMix64::new(2026);
    let ctx = SubringPt6Ctx::new();
    let keys = keygen_pt6_3custodian(&ctx, &SeedSource::FixedForBenchmark(b"3pc-custodians"));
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

    let ct = SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &m_shares, b_tok, k, &OS).unwrap();
    let (a_pl6, rows_pad) = ct.expand_6planes(r);
    let primes6 = ctx.primes_vec();
    let w_pl6: Vec<Vec<u8>> = primes6.iter().map(|f| w_int8.iter().map(|&w| f.from_i64(w as i64) as u8).collect()).collect();
    let job = Job::commit(Dims { m: rows_pad, k, n, r }, primes6, a_pl6, w_pl6);
    let h = Header { sigma: [0x66u8; 32], eta: 9, root: job.root() };
    let outs6: Vec<Vec<u32>> = (0..6)
        .map(|t| solve_plane_honest(&job, &h, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, 0, true).0)
        .collect();

    let settled = settle_stacked_pt6(&ct, &w_int8, rows_pad, n, &job.root(), &outs6);
    let dec_shares = ct.distributed_decrypt_6planes_3pc(&ctx, &keys, &settled, &w_int8, &OS).expect("own token");
    for i in 0..b_tok {
        for j in 0..n {
            let want: i64 = (0..k).map(|l| m_clear[i * k + l] * (w_int8[l * n + j] as i64)).sum();
            assert_eq!(sum_shares_p61(dec_shares[i * n + j]), want, "3PC distributed decrypt mismatch at ({i},{j})");
        }
    }
}

#[test]
fn n6_integer_mask_slack_and_r6_noise_budget() {
    let params = JointRoundParams::pt6();
    let (stage1, stage2) = params.quotient_pad_ranges();
    // The first mask hides at most three carries. The second hides the phase quotient.
    assert!(stage1 / 3 >= 1u128 << 64);
    assert!(stage2 / (1 + params.q / params.delta()) as u128 >= 1u128 << 64);

    // The 3-custodian rounding budget holds for the Qwen3.5 Layer-0 projections (`T = 40`) and is refused
    // where the Hoeffding bound no longer reaches `2^-64`.
    for (kk, nn) in [(1024usize, 3584usize), (3584, 1024)] {
        assert!(dec_noise_tail_log2(kk) + ((40 * nn) as f64).log2() <= DEC_FAIL_LOG2_MAX);
        assert_dec_noise_budget(kk, 40 * nn);
    }
    assert!(std::panic::catch_unwind(|| assert_dec_noise_budget(1 << 16, 40 * 1024)).is_err());
    assert!(DEC_MSG_MIN < 0 && DEC_MSG_MAX > 40_000_000);
}

/// Integer settlement of the Tier-1 stacked product, after checking that the six mined planes are its residues.
fn settle_stacked_pt6(ct: &SeededPt6ActCt, w: &[i8], rows: usize, n: usize, ctx: &Digest, planes6: &[Vec<u32>]) -> Settled<Vec<i128>> {
    let a = ct.stacked_centered(rows);
    let y = exact_int_gemm(&a, w, rows, ct.k, n);
    for (t, pl) in planes6.iter().enumerate() {
        assert!(pl.iter().zip(&y).all(|(&r, &v)| r as i128 == v.rem_euclid(PRIMES6_PT[t] as i128)), "plane {t} is not a residue of Y");
    }
    settle_integer_gemm(&a, w, &y, rows, ct.k, n, Q_PT6 / 2, ctx).expect("honest product settles")
}

/// Exact integer `Y = A * W` for row-major `A` (`rows x k`).
fn int_gemm(a: &[i64], w: &[i8], rows: usize, k: usize, n: usize) -> Vec<i128> {
    (0..rows * n).map(|idx| (0..k).map(|l| (a[(idx / n) * k + l] as i128) * (w[l * n + idx % n] as i128)).sum()).collect()
}

/// Exact 6-plane residues of `Y = B * W` for the `T` active rows (what an honest miner returns).
fn active_rows_planes6(ct: &CompactMlweActCt, w: &[i8], n: usize) -> Vec<Vec<u32>> {
    let y = int_gemm(&ct.centered_padded(ct.t_tok), w, ct.t_tok, ct.k, n);
    PRIMES6_PT.iter().map(|&p| y.iter().map(|&v| v.rem_euclid(p as i128) as u32).collect()).collect()
}

/// Public integer settlement of `B * W` for `ct` zero-padded to `rows` rows (what the miner's verifier runs).
fn settle_compact(ct: &CompactMlweActCt, w: &[i8], rows: usize, n: usize, ctx: &Digest) -> Settled<Vec<i128>> {
    let b = ct.centered_padded(rows);
    let y = int_gemm(&b, w, rows, ct.k, n);
    settle_integer_gemm(&b, w, &y, rows, ct.k, n, Q_PT6 / 2, ctx).expect("honest product settles")
}

#[test]
fn compact_mlwe_precomputed_hints_e2e_and_message_window_tooth() {
    let mut rng = SplitMix64::new(0x1337);
    // CompactMlwe `T`-row download (`40` rows vs `2432`) and bit-exact 3PC distributed decrypt.
    let (t_tok, k, n, r) = (40usize, 128usize, 128usize, 64usize);
    let ctx = SubringPt6Ctx::new();
    let key = CompactMlweKey::keygen_3custodian(k, &SeedSource::FixedForBenchmark(b"cmlwe-test"));
    let w_int8: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let hints = CompactWeightHint::precompute_3custodian(&key, &w_int8, k, n);

    let m_clear: Vec<i64> = (0..t_tok * k).map(|_| ((rng.next_u64() % 1023) as i64) - 511).collect();
    let m_shares: Vec<[i64; 3]> = m_clear.iter().map(|&v| random_shares(&mut rng, v)).collect();
    let ct = key.encrypt_3custodian_shares(&m_shares, t_tok, &OS).unwrap();
    assert_eq!(ct.wan_download_6p_bytes(n), 6 * t_tok * n);
    assert!(ct.wan_download_6p_bytes(n) * 58 < 6 * 2432 * n, "download must shrink >58x at T=40!");
    // Qwen3.5 Layer-0 gate + up + down (`N = 3584 + 3584 + 1024`) at `T = 40`: 1.875 MiB, independent of `D_LWE`.
    assert_eq!(6 * 40 * (3584 + 3584 + 1024), 1_966_080);

    let primes6 = ctx.primes_vec();
    let (b_planes6, b_centered, m_pad) = ct.expand_planes_for_miner(r, &primes6);
    assert!(b_centered.iter().all(|&v| v.unsigned_abs() <= Q_PT6 / 2));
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
    assert_eq!(outs6_active, active_rows_planes6(&ct, &w_int8, n));

    let settled = settle_compact(&ct, &w_int8, m_pad, n, &job.root());
    assert_eq!(&ct.centered_padded(m_pad), &b_centered);
    for (t, pl) in outs6_active.iter().enumerate() {
        let p = PRIMES6_PT[t] as i128;
        assert!(pl.iter().zip(settled.value()).all(|(&r, &y)| r as i128 == y.rem_euclid(p)), "settled Y disagrees with plane {t}");
    }
    let dec_shares = ct.distributed_decrypt_active_rows_3pc(&hints, &settled, n, &OS).expect("own token");
    for i in 0..t_tok {
        for j in 0..n {
            let want: i64 = (0..k).map(|l| m_clear[i * k + l] * (w_int8[l * n + j] as i64)).sum();
            assert_eq!(sum_shares_p61(dec_shares[i * n + j]), want, "CompactMlwe 3PC decrypt mismatch at ({i},{j})");
        }
    }

    // #falsifier window: `W = e_0` per column makes the message equal `x_{i,0}`. Messages at the window edges
    // decrypt exactly for every dealer pad; far outside the window the unwrap fails except with probability
    // `~2^-25` over the pads.
    let (t2, k2, n2) = (4usize, 128usize, 2usize);
    let key2 = CompactMlweKey::keygen_3custodian(k2, &SeedSource::FixedForBenchmark(b"cmlwe-window"));
    let mut w_e0 = vec![0i8; k2 * n2];
    for j in 0..n2 {
        w_e0[j] = 1;
    }
    let hints2 = CompactWeightHint::precompute_3custodian(&key2, &w_e0, k2, n2);
    let span = ((Q_PT6 - 1) / 2 / DELTA_PT6) as i64;
    let probes = [DEC_MSG_MIN, DEC_MSG_MAX, DEC_MSG_MIN - span + 1, DEC_MSG_MAX + span - 2];
    let mut x2 = vec![0i64; t2 * k2];
    for (i, &v) in probes.iter().enumerate() {
        x2[i * k2] = v;
    }
    let sh2: Vec<[i64; 3]> = x2.iter().map(|&v| random_shares(&mut rng, v)).collect();
    let ct2 = key2.encrypt_3custodian_shares(&sh2, t2, &OS).unwrap();
    let settled2 = settle_compact(&ct2, &w_e0, t2, n2, &[0x22u8; 32]);
    let dec2 = ct2.distributed_decrypt_active_rows_3pc(&hints2, &settled2, n2, &OS).expect("own token");
    let got: Vec<i64> = (0..t2).map(|i| sum_shares_p61(dec2[i * n2])).collect();
    assert_eq!(got[0], DEC_MSG_MIN);
    assert_eq!(got[1], DEC_MSG_MAX);
    assert_ne!(got[2], probes[2]);
    assert_ne!(got[3], probes[3]);
    let _ = RING_N_PT;
}

/// #falsifier H2 (Compact-MLWE): a settlement token decrypts only the ciphertext and weight it settled. Tokens for
/// another ciphertext, for this ciphertext with a nonzero padding row (a true statement, same active rows), for
/// a different weight, or for a different output width are refused before any custodian work.
#[test]
fn rejects_compact_settled_token_refuses_foreign_ciphertext_padding_and_weight() {
    let mut rng = SplitMix64::new(0x5E77);
    let (t_tok, k, n) = (6usize, 128usize, 64usize);
    let key = CompactMlweKey::keygen_3custodian(k, &SeedSource::FixedForBenchmark(b"cmlwe-h2"));
    let w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let hints = CompactWeightHint::precompute_3custodian(&key, &w, k, n);
    let x1: Vec<i64> = (0..t_tok * k).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let x2: Vec<i64> = (0..t_tok * k).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let ct1 = key.encrypt_3custodian_shares(&x1.iter().map(|&v| random_shares(&mut rng, v)).collect::<Vec<_>>(), t_tok, &OS).unwrap();
    let ct2 = key.encrypt_3custodian_shares(&x2.iter().map(|&v| random_shares(&mut rng, v)).collect::<Vec<_>>(), t_tok, &OS).unwrap();
    let ctx = [0x9Au8; 32];
    let (tok1, tok2) = (settle_compact(&ct1, &w, t_tok + 2, n, &ctx), settle_compact(&ct2, &w, t_tok, n, &ctx));

    let dec = ct1.distributed_decrypt_active_rows_3pc(&hints, &tok1, n, &OS).expect("own token decrypts");
    for (idx, sh) in dec.iter().enumerate() {
        let want: i64 = (0..k).map(|l| x1[(idx / n) * k + l] * w[l * n + idx % n] as i64).sum();
        assert_eq!(sum_shares_p61(*sh), want);
    }
    assert!(ct2.distributed_decrypt_active_rows_3pc(&hints, &tok2, n, &OS).is_ok());
    assert_eq!(ct2.distributed_decrypt_active_rows_3pc(&hints, &tok1, n, &OS).err(), Some(SettlementMismatch::Ciphertext));
    assert_eq!(ct1.distributed_decrypt_active_rows_3pc(&hints, &tok2, n, &OS).err(), Some(SettlementMismatch::Ciphertext));

    // Same active rows, one nonzero padding row: a true settlement, but not of this ciphertext.
    let mut b_pad = ct1.centered_padded(t_tok + 1);
    b_pad[t_tok * k + 3] = 1;
    let y_pad = int_gemm(&b_pad, &w, t_tok + 1, k, n);
    let tok_pad = settle_integer_gemm(&b_pad, &w, &y_pad, t_tok + 1, k, n, Q_PT6 / 2, &ctx).expect("true statement settles");
    assert_eq!(&tok_pad.value()[..t_tok * n], &tok1.value()[..t_tok * n]);
    assert_eq!(ct1.distributed_decrypt_active_rows_3pc(&hints, &tok_pad, n, &OS).err(), Some(SettlementMismatch::Ciphertext));

    // Hints from a different weight, and a token whose operand range is not the `Q_PT6` ciphertext range.
    let w_other: Vec<i8> = w.iter().map(|&v| v.saturating_add(1).min(127)).collect();
    let hints_other = CompactWeightHint::precompute_3custodian(&key, &w_other, k, n);
    assert_eq!(ct1.distributed_decrypt_active_rows_3pc(&hints_other, &tok1, n, &OS).err(), Some(SettlementMismatch::Weight));
    let b1 = ct1.centered_padded(t_tok);
    let y1 = int_gemm(&b1, &w, t_tok, k, n);
    let tok_wide = settle_integer_gemm(&b1, &w, &y1, t_tok, k, n, Q_PT6, &ctx).expect("wider range settles");
    assert_eq!(ct1.distributed_decrypt_active_rows_3pc(&hints, &tok_wide, n, &OS).err(), Some(SettlementMismatch::Shape));
    // A token for the first `n - 1` output columns.
    let w_narrow: Vec<i8> = (0..k).flat_map(|l| w[l * n..l * n + n - 1].to_vec()).collect();
    let tok_narrow = settle_compact(&ct1, &w_narrow, t_tok, n - 1, &ctx);
    assert_eq!(ct1.distributed_decrypt_active_rows_3pc(&hints, &tok_narrow, n, &OS).err(), Some(SettlementMismatch::Shape));
}

/// #falsifier H2 (Tier-1 and Tier-2): a settlement token decrypts only the ciphertext and weight it settled, for the
/// single-key and 3-custodian Tier-1 paths and the Tier-2 `p61` path. Foreign ciphertext, foreign weight, a true
/// statement with a nonzero padding row and a narrower weight are all refused before any key work. (A Tier-2
/// decrypt takes `Settled<Vec<u64>>`, which only the `p61` settlement issues, so an integer token does not type-check.)
#[test]
fn rejects_tier1_tier2_settled_token_refuses_foreign_ciphertext_weight_and_padding() {
    let mut rng = SplitMix64::new(0x71E1);
    let ctx = SubringPt6Ctx::new();
    let keys = keygen_pt6_3custodian(&ctx, &SeedSource::FixedForBenchmark(b"tier1-h2"));
    let sk = keygen_pt6(&ctx, &SeedSource::FixedForBenchmark(b"tier1-h2-single"));
    let (b_tok, k, n) = (8usize, 32usize, 16usize);
    let rows = b_tok + RING_N_PT;
    let w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let m1: Vec<i64> = (0..b_tok * k).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let sh1: Vec<[i64; 3]> = m1.iter().map(|&v| random_shares(&mut rng, v)).collect();
    let sh2: Vec<[i64; 3]> = m1.iter().map(|&v| random_shares(&mut rng, -v)).collect();
    let ct1 = SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &sh1, b_tok, k, &OS).unwrap();
    let ct2 = SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &sh2, b_tok, k, &OS).unwrap();
    let cx = [0x7Eu8; 32];
    let settle = |ct: &SeededPt6ActCt, w: &[i8], rows: usize| {
        let a = ct.stacked_centered(rows);
        let y = exact_int_gemm(&a, w, rows, k, n);
        settle_integer_gemm(&a, w, &y, rows, k, n, Q_PT6 / 2, &cx).expect("honest product settles")
    };
    let (tok1, tok2) = (settle(&ct1, &w, rows + 3), settle(&ct2, &w, rows));
    let dec = ct1.distributed_decrypt_6planes_3pc(&ctx, &keys, &tok1, &w, &OS).expect("own token decrypts");
    for (idx, s) in dec.iter().enumerate() {
        let want: i64 = (0..k).map(|l| m1[(idx / n) * k + l] * w[l * n + idx % n] as i64).sum();
        assert_eq!(sum_shares_p61(*s), want);
    }
    assert!(ct2.distributed_decrypt_6planes_3pc(&ctx, &keys, &tok2, &w, &OS).is_ok());
    assert_eq!(ct2.distributed_decrypt_6planes_3pc(&ctx, &keys, &tok1, &w, &OS).err(), Some(SettlementMismatch::Ciphertext));
    assert_eq!(ct1.distributed_decrypt_6planes_3pc(&ctx, &keys, &tok2, &w, &OS).err(), Some(SettlementMismatch::Ciphertext));
    assert_eq!(ct1.decrypt_6planes(&ctx, &sk, &tok2, &w).err(), Some(SettlementMismatch::Ciphertext));

    // A true settlement of ct1's operand plus one nonzero padding row: same B and A rows, not this ciphertext.
    let mut a_pad = ct1.stacked_centered(rows + 1);
    a_pad[rows * k] = 5;
    let y_pad = exact_int_gemm(&a_pad, &w, rows + 1, k, n);
    let tok_pad = settle_integer_gemm(&a_pad, &w, &y_pad, rows + 1, k, n, Q_PT6 / 2, &cx).expect("true statement settles");
    assert_eq!(&tok_pad.value()[..rows * n], &tok1.value()[..rows * n]);
    assert_eq!(ct1.distributed_decrypt_6planes_3pc(&ctx, &keys, &tok_pad, &w, &OS).err(), Some(SettlementMismatch::Ciphertext));

    // The settled weight must be the one the caller decrypts under; shapes must match.
    let w_other: Vec<i8> = w.iter().map(|&v| if v == 127 { 126 } else { v + 1 }).collect();
    assert_eq!(ct1.distributed_decrypt_6planes_3pc(&ctx, &keys, &tok1, &w_other, &OS).err(), Some(SettlementMismatch::Weight));
    assert_eq!(ct1.decrypt_6planes(&ctx, &sk, &tok1, &w_other).err(), Some(SettlementMismatch::Weight));
    assert_eq!(ct1.distributed_decrypt_6planes_3pc(&ctx, &keys, &tok1, &w[..k * (n - 1)], &OS).err(), Some(SettlementMismatch::Shape));
    let tok_short = settle(&ct1, &w, rows);
    let a_short = tok_short.statement().a_digest;
    assert_ne!(a_short, tok1.statement().a_digest, "padding is part of the statement");

    // Tier-2: a `p61` token for ct_a refuses ct_b and a foreign weight.
    let rctx = RingCtx::new();
    let rsk = keygen_filtered(&rctx, &SeedSource::FixedForBenchmark(b"tier2-h2"));
    let (bt, kr, nr) = (4usize, 8usize, 8usize);
    let wr: Vec<i8> = (0..kr * nr).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
    let ma: Vec<i64> = (0..bt * kr).map(|_| ((rng.next_u64() % 255) as i64) - 127).collect();
    let cta = SeededActCt::encrypt(&rctx, &rsk, &ma, bt, kr, 1u64 << 30, &OS);
    let ctb = SeededActCt::encrypt(&rctx, &rsk, &ma, bt, kr, 1u64 << 30, &OS);
    let settle_r = |ct: &SeededActCt| {
        let (xq, rp) = ct.expand_stacked(8);
        let cq: Vec<u64> = (0..rp * nr)
            .map(|idx| {
                let s: i128 = (0..kr).map(|l| xq[(idx / nr) * kr + l] as i128 * wr[l * nr + idx % nr] as i128).sum();
                s.rem_euclid(P61 as i128) as u64
            })
            .collect();
        settle_gemm_mod_p61(&xq, &wr, &cq, rp, kr, nr, &cx).expect("honest product settles")
    };
    let (ra, rb) = (settle_r(&cta), settle_r(&ctb));
    let (dec_a, _) = cta.decrypt(&rctx, &rsk, &ra, &wr).expect("own token decrypts");
    assert_eq!(dec_a[3], (0..kr).map(|l| ma[l] * wr[l * nr + 3] as i64).sum::<i64>());
    assert_eq!(cta.decrypt(&rctx, &rsk, &rb, &wr).err(), Some(SettlementMismatch::Ciphertext));
    let wr_other: Vec<i8> = wr.iter().map(|&v| if v == 127 { 126 } else { v + 1 }).collect();
    assert_eq!(cta.decrypt(&rctx, &rsk, &ra, &wr_other).err(), Some(SettlementMismatch::Weight));
}

/// The stacked-`H` cheater mines its own `A = B = 0` job. Its winning proof is valid under its own root, so a verifier
/// that checks only the root (`verify_winning_tile`) accepts it. The registered-weight verifier rejects it: the
/// opened block's rank is 0 and its `B` strip is not a strip of the registered randomized `W S`, and no opening the
/// cheater can build changes that. The honest miner's proof (mined on `W S`) passes both. For a job that zeroes one
/// strip of `W S`, a proof on that strip fails the registry and a proof on an intact strip passes (fixed coordinates at
/// `target = u64::MAX`; this part does not mine).
#[test]
fn stacked_cheater_proof_rejected_by_registered_weight() {
    use dark_pouw::weight_binding::{verify_winning_tile_registered, WeightOpening, WeightTree};
    let d = Dims { m: 64, k: 96, n: 128, r: 32 };
    let crt = Crt::new();
    let mut rng = SplitMix64::new(0x5eed);
    let a: Vec<u64> = (0..d.m * d.k).map(|_| rng.next_p61()).collect();
    let w: Vec<u64> = (0..d.k * d.n).map(|_| rng.next_p61()).collect();
    let (a_planes, w_planes) = (slice_planes(&a, &crt), slice_planes(&w, &crt));
    let primes = primes18();
    let wtree = WeightTree::commit(d.k, d.n, d.r, &primes, &w_planes);
    let registered = wtree.record.clone();
    let target = u64::MAX / 4;
    let dm = DigestMode::TurboShake256;

    // Honest.
    let job = Job::commit(d, primes.clone(), a_planes.clone(), w_planes.clone());
    let h = Header { sigma: [0x11; 32], eta: 7, root: job.root() };
    let (_, st, _) = mine_plane_honest(&job, &h, 0, TranscriptMode::ProductTile, dm, target, true);
    let (i, l, j, su, sv) = st.best_at;
    let pf = prove_winning_tile(&job, &h, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
    let opening = wtree.open(&pf);
    assert!(verify_winning_tile(&h, &d, &job.primes, &pf, dm, target));
    assert!(verify_winning_tile_registered(&h, &d, &job.primes, &pf, dm, target, &registered, &opening));

    // Stacked cheater on its own zero job.
    let zero = |rows: usize, cols: usize| vec![vec![0u8; rows * cols]; primes.len()];
    let zjob = Job::commit(d, primes.clone(), zero(d.m, d.k), zero(d.k, d.n));
    let hz = Header { sigma: [0x11; 32], eta: 7, root: zjob.root() };
    let stz = solve_plane_stacked_cheater(&d, &primes[0], &hz, 0, TranscriptMode::ProductTile, dm, target, true);
    assert!(stz.winners > 0);
    let (i, l, j, su, sv) = stz.best_at;
    let pfz = prove_winning_tile(&zjob, &hz, 0, i as usize, l as usize, j as usize, su as usize, sv as usize);
    assert!(verify_winning_tile(&hz, &d, &primes, &pfz, dm, target), "a root-only verifier accepts the cheater");
    let own = WeightTree::commit(d.k, d.n, d.r, &primes, &zero(d.k, d.n)).open(&pfz);
    assert!(!verify_winning_tile_registered(&hz, &d, &primes, &pfz, dm, target, &registered, &own));
    assert!(!verify_winning_tile_registered(&hz, &d, &primes, &pfz, dm, target, &registered, &opening));
    // The registry record also pins the plane primes and the dims.
    let mut other = registered.clone();
    other.primes[0] += 2;
    assert!(!verify_winning_tile_registered(&h, &d, &job.primes, &pf, dm, target, &other, &opening));
    assert!(!verify_winning_tile_registered(&h, &d, &job.primes, &pf, dm, target, &registered, &WeightOpening { strips: vec![], paths: vec![] }));

    // Zeroing one B strip of the registered weight: a win on that strip is rejected, wins on intact strips are accepted.
    let (zl, zj, zsv) = (1usize, 2usize, 1usize);
    let mut w_cut = w_planes.clone();
    for row in 0..d.r {
        let off = (zl * d.r + row) * d.n + zj * d.r + zsv * SUB_R;
        w_cut[0][off..off + SUB_R].fill(0);
    }
    let cjob = Job::commit(d, primes.clone(), a_planes, w_cut);
    let hc = Header { sigma: [0x12; 32], eta: 1, root: cjob.root() };
    // Openings come from the registered weight's tree, the only tree whose root the registry holds.
    let on_cut = prove_winning_tile(&cjob, &hc, 0, 0, zl, zj, 0, zsv);
    let intact = prove_winning_tile(&cjob, &hc, 0, 0, 0, 0, 0, 0);
    assert!(!verify_winning_tile_registered(&hc, &d, &primes, &on_cut, dm, u64::MAX, &registered, &wtree.open(&on_cut)));
    assert!(verify_winning_tile_registered(&hc, &d, &primes, &intact, dm, u64::MAX, &registered, &wtree.open(&intact)));
}

/// The reassociated honest miner (`X W + (X F_L) F_R`, no dense `B'`) produces the honest transcript bit for bit:
/// same `C'`, same best ticket, coordinates and winner count, in both transcript modes and at a short last row tile.
#[test]
fn reassociated_honest_miner_equals_honest_bit_for_bit() {
    let crt = Crt::new();
    for d in [Dims { m: 64, k: 96, n: 128, r: 32 }, Dims { m: 48, k: 96, n: 128, r: 32 }, Dims { m: 16, k: 128, n: 128, r: 64 }] {
        let mut rng = SplitMix64::new(0xa55 ^ d.m as u64);
        let a: Vec<u64> = (0..d.m * d.k).map(|_| rng.next_p61()).collect();
        let b: Vec<u64> = (0..d.k * d.n).map(|_| rng.next_p61()).collect();
        let job = Job::commit(d, primes18(), slice_planes(&a, &crt), slice_planes(&b, &crt));
        let h = Header { sigma: [0x21; 32], eta: 3, root: job.root() };
        for tm in [TranscriptMode::ProductTile, TranscriptMode::RunningSum] {
            for t in [0usize, 7] {
                let (c1, s1, _) = mine_plane_honest(&job, &h, t, tm, DigestMode::TurboShake256, u64::MAX / 8, true);
                let (c2, s2, _) = mine_plane_honest_reassoc(&job, &h, t, tm, DigestMode::TurboShake256, u64::MAX / 8, true);
                assert_eq!(s1, s2, "{d:?} {tm:?} plane {t}");
                assert_eq!(c1, c2, "{d:?} {tm:?} plane {t}");
                let (c3, _, _) = mine_plane_honest_reassoc(&job, &h, t, tm, DigestMode::TurboShake256, 0, false);
                assert_eq!(denoise_plane_honest(&job, &h, t, c3), bare_plane(&job, t));
            }
        }
    }
}

/// Real multi-process restart test: every encryption key struct (`Pt6SecretKey`, `Pt6CustodianKeys`,
/// `CompactMlweKey`, `Mlwe5Key`, `FlexBaseKey`, `c127_ctct_lora::SecretKey`, `ring_fhe::SecretKey`,
/// `TmClientKey`) persists its on-disk `RowLedger` across an actual OS process restart, so restarting
/// never resets `SAMPLE_CAP`.
#[test]
fn all_key_structs_persist_sample_cap_across_process_restart() {
    use dark_pouw::bonsai_ternary_pouw::{IntWeight, Mlwe5Key, Dec5Plan, SAMPLE_CAP5};
    use dark_pouw::c127_ctct_lora::{C127Ring, Chain, SecretKey as C127Sk, C127_SAMPLE_CAP};
    use dark_pouw::private_finetune::{plan_base_round, FlexBaseKey, SecurityProfile};
    use dark_pouw::ring_fhe::{keygen_filtered, RingCtx, SeededActCt, RLWE_SAMPLE_CAP};
    use dark_pouw::subring_ct_pt::{
        keygen_pt6, keygen_pt6_3custodian, keygen_pt6_share, PT6_JOINT_KEY_ROW_CAP, PT6_SINGLE_KEY_ROW_CAP,
    };
    use hfhss_benches::row_ledger::set_state_dir;
    use hfhss_benches::{TmHssHeadState, TmRng, GDN_DIM, TM_SECRET_ROW_CAP};

    const TEST: &str = "all_key_structs_persist_sample_cap_across_process_restart";
    const PHASE: &str = "HFHSS_ALL_KEYS_LEDGER_PHASE";
    const DIR_ENV: &str = "HFHSS_ALL_KEYS_LEDGER_DIR";

    if let Ok(phase) = std::env::var(PHASE) {
        let dir = std::path::PathBuf::from(std::env::var(DIR_ENV).expect("ledger dir env"));
        set_state_dir(&dir).expect("set_state_dir");
        let fixed = SeedSource::FixedForBenchmark(b"restart-persistence-all-keys-v1");

        // 1 & 2. Pt6SecretKey (single + share) & Pt6CustodianKeys
        let pt6_ctx = SubringPt6Ctx::new();
        let pt6_single = keygen_pt6(&pt6_ctx, &fixed);
        let pt6_share = keygen_pt6_share(&pt6_ctx, 1, &[0x33u8; 32]);
        let pt6_joint = keygen_pt6_3custodian(&pt6_ctx, &fixed);
        assert!(pt6_single.is_durable() && pt6_share.is_durable() && pt6_joint.is_durable());

        // 3. CompactMlweKey
        let cmlwe = CompactMlweKey::keygen_3custodian(4, &fixed);
        assert!(cmlwe.is_durable());

        // 4. Mlwe5Key
        let mlwe5 = Mlwe5Key::keygen_3custodian(4, &fixed);
        assert!(mlwe5.is_durable());

        // 5. FlexBaseKey
        let fparams = SecurityProfile::Everyday80.base_params(1);
        let flex = FlexBaseKey::keygen_3custodian(4, fparams, &fixed);
        assert!(flex.is_durable());

        // 6. c127_ctct_lora::SecretKey
        let ring = C127Ring::with_chain(64, &Chain::rns30(64, 2, 1));
        let c127 = C127Sk::keygen_with_tag(&ring, 7, &fixed);
        assert!(c127.is_durable());

        // 7. ring_fhe::SecretKey
        let rctx = RingCtx::new();
        let rfhe = keygen_filtered(&rctx, &fixed);
        assert!(rfhe.is_durable());

        // 8. TmClientKey (benches)
        let s0 = vec![0i64; GDN_DIM * GDN_DIM];
        let (tm_key, _) = TmHssHeadState::enroll(&s0, &mut TmRng::from_secret_seed([0x7au8; 32]));
        assert!(tm_key.is_durable());

        let msg_i8 = vec![1i8; 8];
        let msg_sh = vec![[1i64, 0, 0]; 8];
        let msg_sh128 = vec![[1i128, 0, 0]; 8];
        let w = IntWeight::from_ternary("t", &[1i8; 4 * 128], &[1.0f32; 4], 4, 128, 1);
        let plan5 = Dec5Plan::for_weight(&w, 8);
        let mut w4 = IntWeight::from_ternary("t4", &[1i8; 4 * 128], &[1.0f32; 4], 4, 128, 1);
        w4.k = 4;
        w4.n = 4;
        w4.w = vec![1i8; 16];
        w4.col_l1_max = 4;
        w4.col_l2sq_max = 4;
        let plan_flex = plan_base_round(&fparams, &w4, 8).unwrap();

        match phase.as_str() {
            "first" => {
                SeededPt6ActCt::encrypt(&pt6_ctx, &pt6_single, &msg_i8, 2, 4, &OS).unwrap();
                SeededPt6ActCt::encrypt(&pt6_ctx, &pt6_share, &msg_i8, 2, 4, &OS).unwrap();
                SeededPt6ActCt::encrypt_3custodian_shares(&pt6_ctx, &pt6_joint, &msg_sh, 2, 4, &OS).unwrap();
                cmlwe.encrypt_3custodian_shares(&msg_sh, 2, &OS).unwrap();
                mlwe5.encrypt_3custodian_shares(&msg_sh128, 2, &plan5.jr, &OS).unwrap();
                flex.encrypt_3custodian(&msg_i8, 2, &plan_flex, &OS).unwrap();
                c127.charge_samples(C127_SAMPLE_CAP).unwrap();
                SeededActCt::try_encrypt(&rctx, &rfhe, &[1i64; 8], 2, 4, 1 << 20, &OS).unwrap();
                let mut trng = TmRng::from_os_entropy();
                tm_key.encrypt(&[1i64; GDN_DIM], &mut trng).unwrap();
                assert_eq!(pt6_single.rows_used(), 8);
                assert_eq!(pt6_share.rows_used(), 8);
                assert_eq!(pt6_joint.rows_used(), 8);
                assert_eq!(cmlwe.rows_used(), 2);
                assert_eq!(mlwe5.rows_used(), 2);
                assert_eq!(flex.rows_used(), 2);
                assert_eq!(c127.samples_used(), C127_SAMPLE_CAP);
                assert_eq!(rfhe.rows_used(), 8);
                assert_eq!(tm_key.rows_used(), GDN_DIM as u64);
                assert!(PT6_SINGLE_KEY_ROW_CAP > 8 && PT6_JOINT_KEY_ROW_CAP > 8);
                assert!(SAMPLE_CAP > 2 && SAMPLE_CAP5 > 2 && RLWE_SAMPLE_CAP > 8 && TM_SECRET_ROW_CAP > GDN_DIM as u64);
            }
            "second" => {
                // After OS process restart, EVERY key struct reads back its exact persisted count (never reset to 0)!
                assert_eq!(pt6_single.rows_used(), 8, "Pt6SecretKey reset across restart");
                assert_eq!(pt6_share.rows_used(), 8, "Pt6SecretKey share reset across restart");
                assert_eq!(pt6_joint.rows_used(), 8, "Pt6CustodianKeys reset across restart");
                assert_eq!(cmlwe.rows_used(), 2, "CompactMlweKey reset across restart");
                assert_eq!(mlwe5.rows_used(), 2, "Mlwe5Key reset across restart");
                assert_eq!(flex.rows_used(), 2, "FlexBaseKey reset across restart");
                assert_eq!(c127.samples_used(), C127_SAMPLE_CAP, "c127 SecretKey reset across restart");
                assert!(c127.charge_samples(1).is_err(), "exhausted c127 SecretKey must refuse after restart");
                assert_eq!(rfhe.rows_used(), 8, "ring_fhe SecretKey reset across restart");
                assert_eq!(tm_key.rows_used(), GDN_DIM as u64, "TmClientKey reset across restart");
            }
            _ => panic!("unknown phase"),
        }
        return;
    }

    let suffix = u64::from_le_bytes(dark_pouw::xof::from_os_rng()[..8].try_into().unwrap());
    let dir = std::env::temp_dir().join(format!("all-keys-ledger-{suffix:x}"));
    std::fs::create_dir_all(&dir).unwrap();
    let run = |phase: &str| {
        std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", TEST])
            .env(DIR_ENV, &dir)
            .env(PHASE, phase)
            .status()
            .unwrap()
            .success()
    };
    let ok = run("first") && run("second");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(ok, "all key structs must persist RowLedger sample counts across OS process restarts");
}
