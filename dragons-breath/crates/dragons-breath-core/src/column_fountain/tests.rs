use super::*;

fn xof(tag: &str) -> Xof {
    Xof::new(&[b"column-fountain-test", tag.as_bytes()])
}

fn pts(n: usize) -> Vec<u32> {
    (1..=n as u32).collect()
}

fn encode(coeffs: &[u32], points: &[u32]) -> Vec<u32> {
    points.iter().map(|&a| eval_poly(coeffs, a)).collect()
}

#[test]
fn rs_corrects_random_erasures_and_errors_up_to_radius() {
    let mut x = xof("rs-random");
    for trial in 0..60 {
        let dim = 1 + x.below(12) as usize;
        let e = x.below(5) as usize;
        let n_full = dim + 2 * e + x.below(8) as usize;
        let all = pts(n_full + 3);
        let coeffs: Vec<u32> = (0..dim).map(|_| x.m31()).collect();
        // erase down to a random count >= dim + 2e
        let keep = dim + 2 * e + x.below((n_full - dim - 2 * e + 1) as u64) as usize;
        let mut idx: Vec<usize> = (0..all.len()).collect();
        for i in (1..idx.len()).rev() {
            idx.swap(i, x.below(i as u64 + 1) as usize);
        }
        idx.truncate(keep);
        idx.sort();
        let points: Vec<u32> = idx.iter().map(|&i| all[i]).collect();
        let mut values = encode(&coeffs, &points);
        let mut pos: Vec<usize> = (0..keep).collect();
        for i in (1..pos.len()).rev() {
            pos.swap(i, x.below(i as u64 + 1) as usize);
        }
        let mut wrong: Vec<usize> = pos[..e].to_vec();
        wrong.sort();
        for &p in &wrong {
            values[p] = fadd(values[p], 1 + x.below(P as u64 - 1) as u32);
        }
        let code = RsCode::new(&points, dim, e).unwrap();
        let dec = code.decode(&values).unwrap_or_else(|er| panic!("trial {trial}: {er:?}"));
        assert_eq!(dec.coefficients, coeffs, "trial {trial}");
        assert_eq!(dec.errors, wrong, "trial {trial}");
    }
}

#[test]
fn rs_rejects_over_radius_random_errors() {
    let mut x = xof("rs-over");
    let (dim, e) = (8usize, 3usize);
    let points = pts(dim + 2 * e);
    let code = RsCode::new(&points, dim, e).unwrap();
    for _ in 0..40 {
        let coeffs: Vec<u32> = (0..dim).map(|_| x.m31()).collect();
        let mut values = encode(&coeffs, &points);
        for v in values.iter_mut().take(e + 1) {
            *v = fadd(*v, x.m31_nonzero());
        }
        assert!(code.decode(&values).is_err());
    }
}

#[test]
fn rs_rejects_bad_shapes() {
    assert_eq!(RsCode::new(&[1, 2, 3], 2, 1).err(), Some(DecodeError::Shape));
    assert_eq!(RsCode::new(&[0, 2, 3, 4], 2, 1).err(), Some(DecodeError::ZeroPoint));
    assert_eq!(RsCode::new(&[1, 2, 2, 4], 2, 1).err(), Some(DecodeError::DuplicatePoint));
    let code = RsCode::new(&[1, 2, 3, 4], 2, 1).unwrap();
    assert_eq!(code.decode(&[1, 2, 3]).err(), Some(DecodeError::Shape));
    assert_eq!(code.decode(&[1, 2, 3, P]).err(), Some(DecodeError::Shape));
}

/// Two codewords at distance `2e + 1`, and a received word `e + 1` from the real one and `e` from
/// the other: bounded-distance decoding accepts the other and blames `e` honest workers.
fn over_radius_case(dim: usize, e: usize) -> (Vec<u32>, Vec<u32>, Vec<u32>) {
    let n = dim + 2 * e;
    let points = pts(n);
    // Polynomial vanishing at every point outside the first `2e + 1`, degree `dim - 1`.
    let mut other = vec![1u32];
    for &a in &points[2 * e + 1..] {
        let mut next = vec![0u32; other.len() + 1];
        for (i, &c) in other.iter().enumerate() {
            next[i] = fsub(next[i], fmul(c, a));
            next[i + 1] = fadd(next[i + 1], c);
        }
        other = next;
    }
    assert_eq!(other.len(), dim);
    let other_eval = encode(&other, &points);
    // The real codeword is zero: positions 0..=e are poisoned to `other`, the rest are honest.
    let received: Vec<u32> = (0..n).map(|i| if i <= e { other_eval[i] } else { 0 }).collect();
    (points, received, other)
}

#[test]
fn over_radius_miscorrection_blames_honest_workers() {
    for (dim, e) in [(4usize, 1usize), (12, 2), (32, 6)] {
        let (points, received, other) = over_radius_case(dim, e);
        let code = RsCode::new(&points, dim, e).unwrap();
        let dec = code.decode(&received).expect("within e of the other codeword");
        assert_eq!(dec.coefficients, other, "decoded the poisoners' codeword");
        assert_eq!(dec.errors.len(), e);
        // The real execution had e + 1 poisoners at positions 0..=e; the decoder blames the e
        // honest workers at positions e+1..=2e instead.
        assert!(dec.errors.iter().all(|&i| i > e && i <= 2 * e));
    }
}

fn keys(n: usize) -> (Vec<SigningKey>, BTreeMap<u32, VerifyingKey>) {
    let sks: Vec<SigningKey> = (0..n)
        .map(|i| {
            let mut seed = [0u8; 32];
            seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
            seed[31] = 0x7a;
            SigningKey::from_bytes(&seed)
        })
        .collect();
    let vks = sks.iter().enumerate().map(|(i, k)| (i as u32, k.verifying_key())).collect();
    (sks, vks)
}

struct Setup {
    fountain: ColumnFountain,
    responses: Vec<Mat>,
    clear: Mat,
}

fn strip_setup(k: usize, n_cols: usize, strips: usize, n: usize, rows: usize, tag: &str) -> Setup {
    let mut x = xof(tag);
    let w = Mat::rand(k, n_cols, &mut x);
    let q = Mat::rand(rows, k, &mut x);
    let fountain = ColumnFountain::new(k, n_cols, strips).unwrap();
    let responses =
        (0..n as u32).map(|t| ColumnFountain::respond(&fountain.strip_for(&w, t), &q)).collect();
    Setup { fountain, responses, clear: matmul(&q, &w) }
}

#[test]
fn strip_decode_recovers_clear_product_with_stragglers_and_poison() {
    let (strips, e, n) = (6usize, 2usize, 16usize);
    let mut s = strip_setup(24, 60, strips, n, 3, "strip");
    for t in [3usize, 9] {
        for v in s.responses[t].d.iter_mut() {
            *v = fadd(*v, 12345);
        }
    }
    let alive: Vec<usize> = (0..n).filter(|t| ![0usize, 5, 11, 14].contains(t)).collect();
    let tasks: Vec<u32> = alive.iter().map(|&t| t as u32).collect();
    let resp: Vec<&Mat> = alive.iter().map(|&t| &s.responses[t]).collect();
    let dec = s.fountain.decode(&tasks, &resp, e).unwrap();
    assert_eq!(dec.product, s.clear);
    let bad: Vec<u32> = dec.bad.iter().map(|b| b.task).collect();
    assert_eq!(bad, vec![3, 9]);
    let need = strips + 2 * e;
    assert!(matches!(
        s.fountain.decode(&tasks[..need - 1], &resp[..need - 1], e),
        Err(FountainError::Stall { .. })
    ));
    // one more poisoner than the budget cannot be corrected
    for t in [1usize, 2, 4] {
        for v in s.responses[t].d.iter_mut() {
            *v = fadd(*v, 777 + t as u32);
        }
    }
    let tasks: Vec<u32> = (0..need as u32).collect();
    let resp: Vec<&Mat> = tasks.iter().map(|&t| &s.responses[t as usize]).collect();
    assert!(s.fountain.decode(&tasks, &resp, e).is_err());
}

#[test]
fn single_column_poison_is_pinpointed_and_cert_verifies() {
    let (strips, e, n) = (4usize, 2usize, 10usize);
    let (sks, vks) = keys(n);
    let mut s = strip_setup(16, 32, strips, n, 2, "cert");
    let flat = 5; // row 0, column 5 of the 2 x 8 answer
    s.responses[7].d[flat] = fadd(s.responses[7].d[flat], 99);
    let tasks: Vec<u32> = (0..n as u32).collect();
    let resp: Vec<&Mat> = s.responses.iter().collect();
    let dec = s.fountain.decode(&tasks, &resp, e).unwrap();
    assert_eq!(dec.product, s.clear);
    assert_eq!(dec.bad, vec![Blame { task: 7, index: 7, flat }]);

    let ctx = query_context(1, &Mat::zeros(1, 1));
    let sd = [0u8; 32];
    let signed: Vec<SignedResponse> =
        (0..n).map(|t| SignedResponse::sign(t as u32, ctx, sd, &s.responses[t], &sks[t])).collect();
    let cert = SlashCert::new(strips, e, ctx, flat, 7, signed.clone());
    cert.verify(&vks).unwrap();
    assert!(cert.bytes() > n * 2 * 8 * 4);

    let mut c = cert.clone();
    c.accused_task = 2;
    assert_eq!(c.verify(&vks), Err(CertError::NotBlamed));
    let mut c = cert.clone();
    c.column = 4;
    assert_eq!(c.verify(&vks), Err(CertError::NotBlamed));
    let mut c = cert.clone();
    c.responses[0].values[flat] = fadd(c.responses[0].values[flat], 1);
    assert_eq!(c.verify(&vks), Err(CertError::Signature));
    let mut c = cert.clone();
    c.responses[7] = SignedResponse::sign(7, ctx, sd, &s.responses[7], &sks[3]);
    assert_eq!(c.verify(&vks), Err(CertError::Signature));
    let mut only = vks.clone();
    only.remove(&4);
    assert_eq!(cert.verify(&only), Err(CertError::UnknownWorker));
    let mut c = cert.clone();
    c.context = [9; 32];
    assert_eq!(c.verify(&vks), Err(CertError::Context));
    let mut c = cert.clone();
    c.responses.truncate(strips + 2 * e - 1);
    assert_eq!(c.verify(&vks), Err(CertError::Shape));
    assert_eq!(signed[3], SignedResponse::sign(3, ctx, sd, &s.responses[3], &sks[3]));
}

#[test]
fn cert_over_radius_can_blame_an_honest_worker() {
    let (dim, e) = (4usize, 1usize);
    let (points, received, _other) = over_radius_case(dim, e);
    let n = points.len();
    let (sks, vks) = keys(n);
    let ctx = [1u8; 32];
    let sd = [0u8; 32];
    // Task i evaluates at point i + 1, matching `pts`.
    let signed: Vec<SignedResponse> = (0..n)
        .map(|t| {
            SignedResponse::sign(t as u32, ctx, sd, &Mat::from_vec(1, 1, vec![received[t]]), &sks[t])
        })
        .collect();
    // Workers 0..=e poisoned (e + 1 > budget); worker e + 1 answered the true value.
    let cert = SlashCert::new(dim, e, ctx, 0, (e + 1) as u32, signed);
    assert_eq!(cert.verify(&vks), Ok(()));
}

#[test]
fn inner_k_recovers_with_errors_and_hides_x_from_t_queries() {
    let (k, n_cols, ks, t, e) = (24usize, 10usize, 3usize, 2usize, 1usize);
    let plan = InnerK::new(k, n_cols, ks, t).unwrap();
    let n = plan.dim() + 2 * e + 2;
    let mut x = xof("inner");
    let w = Mat::rand(k, n_cols, &mut x);
    let q = Mat::rand(2, k, &mut x);
    let masks = plan.masks(2, b"seed");
    let mut answers: Vec<Mat> = (0..n as u32)
        .map(|z| InnerK::respond(&plan.shard_for(&w, z), &plan.query_for(&q, &masks, z)))
        .collect();
    assert_eq!(plan.shard_for(&w, 0).d.len() * ks, w.d.len());
    for v in answers[4].d.iter_mut() {
        *v = fadd(*v, 5);
    }
    let tasks: Vec<u32> = (0..n as u32).filter(|&z| z != 1 && z != 6).collect();
    let resp: Vec<&Mat> = tasks.iter().map(|&z| &answers[z as usize]).collect();
    let dec = plan.decode(&tasks, &resp, e).unwrap();
    assert_eq!(dec.product, matmul(&q, &w));
    assert_eq!(dec.bad.iter().map(|b| b.task).collect::<Vec<_>>(), vec![4]);
    assert!(plan.decode(&tasks[..3], &resp[..3], e).is_err());

    // Any t queries leak nothing about x; t + 1 queries do.
    assert_eq!(plan.leak_dims(&[5]), 0);
    for a in 0..8u32 {
        for b in a + 1..8 {
            assert_eq!(plan.leak_dims(&[a, b]), 0);
        }
    }
    assert!(plan.leak_dims(&[0, 1, 2]) > 0);
}

#[test]
fn inner_k_queries_are_masked() {
    let plan = InnerK::new(8, 4, 2, 1).unwrap();
    let masks = plan.masks(1, b"m");
    let zero = Mat::zeros(1, 8);
    for z in 0..5 {
        assert_ne!(plan.query_for(&zero, &masks, z), Mat::zeros(1, 4));
    }
}

#[test]
fn profile_reports_strip_and_inner_k() {
    let p = Profile { k: 5120, n_cols: 17408, b: 32, t: 2, n: 80, e: 8 };
    let s = p.strip();
    assert_eq!(s.weight_bytes, 4 * 5120 * 544);
    assert_eq!(s.needed, 48);
    assert!((s.return_needed - 1.5).abs() < 1e-12);
    assert!((s.return_offered - 2.5).abs() < 1e-12);
    let small = Profile { k: 576, n_cols: 1536, b: 12, t: 2, n: 24, e: 2 };
    assert_eq!(small.strip().weight_bytes, 4 * 576 * 128);
    let q = Profile { k: 5120, n_cols: 17408, b: 16, t: 0, n: 64, e: 0 };
    let i = q.inner_k();
    assert_eq!(i.needed, 31);
    assert_eq!(i.return_needed, 31.0);
    assert_eq!(i.weight_bytes, 4 * 320 * 17408);
    assert_eq!(i.upload_offered, 4.0);
}

#[test]
fn srpm3_obs1_colluding_precommit_forgery_fails_1000_of_1000() {
    let (k, strips, width) = (16usize, 6usize, 4usize);
    let n_cols = strips * width;
    let n_resp = strips + 2; // 8 responders: 2 Obs. 1 colluders (0, 1) + 6 honest (2..8)
    let (sks, _vks) = keys(n_resp);
    let mut rng = xof("srpm3-obs1-1000");
    let w = Mat::rand(k, n_cols, &mut rng);
    let fountain = ColumnFountain::new(k, n_cols, strips).unwrap();
    let coded_strips: Vec<Mat> = (0..n_resp as u32).map(|t| fountain.strip_for(&w, t)).collect();
    let spark = StripSparkHint::new(&w, &fountain, &[0x33u8; 32]);

    let pts_all: Vec<u32> = (0..n_resp as u32).map(task_point).collect();
    let first_b = &pts_all[..strips];

    let mut naive_forged_accepted = 0usize;
    let mut postcommit_gammas_accepted_forgery = 0usize;
    let mut postcommit_freivalds_accepted_forgery = 0usize;

    for trial in 0..1000u64 {
        let q = Mat::rand(2, k, &mut rng);
        let clear = matmul(&q, &w);
        let ctx = query_context(trial, &q);

        // Colluders target a pre-commitment check point `gamma_0` outside `pts_all`.
        let gamma_0 = (n_resp as u32) + 5 + (trial as u32 % 1000);
        // Construct monic degree `B - 1` polynomial `P(X) = (X - gamma_0) * prod_{i=2}^{B-1} (X - beta_i)`
        // vanishing on all `B - 2` honest interpolation workers `2..B` AND at `gamma_0`!
        let mut poly = vec![fsub(0, gamma_0), 1u32];
        for &beta_i in &pts_all[2..strips] {
            let mut next = vec![0u32; poly.len() + 1];
            for (deg, &c) in poly.iter().enumerate() {
                next[deg] = fsub(next[deg], fmul(c, beta_i));
                next[deg + 1] = fadd(next[deg + 1], c);
            }
            poly = next;
        }
        assert_eq!(poly.len(), strips);
        assert_eq!(eval_poly(&poly, gamma_0), 0);

        let err_amp = rng.m31_nonzero();
        let mut responses_mat: Vec<Mat> = coded_strips
            .iter()
            .map(|cs| ColumnFountain::respond(cs, &q))
            .collect();

        // Only colluding workers 0 and 1 deviate (`P(beta_i) == 0` on `2..strips`).
        for u in 0..2 {
            let delta = fmul(err_amp, eval_poly(&poly, pts_all[u]));
            assert_ne!(delta, 0);
            for v in responses_mat[u].d.iter_mut() {
                *v = fadd(*v, delta);
            }
        }

        // Confirm naive pre-committed check at `gamma_0` is 100% fooled!
        let lam_0 = lagrange_eval_weights(first_b, gamma_0);
        let want_g0 = matmul(&q, &fountain.strip_at_point(&w, gamma_0));
        let mut got_g0 = Mat::zeros(2, width);
        for u in 0..strips {
            got_g0.axpy(lam_0[u], &responses_mat[u]);
        }
        if got_g0 == want_g0 {
            naive_forged_accepted += 1;
        }

        let signed: Vec<SignedResponse> = (0..n_resp)
            .map(|t| {
                SignedResponse::sign(
                    t as u32,
                    ctx,
                    strip_digest(&coded_strips[t]),
                    &responses_mat[t],
                    &sks[t],
                )
            })
            .collect();

        // 1. Direct `SRPM3 Remark 2` post-commitment 2-gamma verification:
        let mut ent = [0u8; 32];
        ent[..8].copy_from_slice(&trial.to_le_bytes());
        let dec_gamma = fountain
            .verify_srpm3_postcommit_gammas(&q, &w, &ctx, &ent, &signed)
            .expect("6 honest >= 6 strips decodes exact qW");
        if dec_gamma.product != clear {
            postcommit_gammas_accepted_forgery += 1;
        }
        assert_eq!(
            dec_gamma.bad.iter().map(|b| b.task).collect::<Vec<_>>(),
            vec![0, 1],
            "trial {trial}: exact colluders [0, 1] must be convicted, 0 honest framed"
        );

        // 2. Precomputed `StripSparkHint` post-commitment 2-probe Freivalds verification:
        let dec_fv = fountain
            .decode_postcommit_freivalds(&q, &spark, &ctx, &ent, &signed)
            .expect("6 honest >= 6 strips decodes exact qW");
        if dec_fv.product != clear {
            postcommit_freivalds_accepted_forgery += 1;
        }
        assert_eq!(
            dec_fv.bad.iter().map(|b| b.task).collect::<Vec<_>>(),
            vec![0, 1],
            "trial {trial}: StripSparkHint must convict exact [0, 1] with 0 honest framed"
        );
    }

    assert_eq!(naive_forged_accepted, 1000, "sanity: Obs. 1 must fool pre-commit gamma 100%");
    assert_eq!(postcommit_gammas_accepted_forgery, 0, "0/1000 Obs. 1 forgeries may survive");
    assert_eq!(postcommit_freivalds_accepted_forgery, 0, "0/1000 Obs. 1 forgeries may survive");
}

#[test]
fn postcommit_freivalds_frames_zero_honest_when_e_plus_1_lie_and_decodes_2x_beyond_singleton() {
    // 1. Exact `over_radius_case` (`a = e + 1` coordinated poisoners that framed `e` honest workers in RS!):
    for (strips, e) in [(4usize, 1usize), (12, 3), (32, 6)] {
        let n_resp = strips + 2 * e + 1; // `strips + e` honest + `e + 1` coordinated liars
        let (sks, vks) = keys(n_resp);
        let mut rng = xof("beyond-singleton-over-radius");
        let k = 24;
        let width = 4;
        let n_cols = strips * width;
        let w = Mat::rand(k, n_cols, &mut rng);
        let q = Mat::rand(2, k, &mut rng);
        let clear = matmul(&q, &w);
        let fountain = ColumnFountain::new(k, n_cols, strips).unwrap();
        let spark = StripSparkHint::new(&w, &fountain, &[0x77u8; 32]);

        let (_pts, _rec, other_poly) = over_radius_case(strips, e);
        let ctx = query_context(99, &q);
        let strips_mat: Vec<Mat> = (0..n_resp as u32).map(|t| fountain.strip_for(&w, t)).collect();
        let signed: Vec<SignedResponse> = (0..n_resp)
            .map(|t| {
                let mut ans = ColumnFountain::respond(&strips_mat[t], &q);
                if t <= e {
                    // `a = e + 1` coordinated liars shift along `other_poly(beta_t)`!
                    let shift = eval_poly(&other_poly, task_point(t as u32));
                    assert_ne!(shift, 0);
                    for v in ans.d.iter_mut() {
                        *v = fadd(*v, shift);
                    }
                }
                SignedResponse::sign(t as u32, ctx, strip_digest(&strips_mat[t]), &ans, &sks[t])
            })
            .collect();

        let dec = fountain
            .decode_postcommit_freivalds(&q, &spark, &ctx, &[0x11u8; 32], &signed)
            .expect("honest count >= strips must decode cleanly");
        assert_eq!(dec.product, clear, "exact output at strips={strips}, e={e}");
        let blamed: Vec<u32> = dec.bad.iter().map(|b| b.task).collect();
        let expected_liars: Vec<u32> = (0..=e as u32).collect();
        assert_eq!(blamed, expected_liars, "all e+1 liars convicted and ZERO honest workers framed!");

        // Public-strip blame verification convicts every liar and refuses to frame any honest worker.
        for b in &dec.bad {
            let cert = SlashCert::new(strips, e, ctx, b.flat, b.task, signed.clone());
            assert_eq!(
                cert.verify_against_strip(99, &q, &strips_mat[b.task as usize], &vks),
                Ok(())
            );
            // Wrong query_id or substituted query MUST fail context verification!
            let q_other = Mat::rand(q.r, q.c, &mut rng);
            assert_eq!(
                cert.verify_against_strip(99, &q_other, &strips_mat[b.task as usize], &vks),
                Err(CertError::Context)
            );
            assert_eq!(
                cert.verify_against_strip(100, &q, &strips_mat[b.task as usize], &vks),
                Err(CertError::Context)
            );
            // Substituted strip MUST fail strip_digest binding!
            let mut wrong_strip = strips_mat[b.task as usize].clone();
            wrong_strip.d[0] = fadd(wrong_strip.d[0], 1);
            assert_eq!(
                cert.verify_against_strip(99, &q, &wrong_strip, &vks),
                Err(CertError::StripDigest)
            );
        }
        for honest in (e + 1)..n_resp {
            let cert = SlashCert::new(strips, e, ctx, 0, honest as u32, signed.clone());
            assert_eq!(
                cert.verify_against_strip(99, &q, &strips_mat[honest], &vks),
                Err(CertError::NotBlamed)
            );
        }
    }

    // 2. Full `2x` beyond Singleton sweep (`B = 12, n_resp = 18`: Singleton max `e = 3`, Remark 2 max `a = 6`!):
    let (k, strips, width, n_resp, e_singleton) = (32usize, 12usize, 8usize, 18usize, 3usize);
    let (sks, vks) = keys(n_resp);
    let mut rng = xof("2x-singleton-sweep");
    let w = Mat::rand(k, strips * width, &mut rng);
    let q = Mat::rand(4, k, &mut rng);
    let clear = matmul(&q, &w);
    let fountain = ColumnFountain::new(k, strips * width, strips).unwrap();
    let spark = StripSparkHint::new(&w, &fountain, &[0x5Cu8; 32]);
    let ctx = query_context(2026, &q);
    let coded: Vec<Mat> = (0..n_resp as u32).map(|t| fountain.strip_for(&w, t)).collect();

    for a_byz in [4usize, 5, 6] {
        assert!(a_byz > e_singleton && a_byz <= 2 * e_singleton);
        // Corrupt a specific non-zero row & column (`row = 2, col = 5 -> flat = 2 * 8 + 5 = 21`) to prove exact column pinpointing!
        let bad_flat = 2 * width + 5;
        let signed: Vec<SignedResponse> = (0..n_resp)
            .map(|t| {
                let mut ans = ColumnFountain::respond(&coded[t], &q);
                if t < a_byz {
                    ans.d[bad_flat] = fadd(ans.d[bad_flat], rng.m31_nonzero());
                }
                SignedResponse::sign(t as u32, ctx, strip_digest(&coded[t]), &ans, &sks[t])
            })
            .collect();

        // Legacy `RsCode` at `e = 3` cannot decode `a = 4..6`.
        let tasks: Vec<u32> = (0..n_resp as u32).collect();
        let mats: Vec<Mat> = signed.iter().map(SignedResponse::to_mat).collect();
        let refs: Vec<&Mat> = mats.iter().collect();
        assert!(fountain.decode(&tasks, &refs, e_singleton).is_err());

        // `SRPM3 Remark 2` post-commitment 2-probe Freivalds decodes exact `qW` up to `a = 6 = 2 * e_singleton`!
        let dec = fountain
            .decode_postcommit_freivalds(&q, &spark, &ctx, &[a_byz as u8; 32], &signed)
            .expect("decodes cleanly up to n_resp - B = 6 (2x Singleton!)");
        assert_eq!(dec.product, clear, "exact qW at a_byz={a_byz}");
        assert_eq!(
            dec.bad.iter().map(|b| b.task).collect::<Vec<_>>(),
            (0..a_byz as u32).collect::<Vec<_>>(),
            "convicted all {a_byz} liars, 0 honest framed"
        );
        for b in &dec.bad {
            assert_eq!(b.flat, bad_flat, "exact bad column must be pinpointed (not row * width)");
            let cert = SlashCert::new(strips, e_singleton, ctx, b.flat, b.task, signed.clone());
            assert_eq!(
                cert.verify_against_strip(2026, &q, &coded[b.task as usize], &vks),
                Ok(())
            );
            // Claiming wrong column (`row * width`) on the same liar MUST be rejected as `NotBlamed`!
            let wrong_col = SlashCert::new(strips, e_singleton, ctx, 2 * width, b.task, signed.clone());
            assert_eq!(
                wrong_col.verify_against_strip(2026, &q, &coded[b.task as usize], &vks),
                Err(CertError::NotBlamed)
            );
        }
    }

    // At `a_byz = 7` (`18 - 7 = 11 < 12`), returns `StallAfterBlame` convicting all 7 liars with 0 honest blamed.
    let signed_7: Vec<SignedResponse> = (0..n_resp)
        .map(|t| {
            let mut ans = ColumnFountain::respond(&coded[t], &q);
            if t < 7 {
                ans.d[0] = fadd(ans.d[0], 1);
            }
            SignedResponse::sign(t as u32, ctx, strip_digest(&coded[t]), &ans, &sks[t])
        })
        .collect();
    match fountain.decode_postcommit_freivalds(&q, &spark, &ctx, &[7u8; 32], &signed_7) {
        Err(FountainError::StallAfterBlame { have: 11, need: 12, bad }) => {
            assert_eq!(bad.iter().map(|b| b.task).collect::<Vec<_>>(), (0..7u32).collect::<Vec<_>>());
        }
        other => panic!("expected StallAfterBlame(11/12), got {other:?}"),
    }
}
