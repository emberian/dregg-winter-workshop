extern crate std;

use super::*;
use crate::column_fountain::CertError;
use crate::field::{fadd, matmul, Xof};
use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey, SECRET_KEY_LEN};
use std::eprintln;
use std::time::{Duration, Instant};

/// Row code that sends rows of `X` in the clear and checks responses against a random projection
/// of the public weight. It stands in for the sprayer: the grid only needs the four operations.
struct ClearRows {
    x: Mat,
    rows_per: usize,
    secret: Mat,
    w_secret: Mat,
}

impl ClearRows {
    fn new(x: Mat, rows_per: usize, w: &Mat) -> ClearRows {
        let mut s = Xof::new(&[b"grid-test", b"spark"]);
        let secret = Mat::rand(w.c, 1, &mut s);
        let w_secret = matmul(w, &secret);
        ClearRows { x, rows_per, secret, w_secret }
    }
}

impl RowCode for ClearRows {
    type Error = &'static str;
    fn droplet(&mut self, id: u64) -> Mat {
        let i = id as usize;
        self.x.rows(i * self.rows_per, (i + 1) * self.rows_per)
    }
    fn spark_check(&self, id: u64, response: &Mat) -> bool {
        matmul(response, &self.secret) == matmul(&self.x.rows(id as usize * self.rows_per, (id as usize + 1) * self.rows_per), &self.w_secret)
    }
    fn ignite(&mut self, responses: &[(u64, Mat)]) -> Result<Mat, &'static str> {
        let mut sorted: Vec<&(u64, Mat)> = responses.iter().collect();
        sorted.sort_by_key(|r| r.0);
        if sorted.len() * self.rows_per != self.x.r {
            return Err("missing droplets");
        }
        let mut out = Mat::zeros(self.x.r, responses[0].1.c);
        for (i, (_, m)) in sorted.iter().enumerate() {
            out.d[i * m.d.len()..(i + 1) * m.d.len()].copy_from_slice(&m.d);
        }
        Ok(out)
    }
}

/// Simulated fleet: each device holds one coded strip; a fraction straggle on every droplet and a
/// fixed set poisons whatever it signs.
struct Fleet {
    strips: Vec<Mat>,
    strip_digests: Vec<[u8; 32]>,
    keys: Vec<Ed448SigningKey>,
    byzantine: BTreeSet<u32>,
    straggle_permille: u64,
    stragglers: BTreeMap<[u8; 32], BTreeSet<u32>>,
    rng: Xof,
    busy: Duration,
}

impl Fleet {
    fn new(w: &Mat, fountain: &ColumnFountain, n: usize, straggle_permille: u64, byz: &[u32]) -> (Fleet, BTreeMap<u32, Ed448VerifyingKey>) {
        let strips: Vec<Mat> = (0..n as u32).map(|t| fountain.strip_for(w, t)).collect();
        let strip_digests: Vec<[u8; 32]> = strips.iter().map(strip_digest).collect();
        let keys: Vec<Ed448SigningKey> = (0..n)
            .map(|i| {
                let mut seed = [0x42u8; SECRET_KEY_LEN];
                seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
                Ed448SigningKey::from_seed(seed)
            })
            .collect();
        let workers = keys.iter().enumerate().map(|(i, k)| (i as u32, k.verifying_key())).collect();
        let fleet = Fleet {
            strips,
            strip_digests,
            keys,
            byzantine: byz.iter().copied().collect(),
            straggle_permille,
            stragglers: BTreeMap::new(),
            rng: Xof::new(&[b"grid-test", b"fleet"]),
            busy: Duration::ZERO,
        };
        (fleet, workers)
    }
}

impl StripDevice for Fleet {
    fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
        let context = query_context(query_id, query);
        // Per query, exactly `straggle_permille / 1000` of the tasks are silent.
        if !self.stragglers.contains_key(&context) {
            let n = self.strips.len();
            let mut order: Vec<u32> = (0..n as u32).collect();
            for i in (1..n).rev() {
                order.swap(i, self.rng.below(i as u64 + 1) as usize);
            }
            let cut = n * self.straggle_permille as usize / 1000;
            self.stragglers.insert(context, order[..cut].iter().copied().collect());
        }
        if self.stragglers[&context].contains(&task) {
            return None;
        }
        let t0 = Instant::now();
        let mut a = ColumnFountain::respond(&self.strips[task as usize], query);
        if self.byzantine.contains(&task) {
            for v in a.d.iter_mut() {
                *v = fadd(*v, self.rng.m31_nonzero());
            }
        }
        let signed = SignedResponse::sign(
            task,
            context,
            self.strip_digests[task as usize],
            &a,
            &self.keys[task as usize],
        );
        self.busy += t0.elapsed();
        Some(signed)
    }
}

struct Run {
    out: GridOutcome,
    clear: Mat,
    encode: Duration,
    total: Duration,
    device: Duration,
    workers: BTreeMap<u32, Ed448VerifyingKey>,
}

#[allow(clippy::too_many_arguments)]
fn run_grid(k: usize, n_cols: usize, strips: usize, n: usize, e: usize, droplets: usize, rows_per: usize, byz: &[u32]) -> Run {
    let mut x = Xof::new(&[b"grid-test", b"data"]);
    let w = Mat::rand(k, n_cols, &mut x);
    let xin = Mat::rand(droplets * rows_per, k, &mut x);
    let fountain = ColumnFountain::new(k, n_cols, strips).unwrap();
    let t0 = Instant::now();
    let (mut fleet, workers) = Fleet::new(&w, &fountain, n, 250, byz);
    let encode = t0.elapsed();
    let digests: BTreeMap<u32, [u8; 32]> =
        fleet.strip_digests.iter().enumerate().map(|(t, d)| (t as u32, *d)).collect();
    // Certificates are only issued against the public strip (FT-4), so the RS-decoding grid carries
    // the public weight for blame recomputation.
    let grid = Grid2D::new(fountain, n, e, workers.clone())
        .unwrap()
        .with_strip_verification(w.clone(), digests);
    let mut code = ClearRows::new(xin.clone(), rows_per, &w);
    let ids: Vec<u64> = (0..droplets as u64).collect();
    let t1 = Instant::now();
    let out = grid.run(&mut code, &ids, &mut fleet).expect("grid run");
    let total = t1.elapsed();
    Run { out, clear: matmul(&xin, &w), encode, total, device: fleet.busy, workers }
}

fn check(run: &Run, byz: &[u32], strips: usize, e: usize) {
    assert_eq!(run.out.output, run.clear, "byte-exact X W");
    assert!(run.out.failed.is_empty(), "{:?}", run.out.failed);
    let byz: BTreeSet<u32> = byz.iter().copied().collect();
    let mut convicted = 0;
    for d in &run.out.droplets {
        // no honest worker is ever blamed, and every poisoner that answered is caught
        assert!(d.bad.iter().all(|b| byz.contains(&b.task)));
        assert_eq!(d.bad.len(), d.certs.len());
        for c in &d.certs {
            c.verify(&run.workers).expect("cert verifies offline");
            assert!(c.responses.len() >= strips + 2 * e);
            convicted += 1;
        }
    }
    assert!(convicted > 0, "poisoners were exercised");
    // the same cert refuses to blame an honest worker
    let c = &run.out.droplets[0].certs[0];
    let honest = c.responses.iter().map(|r| r.task).find(|t| !byz.contains(t)).unwrap();
    let mut wrong = c.clone();
    wrong.accused_task = honest;
    assert_eq!(wrong.verify(&run.workers), Err(CertError::NotBlamed));
}

fn report(name: &str, run: &Run, k: usize, n_cols: usize, strips: usize, n: usize) {
    let s = &run.out.stats;
    eprintln!(
        "{name}: K={k} N={n_cols} B={strips} n={n}; per-device weight {} B; upload {} B; return {} B signed ({} B values, {:.2}x clear); \
         encode {:?}; run {:?} (devices {:?}, client decode+check {:?})",
        s.device_weight_bytes,
        s.upload_bytes,
        s.return_bytes,
        s.return_value_bytes,
        s.return_multiplier(),
        run.encode,
        run.total,
        run.device,
        run.total - run.device,
    );
}

#[test]
fn grid_small_end_to_end() {
    // 576 x 1536 with 12 strips of 128 columns; 24 tasks, 25% stragglers, 2 poisoners (< 10%).
    let byz = [4u32, 17];
    let run = run_grid(576, 1536, 12, 24, 2, 6, 2, &byz);
    check(&run, &byz, 12, 2);
    assert_eq!(run.out.stats.device_weight_bytes, 4 * 576 * 128);
    report("small", &run, 576, 1536, 12, 24);
}

#[test]
fn grid_below_threshold_reports_decode_failure() {
    // heavy straggling leaves fewer than strips + 2e answers: every droplet fails, ignite errors
    let mut x = Xof::new(&[b"grid-test", b"short"]);
    let w = Mat::rand(24, 48, &mut x);
    let xin = Mat::rand(4, 24, &mut x);
    let fountain = ColumnFountain::new(24, 48, 6).unwrap();
    let (mut fleet, workers) = Fleet::new(&w, &fountain, 12, 600, &[]);
    let grid = Grid2D::new(fountain, 12, 2, workers).unwrap();
    let mut code = ClearRows::new(xin, 2, &w);
    assert!(matches!(grid.run(&mut code, &[0, 1], &mut fleet), Err(GridError::Ignite(_))));
}

#[test]
fn grid_drops_unsigned_and_forged_answers() {
    let mut x = Xof::new(&[b"grid-test", b"forge"]);
    let w = Mat::rand(24, 48, &mut x);
    let xin = Mat::rand(2, 24, &mut x);
    let fountain = ColumnFountain::new(24, 48, 6).unwrap();
    let (mut fleet, workers) = Fleet::new(&w, &fountain, 12, 0, &[]);
    let grid = Grid2D::new(fountain, 12, 2, workers).unwrap();
    let mut code = ClearRows::new(xin.clone(), 2, &w);
    let mut tamper = |task: u32, qid: u64, q: &Mat| {
        let mut a = fleet.answer(task, qid, q)?;
        match task {
            0 => a.values[0] = fadd(a.values[0], 1), // signature no longer matches
            1 => a.context = [0; 32],                 // answer to another query
            _ => {}
        }
        Some(a)
    };
    let out = grid.run(&mut code, &[0], &mut tamper).unwrap();
    assert_eq!(out.output, matmul(&xin, &w));
    assert_eq!(out.droplets[0].answered, 10);
    assert!(out.droplets[0].bad.is_empty());
}

#[test]
#[cfg_attr(debug_assertions, ignore = "release only")]
fn grid_5120_by_4096_mini_profile() {
    // 32 strips of 128 columns, 64 tasks: 25% straggle (about 16), 6 poison (about 10%), e = 6.
    let byz = [3u32, 11, 25, 40, 47, 59];
    let run = run_grid(5120, 4096, 32, 64, 6, 4, 2, &byz);
    check(&run, &byz, 32, 6);
    assert_eq!(run.out.stats.device_weight_bytes, 4 * 5120 * 128);
    report("mini", &run, 5120, 4096, 32, 64);
}

/// FT-4: past the error budget, `e + 1` coordinated liars steer bounded-distance decoding onto a
/// codeword that blames `e` honest workers. Without the public weight the grid reports that blame
/// as unconfirmed `bad` and issues no certificate; with the public weight attached, recomputation
/// from the strip refuses the miscorrected blame outright.
#[test]
fn past_budget_rs_blame_never_becomes_a_slash_cert() {
    use crate::field::{fmul, fsub};
    let (k, strips, e) = (12usize, 4usize, 1usize);
    let n = strips + 2 * e;
    let width = 3;
    let mut x = Xof::new(&[b"grid-test", b"ft4-past-budget"]);
    let w = Mat::rand(k, strips * width, &mut x);
    let q = Mat::rand(2, k, &mut x);
    let fountain = ColumnFountain::new(k, strips * width, strips).unwrap();
    let (fleet, workers) = Fleet::new(&w, &fountain, n, 0, &[]);

    // `other(X)` has degree `strips - 1` and vanishes on the task points of tasks `2e+1 .. n`.
    let mut other = vec![1u32];
    for t in (2 * e + 1)..n {
        let a = task_point(t as u32);
        let mut next = vec![0u32; other.len() + 1];
        for (i, &c) in other.iter().enumerate() {
            next[i] = fsub(next[i], fmul(c, a));
            next[i + 1] = fadd(next[i + 1], c);
        }
        other = next;
    }
    assert_eq!(other.len(), strips);
    let eval = |a: u32| other.iter().rev().fold(0u32, |acc, &c| fadd(fmul(acc, a), c));

    let id = 4242u64;
    let ctx = query_context(id, &q);
    let answers: Vec<SignedResponse> = (0..n)
        .map(|t| {
            let mut a = ColumnFountain::respond(&fleet.strips[t], &q);
            if t <= e {
                let shift = eval(task_point(t as u32));
                assert_ne!(shift, 0);
                for v in a.d.iter_mut() {
                    *v = fadd(*v, shift);
                }
            }
            SignedResponse::sign(t as u32, ctx, fleet.strip_digests[t], &a, &fleet.keys[t])
        })
        .collect();
    let liars: BTreeSet<u32> = (0..=e as u32).collect();

    let bare = Grid2D::new(fountain, n, e, workers.clone()).unwrap();
    let (product, outcome) = bare.decode_droplet(id, &q, answers.clone()).expect("decoder lands on other codeword");
    assert_ne!(product, matmul(&q, &w), "sanity: decoding past the budget miscorrected");
    assert!(
        outcome.bad.iter().any(|b| !liars.contains(&b.task)),
        "sanity: the decoder located an honest worker"
    );
    assert!(outcome.certs.is_empty(), "decoder-only blame must not produce a slashable certificate");
    assert!(outcome.blamed_query.is_none());

    let digests: BTreeMap<u32, [u8; 32]> =
        fleet.strip_digests.iter().enumerate().map(|(t, d)| (t as u32, *d)).collect();
    let checked = Grid2D::new(fountain, n, e, workers).unwrap().with_strip_verification(w, digests);
    assert!(matches!(
        checked.decode_droplet(id, &q, answers),
        Err(FountainError::InvalidBlame)
    ));
}

#[test]
fn grid_rejects_bad_geometry() {
    let f = ColumnFountain::new(8, 16, 4).unwrap();
    assert!(Grid2D::new(f, 5, 1, BTreeMap::new()).is_err());
    assert!(ColumnFountain::new(8, 15, 4).is_err());
}

#[test]
fn grid_with_real_sprayer_everyday80() {
    use crate::raa::WeightHint;
    use crate::security::{Params, SecurityTier};
    use crate::spray::Sprayer;
    // 576 x 1536 weight, 12 strips of 128 columns, 24 tasks (25% silent, 2 poisoners).
    let byz = [3u32, 20];
    let mut x = Xof::new(&[b"grid-test", b"sprayer"]);
    let w = Mat::rand(576, 1536, &mut x);
    let xin = Mat::rand(4, 576, &mut x);
    let p = Params::new(SecurityTier::Everyday80, 576, 4, 2).unwrap();
    let hint = WeightHint::new(w.clone(), &p, &[1u8; 32]);
    let mut sp = Sprayer::new(&p, &hint, &[2u8; 32], &xin, b"grid");
    let fountain = ColumnFountain::new(576, 1536, 12).unwrap();
    let (mut fleet, workers) = Fleet::new(&w, &fountain, 24, 250, &byz);
    let grid = Grid2D::new(fountain, 24, 2, workers).unwrap();
    let ids: Vec<u64> = (0..9).collect();
    let out = grid.run(&mut sp, &ids, &mut fleet).expect("grid run");
    assert_eq!(out.output, matmul(&xin, &w));
    assert!(out.failed.is_empty());
}

#[test]
fn disjoint_cluster_routing_gives_full_shannon_entropy_and_blocks_over_budget_leak() {
    use crate::field::{finv, fmul, fsub};
    use crate::raa::WeightHint;
    use crate::security::{Params, SecurityTier};
    use crate::spray::Sprayer;

    // `k_rows = 4, ramp_t = 2`, weightless Cauchy ramp over `M31`:
    // - Broadcasting all `6` droplets to 1 worker leaks `4/4` rows (`collusion_leak_dims == 4`).
    // - Disjoint cluster routing (`6` clusters of `4` workers = `24` tasks, `1` droplet/worker) leaks `0/4`
    //   and admits an explicit 1-to-1 mask bijection mapping `X_1` to ANY candidate `X_2`!
    let (k_in, n_cols, strips, k_rows, ramp_t) = (16usize, 16usize, 2usize, 4usize, 2usize);
    let mut rng = Xof::new(&[b"grid-shannon-entropy"]);
    let w = Mat::rand(k_in, n_cols, &mut rng);
    let x1 = Mat::rand(k_rows, k_in, &mut rng);
    let x2 = Mat::rand(k_rows, k_in, &mut rng);
    assert_ne!(x1, x2);

    let mut params = Params::new(SecurityTier::TestFast, k_in, k_rows, ramp_t).unwrap();
    params.noise_weight = 0;
    let hint = WeightHint::new(w.clone(), &params, &[0x21u8; 32]);
    let fountain = ColumnFountain::new(k_in, n_cols, strips).unwrap();

    let n_workers = 24;
    let (mut fleet, workers) = Fleet::new(&w, &fountain, n_workers, 0, &[5, 19]);
    let digests: BTreeMap<u32, [u8; 32]> =
        fleet.strip_digests.iter().enumerate().map(|(t, d)| (t as u32, *d)).collect();
    let clusters = Grid2D::partition_disjoint_clusters(n_workers, 6);
    let grid =
        Grid2D::new_clustered_fullwidth(fountain, clusters, 1, ramp_t, w.clone(), digests, workers)
            .unwrap();

    // 1. Refuse over-budget droplet batch (`6 * 2 + 1 = 13` droplets across `6` clusters -> `3 > ramp_t = 2`).
    let mut sp_over = Sprayer::new(&params, &hint, &[0x31u8; 32], &x1, b"over");
    let over_ids: Vec<u64> = (0..13).collect();
    assert!(matches!(
        grid.run(&mut sp_over, &over_ids, &mut fleet),
        Err(GridError::PrivacyBudgetExceeded { per_cluster: 3, limit: 2 })
    ));

    // 2. Disjoint cluster run (`ids = 0..6`, `1` droplet per cluster -> `1 < ramp_t = 2`):
    let ids: Vec<u64> = (0..6).collect();
    let mut sp = Sprayer::new(&params, &hint, &[0x41u8; 32], &x1, b"disjoint");

    // Contrast: broadcasting all `6` droplets to one worker leaks ALL `4` blocks (`collusion_leak_dims == 4`)!
    assert_eq!(sp.collusion_leak_dims(&ids), k_rows);

    let views = grid.worker_droplet_views(&ids);
    for (&worker, w_ids) in &views {
        assert_eq!(w_ids.len(), 1, "worker {worker} receives strictly 1 droplet");
        assert_eq!(sp.collusion_leak_dims(w_ids), 0, "worker {worker} has full Shannon entropy over X");
    }

    // Explicit adversarial reconstruction test: given Worker 0's observed query `q_0 = X_0 + c_{0,0} R_0 + c_{0,1} R_1`
    // (and even colluding with Worker 1's `q_1 = X_1 + c_{1,0} R_0 + c_{1,1} R_1`, `2 == ramp_t` droplets!),
    // construct exact masks `(R'_0, R'_1)` under alternative secret `x2` that produce the IDENTICAL queries `(q_0, q_1)`!
    let mut sp_probe = Sprayer::new(&params, &hint, &[0x41u8; 32], &x1, b"disjoint");
    let (_, c0) = sp_probe.coefficients(0);
    let (_, c1) = sp_probe.coefficients(1);
    let q0 = sp_probe.droplet(0).query;
    let q1 = sp_probe.droplet(1).query;
    // Invert the 2x2 Cauchy block `[c0; c1]` to solve `c_{0,0} R'_0 + c_{0,1} R'_1 = q_0 - x2[0]`
    // and `c_{1,0} R'_0 + c_{1,1} R'_1 = q_1 - x2[1]`:
    let det = fsub(fmul(c0[0], c1[1]), fmul(c0[1], c1[0]));
    assert_ne!(det, 0, "Cauchy 2x2 submatrix is invertible");
    let inv_det = finv(det);
    let mut rhs0 = q0.clone();
    rhs0.sub_assign(&x2.rows(0, 1));
    let mut rhs1 = q1.clone();
    rhs1.sub_assign(&x2.rows(1, 2));
    let mut r0_alt = Mat::zeros(1, k_in);
    let mut r1_alt = Mat::zeros(1, k_in);
    for j in 0..k_in {
        r0_alt.d[j] = fmul(fsub(fmul(c1[1], rhs0.d[j]), fmul(c0[1], rhs1.d[j])), inv_det);
        r1_alt.d[j] = fmul(fsub(fmul(c0[0], rhs1.d[j]), fmul(c1[0], rhs0.d[j])), inv_det);
    }
    let mut recon_q0 = x2.rows(0, 1);
    recon_q0.axpy(c0[0], &r0_alt);
    recon_q0.axpy(c0[1], &r1_alt);
    let mut recon_q1 = x2.rows(1, 2);
    recon_q1.axpy(c1[0], &r0_alt);
    recon_q1.axpy(c1[1], &r1_alt);
    assert_eq!(recon_q0, q0, "any candidate X_2 explains Worker 0's query with equal probability p^(-2K)");
    assert_eq!(recon_q1, q1, "any candidate X_2 explains colluding Workers {{0,1}}'s joint view");

    // And the full grid run recovers `x1 * w` bit-exactly while convicting the 2 Byzantine tasks (`5, 19`).
    let out = grid.run(&mut sp, &ids, &mut fleet).expect("clustered grid run");
    assert_eq!(out.output, matmul(&x1, &w));
    assert!(out.failed.is_empty());
    let blamed: BTreeSet<u32> = out.droplets.iter().flat_map(|d| d.bad.iter().map(|b| b.task)).collect();
    assert_eq!(blamed, BTreeSet::from([5, 19]));
}

#[test]
fn clustered_fullwidth_freivalds_grid_uses_no_static_bank_and_verifies_slash_certs() {
    use crate::raa::WeightHint;
    use crate::security::{Params, SecurityTier};
    use crate::spray::Sprayer;

    let (k_in, n_cols, strips, k_rows, ramp_t) = (24usize, 32usize, 2usize, 4usize, 2usize);
    let mut rng = Xof::new(&[b"grid-fullwidth-fresh"]);
    let w = Mat::rand(k_in, n_cols, &mut rng);
    let x = Mat::rand(k_rows, k_in, &mut rng);

    let mut params = Params::new(SecurityTier::TestFast, k_in, k_rows, ramp_t).unwrap();
    params.noise_weight = 0;
    let hint = WeightHint::new(w.clone(), &params, &[0x51u8; 32]);
    let fountain = ColumnFountain::new(k_in, n_cols, strips).unwrap();
    let n_workers = 24;
    let (mut fleet, workers) = Fleet::new(&w, &fountain, n_workers, 0, &[3, 17]);
    let digests: BTreeMap<u32, [u8; 32]> = (0..n_workers as u32)
        .map(|t| (t, strip_digest(&fountain.strip_for(&w, t))))
        .collect();
    let clusters = Grid2D::partition_disjoint_clusters(n_workers, 6);
    let grid = Grid2D::new_clustered_fullwidth(
        fountain,
        clusters,
        1,
        1,
        w.clone(),
        digests,
        workers.clone(),
    )
    .unwrap();
    assert!(grid.uses_fresh_fullwidth_freivalds());

    let ids: Vec<u64> = (0..6).collect();
    let mut sp = Sprayer::new(&params, &hint, &[0x61u8; 32], &x, b"fw-grid");
    let out = grid.run_with_entropy(&mut sp, &ids, &mut fleet, &[0x71u8; 32]).unwrap();
    assert_eq!(out.output, matmul(&x, &w));
    assert!(out.failed.is_empty());

    let mut convicted = BTreeSet::new();
    for d in &out.droplets {
        if !d.certs.is_empty() {
            let q = d.blamed_query.as_ref().expect("blamed droplet carries query");
            for cert in &d.certs {
                let strip = fountain.strip_for(&w, cert.accused_task);
                cert.verify_against_strip(d.id, q, &strip, &workers).unwrap();
                convicted.insert(cert.accused_task);
            }
        }
    }
    assert_eq!(convicted, BTreeSet::from([3, 17]));
}

/// Adversarial falsifier: a fast Byzantine liar responds FIRST while honest workers answer in order.
/// A device honoring `quorum` strictly stops after `quorum` answers. With `quorum = strips + e`,
/// `Grid2D` under fresh post-commit Freivalds still receives `strips` honest answers, decodes in
/// one round without stalling, and emits a verified `SlashCert` against the fast liar.
#[test]
fn postcommit_freivalds_survives_fast_byzantine_liar_without_stall() {
    let mut rng = Xof::new(&[b"fast-byz-quorum"]);
    let (k, n_cols, strips, e) = (32, 32, 4, 1);
    let n = strips + e; // 5 workers in one cluster (1 fast liar + 4 honest)
    let w = Mat::rand(k, n_cols, &mut rng);
    let x = Mat::rand(16, k, &mut rng);
    let fountain = ColumnFountain::new(k, n_cols, strips).unwrap();
    let (mut fleet, workers) = Fleet::new(&w, &fountain, n, 0, &[0]); // worker 0 is Byzantine & FIRST!
    let digests: BTreeMap<u32, [u8; 32]> = (0..n as u32)
        .map(|t| (t, fleet.strip_digests[t as usize]))
        .collect();
    let grid = Grid2D::new_clustered_fullwidth(
        fountain,
        vec![(0..n as u32).collect()],
        e,
        0,
        w.clone(),
        digests,
        workers.clone(),
    )
    .unwrap();

    // Wrapper StripDevice that stops strictly at `quorum` responses (simulating fast-quorum cutoff).
    struct StrictQuorum<'a>(&'a mut Fleet);
    impl StripDevice for StrictQuorum<'_> {
        fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
            self.0.answer(task, query_id, query)
        }
        fn answer_subset(
            &mut self,
            tasks: &[u32],
            query_id: u64,
            query: &Mat,
            quorum: usize,
        ) -> Vec<SignedResponse> {
            tasks
                .iter()
                .take(quorum)
                .filter_map(|&t| self.0.answer(t, query_id, query))
                .collect()
        }
    }

    let mut code = ClearRows::new(x.clone(), 4, &w);
    let ids: Vec<u64> = (0..4).collect();
    let out = grid
        .run_with_entropy(&mut code, &ids, &mut StrictQuorum(&mut fleet), &[0x19u8; 32])
        .expect("fast Byzantine liar must NOT stall post-commit Freivalds");
    assert_eq!(out.output, matmul(&x, &w));
    assert!(out.failed.is_empty(), "zero droplets should stall");
    let mut convicted = BTreeSet::new();
    for d in &out.droplets {
        let q = d.blamed_query.as_ref().expect("liar query captured");
        for cert in &d.certs {
            let strip = fountain.strip_for(&w, cert.accused_task);
            cert.verify_against_strip(d.id, q, &strip, &workers).unwrap();
            convicted.insert(cert.accused_task);
        }
    }
    assert_eq!(convicted, BTreeSet::from([0]));
}

/// Adversarial falsifier: when Byzantine workers exceed `e` on one cluster and force `StallAfterBlame`,
/// `Grid2D` MUST still build, verify, and return `SlashCert`s via `DropletFailure::StallBlamed`
/// so stall-forcing liars never escape slashing.
#[test]
fn stall_after_blame_still_emits_verified_slash_certs() {
    let mut rng = Xof::new(&[b"stall-blame-certs"]);
    let (k, n_cols, strips, e) = (24, 32, 4, 1);
    // 2 disjoint clusters of 5 workers each:
    // cluster 0 (`0..5`) has 2 liars (`0, 1`) -> only 3 < 4 honest -> StallAfterBlame!
    // cluster 1 (`5..10`) is clean -> enough droplets still succeed for ClearRows/Sprayer!
    let n = 10;
    let w = Mat::rand(k, n_cols, &mut rng);
    let x = Mat::rand(8, k, &mut rng);
    let fountain = ColumnFountain::new(k, n_cols, strips).unwrap();
    let (mut fleet, workers) = Fleet::new(&w, &fountain, n, 0, &[0, 1]);
    let digests: BTreeMap<u32, [u8; 32]> = (0..n as u32)
        .map(|t| (t, fleet.strip_digests[t as usize]))
        .collect();
    let clusters = vec![(0..5u32).collect(), (5..10u32).collect()];
    let params = crate::security::Params::new(crate::security::SecurityTier::TestFast, k, 2, 1).unwrap();
    let hint = crate::raa::WeightHint::new(w.clone(), &params, &[0x22u8; 32]);
    let grid = Grid2D::new_clustered_fullwidth(
        fountain,
        clusters,
        e,
        0,
        w.clone(),
        digests,
        workers.clone(),
    )
    .unwrap();

    // Droplets 0, 2, 4 -> cluster 0 (stalls with 2 liars); droplets 1, 3, 5, 7 -> cluster 1 (succeeds).
    // Even if ignite stalls, test a run where cluster 1 supplies enough droplets (`needed = 3`)!
    // Cluster routing is `idx % 2`: idx 0, 2, 4 -> cluster 0 (stalls); idx 1, 3, 5 -> cluster 1 (succeeds).
    let ids: Vec<u64> = vec![0, 1, 2, 3, 4, 5];
    let mut sp = crate::spray::Sprayer::new(&params, &hint, &[0x33u8; 32], &x, b"sb");
    let out = grid
        .run_with_entropy(&mut sp, &ids, &mut fleet, &[0x44u8; 32])
        .expect("honest cluster completes ignite while stalled cluster yields slash certs");
    assert_eq!(out.output, matmul(&x, &w));
    assert!(!out.failed.is_empty(), "poisoned cluster must fail with StallBlamed");

    let mut convicted = BTreeSet::new();
    for &(droplet_id, ref fail) in &out.failed {
        match fail {
            DropletFailure::StallBlamed { have, need, bad, certs, blamed_query } => {
                assert_eq!((*have, *need), (3, 4));
                assert_eq!(bad.len(), 2);
                assert_eq!(certs.len(), 2);
                for cert in certs {
                    let strip = fountain.strip_for(&w, cert.accused_task);
                    cert.verify_against_strip(droplet_id, blamed_query, &strip, &workers).unwrap();
                    convicted.insert(cert.accused_task);
                }
            }
            other => panic!("expected StallBlamed with verified certs, got {other:?}"),
        }
    }
    assert_eq!(convicted, BTreeSet::from([0, 1]));
}

/// Regression falsifier: under post-commit Freivalds, the initial hard blocking quorum MUST stay
/// at `strips` (not `strips + e`), so a hung straggler in an honest cluster never blocks a round
/// once `strips` honest answers have arrived.
#[test]
fn postcommit_freivalds_does_not_block_on_hung_worker_when_honest_quorum_ready() {
    let mut rng = Xof::new(&[b"hung-worker-quorum"]);
    let (k, n_cols, strips, e) = (16, 16, 1, 1);
    let n = 2;
    let w = Mat::rand(k, n_cols, &mut rng);
    let x = Mat::rand(4, k, &mut rng);
    let fountain = ColumnFountain::new(k, n_cols, strips).unwrap();
    let (mut fleet, workers) = Fleet::new(&w, &fountain, n, 0, &[]);
    let digests: BTreeMap<u32, [u8; 32]> = (0..n as u32)
        .map(|t| (t, fleet.strip_digests[t as usize]))
        .collect();
    let grid = Grid2D::new_clustered_fullwidth(
        fountain,
        vec![vec![0, 1]],
        e,
        0,
        w.clone(),
        digests,
        workers,
    )
    .unwrap();

    // Task 0 is honest and fast; task 1 is hung and never answers.
    // Panic if Grid2D asks for a blocking quorum > 1 (which would stall on hung task 1).
    struct HungTaskOne<'a>(&'a mut Fleet);
    impl StripDevice for HungTaskOne<'_> {
        fn answer(&mut self, task: u32, query_id: u64, query: &Mat) -> Option<SignedResponse> {
            if task == 1 {
                return None;
            }
            self.0.answer(task, query_id, query)
        }
        fn answer_subset(
            &mut self,
            tasks: &[u32],
            query_id: u64,
            query: &Mat,
            quorum: usize,
        ) -> Vec<SignedResponse> {
            assert_eq!(quorum, 1, "hard quorum must stay at strips=1 so hung task 1 cannot stall");
            tasks
                .iter()
                .filter_map(|&t| self.answer(t, query_id, query))
                .collect()
        }
    }

    let mut code = ClearRows::new(x.clone(), 2, &w);
    let out = grid
        .run_with_entropy(&mut code, &[0, 1], &mut HungTaskOne(&mut fleet), &[0x55u8; 32])
        .expect("honest worker 0 satisfies strips=1 without waiting on hung worker 1");
    assert_eq!(out.output, matmul(&x, &w));
    assert!(out.failed.is_empty());
}
