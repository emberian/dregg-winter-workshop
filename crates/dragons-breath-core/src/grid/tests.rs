extern crate std;

use super::*;
use crate::column_fountain::CertError;
use crate::field::{fadd, matmul, Xof};
use ed25519_dalek::SigningKey;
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
    keys: Vec<SigningKey>,
    byzantine: BTreeSet<u32>,
    straggle_permille: u64,
    stragglers: BTreeMap<[u8; 32], BTreeSet<u32>>,
    rng: Xof,
    busy: Duration,
}

impl Fleet {
    fn new(w: &Mat, fountain: &ColumnFountain, n: usize, straggle_permille: u64, byz: &[u32]) -> (Fleet, BTreeMap<u32, VerifyingKey>) {
        let strips: Vec<Mat> = (0..n as u32).map(|t| fountain.strip_for(w, t)).collect();
        let keys: Vec<SigningKey> = (0..n)
            .map(|i| {
                let mut seed = [0x42u8; 32];
                seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
                SigningKey::from_bytes(&seed)
            })
            .collect();
        let workers = keys.iter().enumerate().map(|(i, k)| (i as u32, k.verifying_key())).collect();
        let fleet = Fleet {
            strips,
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
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse> {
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
        let signed = SignedResponse::sign(task, context, &a, &self.keys[task as usize]);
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
    workers: BTreeMap<u32, VerifyingKey>,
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
    let grid = Grid2D::new(fountain, n, e, workers.clone()).unwrap();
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
    let mut tamper = |task: u32, ctx: [u8; 32], q: &Mat| {
        let mut a = fleet.answer(task, ctx, q)?;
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
