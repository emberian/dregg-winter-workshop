//! The `DRGBRTH1` row-batch protocol: `spray`, `catalyze`, `ignite` for `Y = X W` over `M31`, with `X`
//! (`rows x K`) private and `W` (`K x N`) public.
//!
//! ## Encoding
//! `X` is split into `k` row blocks of `rb` rows each (zero padded). The client draws `T` uniform mask blocks
//! `R_1..R_T` from its private entropy. Droplet `m` is
//!
//! `q_m = sum_j a_mj X_j + sum_t c_mt R_t + G e_m`
//!
//! * `a_m` is sparse: droplet `m < k` is the systematic block `X_m` (degree one), later droplets are an LT
//!   draw (robust-soliton degree, uniform support, uniform nonzero coefficients). It is rateless: any id
//!   below `2^31 - T - 1` is a valid droplet.
//! * `c_m` is a row of a Cauchy matrix, `c_mt = 1/(beta_m - t)` with `beta_m = T + 1 + m`; any `T` droplets
//!   have independent mask rows, so any `T` queries are jointly uniform whatever `X` is (Shannon secrecy,
//!   [`Sprayer::collusion_leak_dims`] measures this on a concrete droplet set).
//! * `G e_m` is the Dual-LPN mask of [`crate::raa`], one sparse `e` per row. It protects `X` once more than
//!   `T` queries are in a coalition's hands; its strength is an assumption sized by [`crate::security`].
//!
//! The worker computes `q_m W` ([`catalyze`]), one plain `M31` matmul. The client never computes `R_t W`:
//! the products of the masks are unknowns of the decoding system, which is why `k + T` independent droplets
//! are needed instead of `k`.
//!
//! ## Checking and decoding
//! [`Sieve`] holds the secret Freivalds probes and, per issued droplet, the probe images `q_m r_p`; it never
//! reads the ramp, the masks or the noise, so [`Sprayer::spark_check`] runs on a response before any decoder
//! state is touched. A response `y` passes iff `y r_p = q_m (W r_p)` for every probe; a wrong response passes
//! with probability about `p^-probes` against a worker that does not know the probes.
//!
//! [`Sprayer::ignite`] keeps the responses that pass, subtracts the noise contribution `e_m^T HW`, and solves
//! the system over the unknowns `X_j W` (sparse in the LT rows) and `R_t W` (dense, inactivated up front)
//! by peeling with further inactivation; the inactive unknowns are solved by dense Gaussian elimination.

use crate::field::{batch_finv, dot, finv, fmul, fneg, fsub, le_blocks, lincomb, matmul, Mat, Xof, P};
use crate::raa::WeightHint;
use crate::security::Params;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;

// ---------------------------------------------------------------------------------------------
// Wire format
// ---------------------------------------------------------------------------------------------

pub const MAGIC: &[u8; 8] = b"DRGBRTH1";
pub const WIRE_VERSION: u8 = 1;
const KIND_QUERY: u8 = 1;
const KIND_RESPONSE: u8 = 2;
/// magic, version, kind, id, rows, cols.
pub const HEADER_BYTES: usize = 8 + 1 + 1 + 8 + 4 + 4;

/// Exact size of an encoded query of `rows x cols` field elements.
pub fn query_bytes(rows: usize, cols: usize) -> usize {
    HEADER_BYTES + 4 * rows * cols
}
/// Exact size of an encoded response of `rows x cols` field elements.
pub fn response_bytes(rows: usize, cols: usize) -> usize {
    HEADER_BYTES + 4 * rows * cols
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireError {
    Short,
    BadMagic,
    BadVersion(u8),
    BadKind(u8),
    BadShape,
    /// An element is not a canonical `M31` value.
    OutOfField,
}

fn put_frame(kind: u8, id: u64, m: &Mat) -> Vec<u8> {
    let mut out = Vec::with_capacity(HEADER_BYTES + 4 * m.d.len());
    out.extend_from_slice(MAGIC);
    out.push(WIRE_VERSION);
    out.push(kind);
    out.extend_from_slice(&id.to_le_bytes());
    out.extend_from_slice(&(m.r as u32).to_le_bytes());
    out.extend_from_slice(&(m.c as u32).to_le_bytes());
    le_blocks(&m.d, |b| {
        out.extend_from_slice(b);
    });
    out
}

fn take_frame(kind: u8, b: &[u8]) -> Result<(u64, Mat), WireError> {
    if b.len() < HEADER_BYTES {
        return Err(WireError::Short);
    }
    if &b[..8] != MAGIC {
        return Err(WireError::BadMagic);
    }
    if b[8] != WIRE_VERSION {
        return Err(WireError::BadVersion(b[8]));
    }
    if b[9] != kind {
        return Err(WireError::BadKind(b[9]));
    }
    let id = u64::from_le_bytes(b[10..18].try_into().unwrap());
    let r = u32::from_le_bytes(b[18..22].try_into().unwrap()) as usize;
    let c = u32::from_le_bytes(b[22..26].try_into().unwrap()) as usize;
    let want = r.checked_mul(c).and_then(|n| n.checked_mul(4)).ok_or(WireError::BadShape)?;
    if b.len() - HEADER_BYTES != want {
        return Err(if b.len() - HEADER_BYTES < want { WireError::Short } else { WireError::BadShape });
    }
    let d: Vec<u32> = b[HEADER_BYTES..].chunks_exact(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect();
    if d.iter().fold(0, |m, &v| m.max(v)) >= P {
        return Err(WireError::OutOfField);
    }
    Ok((id, Mat { r, c, d }))
}

/// A query the worker multiplies by the weight.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Droplet {
    pub id: u64,
    pub query: Mat,
}

impl Droplet {
    pub fn encode(&self) -> Vec<u8> {
        put_frame(KIND_QUERY, self.id, &self.query)
    }
    pub fn decode(b: &[u8]) -> Result<Droplet, WireError> {
        take_frame(KIND_QUERY, b).map(|(id, query)| Droplet { id, query })
    }
    pub fn wire_len(&self) -> usize {
        query_bytes(self.query.r, self.query.c)
    }
}

pub fn encode_response(id: u64, response: &Mat) -> Vec<u8> {
    put_frame(KIND_RESPONSE, id, response)
}
pub fn decode_response(b: &[u8]) -> Result<(u64, Mat), WireError> {
    take_frame(KIND_RESPONSE, b)
}

/// Worker side: `query * W`, one plain `M31` matmul.
pub fn catalyze(w: &Mat, d: &Droplet) -> Mat {
    matmul(&d.query, w)
}

// ---------------------------------------------------------------------------------------------
// Spark check
// ---------------------------------------------------------------------------------------------

/// Everything the response check needs and nothing else: the secret probe vectors, their images under the
/// weight, and per issued droplet the products `q_m (W r_p)`.
pub struct Sieve {
    probes: Vec<Vec<u32>>,
    expect: BTreeMap<u64, Vec<u32>>,
    images: Vec<Vec<u32>>,
    rb: usize,
    n: usize,
}

impl Sieve {
    fn new(hint: &WeightHint, probes: usize, rb: usize, x: &mut Xof) -> Sieve {
        let bank = hint.bank();
        let (mut ps, mut imgs) = (Vec::new(), Vec::new());
        for _ in 0..probes.max(1) {
            let a: Vec<u32> = (0..bank.c).map(|_| x.m31_nonzero()).collect();
            ps.push((0..bank.r).map(|i| dot(bank.row(i), &a)).collect());
            imgs.push((0..hint.wbank.r).map(|i| dot(hint.wbank.row(i), &a)).collect());
        }
        Sieve { probes: ps, expect: BTreeMap::new(), images: imgs, rb, n: hint.cols }
    }

    fn register(&mut self, id: u64, q: &Mat) {
        let mut e = Vec::with_capacity(q.r * self.images.len());
        for l in 0..q.r {
            for u in &self.images {
                e.push(dot(q.row(l), u));
            }
        }
        self.expect.insert(id, e);
    }

    /// `response * r_p - query * (W r_p)` for every row and probe. `None` for an unknown id or a response of
    /// the wrong shape. The residual is linear in `(query, response)`: when both are additively shared among
    /// several holders of the same probes, the sum of their residuals is the residual of the sums.
    pub fn residual(&self, id: u64, response: &Mat) -> Option<Vec<u32>> {
        let exp = self.expect.get(&id)?;
        if response.r != self.rb || response.c != self.n || response.d.iter().any(|&v| v >= P) {
            return None;
        }
        let np = self.probes.len();
        Some(
            (0..self.rb)
                .flat_map(|l| self.probes.iter().enumerate().map(move |(p, r)| fsub(dot(response.row(l), r), exp[l * np + p])))
                .collect(),
        )
    }

    /// Does `response` satisfy `response * r_p = query * (W r_p)` for every probe? `false` for an unknown id
    /// or a response of the wrong shape.
    pub fn check(&self, id: u64, response: &Mat) -> bool {
        self.residual(id, response).is_some_and(|r| r.iter().all(|&v| v == 0))
    }
}

// ---------------------------------------------------------------------------------------------
// Sprayer
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SprayError {
    /// Fewer independent verified droplets than the system needs; send more (the code is rateless).
    Stall { have: usize, need: usize },
    Shape,
    /// Verified droplets disagree; cannot happen unless a check was bypassed.
    Inconsistent,
}

/// What the last [`Sprayer::ignite`] did.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IgniteReport {
    /// Ids that passed the spark check and reached the decoder.
    pub accepted: Vec<u64>,
    /// Ids the spark check refused (never decoded).
    pub rejected: Vec<u64>,
    /// Unknowns resolved by peeling.
    pub peeled: usize,
    /// Unknowns solved by dense elimination (the masks plus whatever peeling had to inactivate).
    pub inactivated: usize,
}

struct Desc {
    data: Vec<(usize, u32)>,
    mask: Vec<u32>,
}

pub struct Sprayer<'a> {
    params: Params,
    hint: &'a WeightHint,
    label: Vec<u8>,
    /// Keys the LT draws and the probes.
    entropy: [u8; 32],
    /// Keys the mask blocks and the noise.
    secret: [u8; 32],
    rb: usize,
    rows: usize,
    blocks: Vec<Mat>,
    masks: Vec<Mat>,
    cdf: Vec<f64>,
    sieve: Sieve,
    report: IgniteReport,
}

/// Cumulative robust-soliton distribution over `k` symbols: `cdf[d - 1] = Pr[degree <= d]`.
fn robust_soliton_cdf(k: usize, c: f64, delta: f64) -> Vec<f64> {
    let kf = k as f64;
    let r = c * libm::log(kf / delta) * libm::sqrt(kf);
    let split = if r > 0.0 { libm::floor(kf / r) as usize } else { 0 };
    let tau = |d: usize| {
        let df = d as f64;
        if d < split {
            r / (df * kf)
        } else if d == split {
            r * libm::log(r / delta) / kf
        } else {
            0.0
        }
    };
    let beta: f64 = (1..=k).map(tau).sum::<f64>() + (1..=k).map(|d| if d == 1 { 1.0 / kf } else { 1.0 / (d as f64 * (d as f64 - 1.0)) }).sum::<f64>();
    let mut cdf = Vec::with_capacity(k);
    let mut acc = 0.0;
    for d in 1..=k {
        let rho = if d == 1 { 1.0 / kf } else { 1.0 / (d as f64 * (d as f64 - 1.0)) };
        acc += (rho + tau(d)) / beta;
        cdf.push(acc);
    }
    cdf[k - 1] = 1.0;
    cdf
}

impl<'a> Sprayer<'a> {
    /// Start a stage `Y = x * W` for the weight behind `hint`. `entropy` is the client's private randomness
    /// for this stage (masks, noise, probes, LT draws); reuse across stages breaks the masks. `label` binds
    /// the droplets to a stage name.
    pub fn new(params: &Params, hint: &'a WeightHint, entropy: &[u8; 32], x: &Mat, label: &[u8]) -> Sprayer<'a> {
        Self::new_share(params, hint, entropy, entropy, x, label)
    }

    /// One holder's side of a jointly sprayed stage, where `X = sum_s X_s` is additively shared. Every holder
    /// passes the same `joint` entropy (LT draws and probes, so droplet `m` combines the same blocks with the
    /// same coefficients everywhere) and its own `secret` entropy (mask blocks and noise). Droplet `m` of the
    /// stage is the sum of the holders' droplets `m`, a droplet of `X` under the summed masks and noise. Each
    /// holder adds full weight noise, so one honest holder's noise protects the sum against the others.
    ///
    /// Responses reach the holders as additive shares: sum [`Sprayer::residual`] across holders to check a
    /// droplet, then decode the accepted ones with [`Sprayer::ignite_prechecked`] to get a share of `X W`.
    pub fn new_share(params: &Params, hint: &'a WeightHint, joint: &[u8; 32], secret: &[u8; 32], x: &Mat, label: &[u8]) -> Sprayer<'a> {
        assert_eq!(x.c, hint.rows, "x columns must equal the weight rows");
        assert_eq!(params.inner_dim, hint.rows, "params.inner_dim must equal the weight rows");
        assert_eq!(params.rep, hint.raa.rep, "hint was built for a different repetition factor");
        assert!(params.k_rows >= 1 && x.r >= 1);
        let k = params.k_rows;
        let rb = x.r.div_ceil(k);
        let mut padded = x.clone();
        padded.d.resize(rb * k * x.c, 0);
        padded.r = rb * k;
        let blocks = (0..k).map(|j| padded.rows(j * rb, (j + 1) * rb)).collect();
        let masks = (0..params.t)
            .map(|t| Mat::rand(rb, x.c, &mut Xof::new(&[b"DRGBRTH1/R", secret, label, &(t as u64).to_le_bytes()])))
            .collect();
        let mut px = Xof::new(&[b"DRGBRTH1/PROBE", joint, label]);
        let sieve = Sieve::new(hint, params.probes, rb, &mut px);
        Sprayer {
            params: params.clone(),
            hint,
            label: label.to_vec(),
            entropy: *joint,
            secret: *secret,
            rb,
            rows: x.r,
            blocks,
            masks,
            cdf: robust_soliton_cdf(k, 0.1, 0.5),
            sieve,
            report: IgniteReport::default(),
        }
    }

    /// Largest usable droplet id.
    pub fn max_id(&self) -> u64 {
        P as u64 - self.params.t as u64 - 2
    }
    /// Verified, independent droplets needed to decode: `k + T`.
    pub fn needed(&self) -> usize {
        self.params.k_rows + self.params.t
    }
    /// Rows per block.
    pub fn block_rows(&self) -> usize {
        self.rb
    }
    pub fn sieve(&self) -> &Sieve {
        &self.sieve
    }
    pub fn last_report(&self) -> &IgniteReport {
        &self.report
    }

    fn desc(&self, id: u64) -> Desc {
        assert!(id <= self.max_id(), "droplet id out of range");
        let t = self.params.t;
        let beta = (t as u64 + 1 + id) as u32;
        let mut mask: Vec<u32> = (0..t).map(|j| fsub(beta, j as u32)).collect();
        batch_finv(&mut mask);
        let k = self.params.k_rows;
        if id < k as u64 {
            return Desc { data: vec![(id as usize, 1)], mask };
        }
        let mut x = Xof::new(&[b"DRGBRTH1/LT", &self.entropy, &self.label, &id.to_le_bytes()]);
        let u = x.unit_f64();
        let degree = self.cdf.iter().position(|&c| u < c).map_or(k, |i| i + 1);
        let sup = distinct_sorted(&mut x, degree, k as u64);
        Desc { data: sup.into_iter().map(|j| (j as usize, x.m31_nonzero())).collect(), mask }
    }

    /// Dense data row (length `k`) and mask row (length `T`) of droplet `id` over the blocks and masks.
    pub fn coefficients(&self, id: u64) -> (Vec<u32>, Vec<u32>) {
        let d = self.desc(id);
        let mut data = vec![0u32; self.params.k_rows];
        for (j, a) in d.data {
            data[j] = a;
        }
        (data, d.mask)
    }

    /// The noise of droplet `id`: for each of the `rb` rows, `noise_weight` distinct positions with nonzero
    /// values.
    fn noise(&self, id: u64) -> Vec<Vec<(u32, u32)>> {
        let n = self.hint.raa.n();
        let w = self.params.noise_weight.min(n);
        let mut x = Xof::new(&[b"DRGBRTH1/E", &self.secret, &self.label, &id.to_le_bytes()]);
        (0..self.rb)
            .map(|_| {
                let pos = distinct_sorted(&mut x, w, n as u64);
                pos.into_iter().map(|p| (p, x.m31_nonzero())).collect()
            })
            .collect()
    }

    /// `e^T HW` for each row of droplet `id`: the noise's contribution to the worker's response.
    fn correction(&self, id: u64) -> Mat {
        let n = self.hint.cols;
        let mut m = Mat::zeros(self.rb, n);
        for (l, row) in self.noise(id).iter().enumerate() {
            let terms: Vec<(u32, &[u32])> = row.iter().map(|&(pos, v)| (v, self.hint.hw.row(pos as usize))).collect();
            lincomb(m.row_mut(l), &terms);
        }
        m
    }

    /// Spray: build droplet `id` and remember its probe images.
    pub fn droplet(&mut self, id: u64) -> Droplet {
        let d = self.desc(id);
        let mut q = Mat::zeros(self.rb, self.hint.rows);
        let terms: Vec<(u32, &[u32])> = d
            .data
            .iter()
            .map(|&(j, a)| (a, &self.blocks[j].d[..]))
            .chain(d.mask.iter().zip(&self.masks).map(|(&c, m)| (c, &m.d[..])))
            .collect();
        lincomb(&mut q.d, &terms);
        if self.params.noise_weight > 0 {
            let mut u_scratch = vec![0u32; self.hint.raa.n()];
            for (l, row) in self.noise(id).iter().enumerate() {
                self.hint.raa.syndrome_sparse_add(row, &mut u_scratch, q.row_mut(l));
            }
        }
        self.sieve.register(id, &q);
        Droplet { id, query: q }
    }

    /// Pre-peel check: needs no ramp, mask or noise secret and reads none.
    pub fn spark_check(&self, id: u64, response: &Mat) -> bool {
        self.sieve.check(id, response)
    }

    /// See [`Sieve::residual`].
    pub fn residual(&self, id: u64, response: &Mat) -> Option<Vec<u32>> {
        self.sieve.residual(id, response)
    }

    /// Decode response shares whose droplets the holders have already checked jointly (see
    /// [`Sprayer::new_share`]); returns this holder's share of `X W`. No check is made here: a share on its own
    /// satisfies neither the spark check nor the redundant equations. Which equations are solved depends only
    /// on the droplet ids, so holders that pass the same ids in the same order apply the same linear map.
    pub fn ignite_prechecked(&mut self, shares: &[(u64, Mat)]) -> Result<Mat, SprayError> {
        let mut seen = BTreeSet::new();
        let good: Vec<&(u64, Mat)> = shares.iter().filter(|r| seen.insert(r.0)).collect();
        if good
            .iter()
            .any(|r| r.1.r != self.rb || r.1.c != self.hint.cols || r.1.d.iter().any(|&v| v >= P))
        {
            return Err(SprayError::Shape);
        }
        let rep = IgniteReport { accepted: good.iter().map(|r| r.0).collect(), ..IgniteReport::default() };
        self.decode(good, rep, false)
    }

    /// Check every response, decode from those that pass, return `X W` (`rows x N`).
    pub fn ignite(&mut self, responses: &[(u64, Mat)]) -> Result<Mat, SprayError> {
        let mut rep = IgniteReport::default();
        let mut seen = BTreeSet::new();
        let mut good: Vec<&(u64, Mat)> = Vec::new();
        for r in responses {
            if !self.sieve.check(r.0, &r.1) {
                rep.rejected.push(r.0);
            } else if seen.insert(r.0) {
                good.push(r);
            }
        }
        rep.accepted = good.iter().map(|r| r.0).collect();
        self.decode(good, rep, true)
    }

    fn decode(&mut self, good: Vec<&(u64, Mat)>, mut rep: IgniteReport, consistent: bool) -> Result<Mat, SprayError> {
        let need = self.needed();
        let k = self.params.k_rows;
        if good.len() < need {
            let have = good.len();
            self.report = rep;
            return Err(SprayError::Stall { have, need });
        }
        let eqs: Vec<EqRow> = good
            .iter()
            .map(|(id, y)| {
                let d = self.desc(*id);
                // Data unknowns ascending, then the mask unknowns `k..k + T`: already sorted.
                let coef: Vec<(u32, u32)> = d
                    .data
                    .into_iter()
                    .map(|(j, a)| (j as u32, a))
                    .chain(d.mask.into_iter().enumerate().map(|(t, c)| ((k + t) as u32, c)))
                    .collect();
                let mut rhs = y.clone();
                if self.params.noise_weight > 0 {
                    rhs.sub_assign(&self.correction(*id));
                }
                EqRow { coef, rhs }
            })
            .collect();
        let solved = solve(k, self.params.t, eqs, consistent);
        let (blocks, peeled, inactivated) = match solved {
            Ok(s) => s,
            Err(e) => {
                self.report = rep;
                return Err(e);
            }
        };
        rep.peeled = peeled;
        rep.inactivated = inactivated;
        self.report = rep;
        let n = self.hint.cols;
        let mut out = Mat::zeros(self.rb * k, n);
        for (j, b) in blocks.iter().enumerate() {
            out.d[j * self.rb * n..(j + 1) * self.rb * n].copy_from_slice(&b.d);
        }
        out.d.truncate(self.rows * n);
        out.r = self.rows;
        Ok(out)
    }

    /// Exact count of dimensions of `X` the queries `ids` reveal through the ramp:
    /// `rank([A_S | C_S]) - rank(C_S)` over `M31`. Zero means their joint view is independent of `X`
    /// (always the case for `|S| <= T`).
    pub fn collusion_leak_dims(&self, ids: &[u64]) -> usize {
        let rows: Vec<(Vec<u32>, Vec<u32>)> = ids.iter().map(|&i| self.coefficients(i)).collect();
        let full: Vec<Vec<u32>> = rows.iter().map(|(a, c)| a.iter().chain(c).cloned().collect()).collect();
        let masks: Vec<Vec<u32>> = rows.into_iter().map(|(_, c)| c).collect();
        rank(&full) - rank(&masks)
    }
}

/// Row rank over `M31`.
pub fn rank(rows: &[Vec<u32>]) -> usize {
    let mut a: Vec<Vec<u32>> = rows.to_vec();
    let (m, n) = (a.len(), a.first().map_or(0, |r| r.len()));
    let mut r = 0;
    for c in 0..n {
        if r == m {
            break;
        }
        let Some(p) = (r..m).find(|&i| a[i][c] != 0) else { continue };
        a.swap(r, p);
        let iv = finv(a[r][c]);
        for j in c..n {
            a[r][j] = fmul(a[r][j], iv);
        }
        for i in r + 1..m {
            let f = a[i][c];
            if f != 0 {
                for j in c..n {
                    a[i][j] = fsub(a[i][j], fmul(f, a[r][j]));
                }
            }
        }
        r += 1;
    }
    r
}

/// Smallest `M >= need` such that `P[Binomial(M, 1 - fail) < need] <= target`: the first dispatch stalls
/// with at most probability `target`.
pub fn droplets_for_no_stall(need: usize, fail: f64, target: f64) -> usize {
    if fail <= 0.0 {
        return need;
    }
    let surv = 1.0 - fail;
    for m in need..need * 40 + 64 {
        let mut ln_c = 0.0f64;
        let mut tail = 0.0f64;
        for j in 0..need {
            if j > 0 {
                ln_c += libm::log((m - j + 1) as f64) - libm::log(j as f64);
            }
            tail += libm::exp(ln_c + j as f64 * libm::log(surv) + (m - j) as f64 * libm::log(fail));
        }
        if tail <= target {
            return m;
        }
    }
    need * 40 + 64
}

// ---------------------------------------------------------------------------------------------
// Peeling with inactivation
// ---------------------------------------------------------------------------------------------

/// `count` distinct values of `x.below(bound)` in ascending order: draws repeat until `count` distinct
/// ones are seen.
fn distinct_sorted(x: &mut Xof, count: usize, bound: u64) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::with_capacity(count);
    while v.len() < count {
        let d = x.below(bound) as u32;
        if let Err(i) = v.binary_search(&d) {
            v.insert(i, d);
        }
    }
    v
}

/// One equation `sum_c coef[c] U_c = rhs` over the symbol unknowns `U_0..U_{k-1}` (data) and
/// `U_k..U_{k+T-1}` (masks).
struct EqRow {
    /// `(unknown, coefficient)` ascending by unknown, every coefficient nonzero.
    coef: Vec<(u32, u32)>,
    rhs: Mat,
}

impl EqRow {
    fn get(&self, c: u32) -> Option<u32> {
        self.coef.binary_search_by_key(&c, |e| e.0).ok().map(|i| self.coef[i].1)
    }
    fn placeholder() -> EqRow {
        EqRow { coef: Vec::new(), rhs: Mat::zeros(0, 0) }
    }
}

/// `dst - f * src` with unknown `j` dropped from both, entries that cancel removed; written to `out`.
fn eliminate(dst: &[(u32, u32)], f: u32, src: &[(u32, u32)], j: u32, out: &mut Vec<(u32, u32)>) {
    out.clear();
    let (mut a, mut b) = (dst.iter().copied().peekable(), src.iter().copied().filter(|e| e.0 != j).peekable());
    loop {
        let (c, v) = match (a.peek().copied(), b.peek().copied()) {
            (None, None) => break,
            (Some((ca, va)), Some((cb, vb))) if ca == cb => {
                a.next();
                b.next();
                (ca, fsub(va, fmul(f, vb)))
            }
            (Some((ca, va)), Some((cb, _))) if ca < cb => {
                a.next();
                (ca, va)
            }
            (Some(e), None) => {
                a.next();
                e
            }
            (_, Some((cb, vb))) => {
                b.next();
                (cb, fneg(fmul(f, vb)))
            }
        };
        if c != j && v != 0 {
            out.push((c, v));
        }
    }
}

const ACTIVE: u8 = 0;
const INACTIVE: u8 = 1;
const PIVOT: u8 = 2;

/// Solve for the `k` data unknowns. The `T` mask unknowns are inactive from the start; a row with exactly
/// one active unknown is a pivot for it (peeling), and when none exists the active unknown that occurs in
/// the most rows is inactivated. The inactive unknowns are then solved by dense Gaussian elimination on the
/// rows that remain. Returns `(data unknowns, peeled, inactivated)`.
fn solve(k: usize, t: usize, mut rows: Vec<EqRow>, consistent: bool) -> Result<(Vec<Mat>, usize, usize), SprayError> {
    let total = k + t;
    let mut state = vec![ACTIVE; total];
    for s in state.iter_mut().skip(k) {
        *s = INACTIVE;
    }
    let mut col_rows: Vec<Vec<usize>> = vec![Vec::new(); k];
    let mut adeg = vec![0usize; rows.len()];
    for (r, row) in rows.iter().enumerate() {
        for &(c, _) in &row.coef {
            if (c as usize) < k {
                col_rows[c as usize].push(r);
                adeg[r] += 1;
            }
        }
    }
    let mut used = vec![false; rows.len()];
    let mut queue: Vec<usize> = (0..rows.len()).filter(|&r| adeg[r] == 1).collect();
    let mut pivots: Vec<(usize, usize)> = Vec::new(); // (row, unknown)
    let mut active_left = k;
    let mut scratch: Vec<(u32, u32)> = Vec::new();
    loop {
        while let Some(r) = queue.pop() {
            if used[r] || adeg[r] != 1 {
                continue;
            }
            let (j, a) = *rows[r].coef.iter().find(|e| state[e.0 as usize] == ACTIVE).unwrap();
            let j = j as usize;
            let inv = finv(a);
            for e in rows[r].coef.iter_mut() {
                e.1 = fmul(e.1, inv);
            }
            for v in rows[r].rhs.d.iter_mut() {
                *v = fmul(*v, inv);
            }
            used[r] = true;
            state[j] = PIVOT;
            active_left -= 1;
            pivots.push((r, j));
            // Every row eliminated against the pivot is unused, so never the pivot row itself.
            let pivot = core::mem::replace(&mut rows[r], EqRow::placeholder());
            for &r2 in &col_rows[j] {
                if used[r2] {
                    continue;
                }
                let Some(f) = rows[r2].get(j as u32) else { continue };
                eliminate(&rows[r2].coef, f, &pivot.coef, j as u32, &mut scratch);
                core::mem::swap(&mut rows[r2].coef, &mut scratch);
                rows[r2].rhs.axpy(fneg(f), &pivot.rhs);
                adeg[r2] -= 1;
                if adeg[r2] == 1 {
                    queue.push(r2);
                }
            }
            rows[r] = pivot;
        }
        if active_left == 0 {
            break;
        }
        // Stuck: inactivate the active unknown that occurs in the most live rows, chosen from a live row of
        // least active degree. If no live row has an active unknown, the remaining ones are uncovered.
        let pick = (0..rows.len()).filter(|&r| !used[r] && adeg[r] >= 2).min_by_key(|&r| adeg[r]);
        let Some(r0) = pick else {
            for c in 0..k {
                if state[c] == ACTIVE {
                    state[c] = INACTIVE;
                }
            }
            break;
        };
        let live = |c: usize| col_rows[c].iter().filter(|&&r| !used[r] && rows[r].get(c as u32).is_some()).count();
        let c = rows[r0]
            .coef
            .iter()
            .map(|e| e.0 as usize)
            .filter(|&c| state[c] == ACTIVE)
            .max_by_key(|&c| live(c))
            .unwrap();
        state[c] = INACTIVE;
        active_left -= 1;
        for &r2 in &col_rows[c] {
            if !used[r2] && rows[r2].get(c as u32).is_some() {
                adeg[r2] -= 1;
                if adeg[r2] == 1 {
                    queue.push(r2);
                }
            }
        }
    }
    // Dense phase over the inactive unknowns.
    let inactive: Vec<usize> = (0..total).filter(|&c| state[c] == INACTIVE).collect();
    let mut col_of = vec![usize::MAX; total];
    for (i, &c) in inactive.iter().enumerate() {
        col_of[c] = i;
    }
    let m = inactive.len();
    let mut dense: Vec<(Vec<u32>, Mat)> = (0..rows.len())
        .filter(|&r| !used[r])
        .map(|r| {
            let mut v = vec![0u32; m];
            for &(c, a) in &rows[r].coef {
                v[col_of[c as usize]] = a;
            }
            (v, core::mem::replace(&mut rows[r].rhs, Mat::zeros(0, 0)))
        })
        .collect();
    let mut rk = 0;
    for col in 0..m {
        let Some(p) = (rk..dense.len()).find(|&r| dense[r].0[col] != 0) else {
            return Err(SprayError::Stall { have: pivots.len() + rk, need: total });
        };
        dense.swap(rk, p);
        let inv = finv(dense[rk].0[col]);
        for v in dense[rk].0.iter_mut() {
            *v = fmul(*v, inv);
        }
        for v in dense[rk].1.d.iter_mut() {
            *v = fmul(*v, inv);
        }
        // Rows reduced against the pivot skip `rk`, so it can step out of the table meanwhile.
        let (pv, pm) = core::mem::replace(&mut dense[rk], (Vec::new(), Mat::zeros(0, 0)));
        for (r, (v, mat)) in dense.iter_mut().enumerate() {
            if r == rk || v[col] == 0 {
                continue;
            }
            let f = v[col];
            for (a, &b) in v.iter_mut().zip(&pv) {
                *a = fsub(*a, fmul(f, b));
            }
            mat.axpy(fneg(f), &pm);
        }
        dense[rk] = (pv, pm);
        rk += 1;
    }
    if consistent && dense[rk..].iter().any(|(_, mat)| mat.d.iter().any(|&v| v != 0)) {
        return Err(SprayError::Inconsistent);
    }
    // Back-substitution: each pivot row holds one data unknown plus inactive unknowns only.
    let mut out: Vec<Option<Mat>> = vec![None; k];
    for &(r, j) in &pivots {
        let mut v = core::mem::replace(&mut rows[r].rhs, Mat::zeros(0, 0));
        for &(c, a) in &rows[r].coef {
            if c as usize != j {
                v.axpy(fneg(a), &dense[col_of[c as usize]].1);
            }
        }
        out[j] = Some(v);
    }
    for (c, &u) in inactive.iter().enumerate() {
        if u < k {
            out[u] = Some(core::mem::replace(&mut dense[c].1, Mat::zeros(0, 0)));
        }
    }
    // Every data unknown was either peeled or inactivated and then solved densely.
    let out = out.into_iter().map(|m| m.expect("data unknown left unsolved")).collect();
    Ok((out, pivots.len(), m))
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use crate::field::fadd;
    use crate::security::SecurityTier;

    fn setup(inner: usize, n: usize, k: usize, t: usize) -> (Params, Mat) {
        let mut p = Params::new(SecurityTier::TestFast, inner, k, t).unwrap();
        p.noise_weight = 6.min(inner);
        let mut x = Xof::new(&[b"w", &(inner as u64).to_le_bytes()]);
        (p, Mat::rand(inner, n, &mut x))
    }

    fn entropy(tag: u8) -> [u8; 32] {
        [tag; 32]
    }

    fn serve(sp: &mut Sprayer, w: &Mat, ids: &[u64]) -> Vec<(u64, Mat)> {
        ids.iter()
            .map(|&id| {
                let d = sp.droplet(id);
                (id, catalyze(w, &d))
            })
            .collect()
    }

    #[test]
    fn systematic_recovery() {
        for (rows, k, t) in [(8usize, 4usize, 2usize), (1, 1, 1), (5, 3, 0), (13, 4, 3)] {
            let (p, w) = setup(24, 10, k, t);
            let hint = WeightHint::new(w.clone(), &p, &entropy(1));
            let mut xr = Xof::new(&[b"x", &(rows as u64).to_le_bytes()]);
            let x = Mat::rand(rows, 24, &mut xr);
            let mut sp = Sprayer::new(&p, &hint, &entropy(2), &x, b"stage0");
            let ids: Vec<u64> = (0..(k + t) as u64).collect();
            let resp = serve(&mut sp, &w, &ids);
            assert!(resp.iter().all(|(id, y)| sp.spark_check(*id, y)));
            let y = sp.ignite(&resp).unwrap();
            assert_eq!(y, matmul(&x, &w), "rows={rows} k={k} t={t}");
        }
    }

    #[test]
    fn decode_from_any_sufficient_subset_with_loss() {
        let (k, t) = (16usize, 2usize);
        let (p, w) = setup(32, 12, k, t);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let x = Mat::rand(32, 32, &mut Xof::new(&[b"x"]));
        let truth = matmul(&x, &w);
        let (mut stalls, mut trials, mut extra_total) = (0, 0, 0);
        for seed in 0..40u64 {
            let mut sp = Sprayer::new(&p, &hint, &entropy(3), &x, &seed.to_le_bytes());
            let mut ids: Vec<u64> = (0..64).collect();
            let mut rng = Xof::new(&[b"loss", &seed.to_le_bytes()]);
            for i in (1..ids.len()).rev() {
                ids.swap(i, rng.below(i as u64 + 1) as usize);
            }
            let all = serve(&mut sp, &w, &ids);
            let kept: Vec<(u64, Mat)> = all.into_iter().filter(|_| rng.unit_f64() >= 0.25).collect();
            trials += 1;
            // feed prefixes of the surviving set until it decodes
            let mut got = None;
            for upto in sp.needed()..=kept.len() {
                match sp.ignite(&kept[..upto]) {
                    Ok(y) => {
                        got = Some((y, upto));
                        break;
                    }
                    Err(SprayError::Stall { .. }) => stalls += 1,
                    Err(e) => panic!("{e:?}"),
                }
            }
            let (y, upto) = got.expect("48 surviving droplets must decode");
            assert_eq!(y, truth);
            extra_total += upto - sp.needed();
        }
        std::println!("loss 25%: {trials} trials, {stalls} stalled attempts, mean extra droplets over k+T = {:.2}", extra_total as f64 / trials as f64);
    }

    #[test]
    fn larger_batch_peels_and_inactivates() {
        let (k, t) = (64usize, 2usize);
        let (p, w) = setup(16, 4, k, t);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let x = Mat::rand(64, 16, &mut Xof::new(&[b"x"]));
        let truth = matmul(&x, &w);
        let mut sp = Sprayer::new(&p, &hint, &entropy(3), &x, b"big");
        // drop every fourth systematic droplet so the LT rows have to carry the load
        let ids: Vec<u64> = (0..160u64).filter(|i| *i >= 64 || i % 4 != 0).collect();
        let resp = serve(&mut sp, &w, &ids);
        assert_eq!(sp.ignite(&resp).unwrap(), truth);
        let r = sp.last_report();
        std::println!("k=64 T=2, {} droplets: peeled {} inactivated {}", r.accepted.len(), r.peeled, r.inactivated);
        assert!(r.peeled > 0 && r.peeled + r.inactivated == 66);
    }

    #[test]
    fn everyday80_end_to_end_576() {
        let p = Params::new(SecurityTier::Everyday80, 576, 4, 2).unwrap();
        let w = Mat::rand(576, 256, &mut Xof::new(&[b"w-e2e"]));
        let t0 = std::time::Instant::now();
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let t_hint = t0.elapsed();
        let x = Mat::rand(4, 576, &mut Xof::new(&[b"x-e2e"]));
        let t0 = std::time::Instant::now();
        let mut sp = Sprayer::new(&p, &hint, &entropy(2), &x, b"e2e");
        let ids: Vec<u64> = (0..7).collect();
        let ds: Vec<Droplet> = ids.iter().map(|&i| sp.droplet(i)).collect();
        let t_spray = t0.elapsed();
        let resp: Vec<(u64, Mat)> = ds.iter().map(|d| (d.id, catalyze(&w, d))).collect();
        let t0 = std::time::Instant::now();
        let y = sp.ignite(&resp[1..]).unwrap();
        let t_ignite = t0.elapsed();
        assert_eq!(y, matmul(&x, &w));
        std::println!(
            "Everyday80 576x256 k=4 T=2 w={} rep={}: hint {:?} ({} bytes), spray {} droplets {:?}, ignite {:?}, query {} B, response {} B",
            p.noise_weight, p.rep, t_hint, hint.bytes(), ds.len(), t_spray, t_ignite, ds[0].wire_len(), response_bytes(1, 256)
        );
    }

    #[test]
    fn byzantine_responses_never_reach_the_peeler() {
        let (k, t) = (12usize, 2usize);
        let (p, w) = setup(32, 12, k, t);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let x = Mat::rand(24, 32, &mut Xof::new(&[b"x"]));
        let truth = matmul(&x, &w);
        let mut sp = Sprayer::new(&p, &hint, &entropy(4), &x, b"byz");
        let ids: Vec<u64> = (0..40).collect();
        let mut resp = serve(&mut sp, &w, &ids);
        let mut bad = Vec::new();
        let mut rng = Xof::new(&[b"byz"]);
        for (id, y) in resp.iter_mut() {
            if rng.unit_f64() < 0.10 {
                let pos = rng.below(y.d.len() as u64) as usize;
                y.d[pos] = fadd(y.d[pos], 1);
                bad.push(*id);
            }
        }
        assert!(!bad.is_empty());
        for (id, y) in &resp {
            assert_eq!(sp.spark_check(*id, y), !bad.contains(id));
        }
        let y = sp.ignite(&resp).unwrap();
        assert_eq!(y, truth);
        let rep = sp.last_report();
        assert!(bad.iter().all(|b| rep.rejected.contains(b) && !rep.accepted.contains(b)));
        assert_eq!(rep.rejected.len(), bad.len());
    }

    #[test]
    fn wrong_shape_unknown_id_and_noncanonical_values_fail_the_check() {
        let (p, w) = setup(16, 8, 3, 1);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let x = Mat::rand(6, 16, &mut Xof::new(&[b"x"]));
        let mut sp = Sprayer::new(&p, &hint, &entropy(5), &x, b"s");
        let d = sp.droplet(0);
        let y = catalyze(&w, &d);
        assert!(sp.spark_check(0, &y));
        assert!(!sp.spark_check(1, &y));
        let mut z = y.clone();
        z.d[0] += P;
        assert!(!sp.spark_check(0, &z));
        assert!(!sp.spark_check(0, &Mat::zeros(1, 8)));
    }

    #[test]
    fn stalls_below_k_plus_t_and_reports_it() {
        let (p, w) = setup(16, 8, 4, 2);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let x = Mat::rand(8, 16, &mut Xof::new(&[b"x"]));
        let mut sp = Sprayer::new(&p, &hint, &entropy(6), &x, b"s");
        let resp = serve(&mut sp, &w, &[0, 1, 2, 3, 4]);
        assert_eq!(sp.ignite(&resp), Err(SprayError::Stall { have: 5, need: 6 }));
        let more = serve(&mut sp, &w, &[5]);
        let all: Vec<_> = resp.into_iter().chain(more).collect();
        assert_eq!(sp.ignite(&all).unwrap(), matmul(&x, &w));
    }

    #[test]
    fn t_collusion_leaks_nothing_through_the_ramp() {
        let (k, t) = (6usize, 3usize);
        let (p, w) = setup(16, 8, k, t);
        let hint = WeightHint::new(w, &p, &entropy(1));
        let x = Mat::rand(12, 16, &mut Xof::new(&[b"x"]));
        let sp = Sprayer::new(&p, &hint, &entropy(7), &x, b"s");
        // every subset of up to T ids out of the first 14 (systematic and LT droplets)
        let ids: Vec<u64> = (0..14).collect();
        let mut subsets = 0;
        for a in 0..ids.len() {
            assert_eq!(sp.collusion_leak_dims(&[ids[a]]), 0);
            for b in a + 1..ids.len() {
                assert_eq!(sp.collusion_leak_dims(&[ids[a], ids[b]]), 0);
                for c in b + 1..ids.len() {
                    assert_eq!(sp.collusion_leak_dims(&[ids[a], ids[b], ids[c]]), 0);
                    subsets += 1;
                }
            }
        }
        assert!(subsets > 300);
        // T + 1 droplets can leak, and measurably do for systematic ones: the mask block has rank T
        let leak = sp.collusion_leak_dims(&[0, 1, 2, 3]);
        assert_eq!(leak, 1);
        // the leak is bounded by (number of droplets) - T
        assert!(sp.collusion_leak_dims(&(0..9).collect::<Vec<u64>>()) <= 6);
    }

    #[test]
    fn wire_roundtrip_and_exact_sizes() {
        let (p, w) = setup(20, 7, 3, 1);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let x = Mat::rand(9, 20, &mut Xof::new(&[b"x"]));
        let mut sp = Sprayer::new(&p, &hint, &entropy(5), &x, b"s");
        let d = sp.droplet(2);
        let bytes = d.encode();
        assert_eq!(&bytes[..8], b"DRGBRTH1");
        assert_eq!(bytes.len(), query_bytes(3, 20));
        assert_eq!(bytes.len(), d.wire_len());
        assert_eq!(Droplet::decode(&bytes).unwrap(), d);
        let y = catalyze(&w, &d);
        let rb = encode_response(2, &y);
        assert_eq!(rb.len(), response_bytes(3, 7));
        assert_eq!(decode_response(&rb).unwrap(), (2, y));
        // malformed frames
        assert_eq!(Droplet::decode(&bytes[..10]), Err(WireError::Short));
        let mut bad = bytes.clone();
        bad[0] = b'X';
        assert_eq!(Droplet::decode(&bad), Err(WireError::BadMagic));
        let mut bad = bytes.clone();
        bad[8] = 9;
        assert_eq!(Droplet::decode(&bad), Err(WireError::BadVersion(9)));
        assert_eq!(Droplet::decode(&rb), Err(WireError::BadKind(KIND_RESPONSE)));
        let mut bad = bytes.clone();
        bad.push(0);
        assert_eq!(Droplet::decode(&bad), Err(WireError::BadShape));
        let mut bad = bytes.clone();
        bad[HEADER_BYTES..HEADER_BYTES + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(Droplet::decode(&bad), Err(WireError::OutOfField));
    }

    #[test]
    fn jointly_sprayed_shares_decode_to_shares_of_the_product() {
        let (k, t) = (4usize, 2usize);
        let (p, w) = setup(24, 10, k, t);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let mut r = Xof::new(&[b"shared"]);
        let x = Mat::rand(8, 24, &mut r);
        let (a, b) = (Mat::rand(8, 24, &mut r), Mat::rand(8, 24, &mut r));
        let mut c = x.clone();
        c.sub_assign(&a);
        c.sub_assign(&b);
        let shares = [a, b, c];
        let mut sps: Vec<Sprayer> =
            shares.iter().enumerate().map(|(s, xs)| Sprayer::new_share(&p, &hint, &entropy(2), &entropy(10 + s as u8), xs, b"j")).collect();
        let ids: Vec<u64> = (0..(k + t + 3) as u64).collect();
        let mut resp: [Vec<(u64, Mat)>; 3] = Default::default();
        let mut accepted = Vec::new();
        for &id in &ids {
            let ds: Vec<Droplet> = sps.iter_mut().map(|s| s.droplet(id)).collect();
            let mut q = ds[0].query.clone();
            q.add_assign(&ds[1].query);
            q.add_assign(&ds[2].query);
            let mut y = matmul(&q, &w);
            if id == 1 {
                y.d[3] = fadd(y.d[3], 1);
            }
            let (y0, y1) = (Mat::rand(y.r, y.c, &mut r), Mat::rand(y.r, y.c, &mut r));
            y.sub_assign(&y0);
            y.sub_assign(&y1);
            let ys = [y0, y1, y];
            let res: Vec<Vec<u32>> = (0..3).map(|s| sps[s].residual(id, &ys[s]).unwrap()).collect();
            let zero = (0..res[0].len()).all(|i| fadd(fadd(res[0][i], res[1][i]), res[2][i]) == 0);
            assert_eq!(zero, id != 1);
            if zero {
                accepted.push(id);
                for (s, ysh) in ys.into_iter().enumerate() {
                    resp[s].push((id, ysh));
                }
            }
        }
        let out: Vec<Mat> = (0..3).map(|s| sps[s].ignite_prechecked(&resp[s]).unwrap()).collect();
        let mut sum = out[0].clone();
        sum.add_assign(&out[1]);
        sum.add_assign(&out[2]);
        assert_eq!(sum, matmul(&x, &w));
        assert!(out.iter().all(|o| *o != sum));
        assert_eq!(accepted.len(), ids.len() - 1);
    }

    #[test]
    fn no_stall_dispatch_size() {
        assert_eq!(droplets_for_no_stall(18, 0.0, 0.01), 18);
        let m = droplets_for_no_stall(18, 0.25, 0.01);
        assert!(m > 18 && m < 50, "{m}");
    }

    /// Representative size for the check timing: a 576 x 1536 weight, one-row query (per-token decode).
    #[test]
    fn spark_check_timing_576x1536() {
        let mut p = Params::new(SecurityTier::TestFast, 576, 1, 1).unwrap();
        p.noise_weight = 4;
        let w = Mat::rand(576, 1536, &mut Xof::new(&[b"w-big"]));
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let x = Mat::rand(1, 576, &mut Xof::new(&[b"x-big"]));
        let mut sp = Sprayer::new(&p, &hint, &entropy(2), &x, b"s");
        let d = sp.droplet(0);
        let y = catalyze(&w, &d);
        assert!(sp.spark_check(0, &y));
        let iters = 2000;
        let t0 = std::time::Instant::now();
        let mut ok = 0;
        for _ in 0..iters {
            ok += sp.spark_check(0, std::hint::black_box(&y)) as usize;
        }
        let per = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;
        std::println!("spark_check 576x1536, {} probes, 1 row: {per:.2} us per check ({:.2} us per probe)", p.probes, per / p.probes as f64);
        assert_eq!(ok, iters);
        assert!(per < 50.0, "{per} us");
    }

    #[test]
    fn ignite_prechecked_rejects_non_canonical_m31_values() {
        let (p, w) = setup(24, 16, 4, 2);
        let hint = WeightHint::new(w.clone(), &p, &entropy(1));
        let mut x = Xof::new(&[b"non-canon"]);
        let xin = Mat::rand(8, 24, &mut x);
        let mut sp = Sprayer::new(&p, &hint, &entropy(2), &xin, b"nc");
        let ids: Vec<u64> = (0..sp.needed() as u64).collect();
        let mut resp = serve(&mut sp, &w, &ids);
        resp[0].1.d[0] = P; // non-canonical >= P
        assert_eq!(sp.ignite_prechecked(&resp), Err(SprayError::Shape));
    }
}
