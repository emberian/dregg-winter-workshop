//! Tensor read path for backend (a): the memory as an `R x C` matrix per component, DPFs on `R` and on `C`.
//!
//! The 1D scan evaluates a DPF on all `N = R C` points per key, so its PRG work grows with `N` and with the batch
//! size, while its memory traffic does not grow with the batch. Here record `i = h C + l` is selected by
//! `e_h (x) e_l`; each component's holders share `e_h` and `e_l` through a row DPF and a column DPF, so the PRG
//! work per key is `R + C` points. The bulk work becomes `y = u^T X` (a matrix-vector product, a matrix product
//! for a batch), which is what matrix units do. The price is communication: products of two holders' shares
//! (`u_P^T X v_Q`) are inner products of private vectors of length `C`, run with a Beaver correlation from the
//! third custodian.
//!
//! ## Protocol (roles `A, B, H` as in [`crate::scan`])
//! Pair `alpha` has row keys `u` and column keys `v`: `A` holds `(u_a, v_a)`, `B` holds `(u_b, v_b)`, `H` a copy of
//! `(u_a, v_a)`; pair `beta` has `(u'_a, v'_a)` at `A`, `(u'_b, v'_b)` at `B` and a copy at `H`. Row and column
//! shifts `s = (h - r_h mod R, l - r_l mod C)` are opened per pair, so the index is given as `(h, l)` shares.
//! With `Y = X_h + X_a` (pair `alpha` covers both, as in the 1D scan) and `X_b` (pair `beta`):
//! - `(u_a + u_b)^T Y (v_a + v_b) = u_a^T X_h v_a [A] + u_a^T X_a v_a [H] + u_b^T Y v_b [B]`
//!   `+ <u_a^T X_h, v_b> [A x B, helper H] + <u_a^T X_a, v_b> [H x B, helper A] + <u_b^T Y, v_a> [B x A, helper H]`;
//! - `(u'_a + u'_b)^T X_b (v'_a + v'_b) = u'_a^T X_b v'_a [A] + u'_b^T X_b v'_b [H]`
//!   `+ <u'_a^T X_b, v'_b> [A x H, helper B] + <u'_b^T X_b, v'_a> [H x A, helper B]`.
//!
//! Each bracketed product `<y, v>` (`y` of `C x W` words at `P`, `v` of `C` words at `Q`) uses masks `alpha`
//! (`C W` words, shared by the helper `T` and `P`), `beta` (`C` words, shared by `T` and `Q`) and `gamma_P`
//! (`W` words, `T` and `P`); `T` sends `Q` the word vector `gamma_Q = alpha^T beta - gamma_P`. `P` sends
//! `y - alpha`, `Q` sends `v - beta`; then `P` holds `alpha^T (v - beta) + gamma_P` and `Q` holds
//! `(y - alpha)^T (v - beta) + (y - alpha)^T beta + gamma_Q`, which sum to `y^T v`.
//!
//! ## Costs per read
//! Rounds: 3 (shifts and helper words; masked vectors; reshare). Bytes: five products of `8 C (W + 1)` bytes,
//! five helper messages of `8 W` bytes, the shifts (4 words broadcast) and the reshare (`W` words). PRG work per
//! key: a row DPF on `R` points and a column DPF on `C` points. Local work: each custodian multiplies its row
//! vectors into its two components once (`2 N W` multiply-adds), whatever `C` is.
//!
//! Reads only: an increment `Delta e_h (x) e_l` cannot be split between a component's two holders without
//! revealing their shares to each other, so writes stay on the 1D path ([`crate::scan::DpfRam::add_batch`]).
//!
//! ## Security model
//! As [`crate::scan`]: semi-honest, one corrupt custodian, preprocessing from [`TensorDealer`] (ideal) or the
//! custodians' DKG. A helper sees no message of the product it helps; `P` sees `v - beta` with `beta` from the
//! helper's stream with `Q`, `Q` sees `y - alpha` with `alpha` from the helper's stream with `P`.

use crate::dpf::{self, DpfKey, DpfScratch};
use crate::rss::{bytes_to_words, words_to_bytes, PartyCtx, RssVec, STREAM_TAG_BASE};
use crate::scan::{role_of, roles, DpfRam, RamError, Role};
use dark_nonlin::aes_ggm::AesGgm;
use dark_nonlin::dpf_dkg3::Chan3;
use rayon::prelude::*;

/// `R = 2^r_bits` rows, `C = 2^c_bits` columns; record `i = h C + l`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TensorShape {
    pub r_bits: usize,
    pub c_bits: usize,
}

impl TensorShape {
    pub fn rows(&self) -> usize {
        1 << self.r_bits
    }
    pub fn cols(&self) -> usize {
        1 << self.c_bits
    }
}

/// A shared index as (row, column) words.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct RssIndex2 {
    pub h: crate::rss::RssWord,
    pub l: crate::rss::RssWord,
}

/// One party's preprocessing for one tensor read.
#[derive(Clone, Debug)]
pub struct TensorPrep {
    pub t: u64,
    /// `keys[pair][0]` is the row key, `keys[pair][1]` the column key (role-dependent, as in `AccessPrep`).
    pub keys: [[DpfKey; 2]; 2],
    /// Additive shares of `(r_h, r_l)` per pair.
    pub r_share: [[u64; 2]; 2],
}

/// Ideal preprocessing for tensor reads.
pub struct TensorDealer {
    g: AesGgm,
    rng: rand_chacha::ChaCha20Rng,
}

impl TensorDealer {
    pub fn new(seed: u64) -> Self {
        Self { g: AesGgm::new(), rng: rand::SeedableRng::seed_from_u64(seed ^ 0x3c6e_f372_fe94_f82b) }
    }
    fn rnd(&mut self) -> u64 {
        rand::RngCore::next_u64(&mut self.rng)
    }
    fn seed(&mut self) -> [u8; 16] {
        let (x, y) = (self.rnd(), self.rnd());
        ((x as u128) | ((y as u128) << 64)).to_le_bytes()
    }
    fn split3(&mut self, v: u64) -> [u64; 3] {
        let (x, y) = (self.rnd(), self.rnd());
        [x, y, v.wrapping_sub(x).wrapping_sub(y)]
    }

    pub fn deal(&mut self, t: u64, shape: TensorShape) -> [TensorPrep; 3] {
        let [pa, pb, _ph] = roles(t);
        let mut ka: Vec<[DpfKey; 2]> = Vec::new();
        let mut kb: Vec<[DpfKey; 2]> = Vec::new();
        let mut rs = [[[0u64; 3]; 2]; 2];
        for rsp in rs.iter_mut() {
            // Shares uniform over Z_{2^64}; the DPF points are the residues (see TrustedDealer::deal).
            let (rh, rl) = (self.rnd(), self.rnd());
            let (s0, s1, s2, s3) = (self.seed(), self.seed(), self.seed(), self.seed());
            let (ra, rb) = dpf::gen(&self.g, shape.r_bits, rh & (shape.rows() as u64 - 1), &[1], s0, s1);
            let (ca, cb) = dpf::gen(&self.g, shape.c_bits, rl & (shape.cols() as u64 - 1), &[1], s2, s3);
            ka.push([ra, ca]);
            kb.push([rb, cb]);
            rsp[0] = self.split3(rh);
            rsp[1] = self.split3(rl);
        }
        std::array::from_fn(|p| {
            let keys = if p == pa {
                [ka[0].clone(), ka[1].clone()]
            } else if p == pb {
                [kb[0].clone(), kb[1].clone()]
            } else {
                [ka[0].clone(), kb[1].clone()]
            };
            TensorPrep { t, keys, r_share: [[rs[0][0][p], rs[0][1][p]], [rs[1][0][p], rs[1][1][p]]] }
        })
    }
}

/// Which product (`I1..I5` of the module docs) and this party's part in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    /// Holds `y`; peer holds `v`; `helper` deals.
    Y { peer: usize, helper: usize },
    /// Holds `v`; peer holds `y`.
    V { peer: usize, helper: usize },
    /// Deals the correlation for `y_holder` and `v_holder`.
    Helper { y_holder: usize, v_holder: usize },
}

/// The five products of access `t` as `(y holder, v holder, helper)`.
fn products(t: u64) -> [(usize, usize, usize); 5] {
    let [a, b, h] = roles(t);
    [(a, b, h), (h, b, a), (b, a, h), (a, h, b), (h, a, b)]
}

fn part_in(t: u64, k: usize, me: usize) -> Part {
    let (y, v, hp) = products(t)[k];
    if me == y {
        Part::Y { peer: v, helper: hp }
    } else if me == v {
        Part::V { peer: y, helper: hp }
    } else {
        Part::Helper { y_holder: y, v_holder: v }
    }
}

const TAG_TENSOR: u64 = STREAM_TAG_BASE | (1 << 62);

fn stream_tag(t: u64, k: usize, which: u64) -> u64 {
    assert!(t < (1 << 50));
    TAG_TENSOR | (t << 8) | ((k as u64) << 2) | which
}

/// `y[l * w + j] = sum_h u[h] X[(h C + l) w + j]` over the rows of `x` (a whole component), threads over rows.
fn gemv_rows(u: &[u64], x: &[u64], cols: usize, w: usize, pool: Option<&rayon::ThreadPool>, threads: usize) -> Vec<u64> {
    let rows = u.len();
    let row_len = cols * w;
    debug_assert_eq!(x.len(), rows * row_len);
    let chunk = rows.div_ceil(threads.max(1));
    let work = |(ci, xs): (usize, &[u64])| -> Vec<u64> {
        let mut acc = vec![0u64; row_len];
        for (r, row) in xs.chunks_exact(row_len).enumerate() {
            let c = u[ci * chunk + r];
            for (a, v) in acc.iter_mut().zip(row) {
                *a = a.wrapping_add(c.wrapping_mul(*v));
            }
        }
        acc
    };
    let parts: Vec<Vec<u64>> = match pool {
        Some(p) if threads > 1 => p.install(|| x.par_chunks(chunk * row_len).enumerate().map(work).collect()),
        _ => x.chunks(chunk * row_len).enumerate().map(work).collect(),
    };
    let mut out = vec![0u64; row_len];
    for p in parts {
        for (o, v) in out.iter_mut().zip(p) {
            *o = o.wrapping_add(v);
        }
    }
    out
}

/// Rotated full evaluation: `out[x] = Eval(key, x - s mod 2^n)`.
fn rotated(g: &AesGgm, key: &DpfKey, s: u64, sc: &mut DpfScratch) -> Vec<u64> {
    let n = 1usize << key.domain_bits;
    let mut full = vec![0u64; n];
    dpf::eval_subtree_into(g, key, key.depth(), 0, &mut full, sc);
    let s = (s as usize) & (n - 1);
    (0..n).map(|x| full[(x + n - s) & (n - 1)]).collect()
}

impl DpfRam {
    /// Tensor reads of `idx` (one prep per access), `shape.r_bits + shape.c_bits == n_bits`. Three rounds.
    pub fn read_batch_tensor(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, shape: TensorShape, idx: &[RssIndex2], preps: &[TensorPrep]) -> Result<Vec<RssVec>, RamError> {
        // The batch size is public: an empty batch exchanges nothing.
        if idx.is_empty() && preps.is_empty() {
            return if self.is_poisoned() { Err(RamError::Aborted) } else { Ok(Vec::new()) };
        }
        self.guarded(ctx, chan, |s, ctx, chan| s.read_batch_tensor_inner(ctx, chan, shape, idx, preps))
    }

    fn read_batch_tensor_inner(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, shape: TensorShape, idx: &[RssIndex2], preps: &[TensorPrep]) -> Result<Vec<RssVec>, RamError> {
        assert_eq!(idx.len(), preps.len());
        if shape.r_bits + shape.c_bits != self.mem.n_bits {
            return Err(RamError::PrepMismatch("tensor shape does not cover the memory"));
        }
        for (i, p) in preps.iter().enumerate() {
            if p.t != self.t + i as u64 {
                return Err(RamError::PrepMismatch("access number"));
            }
            for pair in &p.keys {
                if pair[0].domain_bits != shape.r_bits || pair[1].domain_bits != shape.c_bits || pair[0].payload_len != 1 || pair[1].payload_len != 1 {
                    return Err(RamError::PrepMismatch("tensor key shape"));
                }
            }
        }
        let me = self.mem.me;
        let (w, cols) = (self.mem.w, shape.cols());
        let nacc = idx.len();

        // Round 1: shifts (row and column, both pairs) and, as helper, gamma_Q for every product I help.
        let mut sh = Vec::with_capacity(4 * nacc);
        for (i, p) in idx.iter().zip(preps) {
            for pair in 0..2 {
                sh.push(i.h.a.wrapping_sub(p.r_share[pair][0]));
                sh.push(i.l.a.wrapping_sub(p.r_share[pair][1]));
            }
        }
        let mut to_peer: [Vec<u64>; 3] = Default::default();
        for (i, _) in preps.iter().enumerate() {
            let t = self.t + i as u64;
            for k in 0..5 {
                if let Part::Helper { y_holder, v_holder } = part_in(t, k, me) {
                    let mut sa = ctx.pair_stream(y_holder, stream_tag(t, k, 0));
                    let mut sb = ctx.pair_stream(v_holder, stream_tag(t, k, 1));
                    let alpha: Vec<u64> = (0..cols * w).map(|_| sa.word()).collect();
                    let gamma_p: Vec<u64> = (0..w).map(|_| sa.word()).collect();
                    let beta: Vec<u64> = (0..cols).map(|_| sb.word()).collect();
                    for j in 0..w {
                        let ab = (0..cols).fold(0u64, |acc, l| acc.wrapping_add(alpha[l * w + j].wrapping_mul(beta[l])));
                        to_peer[v_holder].push(ab.wrapping_sub(gamma_p[j]));
                    }
                }
            }
        }
        let (n, p) = (ctx.next(), ctx.prev());
        ctx.stats.rounds += 1;
        for q in [n, p] {
            let mut msg = words_to_bytes(&sh);
            msg.extend(words_to_bytes(&to_peer[q]));
            ctx.send_to(chan, q, msg);
        }
        let got: [Vec<u64>; 2] = [bytes_to_words(&chan.recv(n))?, bytes_to_words(&chan.recv(p))?];
        if got.iter().any(|g| g.len() < sh.len()) {
            return Err(RamError::Malformed("shift message too short"));
        }
        let mut shifts = sh.clone();
        for g in &got {
            for (s, x) in shifts.iter_mut().zip(g.iter()) {
                *s = s.wrapping_add(*x);
            }
        }
        let helper_words: [Vec<u64>; 2] = [got[0][sh.len()..].to_vec(), got[1][sh.len()..].to_vec()];
        let mut hw_off = [0usize; 2];
        let from_idx = |q: usize| if q == n { 0 } else { 1 };

        // Local: rotated row/column vectors, y vectors, local terms.
        let th = self.cfg.threads.max(1);
        if th > 1 && self.pool_threads() != Some(th) {
            self.build_pool(th);
        }
        let mut out = vec![0u64; nacc * w];
        // Per access and product: (k, part, y or v vector).
        let mut sends: [Vec<u64>; 3] = Default::default();
        let mut pending: Vec<(usize, usize, Part, Vec<u64>)> = Vec::new(); // (access, k, part, my vector)
        let mut sc = DpfScratch::new();
        for (i, prep) in preps.iter().enumerate() {
            let t = self.t + i as u64;
            let [a, b, h] = roles(t);
            let rmask = shape.rows() as u64 - 1;
            let cmask = cols as u64 - 1;
            let s = |pair: usize, rc: usize| shifts[4 * i + 2 * pair + rc] & if rc == 0 { rmask } else { cmask };
            let uv = |pair: usize, sc: &mut DpfScratch| -> (Vec<u64>, Vec<u64>) {
                (rotated(&self.g, &prep.keys[pair][0], s(pair, 0), sc), rotated(&self.g, &prep.keys[pair][1], s(pair, 1), sc))
            };
            let pool = self.pool_ref();
            let comp = |k: usize| -> &[u64] { if k == (me + 1) % 3 { &self.mem.a } else { &self.mem.b } };
            let dot = |y: &[u64], v: &[u64], acc: &mut [u64]| {
                for l in 0..cols {
                    for j in 0..w {
                        acc[j] = acc[j].wrapping_add(y[l * w + j].wrapping_mul(v[l]));
                    }
                }
            };
            let acc = &mut out[i * w..(i + 1) * w];
            match role_of(t, me) {
                Role::A => {
                    let (u, v) = uv(0, &mut sc);
                    let y = gemv_rows(&u, comp(h), cols, w, pool, th);
                    dot(&y, &v, acc);
                    pending.push((i, 0, part_in(t, 0, me), y)); // I1: y_A
                    pending.push((i, 2, part_in(t, 2, me), v)); // I3: v_a
                    let (u2, v2) = uv(1, &mut sc);
                    let y2 = gemv_rows(&u2, comp(b), cols, w, pool, th);
                    dot(&y2, &v2, acc);
                    pending.push((i, 3, part_in(t, 3, me), y2)); // I4: y'_A
                    pending.push((i, 4, part_in(t, 4, me), v2)); // I5: v'_a
                }
                Role::B => {
                    let (u, v) = uv(0, &mut sc);
                    // Y = X_h + X_a, both held by B.
                    let mut y = gemv_rows(&u, comp(h), cols, w, pool, th);
                    let ya = gemv_rows(&u, comp(a), cols, w, pool, th);
                    for (x, z) in y.iter_mut().zip(ya) {
                        *x = x.wrapping_add(z);
                    }
                    dot(&y, &v, acc);
                    pending.push((i, 0, part_in(t, 0, me), v.clone())); // I1: v_b
                    pending.push((i, 1, part_in(t, 1, me), v)); // I2: v_b
                    pending.push((i, 2, part_in(t, 2, me), y)); // I3: y_B
                }
                Role::H => {
                    let (u, v) = uv(0, &mut sc);
                    let y = gemv_rows(&u, comp(a), cols, w, pool, th);
                    dot(&y, &v, acc);
                    pending.push((i, 1, part_in(t, 1, me), y)); // I2: y_H
                    let (u2, v2) = uv(1, &mut sc);
                    let y2 = gemv_rows(&u2, comp(b), cols, w, pool, th);
                    dot(&y2, &v2, acc);
                    pending.push((i, 3, part_in(t, 3, me), v2)); // I4: v'_b
                    pending.push((i, 4, part_in(t, 4, me), y2)); // I5: y'_H
                }
            }
        }
        // Round 2: masked vectors.
        let mut masks: Vec<Vec<u64>> = Vec::with_capacity(pending.len());
        for (i, k, part, vec) in &pending {
            let t = self.t + *i as u64;
            match *part {
                Part::Y { peer, helper } => {
                    let mut sa = ctx.pair_stream(helper, stream_tag(t, *k, 0));
                    let alpha: Vec<u64> = (0..cols * w).map(|_| sa.word()).collect();
                    let gamma: Vec<u64> = (0..w).map(|_| sa.word()).collect();
                    sends[peer].extend(vec.iter().zip(&alpha).map(|(y, m)| y.wrapping_sub(*m)));
                    masks.push([alpha, gamma].concat());
                }
                Part::V { peer, helper } => {
                    let mut sb = ctx.pair_stream(helper, stream_tag(t, *k, 1));
                    let beta: Vec<u64> = (0..cols).map(|_| sb.word()).collect();
                    sends[peer].extend(vec.iter().zip(&beta).map(|(v, m)| v.wrapping_sub(*m)));
                    masks.push(Vec::new());
                }
                Part::Helper { .. } => unreachable!("helpers keep no vector"),
            }
        }
        ctx.stats.rounds += 1;
        for q in [n, p] {
            ctx.send_to(chan, q, words_to_bytes(&sends[q]));
        }
        let recv: [Vec<u64>; 2] = [bytes_to_words(&chan.recv(n))?, bytes_to_words(&chan.recv(p))?];
        // Expected words from each peer, in order: C for each product where I hold y, C W where I hold v.
        let mut expect = [0usize; 2];
        let mut hexpect = [0usize; 2];
        for (i, k, part, _) in &pending {
            match *part {
                Part::Y { peer, .. } => expect[from_idx(peer)] += cols,
                Part::V { peer, helper } => {
                    expect[from_idx(peer)] += cols * w;
                    hexpect[from_idx(helper)] += w;
                    let _ = (i, k);
                }
                Part::Helper { .. } => {}
            }
        }
        if expect != [recv[0].len(), recv[1].len()] {
            return Err(RamError::Malformed("product message length"));
        }
        if hexpect != [helper_words[0].len(), helper_words[1].len()] {
            return Err(RamError::Malformed("helper message length"));
        }
        let mut roff = [0usize; 2];
        for ((i, k, part, vec), mask) in pending.iter().zip(&masks) {
            let acc = &mut out[i * w..(i + 1) * w];
            match *part {
                Part::Y { peer, .. } => {
                    // Receive v - beta (C words): share alpha^T (v - beta) + gamma_P.
                    let q = from_idx(peer);
                    let vt = &recv[q][roff[q]..roff[q] + cols];
                    roff[q] += cols;
                    let (alpha, gamma) = mask.split_at(cols * w);
                    for j in 0..w {
                        let s = (0..cols).fold(gamma[j], |a, l| a.wrapping_add(alpha[l * w + j].wrapping_mul(vt[l])));
                        acc[j] = acc[j].wrapping_add(s);
                    }
                }
                Part::V { peer, .. } => {
                    // Receive y - alpha (C W words): share (y - alpha)^T (v - beta) + (y - alpha)^T beta + gamma_Q
                    // = (y - alpha)^T v + gamma_Q.
                    let q = from_idx(peer);
                    let yt = &recv[q][roff[q]..roff[q] + cols * w];
                    roff[q] += cols * w;
                    let hq = from_idx(match part_in(self.t + *i as u64, *k, me) {
                        Part::V { helper, .. } => helper,
                        _ => unreachable!(),
                    });
                    let gq = &helper_words[hq][hw_off[hq]..hw_off[hq] + w];
                    hw_off[hq] += w;
                    for j in 0..w {
                        let s = (0..cols).fold(gq[j], |a, l| a.wrapping_add(yt[l * w + j].wrapping_mul(vec[l])));
                        acc[j] = acc[j].wrapping_add(s);
                    }
                }
                Part::Helper { .. } => unreachable!(),
            }
        }
        debug_assert_eq!(roff, [recv[0].len(), recv[1].len()]);
        debug_assert_eq!(hw_off, [helper_words[0].len(), helper_words[1].len()]);
        self.t += nacc as u64;
        let r = ctx.reshare(chan, &out)?;
        Ok((0..nacc).map(|i| RssVec { a: r.a[i * w..(i + 1) * w].to_vec(), b: r.b[i * w..(i + 1) * w].to_vec() }).collect())
    }
}
