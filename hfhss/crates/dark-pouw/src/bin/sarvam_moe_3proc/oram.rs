//! Epoch-shuffled square-root ORAM over the experts ([`Oram`], strategy `oram`).
//!
//! ## Storage, per epoch
//! The public table `T` has `n = E + s` rows: expert `e`'s block `[gate_up_e | down_e]` (`3 f d`) then its id one-hot
//! over `n` columns; rows `E..n` are dummies (zero block, their own id). Each epoch it is shuffled by a fresh secret
//! permutation `pi = sigma_20 . sigma_12 . sigma_01`, `sigma_ij` drawn from the pair seed of `i` and `j`:
//! 1. `0`, `1`: `A_1 = sigma_01(T)` split as `(A_1 - R_01, R_01)` (no traffic);
//! 2. `0` sends `A_1 - R_01` to `2` (uniform to `2`); `1`, `2` apply `sigma_12` and re-mask with `R_12`;
//! 3. `1` sends its part to `0` (masked by `R_12`); `0`, `2` apply `sigma_20` and re-mask with `R_20`;
//! 4. the additive result is re-randomized by a zero sharing and made 2-of-3 replicated (`rep::replicate`).
//! Every custodian misses one `sigma`, so `pi` is unknown to each. Traffic: one table from `0`, one from `1` (steps 2,
//! 3) and one from each custodian (step 4).
//!
//! **Checks.** (a) The two holders of each replicated share compare digests (a custodian that forwarded one copy
//! and computes with another is then the `rss_weight_copy` deviation the products' Freivalds check catches). (b) The
//! shuffled rows are a permutation of `T`'s rows: with coins drawn after the shuffle, row hashes `H_j = sum_c psi^c
//! row_j[c]` are authenticated with no traffic (`Party::rss_au`, sound for copy-consistent replicated shares) and
//! one zero test checks `prod_j (rho - H_j) = prod_e (rho - Hpub_e)` (a product tree of `n - 1` Beaver products).
//! A wrong row survives with probability at most `(n + width) / p61`.
//!
//! ## Access (per token, its `k` selected experts as one-hot rows `O_i`)
//! The id column gives the authenticated position map `pi(x) = sum_j j ID_j[x]` and, for the positions `Q` opened so
//! far this epoch (the shelter), the membership `M = sum_(q in Q) ID_(j_q)[0..E]`. Slot `i` opens
//! `pi(e_i) + in_i (pi(E + c_i) - pi(e_i))`, `in_i = O_i . M`, `c_i` the epoch's access counter: the real position the
//! first time an expert is used in the epoch, a fresh dummy afterwards. Every opened position is distinct, so the
//! openings are a uniformly random sequence of distinct positions whatever the routing. The candidates are all of
//! `Q` (including the new positions); `sel_(i,q) = O_i . ID_(j_q)` picks exactly the block holding `e_i` (a dummy's id
//! is outside the expert range). Gate/up and down products with the candidates' secret blocks are `rss_matmul`
//! products (`bonsai27b_full_layer0_3proc/rss.rs`) under one `RssBatch` Freivalds check each; selection and scatter
//! are Beaver products with `sel`. After `s` accesses the epoch ends and the next access reshuffles.

use super::moe::{open_all_fp, split_gu_fp, swiglu_fp, weigh_fp, AccessReport, Bounds, ExpertAccess, Routing, Tables};
use super::mpc::ring::{Aw, Fp61};
use super::mpc::rss::{RssBatch, RssWeight};
use super::mpc::{Au, Party};
use super::net::*;
use super::rep::{replicate, vadd, RepSeeds};
use super::weights::MoeWeights;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub};
use dark_nonlin::turboshake::turboshake128;

fn fp_i(v: i64) -> u64 {
    super::mpc::fp_from_i128(v as i128)
}

/// Fisher-Yates permutation of `n` from a stream: `out[old] = new`.
fn perm(st: &mut Stream, n: usize) -> Vec<usize> {
    let mut idx: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let j = st.below(i as u64 + 1) as usize;
        idx.swap(i, j);
    }
    // idx[new] = old; invert
    let mut out = vec![0; n];
    for (new, &old) in idx.iter().enumerate() {
        out[old] = new;
    }
    out
}

/// Rows of `x` (`n x w`) moved: row `old` goes to `p[old]`.
fn apply(x: &[u64], p: &[usize], w: usize) -> Vec<u64> {
    let n = p.len();
    let mut y = vec![0u64; n * w];
    for old in 0..n {
        y[p[old] * w..(p[old] + 1) * w].copy_from_slice(&x[old * w..(old + 1) * w]);
    }
    y
}

fn digest(x: &[u64]) -> [u8; 32] {
    let mut o = [0u8; 32];
    turboshake128(&enc_u64(x), 0x1F, &mut o);
    o
}

fn hash_rows(x: &[u64], w: usize, psi: &[u64]) -> Vec<u64> {
    x.chunks_exact(w)
        .map(|row| {
            let mut acc = 0u64;
            for c0 in (0..w).step_by(32) {
                let s: u128 = (c0..(c0 + 32).min(w)).map(|c| row[c] as u128 * psi[c] as u128).sum();
                acc = fp61_add(acc, fp61_reduce128(s));
            }
            acc
        })
        .collect()
}

/// One epoch's shuffled storage.
struct Epoch {
    n: usize,
    width: usize,
    /// replicated copies of the shuffled table (`n x width`)
    own: Vec<u64>,
    next: Vec<u64>,
    /// authenticated position map `pi(x)`, `x < n`
    pos: Au,
    /// authenticated id rows (`n x n`)
    ids: Au,
    /// positions opened this epoch, in order
    opened: Vec<usize>,
    count: usize,
}

/// Traffic and work counters of the strategy (this custodian).
#[derive(Default, Debug, Clone)]
pub struct OramStats {
    pub shuffles: usize,
    pub shuffle_ms: f64,
    pub candidates: usize,
}

pub struct Oram {
    pub s: usize,
    epoch: Option<Epoch>,
    epochs: u64,
    pub stats: OramStats,
}

impl Oram {
    pub fn new(s: usize) -> Self {
        assert!(s >= 1);
        Self { s, epoch: None, epochs: 0, stats: OramStats::default() }
    }

    /// The public table `T` (`n x width`).
    fn table(w: &MoeWeights, n: usize) -> (Vec<u64>, usize) {
        let sh = w.sh;
        let (d, f, e) = (sh.d, sh.f, sh.e);
        let bw = 3 * f * d;
        let width = bw + n;
        let mut t = vec![0u64; n * width];
        for x in 0..n {
            let row = &mut t[x * width..(x + 1) * width];
            if x < e {
                let blk = w.gate_up.decode_rows(x * 2 * f, (x + 1) * 2 * f).into_iter().chain(w.down.decode_rows(x * d, (x + 1) * d));
                for (c, v) in blk.enumerate() {
                    row[c] = fp_i(v as i64);
                }
            }
            row[bw + x] = 1;
        }
        (t, width)
    }

    /// Shuffle and check a fresh epoch (module doc).
    fn reshuffle(&mut self, p: &mut Party, seeds: &mut RepSeeds, w: &MoeWeights) {
        let t0 = std::time::Instant::now();
        p.stage("oram_shuffle");
        let n = w.sh.e + self.s;
        let (tab, width) = Self::table(w, n);
        let me = p.id;
        let ep = self.epochs;
        self.epochs += 1;
        let coin = p.coin_commit("oram/shuffle");
        let pair_stream = |j: usize, label: &str| Stream::new(&seeds.pair[j], label, ep);
        let len = n * width;
        // step 1 (parties 0, 1)
        let mut mine: Vec<u64> = Vec::new();
        if me == 0 || me == 1 {
            let other = 1 - me;
            let s01 = perm(&mut pair_stream(other, "oram/sigma01"), n);
            let a1 = apply(&tab, &s01, width);
            let r = pair_stream(other, "oram/r01").fps(len);
            mine = if me == 0 { a1.iter().zip(&r).map(|(&a, &b)| fp61_sub(a, b)).collect() } else { r };
        }
        // step 2: 0 -> 2, then 1, 2 apply sigma_12
        if me == 0 {
            let mut send = mine.clone();
            if p.fire("oram_shuffle_send") {
                send[0] = fp61_add(send[0], 1);
            }
            p.net.exchange(vec![(2, enc_u64(&send))], &[], Traffic::Online);
            mine = Vec::new();
        } else if me == 2 {
            mine = wire_value(dec_u64(&p.net.exchange(Vec::new(), &[0], Traffic::Online).pop().unwrap()));
            assert_eq!(mine.len(), len, "oram: shuffle message of the wrong length");
        }
        if me == 1 || me == 2 {
            let other = 3 - me;
            let s12 = perm(&mut pair_stream(other, "oram/sigma12"), n);
            let r = pair_stream(other, "oram/r12").fps(len);
            let y = apply(&mine, &s12, width);
            mine = if me == 1 { vadd(&y, &r) } else { y.iter().zip(&r).map(|(&a, &b)| fp61_sub(a, b)).collect() };
        }
        // step 3: 1 -> 0, then 0, 2 apply sigma_20
        if me == 1 {
            p.net.exchange(vec![(0, enc_u64(&mine))], &[], Traffic::Online);
            mine = vec![0; len];
        } else if me == 0 {
            mine = wire_value(dec_u64(&p.net.exchange(Vec::new(), &[1], Traffic::Online).pop().unwrap()));
            assert_eq!(mine.len(), len, "oram: shuffle message of the wrong length");
        }
        if me == 0 || me == 2 {
            let other = 2 - me;
            let s20 = perm(&mut pair_stream(other, "oram/sigma20"), n);
            let r = pair_stream(other, "oram/r20").fps(len);
            let y = apply(&mine, &s20, width);
            mine = if me == 0 { vadd(&y, &r) } else { y.iter().zip(&r).map(|(&a, &b)| fp61_sub(a, b)).collect() };
        }
        // step 4: replicated
        let rep = replicate(p, seeds, &Au { v: mine, m: Vec::new() }, "oram_copy_forward", 1);
        drop(tab);
        // (a) copy consistency: share p is held by p (own) and p - 1 (next)
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let got = p.net.exchange(vec![(pv, digest(&rep.own).to_vec())], &[nx], Traffic::Online).pop().unwrap();
        assert_eq!(got, digest(&rep.next).to_vec(), "custodian {me}: custodian {nx}'s replicated share differs from my copy");
        // (b) permutation check
        let coins = p.coin_reveal(coin, 2);
        let (psi0, rho) = (coins[0], coins[1]);
        let mut psi = vec![1u64; width];
        for c in 1..width {
            psi[c] = fp61_mul(psi[c - 1], psi0);
        }
        let h_own = hash_rows(&rep.own, width, &psi);
        let h_next = hash_rows(&rep.next, width, &psi);
        let rw = RssWeight { n: 1, k: n, w: h_own.clone(), s: vadd(&h_own, &h_next) };
        let h = p.rss_au(&rw);
        let mut terms = h.lin(|v| v.iter().map(|&x| fp61_sub(0, x)).collect());
        terms = p.add_const(&terms, rho);
        while terms.len() > 1 {
            let half = terms.len() / 2;
            let a = terms.gather(&(0..half).map(|i| 2 * i).collect::<Vec<_>>());
            let b = terms.gather(&(0..half).map(|i| 2 * i + 1).collect::<Vec<_>>());
            let mut pr = p.mul(&a, &b);
            if terms.len() % 2 == 1 {
                pr.extend(&terms.range(terms.len() - 1..terms.len()));
            }
            terms = pr;
        }
        let (tab, _) = Self::table(w, n);
        let want = hash_rows(&tab, width, &psi).iter().fold(1u64, |acc, &hv| fp61_mul(acc, fp61_sub(rho, hv)));
        let diff = p.add_const(&terms, fp61_sub(0, want));
        p.zero_test(&diff);
        p.flush();
        // authenticated id rows and position map pi(x) = sum_j j ID_j[x]
        let bw = width - n;
        let id_own: Vec<u64> = (0..n).flat_map(|j| rep.own[j * width + bw..(j + 1) * width].to_vec()).collect();
        let id_next: Vec<u64> = (0..n).flat_map(|j| rep.next[j * width + bw..(j + 1) * width].to_vec()).collect();
        let ids = p.rss_au(&RssWeight { n: 1, k: n * n, w: id_own.clone(), s: vadd(&id_own, &id_next) });
        let pos = ids.lin(|v| (0..n).map(|x| (0..n).fold(0u64, |acc, j| fp61_add(acc, fp61_mul(j as u64, v[j * n + x])))).collect());
        self.epoch = Some(Epoch { n, width, own: rep.own, next: rep.next, pos, ids, opened: Vec::new(), count: 0 });
        self.stats.shuffles += 1;
        self.stats.shuffle_ms += t0.elapsed().as_secs_f64() * 1e3;
    }

    /// The replicated share of block `j`'s columns `lo..hi`, as a secret weight (`rows x cols`).
    fn block(ep: &Epoch, j: usize, lo: usize, rows: usize, cols: usize) -> RssWeight {
        let base = j * ep.width + lo;
        let w = ep.own[base..base + rows * cols].to_vec();
        let s = vadd(&w, &ep.next[base..base + rows * cols]);
        RssWeight { n: rows, k: cols, w, s }
    }
}

impl ExpertAccess<Fp61> for Oram {
    fn name(&self) -> &'static str {
        "oram"
    }
    fn routed(&mut self, p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Aw<Fp61>, r: &Routing<Fp61>, t: usize) -> (Aw<Fp61>, AccessReport) {
        let (y, rep) = self.routed_fp(p, seeds, tabs, w, b, &x.to_au(), &r.o.to_au(), &r.g.to_au(), t);
        (y.into(), rep)
    }
}

impl Oram {
    #[allow(clippy::too_many_arguments)]
    fn routed_fp(&mut self, p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, ro: &Au, rg: &Au, t: usize) -> (Au, AccessReport) {
        let sh = w.sh;
        let (d, f, e, k) = (sh.d, sh.f, sh.e, sh.k);
        assert!(k <= self.s, "oram: the shelter must hold one token's k accesses");
        let mut y = Au::zeros(t * d);
        let mut checked = 0;
        let mut opened_all = Vec::new();
        let mut cands = 0;
        for ti in 0..t {
            if self.epoch.as_ref().map_or(true, |ep| ep.count + k > self.s) {
                self.reshuffle(p, seeds, w);
            }
            p.stage("oram_access");
            let ep = self.epoch.as_mut().unwrap();
            let n = ep.n;
            // O rows of this token, padded to n columns (dummy ids are never selected)
            let o = ro.range(ti * k * e..(ti + 1) * k * e);
            let pad = |src: &[u64]| -> Vec<u64> { (0..k * n).map(|q| if q % n < e { src[(q / n) * e + q % n] } else { 0 }).collect() };
            let opad = Au { v: pad(&o.v), m: pad(&o.m) };
            // membership M over the shelter, then in_i and pi(e_i) in one product call
            let mut mem = Au::zeros(n);
            for &q in &ep.opened {
                for c in 0..e {
                    mem.v[c] = fp61_add(mem.v[c], ep.ids.v[q * n + c]);
                    mem.m[c] = fp61_add(mem.m[c], ep.ids.m[q * n + c]);
                }
            }
            let mut rhs = mem.clone();
            rhs.extend(&ep.pos);
            let mut lhs = opad.clone();
            lhs.extend(&opad);
            let map: Vec<u32> = (0..2 * k * n).map(|q| ((q / (k * n)) * n + q % n) as u32).collect();
            let pr = p.mul_map(&lhs, &rhs, &map);
            let sums = pr.lin(|v| v.chunks_exact(n).map(|c| c.iter().fold(0u64, |a, &z| fp61_add(a, z))).collect());
            let (inn, pie) = (sums.range(0..k), sums.range(k..2 * k));
            // target = pi(e) + in (pi(E + c) - pi(e))
            let dum: Vec<usize> = (0..k).map(|i| e + ep.count + i).collect();
            let pd = ep.pos.gather(&dum);
            let delta = Au { v: pd.v.iter().zip(&pie.v).map(|(&a, &b)| fp61_sub(a, b)).collect(), m: pd.m.iter().zip(&pie.m).map(|(&a, &b)| fp61_sub(a, b)).collect() };
            let tgt = pie.add(&p.mul(&inn, &delta));
            let opened = open_all_fp(p, &tgt);
            for &j in &opened {
                assert!((j as usize) < n && !ep.opened.contains(&(j as usize)), "custodian {}: ORAM opened position {j} twice or out of range", p.id);
                ep.opened.push(j as usize);
            }
            ep.count += k;
            opened_all.push(opened.iter().map(|&j| j as usize).collect::<Vec<_>>());
            // candidates: every position opened this epoch; sel_(i,q) = O_i . ID_(j_q)
            let cand = ep.opened.clone();
            let nq = cand.len();
            cands += nq;
            let mut idq = Au::default();
            for &q in &cand {
                idq.extend(&ep.ids.range(q * n..(q + 1) * n));
            }
            let mut lhs = Au::default();
            let mut map = Vec::new();
            for i in 0..k {
                for qi in 0..nq {
                    lhs.extend(&opad.range(i * n..(i + 1) * n));
                    map.extend((0..n).map(|c| (qi * n + c) as u32));
                }
            }
            let sp = p.mul_map(&lhs, &idq, &map);
            let sel = sp.lin(|v| v.chunks_exact(n).map(|c| c.iter().fold(0u64, |a, &z| fp61_add(a, z))).collect()); // k x nq
            // gate/up of every candidate with x_t
            p.stage("oram_gate_up");
            let xt = x.range(ti * d..(ti + 1) * d);
            let gws: Vec<RssWeight> = cand.iter().map(|&j| Self::block(ep, j, 0, 2 * f, d)).collect();
            let mut batch = RssBatch::new(p);
            let gs: Vec<Au> = gws.iter().map(|wq| batch.matmul(p, &xt, wq, 1)).collect();
            p.stage("oram_gate_up_check");
            batch.verify(p);
            checked += nq;
            // g_i = sum_q sel_(i,q) G_q
            let mut gall = Au::default();
            for g in &gs {
                gall.extend(g);
            }
            let mut lhs = Au::default();
            let mut map = Vec::new();
            for i in 0..k {
                for qi in 0..nq {
                    lhs.extend(&gall.range(qi * 2 * f..(qi + 1) * 2 * f));
                    map.extend(std::iter::repeat((i * nq + qi) as u32).take(2 * f));
                }
            }
            let gp = p.mul_map(&lhs, &sel, &map);
            let z = gp.lin(|v| (0..k).flat_map(|i| (0..2 * f).map(move |c| (0..nq).fold(0u64, |a, qi| fp61_add(a, v[(i * nq + qi) * 2 * f + c])))).collect());
            p.stage("oram_swiglu");
            let (gate, up) = split_gu_fp(&z, k, f);
            let act = swiglu_fp(p, tabs, b, &gate, &up);
            let hw = weigh_fp(p, b, &act, &rg.range(ti * k..(ti + 1) * k), f); // k x f
            // H_q = sum_i sel_(i,q) hw_i, then D = sum_q W_down_q H_q
            p.stage("oram_down");
            let mut lhs = Au::default();
            let mut map = Vec::new();
            for qi in 0..nq {
                for i in 0..k {
                    lhs.extend(&hw.range(i * f..(i + 1) * f));
                    map.extend(std::iter::repeat((i * nq + qi) as u32).take(f));
                }
            }
            let hp = p.mul_map(&lhs, &sel, &map);
            let hq: Vec<Au> = (0..nq).map(|qi| hp.lin(|v| (0..f).map(|c| (0..k).fold(0u64, |a, i| fp61_add(a, v[(qi * k + i) * f + c]))).collect())).collect();
            let dws: Vec<RssWeight> = cand.iter().map(|&j| Self::block(ep, j, 2 * f * d, d, f)).collect();
            let mut batch = RssBatch::new(p);
            let ds: Vec<Au> = (0..nq).map(|qi| batch.matmul(p, &hq[qi], &dws[qi], 1)).collect();
            p.stage("oram_down_check");
            batch.verify(p);
            checked += nq;
            for dq in &ds {
                for j in 0..d {
                    y.v[ti * d + j] = fp61_add(y.v[ti * d + j], dq.v[j]);
                    y.m[ti * d + j] = fp61_add(y.m[ti * d + j], dq.m[j]);
                }
            }
        }
        self.stats.candidates += cands;
        (y, AccessReport { opened_experts: opened_all, checked })
    }
}
