// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Silent 3-custodian correlation generator: replicated (CNF) sparse Ring-LPN expansion.
//!
//! Custodian `i` holds the 32-byte seeds of the two pairs `S_i = {i, i+1}` and
//! `S_{i-1} = {i-1, i}` (indices mod 3) and nothing else; no party ever sees the third pair's
//! seed, and no dealer exists. For a batch index `b` each pair seed yields, through a
//! depth-20 GGM puncturable PRF, a batch seed, and from it a regular-noise sparse vector
//! `e = (e_0, .., e_3)` (`t = 16` nonzeros per polynomial, one per block of `N / t`) that
//! expands linearly into
//!
//! `x_S = e_0 + a_1 e_1 + a_2 e_2 + a_3 e_3  in  R = F_p61[X]/(X^N + 1),  N = 2^14`
//!
//! (public `a_k`), pseudorandom under dual Ring-LPN. In the `N` CRT slots
//! `x = x_{S_0} + x_{S_1} + x_{S_2}`; every product term `x_{S_a} y_{S_b}` and every MAC
//! term `alpha_{S_a} x_{S_b}` is known to the party owning `(a, b)`:
//! `(a, a) -> a`, `(a, a+1) -> a+1`, `(a, a-1) -> a`, which gives additive shares of
//! `x`, `alpha x`, `y`, `alpha y` and `z = x y` (slotwise) after pseudorandom zero-sharing.
//! Threat model: one semi-honest custodian (honest majority); opened values carry
//! `B61Ext5` MACs and the triples are checked by sacrifice.

use crate::field::{self, Ext5};
use crate::ggm::{self, GgmKey, Seed};
use crate::ntt::Ntt;
use crate::turboshake::{ds, TurboShake256};

pub const RING_N: usize = 1 << 14;
pub const LPN_C: usize = 4;
pub const LPN_T: usize = 16;
pub const BLOCK: usize = RING_N / LPN_T;
pub const BATCH_DEPTH: u32 = 20;
const NOISE_DEPTH: u32 = 6; // 2^6 = LPN_C * LPN_T noise leaves
pub const PARTIES: usize = 3;

pub struct PublicParams {
    pub ntt: Ntt,
    a_hat: Vec<Vec<u64>>,
    pub public_seed: Seed,
}

impl PublicParams {
    pub fn new(public_seed: Seed) -> Self {
        let ntt = Ntt::new(RING_N);
        let a_hat = (1..LPN_C)
            .map(|k| {
                let mut h = TurboShake256::new(ds::PUBLIC_A);
                h.absorb(&public_seed).absorb_u64(k as u64);
                let mut a: Vec<u64> = (0..RING_N).map(|_| field::sample(&mut h)).collect();
                ntt.forward(&mut a);
                a
            })
            .collect();
        Self { ntt, a_hat, public_seed }
    }

    /// Sparse regular noise for one (batch seed, label): `LPN_C` vectors of `LPN_T` (position, value).
    pub fn noise(batch_seed: &Seed, label: u64) -> Vec<[(usize, u64); LPN_T]> {
        let mut h = TurboShake256::new(ds::NOISE);
        h.absorb(batch_seed).absorb_u64(label);
        let root = h.digest32();
        let leaves = ggm::expand_all(&root, NOISE_DEPTH);
        (0..LPN_C)
            .map(|k| {
                std::array::from_fn(|blk| {
                    let mut x = TurboShake256::new(ds::NOISE);
                    x.absorb(&leaves[k * LPN_T + blk]);
                    let off = (x.squeeze_u64() as usize) & (BLOCK - 1);
                    (blk * BLOCK + off, field::sample_nonzero(&mut x))
                })
            })
            .collect()
    }

    /// Linear expansion `x_S` in the CRT slot domain.
    pub fn expand(&self, batch_seed: &Seed, label: u64) -> Vec<u64> {
        let noise = Self::noise(batch_seed, label);
        self.expand_noise(&noise)
    }

    pub fn expand_noise<N: AsRef<[(usize, u64)]>>(&self, noise: &[N]) -> Vec<u64> {
        let mut acc = vec![0u64; RING_N];
        for (k, nk) in noise.iter().enumerate() {
            let mut e = vec![0u64; RING_N];
            for &(pos, v) in nk.as_ref() {
                e[pos] = field::add(e[pos], v);
            }
            self.ntt.forward(&mut e);
            if k == 0 {
                for (a, ev) in acc.iter_mut().zip(&e) {
                    *a = field::add(*a, *ev);
                }
            } else {
                for ((a, ev), ah) in acc.iter_mut().zip(&e).zip(&self.a_hat[k - 1]) {
                    *a = field::add(*a, field::mul(*ev, *ah));
                }
            }
        }
        acc
    }
}

/// Seed material of one pair `S_j = {j, j+1}` as held by each of its two members.
#[derive(Clone)]
pub struct PairKey {
    pub pair: usize,
    pub ggm: GgmKey,
    pub alpha: Ext5,
}

impl PairKey {
    pub fn from_seed(pair: usize, seed: &Seed) -> Self {
        let mut h = TurboShake256::new(ds::MAC_KEY);
        h.absorb(seed);
        let alpha = Ext5::sample(&mut h);
        let mut r = TurboShake256::new(ds::BATCH);
        r.absorb(seed);
        Self { pair, ggm: GgmKey::new(r.digest32(), BATCH_DEPTH), alpha }
    }

    pub fn batch_seed(&self, b: u64) -> Result<Seed, PcgError> {
        self.ggm.eval(b).ok_or(PcgError::Punctured(b))
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum PcgError {
    Punctured(u64),
    MacCheck,
    TripleCheck,
}

/// Custodian `id`'s replicated view of one expanded vector: `own = x_{S_id}`, `prev = x_{S_{id-1}}`.
pub struct Replicated {
    pub own: Vec<u64>,
    pub prev: Vec<u64>,
}

/// Additive share of an authenticated vector plus its replicated parts (needed for products).
pub struct AuthShare {
    pub val: Vec<u64>,
    pub mac: Vec<Ext5>,
    pub rep: Replicated,
}

pub struct TripleShare {
    pub x: AuthShare,
    pub y: AuthShare,
    pub z: Vec<u64>,
}

pub struct CustodianPcg {
    pub id: usize,
    /// `keys[0]` is pair `S_id`, `keys[1]` is pair `S_{id-1}`.
    pub keys: [PairKey; 2],
}

const LBL_ZERO: u64 = 1 << 40;
const LBL_ZERO_MAC: u64 = 2 << 40;

fn zero_stream(seed: &Seed, label: u64, tag: u64) -> TurboShake256 {
    let mut h = TurboShake256::new(ds::ZERO);
    h.absorb(seed).absorb_u64(label).absorb_u64(tag);
    h
}

impl CustodianPcg {
    pub fn new(id: usize, seed_own: &Seed, seed_prev: &Seed) -> Self {
        Self {
            id,
            keys: [PairKey::from_seed(id, seed_own), PairKey::from_seed((id + PARTIES - 1) % PARTIES, seed_prev)],
        }
    }

    /// This custodian's additive share of the global MAC key `alpha = sum_j alpha_{S_j}`.
    pub fn alpha_share(&self) -> Ext5 {
        self.keys[0].alpha
    }

    pub fn seed_bytes(&self) -> usize {
        self.keys.iter().map(|k| k.ggm.size_bytes()).sum()
    }

    fn replicated(&self, pp: &PublicParams, b: u64, label: u64) -> Result<Replicated, PcgError> {
        Ok(Replicated {
            own: pp.expand(&self.keys[0].batch_seed(b)?, label),
            prev: pp.expand(&self.keys[1].batch_seed(b)?, label),
        })
    }

    /// Authenticated pseudorandom vector of `len <= RING_N` slots (one Ring-LPN element per pair).
    pub fn auth_vector(&self, pp: &PublicParams, b: u64, label: u64, len: usize) -> Result<AuthShare, PcgError> {
        assert!(len <= RING_N);
        let mut rep = self.replicated(pp, b, label)?;
        rep.own.truncate(len);
        rep.prev.truncate(len);
        let (a_own, a_prev) = (self.keys[0].alpha, self.keys[1].alpha);
        let s0 = self.keys[0].batch_seed(b)?;
        let s1 = self.keys[1].batch_seed(b)?;
        let mut z0 = zero_stream(&s0, label, LBL_ZERO_MAC);
        let mut z1 = zero_stream(&s1, label, LBL_ZERO_MAC);
        let mac = (0..len)
            .map(|k| {
                let own = rep.own[k];
                let prev = rep.prev[k];
                // owned MAC terms: (S_i, S_i), (S_{i-1}, S_i), (S_i, S_{i-1})
                let t = a_own.scale(own).add(a_prev.scale(own)).add(a_own.scale(prev));
                t.add(Ext5::sample(&mut z0)).sub(Ext5::sample(&mut z1))
            })
            .collect();
        Ok(AuthShare { val: rep.own.clone(), mac, rep })
    }

    fn zero_share_fp(&self, b: u64, label: u64, len: usize) -> Result<Vec<u64>, PcgError> {
        let mut z0 = zero_stream(&self.keys[0].batch_seed(b)?, label, LBL_ZERO);
        let mut z1 = zero_stream(&self.keys[1].batch_seed(b)?, label, LBL_ZERO);
        Ok((0..len).map(|_| field::sub(field::sample(&mut z0), field::sample(&mut z1))).collect())
    }

    /// `2^14` slotwise authenticated Beaver triples for batch `b`.
    pub fn triples(&self, pp: &PublicParams, b: u64) -> Result<TripleShare, PcgError> {
        let x = self.auth_vector(pp, b, 0, RING_N)?;
        let y = self.auth_vector(pp, b, 1, RING_N)?;
        let rho = self.zero_share_fp(b, 2, RING_N)?;
        let z = (0..RING_N)
            .map(|k| {
                let (xo, xp, yo, yp) = (x.rep.own[k], x.rep.prev[k], y.rep.own[k], y.rep.prev[k]);
                let t = field::add(field::add(field::mul(xo, yo), field::mul(xp, yo)), field::mul(xo, yp));
                field::add(t, rho[k])
            })
            .collect();
        Ok(TripleShare { x, y, z })
    }

    /// Additive share of `<x, y>` for replicated `x`, `y` (dot-product triple), zero-shared under `(b, label)`.
    pub fn dot_share(&self, x: &Replicated, y: &Replicated, b: u64, label: u64) -> Result<u64, PcgError> {
        assert_eq!(x.own.len(), y.own.len());
        let mut acc: u128 = 0;
        let mut out = 0u64;
        for k in 0..x.own.len() {
            acc += (x.own[k] as u128) * (y.own[k] as u128);
            acc += (x.prev[k] as u128) * (y.own[k] as u128);
            acc += (x.own[k] as u128) * (y.prev[k] as u128);
            if k % 16 == 15 {
                out = field::add(out, field::reduce(acc));
                acc = 0;
            }
        }
        out = field::add(out, field::reduce(acc));
        let rho = self.zero_share_fp(b, label, 1)?;
        Ok(field::add(out, rho[0]))
    }

    /// Forward-secure deletion of batch `b` from both held pair keys.
    pub fn puncture(&mut self, b: u64) {
        for k in self.keys.iter_mut() {
            k.ggm.puncture(b);
        }
    }
}

/// Fiat-Shamir challenge stream over a transcript digest.
pub fn challenge(transcript: &[u8]) -> TurboShake256 {
    let mut h = TurboShake256::new(ds::CHALLENGE);
    h.absorb(transcript);
    h
}

pub fn commit(data: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(data);
    h.digest32()
}

pub fn fp_bytes(v: &[u64]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_le_bytes()).collect()
}

/// Local SPDZ MAC-check term `sum_k chi_k (m_k - alpha_i v_k)` for publicly opened `v`.
pub fn mac_check_term(chi: &mut TurboShake256, alpha_i: Ext5, opened: &[u64], mac: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for (v, m) in opened.iter().zip(mac) {
        let c = Ext5::sample(chi);
        acc = acc.add(c.mul(m.sub(alpha_i.scale(*v))));
    }
    acc
}

/// Per-party sacrifice of triple batch `t` (checked) against `t2` (consumed).
impl TripleShare {
    /// Round 0: commitment to this party's product shares (fixes `z` before `r` is known).
    pub fn sacrifice_commit(&self, t2: &TripleShare) -> [u8; 32] {
        let mut b = fp_bytes(&self.z);
        b.extend(fp_bytes(&t2.z));
        commit(&b)
    }

    /// Round 1: shares of `eps = r x - x'` and `delta = y - y'`.
    pub fn sacrifice_open(&self, t2: &TripleShare, r: u64) -> (Vec<u64>, Vec<u64>) {
        let n = self.z.len();
        (
            (0..n).map(|k| field::sub(field::mul(r, self.x.val[k]), t2.x.val[k])).collect(),
            (0..n).map(|k| field::sub(self.y.val[k], t2.y.val[k])).collect(),
        )
    }

    /// Round 2: MAC-check term on the opened `eps`, `delta` and the batched relation share
    /// `sum_k chi_k (r z - z' - r delta x - eps y + [id = 0] eps delta)`.
    pub fn sacrifice_verify(&self, t2: &TripleShare, id: usize, alpha_i: Ext5, r: u64, eps: &[u64], del: &[u64], transcript: &[u8]) -> (Ext5, u64) {
        let n = self.z.len();
        let m_eps: Vec<Ext5> = (0..n).map(|k| self.x.mac[k].scale(r).sub(t2.x.mac[k])).collect();
        let m_del: Vec<Ext5> = (0..n).map(|k| self.y.mac[k].sub(t2.y.mac[k])).collect();
        let mut chi = challenge(transcript);
        let sigma = mac_check_term(&mut chi, alpha_i, eps, &m_eps).add(mac_check_term(&mut chi, alpha_i, del, &m_del));
        let mut chi2 = challenge(transcript);
        chi2.absorb_u64(0xC);
        let mut c = 0u64;
        for k in 0..n {
            let mut ck = field::sub(field::mul(r, self.z[k]), t2.z[k]);
            ck = field::sub(ck, field::mul(field::mul(r, del[k]), self.x.val[k]));
            ck = field::sub(ck, field::mul(eps[k], self.y.val[k]));
            if id == 0 {
                ck = field::add(ck, field::mul(eps[k], del[k]));
            }
            c = field::add(c, field::mul(field::sample(&mut chi2), ck));
        }
        (sigma, c)
    }
}

pub fn sacrifice_scalar(commits: &[[u8; 32]; 3]) -> (u64, Vec<u8>) {
    let tr: Vec<u8> = commits.iter().flatten().copied().collect();
    (field::sample_nonzero(&mut challenge(&tr)), tr)
}

pub fn sacrifice_transcript(mut tr: Vec<u8>, eps: &[u64], del: &[u64]) -> Vec<u8> {
    tr.extend_from_slice(&commit(&fp_bytes(eps)));
    tr.extend_from_slice(&commit(&fp_bytes(del)));
    tr
}

/// Composition of the three parties' sacrifice rounds (each message depends only on the
/// sender's own share and broadcast values); used by the in-process tests.
pub fn sacrifice_check(parties: &[CustodianPcg; 3], t: &[TripleShare; 3], t2: &[TripleShare; 3]) -> Result<(), PcgError> {
    let commits: [[u8; 32]; 3] = std::array::from_fn(|p| t[p].sacrifice_commit(&t2[p]));
    let (r, tr) = sacrifice_scalar(&commits);
    let opens: Vec<(Vec<u64>, Vec<u64>)> = (0..3).map(|p| t[p].sacrifice_open(&t2[p], r)).collect();
    let n = t[0].z.len();
    let eps: Vec<u64> = (0..n).map(|k| field::add(field::add(opens[0].0[k], opens[1].0[k]), opens[2].0[k])).collect();
    let del: Vec<u64> = (0..n).map(|k| field::add(field::add(opens[0].1[k], opens[1].1[k]), opens[2].1[k])).collect();
    let tr2 = sacrifice_transcript(tr, &eps, &del);
    let mut sigma = Ext5::ZERO;
    let mut c = 0u64;
    for p in 0..3 {
        let (s, cp) = t[p].sacrifice_verify(&t2[p], p, parties[p].alpha_share(), r, &eps, &del, &tr2);
        sigma = sigma.add(s);
        c = field::add(c, cp);
    }
    if sigma != Ext5::ZERO {
        return Err(PcgError::MacCheck);
    }
    if c != 0 {
        return Err(PcgError::TripleCheck);
    }
    Ok(())
}

/// Prange information-set-decoding cost (log2 iterations) for the dual Ring-LPN instance
/// `H e = x`, `H in F^{N x cN}`, `wt(e) = c t`: success probability `C(cN - w, N - w) / C(cN, N)`.
pub fn prange_log2_iterations() -> f64 {
    let n = (LPN_C * RING_N) as f64;
    let k = RING_N as f64;
    let w = (LPN_C * LPN_T) as f64;
    let lg = |a: f64, b: f64| -> f64 { (ln_gamma(a + 1.0) - ln_gamma(b + 1.0) - ln_gamma(a - b + 1.0)) / std::f64::consts::LN_2 };
    lg(n, k) - lg(n - w, k - w)
}

fn ln_gamma(x: f64) -> f64 {
    // Stirling series, accurate for x >= 10 (all call sites)
    let x = x.max(10.0);
    (x - 0.5) * x.ln() - x + 0.5 * (2.0 * std::f64::consts::PI).ln() + 1.0 / (12.0 * x) - 1.0 / (360.0 * x * x * x)
}
