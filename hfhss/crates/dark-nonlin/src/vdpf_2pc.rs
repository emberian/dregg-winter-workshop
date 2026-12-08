//! Two-evaluator, one-online-round cubic splines (`SiLU`, `InvSqrt`) from a verifiable DPF with
//! `Ext2(p61) x Ext2(m61)` MACs inside the DPF payload.
//!
//! ## Parties and corruption model
//! - **Dealer** (the client, or its offline preprocessor): samples the MAC key `alpha`, one input mask and one
//!   DPF key pair per gate. It must not collude with either evaluator (it knows `alpha` and the masks).
//! - **Evaluators** `0` and `1`: hold additive shares of `alpha` and of every wire. **Either one may deviate
//!   arbitrarily**; the honest one aborts instead of accepting a wrong output, except with probability at most
//!   `2 / |Ext2| < 2^-120.9` per batched MAC check in whichever plane was altered (`1 / p61^2` that the random
//!   combination of the errors vanishes, `1 / p61^2` of guessing `alpha` times it). This is security with abort
//!   with one of the two evaluators malicious. There is no guaranteed output delivery.
//!
//! What a malicious **dealer** can and cannot do: it chooses the masks, so it is trusted for *which* function
//! the keys compute (the SPDZ trusted-dealer assumption: a key at a point unrelated to its mask gives a wrong
//! output). It cannot make the evaluators' abort depend on their inputs (a selective-failure oracle): every
//! property whose violation could cause an input-dependent abort is checked in the offline phase, from the keys
//! alone:
//! 1. the two keys differ on at most one leaf (the verifiable-DPF consistency proof of de Castro and
//!    Polychroniadou, EUROCRYPT 2022, with the correction words bound into the proof, and a zero proof
//!    correction refused);
//! 2. that leaf's value payload sums to `beta_0 = 1`;
//! 3. every payload word `beta_j` carries the tag `alpha * beta_j` (each `beta_j`, `j >= 1`, is opened
//!    under an authenticated blind and MAC-checked).
//!
//! ## Protocol
//! A gate holds a public cubic table over `K = 2^bucket_bits` buckets and an input `x` in `Z_{2^R}`
//! (`R = bucket_bits + 12`), authenticated-shared in both planes. The dealer draws a mask `r` uniform on
//! `[0, 2^100)`, and deals a DPF at point `r_top = (r mod 2^R) >> 12` with payload
//! `beta = (1, -r_low, r_low^2, -r_low^3)` and tags `alpha * beta`.
//! - **Offline** (before any input exists): both evaluators expand their keys over the whole domain, exchange
//!   the consistency proof and the blinded payload sums, and run one batched MAC check.
//! - **Online**: one message each, their shares of `xhat = x + r` (an integer below `2^101 < p61 m61 / 2`, so
//!   the two planes recover it exactly and it hides `x` to statistical distance `2^-80`). With
//!   `b = xhat_top - r_top` the bucket and `dx = xhat_low - r_low` the offset,
//!   `y = sum_i e_{r_top}(i) sum_j beta_j P_j(xhat_low, c[xhat_top - i])`, where
//!   `P_j(u, c) = sum_{k >= j} binom(k, j) u^{k-j} c_k` is public. So `[y]` and its tag are a *local* linear
//!   function of the DPF output: no Beaver triples and no second evaluation round.
//! - **Release**: the opened `xhat` values go through a batched commit-then-reveal MAC check *before* the
//!   output shares are handed out; opening `y` is MAC-checked the same way ([`Evaluator::open`]).
//!
//! The output is the exact integer `sum_k c_k dx^k` at `2^62` ([`SplineCubicTable::eval_ring`]), so the
//! protocol reconstructs the cleartext table evaluation bit for bit. The input domain is
//! `[x_min + h, x_min + (K-1) h]` (`h` the bucket width).

use crate::aes_ggm::AesGgm;
use crate::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};
use crate::rns_trunc::{crt_centered, m61_add, m61_from_i128, m61_mul, m61_reduce128, m61_sub, p61_from_i128, p61_inv_mod_m61, M61};
use crate::turboshake::{keccak_p1600_12_x4, turboshake256};

/// Offset bits per bucket.
pub const FRAC_BITS: u32 = 12;
/// Fixed-point scale of the table output.
pub const OUT_BITS: u32 = 62;
/// Bits of the integer input mask `r`.
pub const MASK_BITS: u32 = 100;
/// Powers `(-r_low)^0 ..= (-r_low)^3` carried in the DPF payload.
const POWERS: usize = 4;
/// Words of one DPF leaf: `4` values in `p61`, `4` in `m61`, `8` tag words in `p61`, `8` in `m61`.
const LEAF_WORDS: usize = 24;
const MAX_BUCKET_BITS: u32 = 12;

// ------------------------------------------------------------------------------------------------------
// Two-plane field elements
// ------------------------------------------------------------------------------------------------------

/// The residues of one integer modulo `p61` and `m61`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Rns {
    pub p: u64,
    pub q: u64,
}

#[allow(clippy::should_implement_trait)]
impl Rns {
    pub const ZERO: Self = Self { p: 0, q: 0 };

    pub fn from_i128(v: i128) -> Self {
        Self { p: p61_from_i128(v), q: m61_from_i128(v) }
    }
    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self { p: fp61_add(self.p, o.p), q: m61_add(self.q, o.q) }
    }
    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self { p: fp61_sub(self.p, o.p), q: m61_sub(self.q, o.q) }
    }
    #[inline]
    pub fn mul(self, o: Self) -> Self {
        Self { p: fp61_mul(self.p, o.p), q: m61_mul(self.q, o.q) }
    }
    /// The integer in `(-M/2, M/2]` with these residues.
    pub fn centered(self, p_inv: u64) -> i128 {
        crt_centered(self.p, self.q, p_inv)
    }
    fn is_canonical(self) -> bool {
        self.p < P61 && self.q < M61
    }
}

/// An element of `GF(p61)[u]/(u^2 - 3)  x  GF(m61)[i]/(i^2 + 1)` (the same fields as
/// `dark_3pc_core::ext2`): MAC keys, tags and check challenges.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext2Rns {
    pub p: [u64; 2],
    pub q: [u64; 2],
}

#[allow(clippy::should_implement_trait)]
impl Ext2Rns {
    pub const ZERO: Self = Self { p: [0; 2], q: [0; 2] };

    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self {
            p: [fp61_add(self.p[0], o.p[0]), fp61_add(self.p[1], o.p[1])],
            q: [m61_add(self.q[0], o.q[0]), m61_add(self.q[1], o.q[1])],
        }
    }
    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self {
            p: [fp61_sub(self.p[0], o.p[0]), fp61_sub(self.p[1], o.p[1])],
            q: [m61_sub(self.q[0], o.q[0]), m61_sub(self.q[1], o.q[1])],
        }
    }
    /// Product with a base-field element in each plane.
    #[inline]
    pub fn scale(self, s: Rns) -> Self {
        Self { p: [fp61_mul(self.p[0], s.p), fp61_mul(self.p[1], s.p)], q: [m61_mul(self.q[0], s.q), m61_mul(self.q[1], s.q)] }
    }
    #[inline]
    pub fn mul(self, o: Self) -> Self {
        let p0 = fp61_add(fp61_mul(self.p[0], o.p[0]), fp61_mul(3, fp61_mul(self.p[1], o.p[1])));
        let p1 = fp61_add(fp61_mul(self.p[0], o.p[1]), fp61_mul(self.p[1], o.p[0]));
        let q0 = m61_sub(m61_mul(self.q[0], o.q[0]), m61_mul(self.q[1], o.q[1]));
        let q1 = m61_add(m61_mul(self.q[0], o.q[1]), m61_mul(self.q[1], o.q[0]));
        Self { p: [p0, p1], q: [q0, q1] }
    }
    fn is_canonical(self) -> bool {
        self.p.iter().all(|&v| v < P61) && self.q.iter().all(|&v| v < M61)
    }
    fn to_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (c, w) in out.chunks_exact_mut(8).zip(self.p.iter().chain(&self.q)) {
            c.copy_from_slice(&w.to_le_bytes());
        }
        out
    }
}

/// One evaluator's share of an authenticated value: `v_0 + v_1 = v`, `m_0 + m_1 = alpha * v`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AuthShare {
    pub v: Rns,
    pub m: Ext2Rns,
}

#[allow(clippy::should_implement_trait)]
impl AuthShare {
    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self { v: self.v.add(o.v), m: self.m.add(o.m) }
    }
    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self { v: self.v.sub(o.v), m: self.m.sub(o.m) }
    }
    /// Multiply by a public integer.
    #[inline]
    pub fn scale(self, s: Rns) -> Self {
        Self { v: self.v.mul(s), m: self.m.scale(s) }
    }
}

// ------------------------------------------------------------------------------------------------------
// Public cubic tables
// ------------------------------------------------------------------------------------------------------

/// `K = 2^bucket_bits` cubics: bucket `b` approximates `f` on `[x_b - h, x_b + h)` in the offset `dx`
/// (ticks of `h / 2^12`), coefficients `c[b][k]` of `dx^k` at scale `2^62`.
#[derive(Clone, Debug)]
pub struct SplineCubicTable {
    pub bucket_bits: u32,
    pub x_min: f64,
    pub width: f64,
    pub c: Vec<[i128; 4]>,
}

fn cubic_through(us: &[f64; 4], ys: &[f64; 4]) -> [f64; 4] {
    let mut m = [[0f64; 5]; 4];
    for i in 0..4 {
        for j in 0..4 {
            m[i][j] = us[i].powi(j as i32);
        }
        m[i][4] = ys[i];
    }
    for col in 0..4 {
        let piv = (col..4).max_by(|&a, &b| m[a][col].abs().total_cmp(&m[b][col].abs())).unwrap();
        m.swap(col, piv);
        for row in 0..4 {
            if row != col {
                let f = m[row][col] / m[col][col];
                for k in col..5 {
                    m[row][k] -= f * m[col][k];
                }
            }
        }
    }
    std::array::from_fn(|j| m[j][4] / m[j][j])
}

impl SplineCubicTable {
    /// Interpolate `f` at the four Chebyshev nodes of every `[x_b - h, x_b + h]`. `f` must be finite on
    /// `[x_min - h, x_min + width]` with `|f| < 2^8`.
    pub fn interpolate(f: impl Fn(f64) -> f64, x_min: f64, width: f64, bucket_bits: u32) -> Self {
        assert!((1..=MAX_BUCKET_BITS).contains(&bucket_bits) && width > 0.0);
        let k = 1usize << bucket_bits;
        let h = width / k as f64;
        let us: [f64; 4] = std::array::from_fn(|i| (std::f64::consts::PI * (2 * i + 1) as f64 / 8.0).cos());
        let scale = (1u128 << OUT_BITS) as f64;
        let ticks = (1u64 << FRAC_BITS) as f64;
        let c = (0..k)
            .map(|b| {
                let xb = x_min + b as f64 * h;
                let ys: [f64; 4] = std::array::from_fn(|i| {
                    let y = f(xb + us[i] * h);
                    assert!(y.is_finite() && y.abs() < 256.0, "table function out of range at {}", xb + us[i] * h);
                    y
                });
                let a = cubic_through(&us, &ys);
                std::array::from_fn(|j| (a[j] * scale / ticks.powi(j as i32)).round() as i128)
            })
            .collect();
        Self { bucket_bits, x_min, width, c }
    }

    /// `SiLU(x) = x / (1 + e^-x)`, `64` buckets on `[-8, 8)`.
    pub fn silu() -> Self {
        Self::interpolate(|x| x / (1.0 + (-x).exp()), -8.0, 16.0, 6)
    }

    /// `v^(-1/2)` (the `RMSNorm` nonlinearity), `256` buckets on `[0.5, 8.5)`.
    pub fn inv_sqrt() -> Self {
        Self::interpolate(|v| 1.0 / v.sqrt(), 0.5, 8.0, 8)
    }

    pub fn buckets(&self) -> usize {
        1 << self.bucket_bits
    }
    pub fn ring_bits(&self) -> u32 {
        self.bucket_bits + FRAC_BITS
    }
    pub fn bucket_width(&self) -> f64 {
        self.width / self.buckets() as f64
    }
    /// Smallest and largest input in the valid domain.
    pub fn domain(&self) -> (f64, f64) {
        let h = self.bucket_width();
        (self.x_min + h, self.x_min + (self.buckets() - 1) as f64 * h)
    }

    /// Ring encoding of `x`; `None` outside [`Self::domain`].
    pub fn encode(&self, x: f64) -> Option<u64> {
        let (lo, hi) = self.domain();
        if !(lo..=hi).contains(&x) {
            return None;
        }
        let tick = self.bucket_width() / (1u64 << FRAC_BITS) as f64;
        Some(((x - self.x_min) / tick).round() as u64)
    }

    /// The real number a ring element encodes.
    pub fn decode_input(&self, ring: u64) -> f64 {
        self.x_min + ring as f64 * self.bucket_width() / (1u64 << FRAC_BITS) as f64
    }

    pub fn decode_output(y: i128) -> f64 {
        y as f64 / (1u128 << OUT_BITS) as f64
    }

    /// The cleartext evaluation the protocol computes for input `ring` when the mask's low bits are `r_low`
    /// (they decide which of the two adjacent cubics covering `ring` is used).
    pub fn eval_ring(&self, ring: u64, r_low: u64) -> i128 {
        let mask = (1u64 << FRAC_BITS) - 1;
        let carry = ((ring & mask) + (r_low & mask)) >> FRAC_BITS;
        let b = (ring >> FRAC_BITS) + carry;
        let dx = ring as i128 - ((b as i128) << FRAC_BITS);
        let c = &self.c[(b as usize) & (self.buckets() - 1)];
        c[0] + dx * (c[1] + dx * (c[2] + dx * c[3]))
    }

    fn digest(&self) -> [u8; 32] {
        let mut inp = b"hfhss/vdpf2pc/table".to_vec();
        inp.extend_from_slice(&self.bucket_bits.to_le_bytes());
        inp.extend_from_slice(&self.x_min.to_le_bytes());
        inp.extend_from_slice(&self.width.to_le_bytes());
        for c in &self.c {
            for v in c {
                inp.extend_from_slice(&v.to_le_bytes());
            }
        }
        hash32(&inp)
    }
}

// ------------------------------------------------------------------------------------------------------
// Hashing and randomness
// ------------------------------------------------------------------------------------------------------

fn hash32(input: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(input, 0x1F, &mut out);
    out
}

/// Words expanded from `(seed, label, index)` with `TurboSHAKE256`.
fn xof_words<const N: usize>(seed: &[u8; 32], label: &[u8], index: u64) -> [u128; N] {
    let mut inp = Vec::with_capacity(32 + 8 + label.len() + 8);
    inp.extend_from_slice(seed);
    inp.extend_from_slice(&(label.len() as u64).to_le_bytes());
    inp.extend_from_slice(label);
    inp.extend_from_slice(&index.to_le_bytes());
    let mut raw = vec![0u8; 16 * N];
    turboshake256(&inp, 0x1F, &mut raw);
    std::array::from_fn(|i| u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap()))
}

fn bytes32(seed: &[u8; 32], label: &[u8], index: u64) -> [u8; 32] {
    let w: [u128; 2] = xof_words(seed, label, index);
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&w[0].to_le_bytes());
    out[16..].copy_from_slice(&w[1].to_le_bytes());
    out
}

fn uniform_ext2(w: &[u128; 4]) -> Ext2Rns {
    Ext2Rns { p: [fp61_reduce128(w[0]), fp61_reduce128(w[1])], q: [m61_reduce128(w[2]), m61_reduce128(w[3])] }
}

const LEAF_HASH_LABEL: &[u8; 16] = b"vdpf2pc/leafhash";

/// `TurboSHAKE256(label || gate || x || seed_x)`, `64` bytes, four leaves per permutation.
fn leaf_hashes(gate: u64, seeds: &[[u8; 16]]) -> Vec<[u64; 8]> {
    let mut out = Vec::with_capacity(seeds.len());
    for (chunk_idx, chunk) in seeds.chunks(4).enumerate() {
        let mut st = [[0u64; 4]; 25];
        for (lane, s) in chunk.iter().enumerate() {
            let x = (4 * chunk_idx + lane) as u64;
            let mut block = [0u8; 136];
            block[..16].copy_from_slice(LEAF_HASH_LABEL);
            block[16..24].copy_from_slice(&gate.to_le_bytes());
            block[24..32].copy_from_slice(&x.to_le_bytes());
            block[32..48].copy_from_slice(s);
            block[48] = 0x1F;
            block[135] ^= 0x80;
            for (i, word) in block.chunks_exact(8).enumerate() {
                st[i][lane] = u64::from_le_bytes(word.try_into().unwrap());
            }
        }
        keccak_p1600_12_x4(&mut st);
        for lane in 0..chunk.len() {
            out.push(std::array::from_fn(|i| st[i][lane]));
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------------
// Dealer
// ------------------------------------------------------------------------------------------------------

/// One evaluator's share of the MAC key.
#[derive(Clone, Debug)]
pub struct MacKeyShare {
    party: u8,
    alpha: Ext2Rns,
}

/// One evaluator's preprocessing for one gate. Everything but `root_seed`, `mask` and `blind` is identical in
/// the two keys (and the proof exchange checks that it is).
#[derive(Clone, Debug)]
pub struct GateKey {
    pub id: u64,
    root_seed: [u8; 16],
    s_cw: Vec<[u8; 16]>,
    t_cw: Vec<(bool, bool)>,
    leaf_cw: [u64; LEAF_WORDS],
    /// Correction word of the consistency proof.
    cs: [u64; 8],
    /// `[r]`.
    mask: AuthShare,
    /// Authenticated blinds for opening the payload sums `beta_1 .. beta_3`.
    blind: [AuthShare; POWERS - 1],
}

impl GateKey {
    /// Serialized size of one evaluator's key.
    pub fn wire_bytes(&self) -> usize {
        8 + 16 + 17 * self.s_cw.len() + 8 * LEAF_WORDS + 64 + (1 + (POWERS - 1)) * 48
    }
}

/// Offline preprocessor. Holds `alpha`; must not collude with an evaluator.
pub struct Dealer {
    seed: [u8; 32],
    alpha: Ext2Rns,
    ggm: AesGgm,
    next: u64,
}

impl Dealer {
    /// `seed` must be fresh uniform bytes: every key, mask and MAC key share derives from it.
    pub fn new(seed: [u8; 32]) -> Self {
        let alpha = uniform_ext2(&xof_words(&seed, b"alpha", 0));
        Self { seed, alpha, ggm: AesGgm::new(), next: 0 }
    }

    pub fn mac_key_shares(&self) -> [MacKeyShare; 2] {
        let a0 = uniform_ext2(&xof_words(&self.seed, b"alpha-share", 0));
        [MacKeyShare { party: 0, alpha: a0 }, MacKeyShare { party: 1, alpha: self.alpha.sub(a0) }]
    }

    fn next_index(&mut self) -> u64 {
        self.next += 1;
        self.next
    }

    fn share_with(&self, v: Rns, index: u64) -> [AuthShare; 2] {
        let w: [u128; 6] = xof_words(&self.seed, b"share", index);
        let s0 = AuthShare {
            v: Rns { p: fp61_reduce128(w[0]), q: m61_reduce128(w[1]) },
            m: uniform_ext2(&[w[2], w[3], w[4], w[5]]),
        };
        let s1 = AuthShare { v: v.sub(s0.v), m: self.alpha.scale(v).sub(s0.m) };
        [s0, s1]
    }

    /// Authenticated 2-of-2 sharing of an integer.
    pub fn share(&mut self, v: i128) -> [AuthShare; 2] {
        let index = self.next_index();
        self.share_with(Rns::from_i128(v), index)
    }

    /// Keys for one evaluation of `table`.
    pub fn deal_gate(&mut self, table: &SplineCubicTable) -> [GateKey; 2] {
        let id = self.next_index();
        let r = self.mask_integer(id);
        let ring = r & ((1u128 << table.ring_bits()) - 1);
        let r_top = (ring >> FRAC_BITS) as usize;
        let r_low = (ring & ((1 << FRAC_BITS) - 1)) as i128;
        let beta: [Rns; POWERS] = std::array::from_fn(|j| Rns::from_i128((-r_low).pow(j as u32)));
        self.deal_with(table.bucket_bits, id, r, r_top, self.payload(&beta))
    }

    fn mask_integer(&self, id: u64) -> u128 {
        let w: [u128; 1] = xof_words(&self.seed, b"mask", id);
        w[0] >> (128 - MASK_BITS)
    }

    fn payload(&self, beta: &[Rns; POWERS]) -> [u64; LEAF_WORDS] {
        let mut out = [0u64; LEAF_WORDS];
        for (j, &b) in beta.iter().enumerate() {
            let tag = self.alpha.scale(b);
            out[j] = b.p;
            out[POWERS + j] = b.q;
            out[8 + 2 * j..10 + 2 * j].copy_from_slice(&tag.p);
            out[16 + 2 * j..18 + 2 * j].copy_from_slice(&tag.q);
        }
        out
    }

    /// DPF for `payload` at `point`, with mask `r`.
    fn deal_with(&self, bucket_bits: u32, id: u64, r: u128, point: usize, payload: [u64; LEAF_WORDS]) -> [GateKey; 2] {
        let seeds: [u128; 2] = xof_words(&self.seed, b"roots", id);
        let (r0, _) = split_t(seeds[0].to_le_bytes());
        let (r1, _) = split_t(seeds[1].to_le_bytes());
        let (mut s0, mut s1, mut t0, mut t1) = (r0, r1, false, true);
        let depth = bucket_bits as usize;
        let (mut s_cw, mut t_cw) = (Vec::with_capacity(depth), Vec::with_capacity(depth));
        for lvl in 0..depth {
            let bit = (point >> (depth - 1 - lvl)) & 1 == 1;
            let (s0l, t0l, s0r, t0r) = self.ggm.children(&s0);
            let (s1l, t1l, s1r, t1r) = self.ggm.children(&s1);
            let cw_s = if bit { xor16(&s0l, &s1l) } else { xor16(&s0r, &s1r) };
            let cw_t = (t0l ^ t1l ^ bit ^ true, t0r ^ t1r ^ bit);
            let keep = |sl, tl, sr, tr, t: bool| {
                let (mut s, mut tt): ([u8; 16], bool) = if bit { (sr, tr) } else { (sl, tl) };
                if t {
                    s = xor16(&s, &cw_s);
                    tt ^= if bit { cw_t.1 } else { cw_t.0 };
                }
                (s, tt)
            };
            let n0 = keep(s0l, t0l, s0r, t0r, t0);
            let n1 = keep(s1l, t1l, s1r, t1r, t1);
            (s0, t0) = n0;
            (s1, t1) = n1;
            s_cw.push(cw_s);
            t_cw.push(cw_t);
        }
        let w0 = leaf_payload_words(&self.ggm, &[s0]);
        let w1 = leaf_payload_words(&self.ggm, &[s1]);
        let leaf_cw: [u64; LEAF_WORDS] = std::array::from_fn(|i| {
            if is_p_word(i) {
                let d = fp61_add(fp61_sub(payload[i], w0[i]), w1[i]);
                if t1 { fp61_sub(0, d) } else { d }
            } else {
                let d = m61_add(m61_sub(payload[i], w0[i]), w1[i]);
                if t1 { m61_sub(0, d) } else { d }
            }
        });
        let (h0, h1) = (single_leaf_hash(id, point as u64, &s0), single_leaf_hash(id, point as u64, &s1));
        let cs: [u64; 8] = std::array::from_fn(|i| h0[i] ^ h1[i]);
        let mask = self.share_with(Rns::from_i128(r as i128), id << 3 | 1 << 62);
        let blinds: [[AuthShare; 2]; POWERS - 1] = std::array::from_fn(|j| {
            let w: [u128; 2] = xof_words(&self.seed, b"blind", id << 2 | j as u64);
            self.share_with(Rns { p: fp61_reduce128(w[0]), q: m61_reduce128(w[1]) }, (id << 3 | (2 + j as u64)) | 1 << 62)
        });
        std::array::from_fn(|party| GateKey {
            id,
            root_seed: if party == 0 { r0 } else { r1 },
            s_cw: s_cw.clone(),
            t_cw: t_cw.clone(),
            leaf_cw,
            cs,
            mask: mask[party],
            blind: std::array::from_fn(|j| blinds[j][party]),
        })
    }
}

fn single_leaf_hash(gate: u64, x: u64, s: &[u8; 16]) -> [u64; 8] {
    let mut inp = [0u8; 48];
    inp[..16].copy_from_slice(LEAF_HASH_LABEL);
    inp[16..24].copy_from_slice(&gate.to_le_bytes());
    inp[24..32].copy_from_slice(&x.to_le_bytes());
    inp[32..48].copy_from_slice(s);
    let mut out = [0u8; 64];
    turboshake256(&inp, 0x1F, &mut out);
    std::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

#[inline(always)]
fn split_t(mut s: [u8; 16]) -> ([u8; 16], bool) {
    let t = s[0] & 1 != 0;
    s[0] &= 0xfe;
    (s, t)
}

#[inline(always)]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    std::array::from_fn(|i| a[i] ^ b[i])
}

#[inline(always)]
fn is_p_word(i: usize) -> bool {
    i < POWERS || (8..16).contains(&i)
}

/// `LEAF_WORDS` field elements per leaf seed from fixed-key AES.
fn leaf_payload_words(g: &AesGgm, seeds: &[[u8; 16]]) -> Vec<u64> {
    let mut blk = Vec::with_capacity(seeds.len() * LEAF_WORDS);
    for s in seeds {
        for i in 0..LEAF_WORDS {
            let mut b = *s;
            b[12] ^= i as u8;
            blk.push(b);
        }
    }
    let mut tmp = Vec::with_capacity(blk.len());
    g.leaf.mmo_blocks(&mut blk, &mut tmp);
    blk.iter()
        .enumerate()
        .map(|(n, b)| {
            let w = u128::from_le_bytes(*b);
            if is_p_word(n % LEAF_WORDS) { fp61_reduce128(w) } else { m61_reduce128(w) }
        })
        .collect()
}

// ------------------------------------------------------------------------------------------------------
// Evaluators
// ------------------------------------------------------------------------------------------------------

/// Why an honest evaluator stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Abort {
    /// A message does not have the expected number of entries, or holds a non-canonical field element.
    Malformed,
    /// A reveal does not match the commitment sent before it.
    CommitmentMismatch,
    /// The two keys are not consistent: they differ on more than one leaf, or in a public word.
    VdpfProofMismatch,
    /// A proof correction word is zero.
    ZeroProofCorrection { gate: u64 },
    /// A payload does not have `beta_0 = 1`.
    PayloadNotUnit { gate: u64 },
    /// The batched MAC check failed: an opened value or a payload tag is wrong.
    MacCheckFailed,
    /// A gate key this evaluator has already expanded: a second online use of its mask would reveal the
    /// difference of the two inputs.
    KeyReused { gate: u64 },
}

struct ExpandedGate {
    key: GateKey,
    /// This evaluator's output shares, `[bucket * LEAF_WORDS + w]`.
    leaves: Vec<u64>,
}

/// Full-domain expansion: this evaluator's payload shares and its proof digest for one gate.
fn expand_gate(g: &AesGgm, party: u8, table_digest: &[u8; 32], key: GateKey) -> (ExpandedGate, [u8; 32]) {
    let mut seeds = vec![key.root_seed];
    let mut ts = vec![party == 1];
    let (mut nl, mut nr, mut tmp) = (Vec::new(), Vec::new(), Vec::new());
    for (cws, &(cwl, cwr)) in key.s_cw.iter().zip(&key.t_cw) {
        g.expand(&seeds, &mut nl, &mut nr, &mut tmp);
        let mut next_s = Vec::with_capacity(2 * seeds.len());
        let mut next_t = Vec::with_capacity(2 * seeds.len());
        for i in 0..seeds.len() {
            for (child, cw_t) in [(nl[i], cwl), (nr[i], cwr)] {
                let (mut s, mut t) = split_t(child);
                if ts[i] {
                    s = xor16(&s, cws);
                    t ^= cw_t;
                }
                next_s.push(s);
                next_t.push(t);
            }
        }
        seeds = next_s;
        ts = next_t;
    }
    let mut leaves = leaf_payload_words(g, &seeds);
    for (leaf, &t) in leaves.chunks_exact_mut(LEAF_WORDS).zip(&ts) {
        for (i, w) in leaf.iter_mut().enumerate() {
            let p = is_p_word(i);
            if t {
                *w = if p { fp61_add(*w, key.leaf_cw[i]) } else { m61_add(*w, key.leaf_cw[i]) };
            }
            if party == 1 {
                *w = if p { fp61_sub(0, *w) } else { m61_sub(0, *w) };
            }
        }
    }
    let mut transcript = Vec::with_capacity(256 + 64 * seeds.len());
    transcript.extend_from_slice(b"hfhss/vdpf2pc/proof");
    transcript.extend_from_slice(table_digest);
    transcript.extend_from_slice(&key.id.to_le_bytes());
    for (cws, &(l, r)) in key.s_cw.iter().zip(&key.t_cw) {
        transcript.extend_from_slice(cws);
        transcript.push(l as u8 | (r as u8) << 1);
    }
    for w in key.leaf_cw.iter().chain(&key.cs) {
        transcript.extend_from_slice(&w.to_le_bytes());
    }
    for (h, &t) in leaf_hashes(key.id, &seeds).iter().zip(&ts) {
        let m = 0u64.wrapping_sub(t as u64);
        for (w, c) in h.iter().zip(&key.cs) {
            transcript.extend_from_slice(&(w ^ (c & m)).to_le_bytes());
        }
    }
    let proof = hash32(&transcript);
    (ExpandedGate { key, leaves }, proof)
}

/// Contiguous-chunk parallel map over owned items with scoped threads.
fn par_map_owned<T: Send, U: Send>(items: Vec<T>, f: impl Fn(T) -> U + Sync) -> Vec<U> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    if threads == 1 || items.len() < 8 {
        return items.into_iter().map(f).collect();
    }
    let chunk = items.len().div_ceil(threads);
    let mut it = items.into_iter();
    let chunks: Vec<Vec<T>> = std::iter::from_fn(|| {
        let c: Vec<T> = it.by_ref().take(chunk).collect();
        (!c.is_empty()).then_some(c)
    })
    .collect();
    let f = &f;
    std::thread::scope(|s| {
        let handles: Vec<_> = chunks.into_iter().map(|c| s.spawn(move || c.into_iter().map(f).collect::<Vec<U>>())).collect();
        handles.into_iter().flat_map(|h| h.join().expect("worker panicked")).collect()
    })
}

/// An evaluator's long-lived state.
pub struct Evaluator {
    party: u8,
    alpha: Ext2Rns,
    /// Local randomness for challenge coins and commitment nonces.
    seed: [u8; 32],
    next: u64,
    ggm: AesGgm,
    /// Ids of every gate key expanded so far.
    used: std::collections::HashSet<u64>,
}

/// First offline message: commitment to [`KeyOpen`].
#[derive(Clone, Debug)]
pub struct KeyCommit(pub [u8; 32]);

/// Second offline message.
#[derive(Clone, Debug)]
pub struct KeyOpen {
    pub nonce: [u8; 32],
    /// Consistency proof over all gates.
    pub proof: [u8; 32],
    /// Per gate: shares of `sum beta_0` and of `sum beta_j + blind_j`, `j = 1..=3`.
    pub sums: Vec<[Rns; POWERS]>,
}

fn key_open_digest(party: u8, m: &KeyOpen) -> [u8; 32] {
    let mut inp = b"hfhss/vdpf2pc/keyopen".to_vec();
    inp.push(party);
    inp.extend_from_slice(&m.nonce);
    inp.extend_from_slice(&m.proof);
    for g in &m.sums {
        for v in g {
            inp.extend_from_slice(&v.p.to_le_bytes());
            inp.extend_from_slice(&v.q.to_le_bytes());
        }
    }
    hash32(&inp)
}

/// Offline phase in progress.
pub struct KeyVerification {
    party: u8,
    alpha: Ext2Rns,
    check_seed: [u8; 32],
    table: SplineCubicTable,
    gates: Vec<ExpandedGate>,
    open: KeyOpen,
    sum_tags: Vec<[Ext2Rns; POWERS]>,
    peer_commit: Option<[u8; 32]>,
}

/// Verified preprocessing for one batch of gates. Consumed by the single online evaluation it supports.
pub struct Prepared {
    party: u8,
    alpha: Ext2Rns,
    check_seed: [u8; 32],
    table: SplineCubicTable,
    gates: Vec<ExpandedGate>,
}

/// The online message: this evaluator's shares of `x + r`, one per gate.
#[derive(Clone, Debug)]
pub struct OnlineMsg {
    pub xhat: Vec<Rns>,
}

/// Online evaluation waiting for the peer's [`OnlineMsg`].
pub struct OnlinePending {
    prepared: Prepared,
    mine: Vec<AuthShare>,
}

/// An opening of authenticated shares waiting for the peer's values.
pub struct OpenPending {
    party: u8,
    alpha: Ext2Rns,
    check_seed: [u8; 32],
    shares: Vec<AuthShare>,
}

/// The values of an opening.
#[derive(Clone, Debug)]
pub struct OpenMsg {
    pub values: Vec<Rns>,
}

impl Evaluator {
    /// `local_seed` must be fresh uniform bytes private to this evaluator.
    pub fn new(key: MacKeyShare, local_seed: [u8; 32]) -> Self {
        Self { party: key.party, alpha: key.alpha, seed: local_seed, next: 0, ggm: AesGgm::new(), used: Default::default() }
    }

    fn fresh_seed(&mut self) -> [u8; 32] {
        self.next += 1;
        bytes32(&self.seed, b"evaluator", self.next)
    }

    /// Offline phase, first step: expand `keys` (one per gate of a batch over `table`) over the full domain.
    pub fn verify_keys(&mut self, table: &SplineCubicTable, keys: Vec<GateKey>) -> Result<(KeyVerification, KeyCommit), Abort> {
        if keys.is_empty() || keys.iter().any(|k| k.s_cw.len() != table.bucket_bits as usize || k.t_cw.len() != k.s_cw.len()) {
            return Err(Abort::Malformed);
        }
        if let Some(k) = keys.iter().find(|k| k.cs == [0u64; 8]) {
            return Err(Abort::ZeroProofCorrection { gate: k.id });
        }
        if let Some(k) = keys.iter().find(|k| !self.used.insert(k.id)) {
            return Err(Abort::KeyReused { gate: k.id });
        }
        let digest = table.digest();
        let (ggm, party) = (&self.ggm, self.party);
        let expanded = par_map_owned(keys, |k| expand_gate(ggm, party, &digest, k));
        let mut proofs = b"hfhss/vdpf2pc/batch".to_vec();
        let (mut gates, mut sums, mut sum_tags) = (Vec::new(), Vec::new(), Vec::new());
        for (gate, proof) in expanded {
            proofs.extend_from_slice(&proof);
            let mut value = [Rns::ZERO; POWERS];
            let mut tag = [Ext2Rns::ZERO; POWERS];
            for leaf in gate.leaves.chunks_exact(LEAF_WORDS) {
                for j in 0..POWERS {
                    value[j] = value[j].add(Rns { p: leaf[j], q: leaf[POWERS + j] });
                    tag[j] = tag[j].add(Ext2Rns { p: [leaf[8 + 2 * j], leaf[9 + 2 * j]], q: [leaf[16 + 2 * j], leaf[17 + 2 * j]] });
                }
            }
            for j in 1..POWERS {
                value[j] = value[j].add(gate.key.blind[j - 1].v);
                tag[j] = tag[j].add(gate.key.blind[j - 1].m);
            }
            sums.push(value);
            sum_tags.push(tag);
            gates.push(gate);
        }
        let open = KeyOpen { nonce: self.fresh_seed(), proof: hash32(&proofs), sums };
        let commit = KeyCommit(key_open_digest(self.party, &open));
        let verification = KeyVerification {
            party: self.party,
            alpha: self.alpha,
            check_seed: self.fresh_seed(),
            table: table.clone(),
            gates,
            open,
            sum_tags,
            peer_commit: None,
        };
        Ok((verification, commit))
    }

    /// Open authenticated shares to both evaluators; the values are released only by the returned check.
    pub fn open(&mut self, shares: Vec<AuthShare>) -> (OpenPending, OpenMsg) {
        let msg = OpenMsg { values: shares.iter().map(|s| s.v).collect() };
        (OpenPending { party: self.party, alpha: self.alpha, check_seed: self.fresh_seed(), shares }, msg)
    }
}

impl KeyVerification {
    /// Reveal, after holding the peer's commitment.
    pub fn open(&mut self, peer: KeyCommit) -> KeyOpen {
        self.peer_commit = Some(peer.0);
        self.open.clone()
    }

    /// Compare proofs, check `beta_0 = 1`, and return the MAC check that releases the preprocessing.
    pub fn receive(self, peer: &KeyOpen) -> Result<MacCheck<Prepared>, Abort> {
        if self.peer_commit != Some(key_open_digest(1 - self.party, peer)) {
            return Err(Abort::CommitmentMismatch);
        }
        if peer.sums.len() != self.open.sums.len() || peer.sums.iter().flatten().any(|v| !v.is_canonical()) {
            return Err(Abort::Malformed);
        }
        if peer.proof != self.open.proof {
            return Err(Abort::VdpfProofMismatch);
        }
        let mut batch = Vec::with_capacity(POWERS * self.gates.len());
        for ((gate, (mine, theirs)), tags) in self.gates.iter().zip(self.open.sums.iter().zip(&peer.sums)).zip(&self.sum_tags) {
            let opened: [Rns; POWERS] = std::array::from_fn(|j| mine[j].add(theirs[j]));
            if opened[0] != Rns::from_i128(1) {
                return Err(Abort::PayloadNotUnit { gate: gate.key.id });
            }
            batch.extend(opened.into_iter().zip(tags.iter().copied()));
        }
        let prepared = Prepared {
            party: self.party,
            alpha: self.alpha,
            check_seed: bytes32(&self.check_seed, b"online", 0),
            table: self.table,
            gates: self.gates,
        };
        Ok(MacCheck::new(self.party, self.alpha, self.check_seed, batch, prepared))
    }
}

impl Prepared {
    pub fn gates(&self) -> usize {
        self.gates.len()
    }

    /// Total prepared bytes held in memory (`GateKey` + expanded `K * LEAF_WORDS` leaves per gate).
    pub fn stored_bytes(&self) -> usize {
        self.gates.iter().map(|g| g.key.wire_bytes() + g.leaves.len() * 8).sum()
    }

    /// Online, first step: mask this evaluator's input shares.
    pub fn online(self, inputs: &[AuthShare]) -> Result<(OnlinePending, OnlineMsg), Abort> {
        if inputs.len() != self.gates.len() {
            return Err(Abort::Malformed);
        }
        let mine: Vec<AuthShare> = inputs.iter().zip(&self.gates).map(|(x, g)| x.add(g.key.mask)).collect();
        let msg = OnlineMsg { xhat: mine.iter().map(|s| s.v).collect() };
        Ok((OnlinePending { prepared: self, mine }, msg))
    }
}

/// `[y] = sum_i sum_j [beta_j e(i)] P_j(xhat_low, c[xhat_top - i])`, value and tag.
fn spline_output(table: &SplineCubicTable, gate: &ExpandedGate, xhat: u128) -> AuthShare {
    const BINOM: [[i128; POWERS]; POWERS] = [[1, 0, 0, 0], [1, 1, 0, 0], [1, 2, 1, 0], [1, 3, 3, 1]];
    let ring = (xhat & ((1u128 << table.ring_bits()) - 1)) as u64;
    let top = (ring >> FRAC_BITS) as usize;
    let low = (ring & ((1 << FRAC_BITS) - 1)) as i128;
    let low_pow = [1, low, low * low, low * low * low];
    let mask = table.buckets() - 1;
    let mut y = AuthShare::default();
    for (i, leaf) in gate.leaves.chunks_exact(LEAF_WORDS).enumerate() {
        let c = &table.c[top.wrapping_sub(i) & mask];
        for j in 0..POWERS {
            let pj: i128 = (j..POWERS).map(|k| BINOM[k][j] * low_pow[k - j] * c[k]).sum();
            let beta = AuthShare {
                v: Rns { p: leaf[j], q: leaf[POWERS + j] },
                m: Ext2Rns { p: [leaf[8 + 2 * j], leaf[9 + 2 * j]], q: [leaf[16 + 2 * j], leaf[17 + 2 * j]] },
            };
            y = y.add(beta.scale(Rns::from_i128(pj)));
        }
    }
    y
}

impl OnlinePending {
    /// Online, second step: evaluate every gate locally. The output shares are released by the returned MAC
    /// check on the opened `xhat` values.
    pub fn evaluate(self, peer: &OnlineMsg) -> Result<MacCheck<Vec<AuthShare>>, Abort> {
        let Self { prepared, mine } = self;
        if peer.xhat.len() != mine.len() || peer.xhat.iter().any(|v| !v.is_canonical()) {
            return Err(Abort::Malformed);
        }
        let p_inv = p61_inv_mod_m61();
        let opened: Vec<Rns> = mine.iter().zip(&peer.xhat).map(|(m, &p)| m.v.add(p)).collect();
        let table = &prepared.table;
        let jobs: Vec<(&ExpandedGate, Rns)> = prepared.gates.iter().zip(opened.iter().copied()).collect();
        let out = par_map_owned(jobs, |(gate, x)| spline_output(table, gate, x.centered(p_inv) as u128));
        let batch = opened.into_iter().zip(mine.iter().map(|s| s.m)).collect();
        Ok(MacCheck::new(prepared.party, prepared.alpha, prepared.check_seed, batch, out))
    }
}

impl OpenPending {
    pub fn receive(self, peer: &OpenMsg) -> Result<MacCheck<Vec<Rns>>, Abort> {
        if peer.values.len() != self.shares.len() || peer.values.iter().any(|v| !v.is_canonical()) {
            return Err(Abort::Malformed);
        }
        let opened: Vec<Rns> = self.shares.iter().zip(&peer.values).map(|(s, &p)| s.v.add(p)).collect();
        let batch = opened.iter().copied().zip(self.shares.iter().map(|s| s.m)).collect();
        Ok(MacCheck::new(self.party, self.alpha, self.check_seed, batch, opened))
    }
}

// ------------------------------------------------------------------------------------------------------
// Batched MAC check
// ------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct SigmaReveal {
    pub sigma: Ext2Rns,
    pub nonce: [u8; 32],
}

fn commit32(label: &[u8], party: u8, parts: &[&[u8]]) -> [u8; 32] {
    let mut inp = label.to_vec();
    inp.push(party);
    for p in parts {
        inp.extend_from_slice(p);
    }
    hash32(&inp)
}

/// The SPDZ batched check of opened values `v_i` against tag shares: with challenges `chi_i` from both
/// evaluators' coins, `sigma_b = sum chi_i (m_{i,b} - alpha_b v_i)` must sum to zero. Four messages each way:
/// coin commitment, coin, `sigma` commitment, `sigma`. `T` is handed out only on success.
pub struct MacCheck<T> {
    party: u8,
    alpha: Ext2Rns,
    batch: Vec<(Rns, Ext2Rns)>,
    coin: [u8; 32],
    nonce: [u8; 32],
    peer_coin_commit: Option<[u8; 32]>,
    sigma: Option<Ext2Rns>,
    peer_sigma_commit: Option<[u8; 32]>,
    released: T,
}

impl<T> MacCheck<T> {
    fn new(party: u8, alpha: Ext2Rns, seed: [u8; 32], batch: Vec<(Rns, Ext2Rns)>, released: T) -> Self {
        Self {
            party,
            alpha,
            batch,
            coin: bytes32(&seed, b"coin", 0),
            nonce: bytes32(&seed, b"sigma-nonce", 0),
            peer_coin_commit: None,
            sigma: None,
            peer_sigma_commit: None,
            released,
        }
    }

    pub fn coin_commit(&self) -> [u8; 32] {
        commit32(b"hfhss/vdpf2pc/coin", self.party, &[&self.coin])
    }

    pub fn coin_reveal(&mut self, peer_coin_commit: [u8; 32]) -> [u8; 32] {
        self.peer_coin_commit.get_or_insert(peer_coin_commit);
        self.coin
    }

    pub fn sigma_commit(&mut self, peer_coin: [u8; 32]) -> Result<[u8; 32], Abort> {
        if self.peer_coin_commit != Some(commit32(b"hfhss/vdpf2pc/coin", 1 - self.party, &[&peer_coin])) {
            return Err(Abort::CommitmentMismatch);
        }
        let (c0, c1) = if self.party == 0 { (self.coin, peer_coin) } else { (peer_coin, self.coin) };
        let mut inp = b"hfhss/vdpf2pc/chi".to_vec();
        inp.extend_from_slice(&c0);
        inp.extend_from_slice(&c1);
        for (v, _) in &self.batch {
            inp.extend_from_slice(&v.p.to_le_bytes());
            inp.extend_from_slice(&v.q.to_le_bytes());
        }
        let chi_seed = hash32(&inp);
        let mut raw = vec![0u8; 64 * self.batch.len()];
        turboshake256(&chi_seed, 0x1F, &mut raw);
        let sigma = self.batch.iter().zip(raw.chunks_exact(64)).fold(Ext2Rns::ZERO, |acc, (&(v, m), c)| {
            let chi = uniform_ext2(&std::array::from_fn(|i| u128::from_le_bytes(c[16 * i..16 * i + 16].try_into().unwrap())));
            acc.add(chi.mul(m.sub(self.alpha.scale(v))))
        });
        self.sigma = Some(sigma);
        Ok(commit32(b"hfhss/vdpf2pc/sigma", self.party, &[&sigma.to_bytes(), &self.nonce]))
    }

    pub fn sigma_reveal(&mut self, peer_sigma_commit: [u8; 32]) -> Result<SigmaReveal, Abort> {
        let sigma = self.sigma.ok_or(Abort::Malformed)?;
        self.peer_sigma_commit.get_or_insert(peer_sigma_commit);
        Ok(SigmaReveal { sigma, nonce: self.nonce })
    }

    pub fn finish(self, peer: &SigmaReveal) -> Result<T, Abort> {
        let expected = commit32(b"hfhss/vdpf2pc/sigma", 1 - self.party, &[&peer.sigma.to_bytes(), &peer.nonce]);
        if self.peer_sigma_commit != Some(expected) || !peer.sigma.is_canonical() {
            return Err(Abort::CommitmentMismatch);
        }
        match self.sigma {
            Some(mine) if mine.add(peer.sigma) == Ext2Rns::ZERO => Ok(self.released),
            _ => Err(Abort::MacCheckFailed),
        }
    }
}

/// Drive both halves of a MAC check in one process. Each result is what that evaluator concludes.
pub fn run_mac_check<A, B>(mut a: MacCheck<A>, mut b: MacCheck<B>) -> (Result<A, Abort>, Result<B, Abort>) {
    let (ca, cb) = (a.coin_commit(), b.coin_commit());
    let (oa, ob) = (a.coin_reveal(cb), b.coin_reveal(ca));
    let (sa, sb) = match (a.sigma_commit(ob), b.sigma_commit(oa)) {
        (Ok(x), Ok(y)) => (x, y),
        (x, y) => return (Err(x.err().unwrap_or(Abort::CommitmentMismatch)), Err(y.err().unwrap_or(Abort::CommitmentMismatch))),
    };
    match (a.sigma_reveal(sb), b.sigma_reveal(sa)) {
        (Ok(ra), Ok(rb)) => (a.finish(&rb), b.finish(&ra)),
        (x, y) => (Err(x.err().unwrap_or(Abort::Malformed)), Err(y.err().unwrap_or(Abort::Malformed))),
    }
}

// ======================================================================================================
// FuseFSS Carry-Cancelled (m + 1)-Padded Verifiable Interval Spline Gate
// ======================================================================================================
//
// Compiles an m-piece (potentially non-uniform) cubic spline over Z_{2^R} (R = bucket_bits + FRAC_BITS)
// with public boundaries 0 = alpha_0 < alpha_1 < ... < alpha_m = 2^R into:
//   1. Exact carry-cancelled cyclic interval indicators in xhat-space (FuseFSS §4.3-4.4, Protocol 3):
//        I[x in [alpha_i, alpha_{i+1})] = I[xhat < theta_{i+1}] - I[xhat < theta_i] + w_{i+1} - w_i
//      padded to fixed mask-independent length M = m + 1 (inserting 1 zero-width dummy boundary [0, 0)
//      whenever the mask lands exactly on an alpha_i).
//   2. A single compact active-MAC Verifiable DCF (V-DCF) key over the bucket domain 2^bucket_bits
//      sharing D(u) = beta0 * I[u < r_top] with Ext2(p61) x Ext2(m61) MAC tags inside the payload.
//      Because the public shifted interval boundaries in dual r-space are phi_t(xhat_top) =
//      (xhat_top - a_t) mod K, evaluating this single V-DCF at the m public points phi_0..phi_{m-1}
//      reconstructs authenticated shares of the shifted cubic coefficients ([c'_0], [c'_1], [c'_2], [c'_3])
//      across all M = m + 1 cyclic intervals and evaluates y = sum_{k=0}^3 c'_k xhat_ring^k locally in
//      1 online round with zero Beaver triples and zero expanded full-domain leaf storage.
//   3. Offline malicious-dealer verification: EUROCRYPT'22 leaf-consistency proof + 3-fold verifier-coin
//      batched Ext2Rns MAC check over sum_x r_f^x D(x) (soundness <= (2^d / p61)^3 < 2^-146.9 plus
//      < 2^-120.9 per batched MAC check; zero selective-failure oracle).

/// Fixed-point output scale for [`IntervalSplineTable`] (`|y| < 2^96 << p61 * m61 / 2 ~ 2^121`).
pub const FUSE_OUT_BITS: u32 = 88;
/// Independent random evaluation folds for offline dealer V-DCF MAC verification (`(2^12 / p61)^3 < 2^-146.9`).
const FUSE_FOLDS: usize = 3;

/// An `m`-piece (possibly non-uniform) cubic spline over `[x_min, x_min + width)` with `K = 2^bucket_bits`
/// fine buckets (`ring_bits = bucket_bits + FRAC_BITS`, boundaries `alpha_i = boundaries[i] << FRAC_BITS`).
///
/// Interval `i` covers fine buckets `[boundaries[i], boundaries[i + 1])` with cubic `c[i]` fitted over
/// `[x_min + (boundaries[i] - 1) * h, x_min + boundaries[i + 1] * h]` centered at
/// `center_tick(i) = (boundaries[i] + boundaries[i + 1]) << (FRAC_BITS - 1)` at scale `2^FUSE_OUT_BITS`.
#[derive(Clone, Debug)]
pub struct IntervalSplineTable {
    pub bucket_bits: u32,
    pub x_min: f64,
    pub width: f64,
    /// Strictly increasing fine-bucket boundaries `0 = a_0 < a_1 < ... < a_m = 2^bucket_bits`.
    pub boundaries: Vec<usize>,
    /// Per-interval cubic coefficients `c[i][k]` multiplying `(ring - center_tick(i))^k` at `2^FUSE_OUT_BITS`.
    pub c: Vec<[i128; 4]>,
}

fn snap_strict_boundaries(u_fracs: &[f64], k: usize) -> Vec<usize> {
    let m = u_fracs.len() - 1;
    assert!(m >= 2 && m <= k, "interval count {m} must lie in 2..={k}");
    let mut a = vec![0usize; m + 1];
    a[0] = 0;
    a[m] = k;
    for i in 1..m {
        let raw = (u_fracs[i].clamp(0.0, 1.0) * k as f64).round() as usize;
        a[i] = raw.max(a[i - 1] + 1).min(k - (m - i));
    }
    for i in (1..m).rev() {
        if a[i] >= a[i + 1] {
            a[i] = a[i + 1] - 1;
        }
    }
    debug_assert!(a[0] == 0 && a[m] == k && a.windows(2).all(|w| w[0] < w[1]));
    a
}

/// Equidistribute `(|f^(4)(x)| + eps)^(1/4)` across `[x_min, x_min + width]` to obtain
/// asymptotically minimax Chebyshev cubic spline knot placements.
fn curvature_optimal_boundaries(f: impl Fn(f64) -> f64, x_min: f64, width: f64, m: usize, k: usize) -> Vec<usize> {
    const N: usize = 2048;
    let dx = width / N as f64;
    let eps_h = (dx * 0.5).max(1e-3);
    let mut cdf = Vec::with_capacity(N + 1);
    cdf.push(0.0f64);
    for i in 0..N {
        let x = x_min + (i as f64 + 0.5) * dx;
        let d4 = (f(x - 2.0 * eps_h) - 4.0 * f(x - eps_h) + 6.0 * f(x) - 4.0 * f(x + eps_h) + f(x + 2.0 * eps_h))
            / eps_h.powi(4);
        let w = (d4.abs() + 1e-6).powf(0.25);
        cdf.push(cdf[i] + w);
    }
    let total = *cdf.last().unwrap();
    let mut fracs = Vec::with_capacity(m + 1);
    fracs.push(0.0);
    let mut j = 0usize;
    for i in 1..m {
        let target = total * (i as f64 / m as f64);
        while j + 1 < N && cdf[j + 1] < target {
            j += 1;
        }
        let span = (cdf[j + 1] - cdf[j]).max(1e-18);
        let alpha = (target - cdf[j]) / span;
        fracs.push((j as f64 + alpha) / N as f64);
    }
    fracs.push(1.0);
    snap_strict_boundaries(&fracs, k)
}

impl IntervalSplineTable {
    /// Interpolate `f` with Chebyshev cubics over the `m` intervals defined by strictly increasing
    /// fine-bucket `boundaries` (`0 = a_0 < a_1 < ... < a_m = 2^bucket_bits`).
    pub fn interpolate(f: impl Fn(f64) -> f64, x_min: f64, width: f64, bucket_bits: u32, boundaries: Vec<usize>) -> Self {
        assert!((1..=MAX_BUCKET_BITS).contains(&bucket_bits) && width > 0.0);
        let k = 1usize << bucket_bits;
        assert!(boundaries.len() >= 3 && boundaries[0] == 0 && *boundaries.last().unwrap() == k);
        assert!(boundaries.windows(2).all(|w| w[0] < w[1]), "boundaries must be strictly increasing");
        let h_fine = width / k as f64;
        let tick = h_fine / (1u64 << FRAC_BITS) as f64;
        let us: [f64; 4] = std::array::from_fn(|i| (std::f64::consts::PI * (2 * i + 1) as f64 / 8.0).cos());
        let scale = (1u128 << FUSE_OUT_BITS) as f64;
        let m = boundaries.len() - 1;
        let mut c = Vec::with_capacity(m);
        for i in 0..m {
            let x_lo = x_min + (boundaries[i] as f64 - 1.0) * h_fine;
            let x_hi = x_min + boundaries[i + 1] as f64 * h_fine;
            let mid = 0.5 * (x_lo + x_hi);
            let half = 0.5 * (x_hi - x_lo);
            let ys: [f64; 4] = std::array::from_fn(|q| {
                let y = f(mid + us[q] * half);
                assert!(y.is_finite() && y.abs() < 256.0, "interval table out of range at {}", mid + us[q] * half);
                y
            });
            let a = cubic_through(&us, &ys);
            // Reparametrize from u = (x - mid) / half to dx = ring - center_tick(i):
            // x = x_center + dx * tick => u = u0 + s * dx.
            let center_tick = ((boundaries[i] + boundaries[i + 1]) as i128) << (FRAC_BITS - 1);
            let x_center = x_min + center_tick as f64 * tick;
            let u0 = (x_center - mid) / half;
            let s = tick / half;
            let p = [
                a[0] + u0 * (a[1] + u0 * (a[2] + u0 * a[3])),
                s * (a[1] + u0 * (2.0 * a[2] + 3.0 * u0 * a[3])),
                s * s * (a[2] + 3.0 * u0 * a[3]),
                s * s * s * a[3],
            ];
            c.push(std::array::from_fn(|j| (p[j] * scale).round() as i128));
        }
        Self { bucket_bits, x_min, width, boundaries, c }
    }

    /// Uniform `m`-piece cubic spline over `[x_min, x_min + width)`.
    pub fn uniform(f: impl Fn(f64) -> f64, x_min: f64, width: f64, bucket_bits: u32, m: usize) -> Self {
        let k = 1usize << bucket_bits;
        let fracs: Vec<f64> = (0..=m).map(|i| i as f64 / m as f64).collect();
        Self::interpolate(f, x_min, width, bucket_bits, snap_strict_boundaries(&fracs, k))
    }

    /// `SiLU(x) = x / (1 + e^-x)` on `[-8, 8)` with `m` fourth-derivative-equidistributed intervals.
    pub fn silu(m: usize, bucket_bits: u32) -> Self {
        let f = |x: f64| x / (1.0 + (-x).exp());
        let b = curvature_optimal_boundaries(f, -8.0, 16.0, m, 1usize << bucket_bits);
        Self::interpolate(f, -8.0, 16.0, bucket_bits, b)
    }

    /// `v^(-1/2)` on `[0.5, 8.5)` with `m` geometric non-uniform intervals (dense near `0.5`).
    pub fn inv_sqrt(m: usize, bucket_bits: u32) -> Self {
        let k = 1usize << bucket_bits;
        let (lo, hi) = (0.5f64, 8.5f64);
        let ratio = hi / lo;
        let fracs: Vec<f64> = (0..=m).map(|i| (lo * ratio.powf(i as f64 / m as f64) - lo) / (hi - lo)).collect();
        Self::interpolate(|v| 1.0 / v.sqrt(), lo, hi - lo, bucket_bits, snap_strict_boundaries(&fracs, k))
    }

    /// `exp(x)` on `[-16, 0]` with `m` curvature-adapted non-uniform intervals (dense near `0`).
    pub fn exp(m: usize, bucket_bits: u32) -> Self {
        let k = 1usize << bucket_bits;
        // e^(x/4) spacing balances the 4th-derivative error e^x * h^4 across [-16, 0].
        let (e_lo, e_hi) = ((-4.0f64).exp(), 1.0f64);
        let fracs: Vec<f64> = (0..=m)
            .map(|i| {
                let y = e_lo + (e_hi - e_lo) * (i as f64 / m as f64);
                let x = 4.0 * y.ln();
                (x + 16.0) / 16.0
            })
            .collect();
        Self::interpolate(|x| x.exp(), -16.0, 16.0, bucket_bits, snap_strict_boundaries(&fracs, k))
    }

    /// `Sigmoid(x) = 1 / (1 + e^-x)` on `[-16, 16)` with `m` fourth-derivative-equidistributed intervals.
    pub fn sigmoid(m: usize, bucket_bits: u32) -> Self {
        let f = |x: f64| 1.0 / (1.0 + (-x).exp());
        let b = curvature_optimal_boundaries(f, -16.0, 32.0, m, 1usize << bucket_bits);
        Self::interpolate(f, -16.0, 32.0, bucket_bits, b)
    }

    pub fn intervals(&self) -> usize {
        self.c.len()
    }
    pub fn padded_intervals(&self) -> usize {
        self.c.len() + 1
    }
    pub fn buckets(&self) -> usize {
        1 << self.bucket_bits
    }
    pub fn ring_bits(&self) -> u32 {
        self.bucket_bits + FRAC_BITS
    }
    pub fn bucket_width(&self) -> f64 {
        self.width / self.buckets() as f64
    }
    pub fn domain(&self) -> (f64, f64) {
        let h = self.bucket_width();
        (self.x_min + h, self.x_min + (self.buckets() - 1) as f64 * h)
    }
    pub fn encode(&self, x: f64) -> Option<u64> {
        let (lo, hi) = self.domain();
        if !(lo..=hi).contains(&x) {
            return None;
        }
        let tick = self.bucket_width() / (1u64 << FRAC_BITS) as f64;
        Some(((x - self.x_min) / tick).round() as u64)
    }
    pub fn decode_input(&self, ring: u64) -> f64 {
        self.x_min + ring as f64 * self.bucket_width() / (1u64 << FRAC_BITS) as f64
    }
    pub fn decode_output(y: i128) -> f64 {
        y as f64 / (1u128 << FUSE_OUT_BITS) as f64
    }
    #[inline]
    pub fn center_tick(&self, interval: usize) -> i128 {
        ((self.boundaries[interval] + self.boundaries[interval + 1]) as i128) << (FRAC_BITS - 1)
    }
    /// Unique interval index `i` with `boundaries[i] <= b < boundaries[i + 1]`.
    #[inline]
    pub fn interval_of_bucket(&self, b: usize) -> usize {
        debug_assert!(b < self.buckets());
        match self.boundaries.binary_search(&b) {
            Ok(i) => i,
            Err(i) => i - 1,
        }
    }
    /// Exact cleartext integer evaluation at ring input `ring` and low mask bits `r_low`.
    pub fn eval_ring(&self, ring: u64, r_low: u64) -> i128 {
        let mask = (1u64 << FRAC_BITS) - 1;
        let carry = ((ring & mask) + (r_low & mask)) >> FRAC_BITS;
        let b = (((ring >> FRAC_BITS) + carry) as usize) & (self.buckets() - 1);
        let i = self.interval_of_bucket(b);
        let dx = ring as i128 - self.center_tick(i);
        let c = &self.c[i];
        c[0] + dx * (c[1] + dx * (c[2] + dx * c[3]))
    }

    fn digest(&self) -> [u8; 32] {
        let mut inp = b"hfhss/fusefss/table".to_vec();
        inp.extend_from_slice(&self.bucket_bits.to_le_bytes());
        inp.extend_from_slice(&self.x_min.to_le_bytes());
        inp.extend_from_slice(&self.width.to_le_bytes());
        inp.extend_from_slice(&(self.boundaries.len() as u64).to_le_bytes());
        for &b in &self.boundaries {
            inp.extend_from_slice(&(b as u64).to_le_bytes());
        }
        for c in &self.c {
            for v in c {
                inp.extend_from_slice(&v.to_le_bytes());
            }
        }
        hash32(&inp)
    }
}

/// Cyclic-shifted, mask-independent `(m + 1)`-padded partition in `xhat`-space (FuseFSS §4.3-4.4, Protocol 3).
///
/// For any `m` public intervals `0 = a_0 < a_1 < ... < a_m = K` and secret mask `r_ring = r mod 2^R`:
/// - `bounds_xhat` has exact length `m + 2` (`M = m + 1` intervals `[B_j, B_{j+1})`), inserting a zero-width
///   dummy interval `[0, 0)` whenever `r_top` lands on an existing boundary `(K - a_i) mod K`.
/// - `theta[t] = (r_top + a_t) mod K` and `carry_w[t] = I[r_top + a_t >= K]` realize the carry-cancelled
///   indicator `I[b in [a_i, a_{i+1})] = I[xhat_top < theta_{i+1}] - I[xhat_top < theta_i] + w_{i+1} - w_i`.
/// - `shifted_coeffs[j]` holds `(c'_0, c'_1, c'_2, c'_3)` in `Rns` pre-shifted by `-r_ring` (and `+2^R` when
///   wrapped) so `sum_{k=0}^3 c'_k xhat_ring^k == P_{ord[j]}(x)` exactly in `Rns`.
#[derive(Clone, Debug)]
pub struct FuseFssPartition {
    pub domain_k: usize,
    pub ring_bits: u32,
    pub padded_len: usize,
    pub bounds_xhat: Vec<usize>,
    pub ord: Vec<usize>,
    pub wrapped: Vec<bool>,
    pub theta: Vec<usize>,
    pub carry_w: Vec<u8>,
    pub shifted_coeffs: Vec<[Rns; POWERS]>,
}

fn shift_cubic_rns(c_i128: &[i128; POWERS], shift: Rns) -> [Rns; POWERS] {
    let c: [Rns; POWERS] = std::array::from_fn(|k| Rns::from_i128(c_i128[k]));
    let s1 = shift;
    let s2 = s1.mul(s1);
    let s3 = s2.mul(s1);
    let two = Rns::from_i128(2);
    let three = Rns::from_i128(3);
    let c0 = c[0].add(c[1].mul(s1)).add(c[2].mul(s2)).add(c[3].mul(s3));
    let c1 = c[1].add(two.mul(c[2]).mul(s1)).add(three.mul(c[3]).mul(s2));
    let c2 = c[2].add(three.mul(c[3]).mul(s1));
    let c3 = c[3];
    [c0, c1, c2, c3]
}

impl FuseFssPartition {
    /// Compile the mask-independent `(m + 1)`-padded cyclic partition in `xhat`-space for `r_ring = r mod 2^R`.
    pub fn compile(table: &IntervalSplineTable, r_ring: u64) -> Self {
        let k = table.buckets();
        let m = table.intervals();
        let padded_len = m + 1;
        let ring_bits = table.ring_bits();
        let n_ring = 1i128 << ring_bits;
        let r_mask = r_ring & ((1u64 << ring_bits) - 1);
        let r_top = ((r_mask >> FRAC_BITS) as usize) & (k - 1);

        let mut theta = Vec::with_capacity(m + 1);
        let mut carry_w = Vec::with_capacity(m + 1);
        for &a in &table.boundaries {
            let sum = r_top + a;
            theta.push(sum % k);
            carry_w.push(u8::from(sum >= k));
        }

        let mut sorted: Vec<(usize, usize)> = (0..m).map(|i| (theta[i], i)).collect();
        sorted.sort_unstable_by_key(|&(th, _)| th);

        let mut bounds_xhat = Vec::with_capacity(padded_len + 1);
        bounds_xhat.push(0);
        for &(th, _) in &sorted {
            bounds_xhat.push(th);
        }
        bounds_xhat.push(k);

        let mut ord = Vec::with_capacity(padded_len);
        let mut wrapped = Vec::with_capacity(padded_len);
        ord.push(sorted[m - 1].1);
        wrapped.push(true);
        for j in 1..padded_len {
            ord.push(sorted[j - 1].1);
            wrapped.push(bounds_xhat[j] < r_top);
        }

        let shifted_coeffs: Vec<[Rns; POWERS]> = (0..padded_len)
            .map(|j| {
                let i = ord[j];
                let center = table.center_tick(i);
                let delta = (if wrapped[j] { n_ring } else { 0 }) - r_mask as i128 - center;
                shift_cubic_rns(&table.c[i], Rns::from_i128(delta))
            })
            .collect();

        Self { domain_k: k, ring_bits, padded_len, bounds_xhat, ord, wrapped, theta, carry_w, shifted_coeffs }
    }

    /// Carry-cancelled interval indicator `I[xhat_top < theta_{i+1}] - I[xhat_top < theta_i] + w_{i+1} - w_i`
    /// (exact integer in `{0, 1}`, cancelling the global wrap comparison `I[xhat_top < r_top]`).
    #[inline]
    pub fn carry_cancelled_indicator(&self, i: usize, xhat_top: usize) -> i64 {
        let c_next = i64::from(xhat_top < self.theta[i + 1]);
        let c_curr = i64::from(xhat_top < self.theta[i]);
        c_next - c_curr + i64::from(self.carry_w[i + 1]) - i64::from(self.carry_w[i])
    }

    /// Unique piece `j in 0..M` containing `xhat_top` (skipping the zero-width `[0, 0)` dummy piece if present).
    #[inline]
    pub fn active_piece(&self, xhat_top: usize) -> usize {
        debug_assert!(xhat_top < self.domain_k);
        // Rightmost j with bounds_xhat[j] <= xhat_top < bounds_xhat[j + 1].
        let idx = self.bounds_xhat.partition_point(|&b| b <= xhat_top);
        idx - 1
    }

    /// Evaluate the pre-shifted polynomial `sum_{k=0}^3 c'_k xhat_ring^k` in `Rns`.
    pub fn eval_xhat(&self, xhat_ring: u64) -> Rns {
        let xhat_top = ((xhat_ring >> FRAC_BITS) as usize) & (self.domain_k - 1);
        let c = &self.shifted_coeffs[self.active_piece(xhat_top)];
        let xh = Rns::from_i128(xhat_ring as i128);
        c[0].add(xh.mul(c[1].add(xh.mul(c[2].add(xh.mul(c[3]))))))
    }
}

// ------------------------------------------------------------------------------------------------------
// Verifiable Single-DCF Group Arithmetic & Keys
// ------------------------------------------------------------------------------------------------------

#[inline]
fn g_add(a: &[u64; LEAF_WORDS], b: &[u64; LEAF_WORDS]) -> [u64; LEAF_WORDS] {
    std::array::from_fn(|i| if is_p_word(i) { fp61_add(a[i], b[i]) } else { m61_add(a[i], b[i]) })
}

#[inline]
fn g_sub(a: &[u64; LEAF_WORDS], b: &[u64; LEAF_WORDS]) -> [u64; LEAF_WORDS] {
    std::array::from_fn(|i| if is_p_word(i) { fp61_sub(a[i], b[i]) } else { m61_sub(a[i], b[i]) })
}

#[inline]
fn g_neg(a: &[u64; LEAF_WORDS]) -> [u64; LEAF_WORDS] {
    std::array::from_fn(|i| if is_p_word(i) { fp61_sub(0, a[i]) } else { m61_sub(0, a[i]) })
}

#[inline]
fn g_scale(a: &[u64; LEAF_WORDS], s: Rns) -> [u64; LEAF_WORDS] {
    std::array::from_fn(|i| if is_p_word(i) { fp61_mul(a[i], s.p) } else { m61_mul(a[i], s.q) })
}

#[inline]
fn words_to_shares(w: &[u64; LEAF_WORDS]) -> [AuthShare; POWERS] {
    std::array::from_fn(|j| AuthShare {
        v: Rns { p: w[j], q: w[POWERS + j] },
        m: Ext2Rns { p: [w[8 + 2 * j], w[9 + 2 * j]], q: [w[16 + 2 * j], w[17 + 2 * j]] },
    })
}

fn convert_24(g: &AesGgm, s: &[u8; 16]) -> [u64; LEAF_WORDS] {
    let raw = leaf_payload_words(g, &[*s]);
    raw.try_into().unwrap()
}

/// One evaluator's compact preprocessing key for a FuseFSS verifiable interval spline gate.
///
/// Key size is strictly mask-independent (and independent of interval count `m`):
/// `8 + 16 + (17 + 8 * LEAF_WORDS) * bucket_bits + 8 * LEAF_WORDS + 64 + (1 + POWERS + FUSE_FOLDS) * 48` bytes.
/// Unlike [`GateKey`] + [`ExpandedGate`] (which materializes `2^bucket_bits * 24` words = up to `768 KiB`/gate),
/// [`FuseFssPrepared`] retains only this compact key (`~2.7-3.1 KiB`/gate, zero expanded leaf storage).
#[derive(Clone, Debug)]
pub struct FuseFssGateKey {
    pub id: u64,
    root_seed: [u8; 16],
    s_cw: Vec<[u8; 16]>,
    t_cw: Vec<(bool, bool)>,
    v_cw: Vec<[u64; LEAF_WORDS]>,
    leaf_cw: [u64; LEAF_WORDS],
    /// Consistency proof correction word (EUROCRYPT'22).
    cs: [u64; 8],
    /// `[r]`.
    mask: AuthShare,
    /// Authenticated shares of `beta0 = (1, -r_ring, r_ring^2, -r_ring^3)`.
    beta0: [AuthShare; POWERS],
    /// Authenticated blinds for the `FUSE_FOLDS = 3` offline level-sum MAC verification folds.
    blinds: [AuthShare; FUSE_FOLDS],
}

impl FuseFssGateKey {
    /// Serialized wire (and prepared RAM) size of one evaluator's key, in bytes.
    pub fn wire_bytes(&self) -> usize {
        8 + 16
            + (17 + 8 * LEAF_WORDS) * self.s_cw.len()
            + 8 * LEAF_WORDS
            + 64
            + (1 + POWERS + FUSE_FOLDS) * 48
    }

    fn is_canonical(&self) -> bool {
        let words_ok = |w: &[u64; LEAF_WORDS]| {
            w.iter().enumerate().all(|(i, &x)| if is_p_word(i) { x < P61 } else { x < M61 })
        };
        let share_ok = |s: &AuthShare| s.v.is_canonical() && s.m.is_canonical();
        self.v_cw.iter().all(words_ok)
            && words_ok(&self.leaf_cw)
            && share_ok(&self.mask)
            && self.beta0.iter().all(share_ok)
            && self.blinds.iter().all(share_ok)
    }
}

impl Dealer {
    /// Deal a FuseFSS active-MAC verifiable interval spline key pair for `table`.
    pub fn deal_fuse_gate(&mut self, table: &IntervalSplineTable) -> [FuseFssGateKey; 2] {
        let id = self.next_index();
        let r = self.mask_integer(id);
        let ring = r & ((1u128 << table.ring_bits()) - 1);
        let r_top = (ring >> FRAC_BITS) as usize;
        let s = Rns::from_i128(-(ring as i128));
        let s2 = s.mul(s);
        let s3 = s2.mul(s);
        let beta0 = [Rns::from_i128(1), s, s2, s3];
        let payload = self.payload(&beta0);
        self.deal_fuse_with(table.bucket_bits, id, r, r_top, beta0, payload)
    }

    fn deal_fuse_with(
        &self,
        bucket_bits: u32,
        id: u64,
        r: u128,
        point: usize,
        beta0_vals: [Rns; POWERS],
        dcf_payload: [u64; LEAF_WORDS],
    ) -> [FuseFssGateKey; 2] {
        let seeds: [u128; 2] = xof_words(&self.seed, b"fuse-roots", id);
        let (r0, _) = split_t(seeds[0].to_le_bytes());
        let (r1, _) = split_t(seeds[1].to_le_bytes());
        let (mut s0, mut s1, mut t0, mut t1) = (r0, r1, false, true);
        let depth = bucket_bits as usize;
        let mut s_cw = Vec::with_capacity(depth);
        let mut t_cw = Vec::with_capacity(depth);
        let mut v_cw = Vec::with_capacity(depth);
        let mut v_alpha = [0u64; LEAF_WORDS];

        for lvl in 0..depth {
            let bit = ((point >> (depth - 1 - lvl)) & 1) == 1;
            let (s0l, t0l, s0r, t0r) = self.ggm.children(&s0);
            let (s1l, t1l, s1r, t1r) = self.ggm.children(&s1);
            let v0l = convert_24(&self.ggm, &s0l);
            let v0r = convert_24(&self.ggm, &s0r);
            let v1l = convert_24(&self.ggm, &s1l);
            let v1r = convert_24(&self.ggm, &s1r);

            let cw_s = if bit { xor16(&s0l, &s1l) } else { xor16(&s0r, &s1r) };
            let (v0_lose, v1_lose, v0_keep, v1_keep) = if bit { (v0l, v1l, v0r, v1r) } else { (v0r, v1r, v0l, v1l) };
            let target_lose = if bit { dcf_payload } else { [0u64; LEAF_WORDS] };
            let raw_vcw = g_add(&g_sub(&g_sub(&target_lose, &v_alpha), &v0_lose), &v1_lose);
            let cw_v = if t1 { g_neg(&raw_vcw) } else { raw_vcw };
            v_alpha = g_add(&v_alpha, &g_add(&g_sub(&v0_keep, &v1_keep), &raw_vcw));

            let cw_t = (t0l ^ t1l ^ bit ^ true, t0r ^ t1r ^ bit);
            let keep = |sl, tl, sr, tr, t: bool| {
                let (mut s, mut tt): ([u8; 16], bool) = if bit { (sr, tr) } else { (sl, tl) };
                if t {
                    s = xor16(&s, &cw_s);
                    tt ^= if bit { cw_t.1 } else { cw_t.0 };
                }
                (s, tt)
            };
            (s0, t0) = keep(s0l, t0l, s0r, t0r, t0);
            (s1, t1) = keep(s1l, t1l, s1r, t1r, t1);
            s_cw.push(cw_s);
            t_cw.push(cw_t);
            v_cw.push(cw_v);
        }

        let c0 = convert_24(&self.ggm, &s0);
        let c1 = convert_24(&self.ggm, &s1);
        let zero = [0u64; LEAF_WORDS];
        let raw_leaf = g_add(&g_sub(&g_sub(&zero, &v_alpha), &c0), &c1);
        let leaf_cw = if t1 { g_neg(&raw_leaf) } else { raw_leaf };
        let (h0, h1) = (single_leaf_hash(id, point as u64, &s0), single_leaf_hash(id, point as u64, &s1));
        let cs: [u64; 8] = std::array::from_fn(|i| h0[i] ^ h1[i]);

        let mask = self.share_with(Rns::from_i128(r as i128), (id << 4 | 1) | (1 << 62));
        let beta0_shares: [[AuthShare; 2]; POWERS] = std::array::from_fn(|j| {
            self.share_with(beta0_vals[j], (id << 4 | (4 + j as u64)) | (1 << 62))
        });
        let blinds: [[AuthShare; 2]; FUSE_FOLDS] = std::array::from_fn(|f| {
            let w: [u128; 2] = xof_words(&self.seed, b"fuse-blind", id << 2 | f as u64);
            self.share_with(
                Rns { p: fp61_reduce128(w[0]), q: m61_reduce128(w[1]) },
                (id << 4 | (8 + f as u64)) | (1 << 62),
            )
        });

        std::array::from_fn(|party| FuseFssGateKey {
            id,
            root_seed: if party == 0 { r0 } else { r1 },
            s_cw: s_cw.clone(),
            t_cw: t_cw.clone(),
            v_cw: v_cw.clone(),
            leaf_cw,
            cs,
            mask: mask[party],
            beta0: std::array::from_fn(|j| beta0_shares[j][party]),
            blinds: std::array::from_fn(|f| blinds[f][party]),
        })
    }
}

/// Evaluate one V-DCF key at a single bucket point `x in [0, 2^d)`.
fn vdcf_eval(g: &AesGgm, party: u8, key: &FuseFssGateKey, x: usize) -> [AuthShare; POWERS] {
    let d = key.s_cw.len();
    let mut s = key.root_seed;
    let mut t = party == 1;
    let mut acc = [0u64; LEAF_WORDS];
    for lvl in 0..d {
        let bit = ((x >> (d - 1 - lvl)) & 1) == 1;
        let (sl, tl, sr, tr) = g.children(&s);
        let (mut ns, mut nt) = if bit { (sr, tr) } else { (sl, tl) };
        let mut step_v = convert_24(g, &ns);
        if t {
            step_v = g_add(&step_v, &key.v_cw[lvl]);
            ns = xor16(&ns, &key.s_cw[lvl]);
            nt ^= if bit { key.t_cw[lvl].1 } else { key.t_cw[lvl].0 };
        }
        acc = if party == 1 { g_sub(&acc, &step_v) } else { g_add(&acc, &step_v) };
        s = ns;
        t = nt;
    }
    let mut lv = convert_24(g, &s);
    if t {
        lv = g_add(&lv, &key.leaf_cw);
    }
    acc = if party == 1 { g_sub(&acc, &lv) } else { g_add(&acc, &lv) };
    words_to_shares(&acc)
}

/// Pass 1 of offline V-DCF verification: expand only `(s, t)` over `2^d` leaves to compute the
/// EUROCRYPT'22 leaf-consistency proof binding every public correction word (`s_cw, t_cw, v_cw, leaf_cw, cs`).
fn fuse_key_proof(g: &AesGgm, party: u8, table_digest: &[u8; 32], key: &FuseFssGateKey) -> [u8; 32] {
    let mut seeds = vec![key.root_seed];
    let mut ts = vec![party == 1];
    let (mut nl, mut nr, mut tmp) = (Vec::new(), Vec::new(), Vec::new());
    for (cws, &(cwl, cwr)) in key.s_cw.iter().zip(&key.t_cw) {
        g.expand(&seeds, &mut nl, &mut nr, &mut tmp);
        let mut next_s = Vec::with_capacity(2 * seeds.len());
        let mut next_t = Vec::with_capacity(2 * seeds.len());
        for i in 0..seeds.len() {
            for (child, cw_t) in [(nl[i], cwl), (nr[i], cwr)] {
                let (mut s, mut t) = split_t(child);
                if ts[i] {
                    s = xor16(&s, cws);
                    t ^= cw_t;
                }
                next_s.push(s);
                next_t.push(t);
            }
        }
        seeds = next_s;
        ts = next_t;
    }
    let mut transcript = Vec::with_capacity(256 + 216 * key.s_cw.len() + 64 * seeds.len());
    transcript.extend_from_slice(b"hfhss/fusefss/proof");
    transcript.extend_from_slice(table_digest);
    transcript.extend_from_slice(&key.id.to_le_bytes());
    for ((cws, &(l, r)), cwv) in key.s_cw.iter().zip(&key.t_cw).zip(&key.v_cw) {
        transcript.extend_from_slice(cws);
        transcript.push(l as u8 | ((r as u8) << 1));
        for &w in cwv {
            transcript.extend_from_slice(&w.to_le_bytes());
        }
    }
    for &w in key.leaf_cw.iter().chain(&key.cs) {
        transcript.extend_from_slice(&w.to_le_bytes());
    }
    for (h, &t) in leaf_hashes(key.id, &seeds).iter().zip(&ts) {
        let m = 0u64.wrapping_sub(t as u64);
        for (w, c) in h.iter().zip(&key.cs) {
            transcript.extend_from_slice(&(w ^ (c & m)).to_le_bytes());
        }
    }
    hash32(&transcript)
}

/// Pass 2 of offline V-DCF verification: compute the exact `FUSE_FOLDS` geometric-weighted domain sums
/// `sum_{x=0}^{2^d - 1} r_f^x * D_party(x)` in one top-down streaming traversal (zero stored leaves!)
/// and fold all 4 powers + `beta0[1..4]` + `blinds[f]` into `FUSE_FOLDS` blinded `AuthShare`s.
fn fuse_key_fold(
    g: &AesGgm,
    party: u8,
    key: &FuseFssGateKey,
    r_roots: &[Rns; FUSE_FOLDS],
    lam: &[[Rns; POWERS + POWERS - 1]; FUSE_FOLDS],
) -> [AuthShare; FUSE_FOLDS] {
    let d = key.s_cw.len();
    // Precompute geometric subtree sums S_f[rem] = sum_{k=0}^{2^rem - 1} r_f^k and step powers P_f[rem] = r_f^(2^rem).
    let mut geom_sum = [[Rns::ZERO; MAX_BUCKET_BITS as usize + 1]; FUSE_FOLDS];
    let mut geom_pow = [[Rns::ZERO; MAX_BUCKET_BITS as usize + 1]; FUSE_FOLDS];
    for f in 0..FUSE_FOLDS {
        geom_sum[f][0] = Rns::from_i128(1);
        geom_pow[f][0] = r_roots[f];
        for rem in 0..d {
            let p = geom_pow[f][rem];
            geom_sum[f][rem + 1] = geom_sum[f][rem].mul(Rns::from_i128(1).add(p));
            geom_pow[f][rem + 1] = p.mul(p);
        }
    }

    let mut seeds = vec![key.root_seed];
    let mut ts = vec![party == 1];
    let (mut nl, mut nr, mut tmp) = (Vec::new(), Vec::new(), Vec::new());
    let mut acc = [[0u64; LEAF_WORDS]; FUSE_FOLDS];

    for lvl in 0..d {
        let rem = d - 1 - lvl; // subtree height of each child
        g.expand(&seeds, &mut nl, &mut nr, &mut tmp);
        let n_nodes = seeds.len();
        let mut child_seeds = Vec::with_capacity(2 * n_nodes);
        let mut child_ts = Vec::with_capacity(2 * n_nodes);
        for i in 0..n_nodes {
            let (sl, tl) = split_t(nl[i]);
            let (sr, tr) = split_t(nr[i]);
            child_seeds.push(sl);
            child_ts.push(tl);
            child_seeds.push(sr);
            child_ts.push(tr);
        }
        let child_vals = leaf_payload_words(g, &child_seeds);
        let (cwl, cwr) = key.t_cw[lvl];
        let cws = &key.s_cw[lvl];
        let cwv = &key.v_cw[lvl];

        let mut pow_cur = [Rns::from_i128(1); FUSE_FOLDS];
        let mut next_s = Vec::with_capacity(2 * n_nodes);
        let mut next_t = Vec::with_capacity(2 * n_nodes);
        for c_idx in 0..(2 * n_nodes) {
            let parent_t = ts[c_idx >> 1];
            let is_right = (c_idx & 1) == 1;
            let mut step_v: [u64; LEAF_WORDS] = child_vals[c_idx * LEAF_WORDS..(c_idx + 1) * LEAF_WORDS].try_into().unwrap();
            if parent_t {
                step_v = g_add(&step_v, cwv);
            }
            for f in 0..FUSE_FOLDS {
                let weight = pow_cur[f].mul(geom_sum[f][rem]);
                let term = g_scale(&step_v, weight);
                acc[f] = if party == 1 { g_sub(&acc[f], &term) } else { g_add(&acc[f], &term) };
                pow_cur[f] = pow_cur[f].mul(geom_pow[f][rem]);
            }
            let mut ns = child_seeds[c_idx];
            let mut nt = child_ts[c_idx];
            if parent_t {
                ns = xor16(&ns, cws);
                nt ^= if is_right { cwr } else { cwl };
            }
            next_s.push(ns);
            next_t.push(nt);
        }
        seeds = next_s;
        ts = next_t;
    }

    let leaf_vals = leaf_payload_words(g, &seeds);
    let mut pow_cur = [Rns::from_i128(1); FUSE_FOLDS];
    for (x, &t) in ts.iter().enumerate() {
        let mut lv: [u64; LEAF_WORDS] = leaf_vals[x * LEAF_WORDS..(x + 1) * LEAF_WORDS].try_into().unwrap();
        if t {
            lv = g_add(&lv, &key.leaf_cw);
        }
        for f in 0..FUSE_FOLDS {
            let term = g_scale(&lv, pow_cur[f]);
            acc[f] = if party == 1 { g_sub(&acc[f], &term) } else { g_add(&acc[f], &term) };
            pow_cur[f] = pow_cur[f].mul(r_roots[f]);
        }
    }

    std::array::from_fn(|f| {
        let eval_shares = words_to_shares(&acc[f]);
        let mut s = key.blinds[f];
        for j in 0..POWERS {
            s = s.add(eval_shares[j].scale(lam[f][j]));
        }
        for j in 1..POWERS {
            s = s.add(key.beta0[j].scale(lam[f][POWERS + j - 1]));
        }
        s
    })
}

/// First offline message for FuseFSS interval gates: commitment to [`FuseKeyOpen`].
#[derive(Clone, Debug)]
pub struct FuseKeyCommit(pub [u8; 32]);

/// Second offline message: consistency proof, verifier coin, and unblinded `beta0[0]` shares.
#[derive(Clone, Debug)]
pub struct FuseKeyOpen {
    pub nonce: [u8; 32],
    pub proof: [u8; 32],
    pub chal_coin: [u8; 32],
    pub beta0_unit: Vec<Rns>,
}

fn fuse_key_open_digest(party: u8, m: &FuseKeyOpen) -> [u8; 32] {
    let mut inp = b"hfhss/fusefss/keyopen".to_vec();
    inp.push(party);
    inp.extend_from_slice(&m.nonce);
    inp.extend_from_slice(&m.proof);
    inp.extend_from_slice(&m.chal_coin);
    for v in &m.beta0_unit {
        inp.extend_from_slice(&v.p.to_le_bytes());
        inp.extend_from_slice(&v.q.to_le_bytes());
    }
    hash32(&inp)
}

/// Third offline message: opened values of the `FUSE_FOLDS` blinded domain-sum MAC folds per gate.
#[derive(Clone, Debug)]
pub struct FuseFoldMsg {
    pub folded: Vec<[Rns; FUSE_FOLDS]>,
}

/// Offline FuseFSS verification in progress (Phase 1: proof + unit check).
pub struct FuseKeyVerification {
    party: u8,
    alpha: Ext2Rns,
    check_seed: [u8; 32],
    ggm: AesGgm,
    table: IntervalSplineTable,
    keys: Vec<FuseFssGateKey>,
    open: FuseKeyOpen,
    peer_commit: Option<[u8; 32]>,
}

/// Offline FuseFSS verification in progress (Phase 2: waiting for peer's folded domain sums).
pub struct FuseFoldPending {
    party: u8,
    alpha: Ext2Rns,
    check_seed: [u8; 32],
    ggm: AesGgm,
    table: IntervalSplineTable,
    keys: Vec<FuseFssGateKey>,
    unit_opened: Vec<(Rns, Ext2Rns)>,
    my_folded: Vec<[AuthShare; FUSE_FOLDS]>,
}

/// Verified compact FuseFSS preprocessing for one batch of interval spline gates.
/// Retains only the compact [`FuseFssGateKey`]s (zero expanded full-domain leaf tables!).
pub struct FuseFssPrepared {
    party: u8,
    alpha: Ext2Rns,
    check_seed: [u8; 32],
    ggm: AesGgm,
    table: IntervalSplineTable,
    keys: Vec<FuseFssGateKey>,
}

/// Online FuseFSS evaluation waiting for the peer's [`OnlineMsg`].
pub struct FuseOnlinePending {
    prepared: FuseFssPrepared,
    mine: Vec<AuthShare>,
}

impl Evaluator {
    /// Offline Phase 1 for FuseFSS interval gates: verify tree consistency across `2^bucket_bits` leaves
    /// and commit to `(proof, chal_coin, beta0[0])`.
    pub fn verify_fuse_keys(
        &mut self,
        table: &IntervalSplineTable,
        keys: Vec<FuseFssGateKey>,
    ) -> Result<(FuseKeyVerification, FuseKeyCommit), Abort> {
        let d = table.bucket_bits as usize;
        if keys.is_empty()
            || keys.iter().any(|k| {
                k.s_cw.len() != d || k.t_cw.len() != d || k.v_cw.len() != d || !k.is_canonical()
            })
        {
            return Err(Abort::Malformed);
        }
        if let Some(k) = keys.iter().find(|k| k.cs == [0u64; 8]) {
            return Err(Abort::ZeroProofCorrection { gate: k.id });
        }
        if let Some(k) = keys.iter().find(|k| !self.used.insert(k.id)) {
            return Err(Abort::KeyReused { gate: k.id });
        }
        let digest = table.digest();
        let (ggm, party) = (&self.ggm, self.party);
        let key_refs: Vec<&FuseFssGateKey> = keys.iter().collect();
        let per_proof = par_map_owned(key_refs, |k| fuse_key_proof(ggm, party, &digest, k));
        let mut proofs = b"hfhss/fusefss/batch".to_vec();
        for p in &per_proof {
            proofs.extend_from_slice(p);
        }
        let beta0_unit: Vec<Rns> = keys.iter().map(|k| k.beta0[0].v).collect();
        let open = FuseKeyOpen {
            nonce: self.fresh_seed(),
            proof: hash32(&proofs),
            chal_coin: self.fresh_seed(),
            beta0_unit,
        };
        let commit = FuseKeyCommit(fuse_key_open_digest(self.party, &open));
        let verification = FuseKeyVerification {
            party: self.party,
            alpha: self.alpha,
            check_seed: self.fresh_seed(),
            ggm: self.ggm.clone(),
            table: table.clone(),
            keys,
            open,
            peer_commit: None,
        };
        Ok((verification, commit))
    }
}

impl FuseKeyVerification {
    /// Reveal Phase 1 opening after holding the peer's commitment.
    pub fn open(&mut self, peer: FuseKeyCommit) -> FuseKeyOpen {
        self.peer_commit = Some(peer.0);
        self.open.clone()
    }

    /// Check consistency proof and `beta0[0] == 1`, derive verifier-coin fold challenges,
    /// and run the streaming 3-fold domain-sum MAC check without storing expanded leaves.
    pub fn fold_and_open(self, peer: &FuseKeyOpen) -> Result<(FuseFoldPending, FuseFoldMsg), Abort> {
        if self.peer_commit != Some(fuse_key_open_digest(1 - self.party, peer)) {
            return Err(Abort::CommitmentMismatch);
        }
        if peer.beta0_unit.len() != self.keys.len() || peer.beta0_unit.iter().any(|v| !v.is_canonical()) {
            return Err(Abort::Malformed);
        }
        if peer.proof != self.open.proof {
            return Err(Abort::VdpfProofMismatch);
        }
        let mut unit_opened = Vec::with_capacity(self.keys.len());
        for ((key, &mine), &theirs) in self.keys.iter().zip(&self.open.beta0_unit).zip(&peer.beta0_unit) {
            let v = mine.add(theirs);
            if v != Rns::from_i128(1) {
                return Err(Abort::PayloadNotUnit { gate: key.id });
            }
            unit_opened.push((v, key.beta0[0].m));
        }
        let (c0, c1) = if self.party == 0 {
            (self.open.chal_coin, peer.chal_coin)
        } else {
            (peer.chal_coin, self.open.chal_coin)
        };
        let mut chal_inp = b"hfhss/fusefss/fold".to_vec();
        chal_inp.extend_from_slice(&c0);
        chal_inp.extend_from_slice(&c1);
        chal_inp.extend_from_slice(&self.open.proof);
        let chal_seed = hash32(&chal_inp);
        let r_roots: [Rns; FUSE_FOLDS] = std::array::from_fn(|f| {
            let w: [u128; 2] = xof_words(&chal_seed, b"root", f as u64);
            Rns { p: fp61_reduce128(w[0]), q: m61_reduce128(w[1]) }
        });
        let lam: [[Rns; POWERS + POWERS - 1]; FUSE_FOLDS] = std::array::from_fn(|f| {
            std::array::from_fn(|k| {
                let w: [u128; 2] = xof_words(&chal_seed, b"lam", ((f as u64) << 4) | k as u64);
                Rns { p: fp61_reduce128(w[0]), q: m61_reduce128(w[1]) }
            })
        });
        let (ggm, party) = (&self.ggm, self.party);
        let key_refs: Vec<&FuseFssGateKey> = self.keys.iter().collect();
        let my_folded = par_map_owned(key_refs, |k| fuse_key_fold(ggm, party, k, &r_roots, &lam));
        let msg = FuseFoldMsg {
            folded: my_folded.iter().map(|arr| std::array::from_fn(|f| arr[f].v)).collect(),
        };
        Ok((
            FuseFoldPending {
                party: self.party,
                alpha: self.alpha,
                check_seed: self.check_seed,
                ggm: self.ggm,
                table: self.table,
                keys: self.keys,
                unit_opened,
                my_folded,
            },
            msg,
        ))
    }
}

impl FuseFoldPending {
    /// Receive the peer's folded domain sums and return the batched `Ext2Rns` MAC check releasing [`FuseFssPrepared`].
    pub fn receive(self, peer: &FuseFoldMsg) -> Result<MacCheck<FuseFssPrepared>, Abort> {
        if peer.folded.len() != self.keys.len() || peer.folded.iter().flatten().any(|v| !v.is_canonical()) {
            return Err(Abort::Malformed);
        }
        let mut batch = Vec::with_capacity((1 + FUSE_FOLDS) * self.keys.len());
        batch.extend(self.unit_opened);
        for (mine, theirs) in self.my_folded.iter().zip(&peer.folded) {
            for f in 0..FUSE_FOLDS {
                batch.push((mine[f].v.add(theirs[f]), mine[f].m));
            }
        }
        let prepared = FuseFssPrepared {
            party: self.party,
            alpha: self.alpha,
            check_seed: bytes32(&self.check_seed, b"fuse-online", 0),
            ggm: self.ggm,
            table: self.table,
            keys: self.keys,
        };
        Ok(MacCheck::new(self.party, self.alpha, self.check_seed, batch, prepared))
    }
}

impl FuseFssPrepared {
    pub fn gates(&self) -> usize {
        self.keys.len()
    }

    /// Total prepared key bytes held in memory for this batch (`0` expanded leaf tables!).
    pub fn stored_bytes(&self) -> usize {
        self.keys.iter().map(FuseFssGateKey::wire_bytes).sum()
    }

    /// Online Phase 1 (the sole online round): mask input shares `xhat = x + r`.
    pub fn online(self, inputs: &[AuthShare]) -> Result<(FuseOnlinePending, OnlineMsg), Abort> {
        if inputs.len() != self.keys.len() {
            return Err(Abort::Malformed);
        }
        let mine: Vec<AuthShare> = inputs.iter().zip(&self.keys).map(|(x, k)| x.add(k.mask)).collect();
        let msg = OnlineMsg { xhat: mine.iter().map(|s| s.v).collect() };
        Ok((FuseOnlinePending { prepared: self, mine }, msg))
    }
}

#[inline]
fn sub_shares(a: &[AuthShare; POWERS], b: &[AuthShare; POWERS]) -> [AuthShare; POWERS] {
    std::array::from_fn(|j| a[j].sub(b[j]))
}

fn accum_shifted_piece(
    coeffs: &mut [AuthShare; POWERS],
    table: &IntervalSplineTable,
    interval_idx: usize,
    wrapped: bool,
    ind_beta0: &[AuthShare; POWERS],
) {
    let n_ring = 1i128 << table.ring_bits();
    let center = table.center_tick(interval_idx);
    let a = Rns::from_i128(if wrapped { n_ring - center } else { -center });
    let a2 = a.mul(a);
    let a3 = a2.mul(a);
    let c: [Rns; POWERS] = std::array::from_fn(|k| Rns::from_i128(table.c[interval_idx][k]));
    let two = Rns::from_i128(2);
    let three = Rns::from_i128(3);
    let six = Rns::from_i128(6);

    let k30 = c[3];
    let k20 = c[2].add(three.mul(c[3]).mul(a));
    let k21 = three.mul(c[3]);
    let k10 = c[1].add(two.mul(c[2]).mul(a)).add(three.mul(c[3]).mul(a2));
    let k11 = two.mul(c[2]).add(six.mul(c[3]).mul(a));
    let k12 = three.mul(c[3]);
    let k00 = c[0].add(c[1].mul(a)).add(c[2].mul(a2)).add(c[3].mul(a3));
    let k01 = k10;
    let k02 = k20;
    let k03 = c[3];

    coeffs[3] = coeffs[3].add(ind_beta0[0].scale(k30));
    coeffs[2] = coeffs[2].add(ind_beta0[0].scale(k20)).add(ind_beta0[1].scale(k21));
    coeffs[1] = coeffs[1].add(ind_beta0[0].scale(k10)).add(ind_beta0[1].scale(k11)).add(ind_beta0[2].scale(k12));
    coeffs[0] = coeffs[0]
        .add(ind_beta0[0].scale(k00))
        .add(ind_beta0[1].scale(k01))
        .add(ind_beta0[2].scale(k02))
        .add(ind_beta0[3].scale(k03));
}

/// Evaluate authenticated shifted cubic coefficients `([c'_0], [c'_1], [c'_2], [c'_3])` across all
/// `M = m + 1` cyclic-shifted intervals using the single V-DCF key (constant `m` DCF walks and
/// constant `m + 1` interval accumulations, 100% independent of `r`).
fn fuse_shifted_coeffs(
    table: &IntervalSplineTable,
    ggm: &AesGgm,
    party: u8,
    key: &FuseFssGateKey,
    xhat_ring: u64,
) -> [AuthShare; POWERS] {
    let k = table.buckets();
    let m = table.intervals();
    let xhat_top = ((xhat_ring >> FRAC_BITS) as usize) & (k - 1);
    let k_hat = table.interval_of_bucket(xhat_top);

    let d: Vec<[AuthShare; POWERS]> = (0..m)
        .map(|t| {
            let phi = (xhat_top + k - table.boundaries[t]) % k;
            vdcf_eval(ggm, party, key, phi)
        })
        .collect();

    let mut coeffs = [AuthShare::default(); POWERS];
    for i in 0..k_hat {
        let diff = sub_shares(&d[i + 1], &d[i]);
        accum_shifted_piece(&mut coeffs, table, i, false, &diff);
    }
    // Unique wrap-split interval `k_hat`: non-wrapped half and wrapped half (always both accumulated => M = m + 1).
    let nw = sub_shares(&key.beta0, &d[k_hat]);
    accum_shifted_piece(&mut coeffs, table, k_hat, false, &nw);
    let wr = d[(k_hat + 1) % m];
    accum_shifted_piece(&mut coeffs, table, k_hat, true, &wr);
    for i in (k_hat + 1)..m {
        let diff = sub_shares(&d[(i + 1) % m], &d[i]);
        accum_shifted_piece(&mut coeffs, table, i, true, &diff);
    }
    coeffs
}

/// Local 0-Beaver-triple Horner evaluation of `sum_{k=0}^3 [c'_k] xhat_ring^k`.
fn fuse_spline_output(
    table: &IntervalSplineTable,
    ggm: &AesGgm,
    party: u8,
    key: &FuseFssGateKey,
    xhat: u128,
) -> AuthShare {
    let xhat_ring = (xhat & ((1u128 << table.ring_bits()) - 1)) as u64;
    let c = fuse_shifted_coeffs(table, ggm, party, key, xhat_ring);
    let xh = Rns::from_i128(xhat_ring as i128);
    c[0].add(c[1].add(c[2].add(c[3].scale(xh)).scale(xh)).scale(xh))
}

impl FuseOnlinePending {
    /// Online Phase 2: evaluate all FuseFSS interval gates locally in 0 Beaver triples; output shares are
    /// released only after the returned `Ext2Rns` MAC check on the opened `xhat` values succeeds.
    pub fn evaluate(self, peer: &OnlineMsg) -> Result<MacCheck<Vec<AuthShare>>, Abort> {
        let Self { prepared, mine } = self;
        if peer.xhat.len() != mine.len() || peer.xhat.iter().any(|v| !v.is_canonical()) {
            return Err(Abort::Malformed);
        }
        let p_inv = p61_inv_mod_m61();
        let opened: Vec<Rns> = mine.iter().zip(&peer.xhat).map(|(m, &p)| m.v.add(p)).collect();
        let table = &prepared.table;
        let ggm = &prepared.ggm;
        let party = prepared.party;
        let jobs: Vec<(&FuseFssGateKey, Rns)> = prepared.keys.iter().zip(opened.iter().copied()).collect();
        let out = par_map_owned(jobs, |(key, x)| fuse_spline_output(table, ggm, party, key, x.centered(p_inv) as u128));
        let batch = opened.into_iter().zip(mine.iter().map(|s| s.m)).collect();
        Ok(MacCheck::new(prepared.party, prepared.alpha, prepared.check_seed, batch, out))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn pair(seed: u8) -> (Dealer, Evaluator, Evaluator) {
        let dealer = Dealer::new([seed; 32]);
        let [k0, k1] = dealer.mac_key_shares();
        (dealer, Evaluator::new(k0, [seed ^ 0x5a; 32]), Evaluator::new(k1, [seed ^ 0xa5; 32]))
    }

    fn deal(d: &mut Dealer, t: &SplineCubicTable, n: usize) -> (Vec<GateKey>, Vec<GateKey>) {
        (0..n)
            .map(|_| {
                let [a, b] = d.deal_gate(t);
                (a, b)
            })
            .unzip()
    }

    /// Offline phase between two in-process evaluators, with a hook on evaluator 1's reveal.
    fn offline(
        t: &SplineCubicTable,
        e0: &mut Evaluator,
        e1: &mut Evaluator,
        k0: Vec<GateKey>,
        k1: Vec<GateKey>,
        tamper: impl FnOnce(&mut KeyOpen),
    ) -> Result<(Prepared, Prepared), Abort> {
        let (mut v0, c0) = e0.verify_keys(t, k0)?;
        let (mut v1, c1) = e1.verify_keys(t, k1)?;
        let m0 = v0.open(c1);
        // Evaluator 1 may send something else than what it computed, committing to what it sends.
        let mut m1 = v1.open(c0.clone());
        tamper(&mut m1);
        v0.peer_commit = Some(key_open_digest(1, &m1));
        let a = v0.receive(&m1)?;
        let b = v1.receive(&m0)?;
        let (a, b) = run_mac_check(a, b);
        Ok((a?, b?))
    }

    struct Inputs {
        rings: Vec<u64>,
        r_low: Vec<u64>,
        s0: Vec<AuthShare>,
        s1: Vec<AuthShare>,
    }

    fn inputs(d: &mut Dealer, t: &SplineCubicTable, keys: &[GateKey], salt: u64) -> Inputs {
        let (lo, hi) = t.domain();
        let mut st = salt | 1;
        let mut out = Inputs { rings: Vec::new(), r_low: Vec::new(), s0: Vec::new(), s1: Vec::new() };
        for (i, key) in keys.iter().enumerate() {
            st ^= st << 13;
            st ^= st >> 7;
            st ^= st << 17;
            let x = match i {
                0 => lo,
                1 => hi,
                _ => lo + (hi - lo) * ((st >> 11) as f64 / (1u64 << 53) as f64),
            };
            let ring = t.encode(x).unwrap();
            let [a, b] = d.share(ring as i128);
            out.rings.push(ring);
            out.r_low.push((d.mask_integer(key.id) as u64) & ((1 << FRAC_BITS) - 1));
            out.s0.push(a);
            out.s1.push(b);
        }
        out
    }

    fn open_both(e0: &mut Evaluator, e1: &mut Evaluator, y0: Vec<AuthShare>, y1: Vec<AuthShare>, tamper: impl FnOnce(&mut OpenMsg)) -> (Result<Vec<Rns>, Abort>, Result<Vec<Rns>, Abort>) {
        let (p0, m0) = e0.open(y0);
        let (p1, mut m1) = e1.open(y1);
        tamper(&mut m1);
        let a = p0.receive(&m1).unwrap();
        let b = p1.receive(&m0).unwrap();
        run_mac_check(a, b)
    }

    #[test]
    fn leaf_hash_four_way_matches_scalar_turboshake() {
        let seeds: Vec<[u8; 16]> = (0..11u8).map(|i| [i; 16]).collect();
        let got = leaf_hashes(99, &seeds);
        for (x, s) in seeds.iter().enumerate() {
            assert_eq!(got[x], single_leaf_hash(99, x as u64, s), "leaf {x}");
        }
    }

    #[test]
    fn honest_2pc_silu_and_invsqrt_match_reference() {
        let silu = |x: f64| x / (1.0 + (-x).exp());
        let inv_sqrt = |x: f64| 1.0 / x.sqrt();
        let cases: [(SplineCubicTable, &dyn Fn(f64) -> f64, f64, &str); 2] =
            [(SplineCubicTable::silu(), &silu, 2e-5, "silu"), (SplineCubicTable::inv_sqrt(), &inv_sqrt, 2e-5, "inv_sqrt")];
        for (idx, (t, f, tol, name)) in cases.into_iter().enumerate() {
            let (mut d, mut e0, mut e1) = pair(3 + idx as u8);
            let n = 600;
            let (k0, k1) = deal(&mut d, &t, n);
            let inp = inputs(&mut d, &t, &k0, 0x1234_5678 + idx as u64);
            let (p0, p1) = offline(&t, &mut e0, &mut e1, k0, k1, |_| {}).expect("honest offline phase");
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, m1) = p1.online(&inp.s1).unwrap();
            let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            let (a, b) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |_| {});
            let (a, b) = (a.unwrap(), b.unwrap());
            assert_eq!(a, b);
            let p_inv = p61_inv_mod_m61();
            let mut worst = 0.0f64;
            for i in 0..n {
                let y = a[i].centered(p_inv);
                assert_eq!(y, t.eval_ring(inp.rings[i], inp.r_low[i]), "{name} gate {i}: protocol != cleartext table");
                worst = worst.max((SplineCubicTable::decode_output(y) - f(t.decode_input(inp.rings[i]))).abs());
            }
            assert!(worst < tol, "{name}: max error {worst:e}");
            eprintln!("{name}: {n} gates exact against the cleartext table; max error vs f = {worst:.3e}");
        }
    }

    /// The cubic of every bucket, at every ring point and both carries, against the function.
    #[test]
    fn table_sup_error_over_the_whole_domain() {
        let t = SplineCubicTable::silu();
        let (lo, hi) = t.domain();
        let (lo, hi) = (t.encode(lo).unwrap(), t.encode(hi).unwrap());
        let mut worst = 0.0f64;
        for ring in (lo..=hi).step_by(7) {
            for r_low in [0, (1 << FRAC_BITS) - 1] {
                let x = t.decode_input(ring);
                worst = worst.max((SplineCubicTable::decode_output(t.eval_ring(ring, r_low)) - x / (1.0 + (-x).exp())).abs());
            }
        }
        assert!(worst < 2e-5, "silu sup error {worst:e}");
    }

    #[test]
    fn rejects_malformed_dealer_vdpf_keys() {
        let t = SplineCubicTable::silu();
        let run = |mutate: &dyn Fn(&mut Dealer, &mut Vec<GateKey>, &mut Vec<GateKey>)| {
            let (mut d, mut e0, mut e1) = pair(11);
            let (mut k0, mut k1) = deal(&mut d, &t, 5);
            mutate(&mut d, &mut k0, &mut k1);
            offline(&t, &mut e0, &mut e1, k0, k1, |_| {}).map(|_| ())
        };
        assert_eq!(run(&|_, _, _| {}), Ok(()));

        // A correction word that differs between the two keys.
        assert_eq!(run(&|_, _, k1| k1[2].leaf_cw[5] = m61_add(k1[2].leaf_cw[5], 1)), Err(Abort::VdpfProofMismatch));
        // The same wrong seed correction in both keys: the keys now differ on a whole subtree.
        for lvl in [0usize, 3, 5] {
            assert_eq!(
                run(&|_, k0, k1| {
                    k0[1].s_cw[lvl][7] ^= 0x40;
                    k1[1].s_cw[lvl][7] ^= 0x40;
                }),
                Err(Abort::VdpfProofMismatch),
                "level {lvl}"
            );
        }
        // Control-bit correction flipped in both keys.
        assert_eq!(
            run(&|_, k0, k1| {
                k0[0].t_cw[2].0 ^= true;
                k1[0].t_cw[2].0 ^= true;
            }),
            Err(Abort::VdpfProofMismatch)
        );
        // Unrelated root seed for one evaluator (a second non-zero point everywhere).
        assert_eq!(run(&|_, _, k1| k1[4].root_seed[3] ^= 1), Err(Abort::VdpfProofMismatch));
        // Wrong or zero proof correction word.
        assert_eq!(
            run(&|_, k0, k1| {
                k0[3].cs[1] ^= 1;
                k1[3].cs[1] ^= 1;
            }),
            Err(Abort::VdpfProofMismatch)
        );
        assert!(matches!(
            run(&|_, k0, k1| {
                k0[3].cs = [0; 8];
                k1[3].cs = [0; 8];
            }),
            Err(Abort::ZeroProofCorrection { .. })
        ));

        // Well-formed point functions with a bad payload: the proof passes, the payload checks must not.
        let replace = |d: &mut Dealer, k0: &mut Vec<GateKey>, k1: &mut Vec<GateKey>, edit: &dyn Fn(&mut [u64; LEAF_WORDS], &Dealer)| {
            let id = d.next_index();
            let r = d.mask_integer(id);
            let beta = [Rns::from_i128(1), Rns::from_i128(-5), Rns::from_i128(25), Rns::from_i128(-125)];
            let mut payload = d.payload(&beta);
            edit(&mut payload, d);
            let [a, b] = d.deal_with(t.bucket_bits, id, r, 17, payload);
            k0[2] = a;
            k1[2] = b;
        };
        // Unedited, the hand-dealt key passes (control for the cases below).
        assert_eq!(run(&|d, k0, k1| replace(d, k0, k1, &|_, _| {})), Ok(()));
        // beta_0 = 2 with a matching tag.
        assert!(matches!(
            run(&|d, k0, k1| replace(d, k0, k1, &|p, d| {
                let two = d.payload(&[Rns::from_i128(2), Rns::from_i128(-5), Rns::from_i128(25), Rns::from_i128(-125)]);
                *p = two;
            })),
            Err(Abort::PayloadNotUnit { .. })
        ));
        // One wrong tag word, in either plane, for any power: left unchecked this would abort the online phase
        // for some inputs only.
        for word in [8usize, 11, 15, 16, 19, 23] {
            assert_eq!(
                run(&|d, k0, k1| replace(d, k0, k1, &|p, _| {
                    p[word] = if is_p_word(word) { fp61_add(p[word], 1) } else { m61_add(p[word], 1) };
                })),
                Err(Abort::MacCheckFailed),
                "tag word {word}"
            );
        }
        // The same key dealt into two slots of a batch.
        assert!(matches!(
            run(&|_, k0, k1| {
                k0[1] = k0[0].clone();
                k1[1] = k1[0].clone();
            }),
            Err(Abort::KeyReused { .. })
        ));
        // Dealer's blind carries a wrong tag.
        assert_eq!(run(&|_, _, k1| k1[0].blind[1].m.p[0] = fp61_add(k1[0].blind[1].m.p[0], 1)), Err(Abort::MacCheckFailed));
    }

    #[test]
    fn rejects_corrupt_party_output_share_tamper() {
        let t = SplineCubicTable::silu();
        let n = 16;
        let setup = || {
            let (mut d, mut e0, mut e1) = pair(23);
            let (k0, k1) = deal(&mut d, &t, n);
            let inp = inputs(&mut d, &t, &k0, 77);
            let (p0, p1) = offline(&t, &mut e0, &mut e1, k0, k1, |_| {}).unwrap();
            (e0, e1, p0, p1, inp)
        };
        let bump = |v: &mut Rns, plane: usize| {
            if plane == 0 {
                v.p = fp61_add(v.p, 1)
            } else {
                v.q = m61_add(v.q, 1)
            }
        };
        for plane in 0..2 {
            // Evaluator 1 lies about its share of xhat: the honest evaluator gets no output shares.
            let (_, _, p0, p1, inp) = setup();
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, mut m1) = p1.online(&inp.s1).unwrap();
            bump(&mut m1.xhat[9], plane);
            let (y0, _) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            assert_eq!(y0.unwrap_err(), Abort::MacCheckFailed, "xhat plane {plane}");

            // Evaluator 1 lies when the outputs are opened.
            let (mut e0, mut e1, p0, p1, inp) = setup();
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, m1) = p1.online(&inp.s1).unwrap();
            let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            let (a, _) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |m| bump(&mut m.values[3], plane));
            assert_eq!(a.unwrap_err(), Abort::MacCheckFailed, "output plane {plane}");

            // Evaluator 1 corrupts its expanded DPF shares, value or tag, at one bucket.
            for word in [0usize, 2, 10] {
                let word = if plane == 0 { word } else if word < POWERS { word + POWERS } else { word + 8 };
                let (mut e0, mut e1, p0, mut p1, inp) = setup();
                for bucket in 0..t.buckets() {
                    let w = &mut p1.gates[5].leaves[bucket * LEAF_WORDS + word];
                    *w = if is_p_word(word) { fp61_add(*w, 1) } else { m61_add(*w, 1) };
                }
                let (o0, m0) = p0.online(&inp.s0).unwrap();
                let (o1, m1) = p1.online(&inp.s1).unwrap();
                let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
                let (a, _) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |_| {});
                assert_eq!(a.unwrap_err(), Abort::MacCheckFailed, "leaf word {word}");
            }

            // Evaluator 1 substitutes an input share.
            let (_, _, p0, p1, mut inp) = setup();
            bump(&mut inp.s1[0].v, plane);
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, m1) = p1.online(&inp.s1).unwrap();
            let (y0, _) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            assert_eq!(y0.unwrap_err(), Abort::MacCheckFailed);
        }

        // Evaluator 1 lies in the offline phase (about a payload sum, or by echoing a wrong proof).
        let offline_with = |tamper: &dyn Fn(&mut KeyOpen)| {
            let (mut d, mut e0, mut e1) = pair(29);
            let (k0, k1) = deal(&mut d, &t, 4);
            offline(&t, &mut e0, &mut e1, k0, k1, tamper).map(|_| ())
        };
        assert_eq!(offline_with(&|m| m.sums[1][2].p = fp61_add(m.sums[1][2].p, 1)), Err(Abort::MacCheckFailed));
        assert!(matches!(offline_with(&|m| m.sums[1][0].q = m61_add(m.sums[1][0].q, 1)), Err(Abort::PayloadNotUnit { .. })));
        assert_eq!(offline_with(&|m| m.proof[0] ^= 1), Err(Abort::VdpfProofMismatch));
    }

    #[test]
    fn mac_check_refuses_a_sigma_chosen_after_the_peer_reveal() {
        let (mut d, mut e0, mut e1) = pair(31);
        let [a, b] = d.share(42);
        let (p0, m0) = e0.open(vec![a]);
        let (p1, mut m1) = e1.open(vec![b]);
        m1.values[0].p = fp61_add(m1.values[0].p, 1);
        let (mut c0, mut c1) = (p0.receive(&m1).unwrap(), p1.receive(&m0).unwrap());
        let (k0, k1) = (c0.coin_commit(), c1.coin_commit());
        let (o0, o1) = (c0.coin_reveal(k1), c1.coin_reveal(k0));
        let (_s0, s1) = (c0.sigma_commit(o1).unwrap(), c1.sigma_commit(o0).unwrap());
        let r0 = c0.sigma_reveal(s1).unwrap();
        // Evaluator 1 answers with the negation of what it just saw.
        let forged = SigmaReveal { sigma: Ext2Rns::ZERO.sub(r0.sigma), nonce: [0; 32] };
        assert_eq!(c0.finish(&forged).unwrap_err(), Abort::CommitmentMismatch);
    }

    /// Multi-row throughput; run with `--release -- --nocapture`.
    #[test]
    fn multi_row_throughput() {
        for (name, t) in [("silu/64", SplineCubicTable::silu()), ("inv_sqrt/256", SplineCubicTable::inv_sqrt())] {
            let rows = if cfg!(debug_assertions) { 64 } else { 4096 };
            let (mut d, mut e0, mut e1) = pair(41);
            let t0 = Instant::now();
            let (k0, k1) = deal(&mut d, &t, rows);
            let deal_s = t0.elapsed().as_secs_f64();
            let key_bytes = k0[0].wire_bytes();
            let inp = inputs(&mut d, &t, &k0, 5);
            let t0 = Instant::now();
            let (p0, p1) = offline(&t, &mut e0, &mut e1, k0, k1, |_| {}).unwrap();
            let offline_s = t0.elapsed().as_secs_f64();
            let t0 = Instant::now();
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, m1) = p1.online(&inp.s1).unwrap();
            let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            let (a, _) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |_| {});
            let online_s = t0.elapsed().as_secs_f64();
            assert_eq!(a.unwrap().len(), rows);
            eprintln!(
                "{name}: {rows} gates, both evaluators in one process | deal {:.1} us/gate | offline verify {:.1} us/gate | online eval+check+open {:.2} us/gate ({:.0} gates/s) | key {key_bytes} B/gate/evaluator, online 16 B/gate each way",
                1e6 * deal_s / rows as f64,
                1e6 * offline_s / rows as f64,
                1e6 * online_s / rows as f64,
                rows as f64 / online_s,
            );
        }
    }

    // --------------------------------------------------------------------------------------------------
    // FuseFSS Carry-Cancelled (m + 1)-Padded Verifiable Interval Spline Tests
    // --------------------------------------------------------------------------------------------------

    fn deal_fuse(d: &mut Dealer, t: &IntervalSplineTable, n: usize) -> (Vec<FuseFssGateKey>, Vec<FuseFssGateKey>) {
        (0..n)
            .map(|_| {
                let [a, b] = d.deal_fuse_gate(t);
                (a, b)
            })
            .unzip()
    }

    fn fuse_offline(
        t: &IntervalSplineTable,
        e0: &mut Evaluator,
        e1: &mut Evaluator,
        k0: Vec<FuseFssGateKey>,
        k1: Vec<FuseFssGateKey>,
        tamper_open: impl FnOnce(&mut FuseKeyOpen),
        tamper_fold: impl FnOnce(&mut FuseFoldMsg),
    ) -> Result<(FuseFssPrepared, FuseFssPrepared), Abort> {
        let (mut v0, c0) = e0.verify_fuse_keys(t, k0)?;
        let (mut v1, c1) = e1.verify_fuse_keys(t, k1)?;
        let m0 = v0.open(c1);
        let mut m1 = v1.open(c0);
        tamper_open(&mut m1);
        v0.peer_commit = Some(fuse_key_open_digest(1, &m1));
        let (f0, fm0) = v0.fold_and_open(&m1)?;
        let (f1, mut fm1) = v1.fold_and_open(&m0)?;
        tamper_fold(&mut fm1);
        let a = f0.receive(&fm1)?;
        let b = f1.receive(&fm0)?;
        let (a, b) = run_mac_check(a, b);
        Ok((a?, b?))
    }

    fn fuse_inputs(d: &mut Dealer, t: &IntervalSplineTable, keys: &[FuseFssGateKey], salt: u64) -> Inputs {
        let (lo, hi) = t.domain();
        let mut st = salt | 1;
        let mut out = Inputs { rings: Vec::new(), r_low: Vec::new(), s0: Vec::new(), s1: Vec::new() };
        for (i, key) in keys.iter().enumerate() {
            st ^= st << 13;
            st ^= st >> 7;
            st ^= st << 17;
            let x = match i {
                0 => lo,
                1 => hi,
                _ => lo + (hi - lo) * ((st >> 11) as f64 / (1u64 << 53) as f64),
            };
            let ring = t.encode(x).unwrap();
            let [a, b] = d.share(ring as i128);
            out.rings.push(ring);
            out.r_low.push((d.mask_integer(key.id) as u64) & ((1 << FRAC_BITS) - 1));
            out.s0.push(a);
            out.s1.push(b);
        }
        out
    }

    #[test]
    fn fusefss_carry_cancelled_partition_and_zero_width_padding() {
        let t = IntervalSplineTable::inv_sqrt(16, 8);
        let k = t.buckets();
        let m = t.intervals();
        let p_inv = p61_inv_mod_m61();
        let mut boundary_hits = 0usize;
        let mut strict_wraps = 0usize;
        for r_top in 0..k {
            let r_low = ((r_top as u64 * 997) + 13) & ((1 << FRAC_BITS) - 1);
            let r_ring = ((r_top as u64) << FRAC_BITS) | r_low;
            let part = FuseFssPartition::compile(&t, r_ring);
            assert_eq!(part.padded_len, m + 1);
            assert_eq!(part.bounds_xhat.len(), m + 2);
            assert_eq!(part.ord.len(), m + 1);
            assert_eq!(part.shifted_coeffs.len(), m + 1);

            let is_hit = t.boundaries[..m].iter().any(|&a| (r_top + a) % k == 0);
            if is_hit {
                boundary_hits += 1;
                assert_eq!(part.bounds_xhat[0], 0);
                assert_eq!(part.bounds_xhat[1], 0, "r_top={r_top}: expected 1 zero-width dummy boundary [0, 0)");
            } else {
                strict_wraps += 1;
                assert!(part.bounds_xhat[1] > 0);
            }
            for xhat_top in 0..k {
                let b = (xhat_top + k - r_top) % k;
                let true_i = t.interval_of_bucket(b);
                let mut sum_ind = 0i64;
                for i in 0..m {
                    let ind = part.carry_cancelled_indicator(i, xhat_top);
                    assert_eq!(ind, i64::from(i == true_i), "r_top={r_top} xhat_top={xhat_top} i={i}");
                    sum_ind += ind;
                }
                assert_eq!(sum_ind, 1);
                let piece = part.active_piece(xhat_top);
                assert_eq!(part.ord[piece], true_i);
            }
            // Spot-check bit-exact polynomial parity in Rns across domain.
            for step in 0..16u64 {
                let ring = ((1 + step * 15) << FRAC_BITS) | ((step * 251) & ((1 << FRAC_BITS) - 1));
                let xhat_ring = (ring + r_ring) & ((1u64 << t.ring_bits()) - 1);
                let got = part.eval_xhat(xhat_ring).centered(p_inv);
                let want = t.eval_ring(ring, r_low);
                assert_eq!(got, want, "r_top={r_top} ring={ring}");
            }
        }
        assert_eq!(boundary_hits, m);
        assert_eq!(strict_wraps, k - m);
    }

    #[test]
    fn fusefss_honest_2pc_silu_invsqrt_exp_sigmoid_bit_exact() {
        let silu = |x: f64| x / (1.0 + (-x).exp());
        let inv_sqrt = |x: f64| 1.0 / x.sqrt();
        let exp_fn = |x: f64| x.exp();
        let sig_fn = |x: f64| 1.0 / (1.0 + (-x).exp());
        let cases: [(IntervalSplineTable, &dyn Fn(f64) -> f64, f64, &str); 5] = [
            (IntervalSplineTable::silu(16, 10), &silu, 2e-5, "silu/m16/b10"),
            (IntervalSplineTable::inv_sqrt(16, 10), &inv_sqrt, 2e-5, "inv_sqrt/m16/b10"),
            (IntervalSplineTable::exp(16, 10), &exp_fn, 2e-5, "exp/m16/b10"),
            (IntervalSplineTable::sigmoid(16, 10), &sig_fn, 2e-5, "sigmoid/m16/b10"),
            (IntervalSplineTable::inv_sqrt(32, 12), &inv_sqrt, 2e-6, "inv_sqrt/m32/b12"),
        ];
        let p_inv = p61_inv_mod_m61();
        for (idx, (t, f, tol, name)) in cases.into_iter().enumerate() {
            let (mut d, mut e0, mut e1) = pair(50 + idx as u8);
            let n = 48;
            let (mut k0, mut k1) = deal_fuse(&mut d, &t, n);
            // Explicitly inject boundary-hit masks (r_top == 0 and r_top == K - a_3) to test zero-width padding.
            for (slot, forced_r_top) in [(0usize, 0usize), (1, (t.buckets() - t.boundaries[3]) % t.buckets())] {
                let id = d.next_index();
                let r_low = 1337u128;
                let r = (1u128 << (t.ring_bits() + 5)) | ((forced_r_top as u128) << FRAC_BITS) | r_low;
                let ring = r & ((1u128 << t.ring_bits()) - 1);
                let s = Rns::from_i128(-(ring as i128));
                let s2 = s.mul(s);
                let beta0 = [Rns::from_i128(1), s, s2, s2.mul(s)];
                let payload = d.payload(&beta0);
                let [a, b] = d.deal_fuse_with(t.bucket_bits, id, r, forced_r_top, beta0, payload);
                assert_eq!(a.wire_bytes(), k0[2].wire_bytes(), "key size must be strictly mask-independent");
                k0[slot] = a;
                k1[slot] = b;
            }
            // Verify every key has identical mask-independent wire byte length.
            let expected_bytes = k0[0].wire_bytes();
            assert!(k0.iter().chain(&k1).all(|k| k.wire_bytes() == expected_bytes));

            let (lo, hi) = t.domain();
            let mut rings = Vec::with_capacity(n);
            let mut r_rings = Vec::with_capacity(n);
            let mut s0 = Vec::with_capacity(n);
            let mut s1 = Vec::with_capacity(n);
            let mut st = (0xCAFE_BABEu64 + idx as u64) | 1;
            for i in 0..n {
                st ^= st << 13;
                st ^= st >> 7;
                st ^= st << 17;
                let x = match i {
                    0 => lo,
                    1 => hi,
                    _ => lo + (hi - lo) * ((st >> 11) as f64 / (1u64 << 53) as f64),
                };
                let ring = t.encode(x).unwrap();
                let [a, b] = d.share(ring as i128);
                rings.push(ring);
                let r_full = match i {
                    0 => (1u128 << (t.ring_bits() + 5)) | 1337u128,
                    1 => (1u128 << (t.ring_bits() + 5)) | (((t.buckets() - t.boundaries[3]) % t.buckets()) as u128) << FRAC_BITS | 1337u128,
                    _ => d.mask_integer(k0[i].id),
                };
                r_rings.push((r_full & ((1u128 << t.ring_bits()) - 1)) as u64);
                s0.push(a);
                s1.push(b);
            }

            let (p0, p1) = fuse_offline(&t, &mut e0, &mut e1, k0, k1, |_| {}, |_| {}).expect("honest FuseFSS offline");
            // Check exact shifted polynomial coefficient parity against FuseFssPartition on every gate.
            for i in 0..n {
                let xhat_ring = (rings[i] + r_rings[i]) & ((1u64 << t.ring_bits()) - 1);
                let c0 = fuse_shifted_coeffs(&t, &p0.ggm, 0, &p0.keys[i], xhat_ring);
                let c1 = fuse_shifted_coeffs(&t, &p1.ggm, 1, &p1.keys[i], xhat_ring);
                let part = FuseFssPartition::compile(&t, r_rings[i]);
                let xhat_top = ((xhat_ring >> FRAC_BITS) as usize) & (t.buckets() - 1);
                let expected = part.shifted_coeffs[part.active_piece(xhat_top)];
                for j in 0..POWERS {
                    assert_eq!(c0[j].v.add(c1[j].v), expected[j], "{name} gate {i} shifted coeff {j} mismatch");
                }
            }

            let (o0, m0) = p0.online(&s0).unwrap();
            let (o1, m1) = p1.online(&s1).unwrap();
            let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            let (a, b) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |_| {});
            let (a, b) = (a.unwrap(), b.unwrap());
            assert_eq!(a, b);
            let mut worst = 0.0f64;
            for i in 0..n {
                let y = a[i].centered(p_inv);
                let r_low = r_rings[i] & ((1 << FRAC_BITS) - 1);
                assert_eq!(y, t.eval_ring(rings[i], r_low), "{name} gate {i}: protocol != cleartext table");
                worst = worst.max((IntervalSplineTable::decode_output(y) - f(t.decode_input(rings[i]))).abs());
            }
            assert!(worst < tol, "{name}: max error {worst:e} >= {tol:e}");
            eprintln!("FuseFSS {name}: {n} gates bit-exact; max error vs f = {worst:.3e}; key {expected_bytes} B");
        }
    }

    #[test]
    fn fusefss_rejects_malformed_dealer_keys_and_corrupt_evaluator() {
        let t = IntervalSplineTable::silu(16, 8);
        let run_dealer = |mutate: &dyn Fn(&mut Dealer, &mut Vec<FuseFssGateKey>, &mut Vec<FuseFssGateKey>)| {
            let (mut d, mut e0, mut e1) = pair(71);
            let (mut k0, mut k1) = deal_fuse(&mut d, &t, 4);
            mutate(&mut d, &mut k0, &mut k1);
            fuse_offline(&t, &mut e0, &mut e1, k0, k1, |_| {}, |_| {}).map(|_| ())
        };
        assert_eq!(run_dealer(&|_, _, _| {}), Ok(()));

        // 1. Mismatched correction word between k0 and k1.
        assert_eq!(run_dealer(&|_, _, k1| k1[1].v_cw[2][5] = m61_add(k1[1].v_cw[2][5], 1)), Err(Abort::VdpfProofMismatch));
        assert_eq!(run_dealer(&|_, _, k1| k1[1].leaf_cw[0] = fp61_add(k1[1].leaf_cw[0], 1)), Err(Abort::VdpfProofMismatch));

        // 2. Corrupted s_cw / t_cw in BOTH keys (subtree fork -> selective-failure prevention).
        for lvl in [0usize, 4, 7] {
            assert_eq!(
                run_dealer(&|_, k0, k1| {
                    k0[0].s_cw[lvl][3] ^= 0x20;
                    k1[0].s_cw[lvl][3] ^= 0x20;
                }),
                Err(Abort::VdpfProofMismatch),
                "s_cw level {lvl}"
            );
        }
        assert_eq!(
            run_dealer(&|_, k0, k1| {
                k0[2].t_cw[3].1 ^= true;
                k1[2].t_cw[3].1 ^= true;
            }),
            Err(Abort::VdpfProofMismatch)
        );
        // 3. Unrelated root seed or bad/zero cs.
        assert_eq!(run_dealer(&|_, _, k1| k1[3].root_seed[2] ^= 4), Err(Abort::VdpfProofMismatch));
        assert_eq!(
            run_dealer(&|_, k0, k1| {
                k0[1].cs[0] ^= 1;
                k1[1].cs[0] ^= 1;
            }),
            Err(Abort::VdpfProofMismatch)
        );
        assert!(matches!(
            run_dealer(&|_, k0, k1| {
                k0[1].cs = [0; 8];
                k1[1].cs = [0; 8];
            }),
            Err(Abort::ZeroProofCorrection { .. })
        ));
        // 4. Key reuse.
        assert!(matches!(
            run_dealer(&|_, k0, k1| {
                k0[2] = k0[0].clone();
                k1[2] = k1[0].clone();
            }),
            Err(Abort::KeyReused { .. })
        ));
        // 5. Well-formed tree with bad v_cw / leaf_cw MAC tag in BOTH keys (either plane, any level):
        //    must be caught offline before any input exists!
        for lvl in [0usize, 3, 7] {
            for word in [8usize, 15, 16, 23] {
                assert_eq!(
                    run_dealer(&|_, k0, k1| {
                        let bump_w = |x: &mut u64| *x = if is_p_word(word) { fp61_add(*x, 1) } else { m61_add(*x, 1) };
                        bump_w(&mut k0[1].v_cw[lvl][word]);
                        bump_w(&mut k1[1].v_cw[lvl][word]);
                    }),
                    Err(Abort::MacCheckFailed),
                    "v_cw lvl={lvl} word={word}"
                );
            }
        }
        for word in [8usize, 16] {
            assert_eq!(
                run_dealer(&|_, k0, k1| {
                    let bump_w = |x: &mut u64| *x = if is_p_word(word) { fp61_add(*x, 1) } else { m61_add(*x, 1) };
                    bump_w(&mut k0[2].leaf_cw[word]);
                    bump_w(&mut k1[2].leaf_cw[word]);
                }),
                Err(Abort::MacCheckFailed),
                "leaf_cw word={word}"
            );
        }
        // 6. Bad beta0[0] != 1 (with matching MAC) and bad beta0 / blind MACs.
        assert!(matches!(
            run_dealer(&|d, k0, k1| {
                let id = d.next_index();
                let r = d.mask_integer(id);
                let beta = [Rns::from_i128(2), Rns::from_i128(-7), Rns::from_i128(49), Rns::from_i128(-343)];
                let pay = d.payload(&beta);
                let [a, b] = d.deal_fuse_with(t.bucket_bits, id, r, 19, beta, pay);
                k0[0] = a;
                k1[0] = b;
            }),
            Err(Abort::PayloadNotUnit { .. })
        ));
        assert_eq!(run_dealer(&|_, _, k1| k1[0].beta0[2].m.q[1] = m61_add(k1[0].beta0[2].m.q[1], 1)), Err(Abort::MacCheckFailed));
        assert_eq!(run_dealer(&|_, _, k1| k1[0].blinds[1].m.p[0] = fp61_add(k1[0].blinds[1].m.p[0], 1)), Err(Abort::MacCheckFailed));

        // 7. Malicious evaluator deviations (both planes p61 and m61).
        let setup = || {
            let (mut d, mut e0, mut e1) = pair(73);
            let (k0, k1) = deal_fuse(&mut d, &t, 8);
            let inp = fuse_inputs(&mut d, &t, &k0, 99);
            let (p0, p1) = fuse_offline(&t, &mut e0, &mut e1, k0, k1, |_| {}, |_| {}).unwrap();
            (e0, e1, p0, p1, inp)
        };
        let bump = |v: &mut Rns, plane: usize| {
            if plane == 0 {
                v.p = fp61_add(v.p, 1);
            } else {
                v.q = m61_add(v.q, 1);
            }
        };
        for plane in 0..2 {
            // Online xhat tamper.
            let (_, _, p0, p1, inp) = setup();
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, mut m1) = p1.online(&inp.s1).unwrap();
            bump(&mut m1.xhat[3], plane);
            let (y0, _) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            assert_eq!(y0.unwrap_err(), Abort::MacCheckFailed, "fuse xhat plane {plane}");

            // Output opening tamper.
            let (mut e0, mut e1, p0, p1, inp) = setup();
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, m1) = p1.online(&inp.s1).unwrap();
            let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            let (a, _) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |m| bump(&mut m.values[2], plane));
            assert_eq!(a.unwrap_err(), Abort::MacCheckFailed, "fuse open plane {plane}");

            // Post-offline local DCF tampering by evaluator 1.
            let (mut e0, mut e1, p0, mut p1, inp) = setup();
            bump(&mut p1.keys[4].beta0[0].v, plane);
            let (o0, m0) = p0.online(&inp.s0).unwrap();
            let (o1, m1) = p1.online(&inp.s1).unwrap();
            let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
            let (a, _) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |_| {});
            assert_eq!(a.unwrap_err(), Abort::MacCheckFailed, "fuse post-offline tamper plane {plane}");
        }
        // Offline evaluator tamper on proof, unit, and fold messages.
        let run_eval_off = |to: &dyn Fn(&mut FuseKeyOpen), tf: &dyn Fn(&mut FuseFoldMsg)| {
            let (mut d, mut e0, mut e1) = pair(79);
            let (k0, k1) = deal_fuse(&mut d, &t, 4);
            fuse_offline(&t, &mut e0, &mut e1, k0, k1, to, tf).map(|_| ())
        };
        assert_eq!(run_eval_off(&|m| m.proof[0] ^= 1, &|_| {}), Err(Abort::VdpfProofMismatch));
        assert!(matches!(run_eval_off(&|m| m.beta0_unit[1].p = fp61_add(m.beta0_unit[1].p, 1), &|_| {}), Err(Abort::PayloadNotUnit { .. })));
        assert_eq!(run_eval_off(&|_| {}, &|m| m.folded[1][0].q = m61_add(m.folded[1][0].q, 1)), Err(Abort::MacCheckFailed));
    }

    /// Measures exact FuseFSS key-byte reduction vs full-domain `vdpf_2pc` (`bucket_bits = 10..12`)
    /// and naive `m`-DCF across 16-64-piece `SiLU`, `InvSqrt`, `Exp`, and `Sigmoid` splines.
    #[test]
    fn fusefss_key_size_reduction_and_throughput_benchmark() {
        let silu = |x: f64| x / (1.0 + (-x).exp());
        let inv_sqrt = |x: f64| 1.0 / x.sqrt();
        let exp_fn = |x: f64| x.exp();

        let rows = if cfg!(debug_assertions) { 8 } else { 64 };
        for bucket_bits in [10u32, 12u32] {
            let full_t = SplineCubicTable::interpolate(silu, -8.0, 16.0, bucket_bits);
            let (mut df, mut ef0, mut ef1) = pair(81 + bucket_bits as u8);
            let (fk0, fk1) = deal(&mut df, &full_t, rows);
            let full_wire = fk0[0].wire_bytes();
            let (fp0, _fp1) = offline(&full_t, &mut ef0, &mut ef1, fk0, fk1, |_| {}).unwrap();
            let full_prepared = fp0.stored_bytes() / rows;

            for (name, m, ft, f_ref) in [
                ("SiLU", 16usize, IntervalSplineTable::silu(16, bucket_bits), &silu as &dyn Fn(f64) -> f64),
                ("InvSqrt", 16, IntervalSplineTable::inv_sqrt(16, bucket_bits), &inv_sqrt as &dyn Fn(f64) -> f64),
                ("Exp", 16, IntervalSplineTable::exp(16, bucket_bits), &exp_fn as &dyn Fn(f64) -> f64),
                ("SiLU", 32, IntervalSplineTable::silu(32, bucket_bits), &silu as &dyn Fn(f64) -> f64),
                ("InvSqrt", 64, IntervalSplineTable::inv_sqrt(64, bucket_bits), &inv_sqrt as &dyn Fn(f64) -> f64),
            ] {
                let (mut d, mut e0, mut e1) = pair(91 + m as u8);
                let t0 = Instant::now();
                let (k0, k1) = deal_fuse(&mut d, &ft, rows);
                let deal_us = 1e6 * t0.elapsed().as_secs_f64() / rows as f64;
                let inp = fuse_inputs(&mut d, &ft, &k0, 12345);
                let t1 = Instant::now();
                let (p0, p1) = fuse_offline(&ft, &mut e0, &mut e1, k0, k1, |_| {}, |_| {}).unwrap();
                let off_us = 1e6 * t1.elapsed().as_secs_f64() / rows as f64;
                let fuse_bytes = p0.stored_bytes() / rows;
                let t2 = Instant::now();
                let (o0, m0) = p0.online(&inp.s0).unwrap();
                let (o1, m1) = p1.online(&inp.s1).unwrap();
                let (y0, y1) = run_mac_check(o0.evaluate(&m1).unwrap(), o1.evaluate(&m0).unwrap());
                let (a, _) = open_both(&mut e0, &mut e1, y0.unwrap(), y1.unwrap(), |_| {});
                let on_us = 1e6 * t2.elapsed().as_secs_f64() / rows as f64;
                let opened = a.unwrap();
                let p_inv = p61_inv_mod_m61();
                let mut worst = 0.0f64;
                for i in 0..rows {
                    let y = opened[i].centered(p_inv);
                    assert_eq!(y, ft.eval_ring(inp.rings[i], inp.r_low[i]));
                    worst = worst.max((IntervalSplineTable::decode_output(y) - f_ref(ft.decode_input(inp.rings[i]))).abs());
                }
                let ratio_vs_full = full_prepared as f64 / fuse_bytes as f64;
                let naive_m_dcf_bytes = m * ((17 + 8 * LEAF_WORDS) * bucket_bits as usize + 8 * LEAF_WORDS + 16) + 48 * 5;
                let ratio_vs_naive_m = naive_m_dcf_bytes as f64 / fuse_bytes as f64;
                assert!(ratio_vs_full >= 4.5, "expected >= 4.5x reduction vs full-domain vdpf_2pc, got {ratio_vs_full:.2}x");
                eprintln!(
                    "FuseFSS {name:<7} m={m:<2} (M={:<2}) b={bucket_bits}: key={fuse_bytes} B vs full-domain prepared={full_prepared} B (wire={full_wire} B) => {ratio_vs_full:.1}x smaller | vs naive m-DCF={naive_m_dcf_bytes} B => {ratio_vs_naive_m:.1}x smaller | deal {deal_us:.1} us, off {off_us:.1} us, on {on_us:.1} us | max_err={worst:.2e}",
                    m + 1
                );
            }
        }
    }
}
