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
}
