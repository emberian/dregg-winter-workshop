//! Boyle–Gilboa–Ishai (BGI16) 128-bit `TurboSHAKE128` GGM-Tree Distributed Point Function
//! with Early Termination (`2^3 = 8` group elements per leaf block) & 4-way SIMD `EvalFull`.
//! Key size: `16 + 16*(n - 3) + 4 + 64` bytes = `228 B` (n=12) .. `292 B < 300 B` (n=16).

use crate::field61::{fp61_add, fp61_reduce128, fp61_reduce_u64, fp61_sub, P61};
use crate::turboshake::{prg_ggm_children, prg_ggm_children_x4, prg_leaf_words8, prg_leaf_words8_x4};

pub const DPF_LEAF_BITS: usize = 3;
pub const DPF_LEAF_SLOTS: usize = 1 << DPF_LEAF_BITS;
const DOM_DPF_TREE: u8 = 0x1F;
const DOM_DPF_LEAF: u8 = 0x2F;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpfKey {
    pub domain_bits: usize,
    pub party: u8,
    pub modulus: u64,
    pub root_seed: [u8; 16],
    pub s_cw: Vec<[u8; 16]>,
    pub t_cw_packed: u32,
    pub leaf_cw: [u64; DPF_LEAF_SLOTS],
}

/// Output group of a key, resolved once per key instead of once per lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ring {
    /// `Z_{2^64}` (`modulus == 0`).
    Wrap64,
    /// `Z_{2^k}`, `mask = 2^k - 1`.
    Pow2(u64),
    /// `F_{p61}`: shift-subtract reduction.
    P61,
    /// Any other modulus (generic `u128` remainder; no in-tree caller uses one).
    Other(u64),
}

impl Ring {
    #[inline(always)]
    fn of(m: u64) -> Self {
        if m == 0 {
            Ring::Wrap64
        } else if m == P61 {
            Ring::P61
        } else if m.is_power_of_two() {
            Ring::Pow2(m - 1)
        } else {
            Ring::Other(m)
        }
    }

    /// Uniform-to-`2^-64` image of a 128-bit PRG word.
    #[inline(always)]
    fn convert(self, raw: u128) -> u64 {
        match self {
            Ring::Wrap64 => raw as u64,
            Ring::Pow2(mask) => raw as u64 & mask,
            Ring::P61 => fp61_reduce128(raw),
            Ring::Other(m) => (raw % m as u128) as u64,
        }
    }

    #[inline(always)]
    fn reduce(self, a: u64) -> u64 {
        match self {
            Ring::Wrap64 => a,
            Ring::Pow2(mask) => a & mask,
            Ring::P61 => fp61_reduce_u64(a),
            Ring::Other(m) => a % m,
        }
    }

    /// `a + b` for reduced `a, b`.
    #[inline(always)]
    fn add(self, a: u64, b: u64) -> u64 {
        match self {
            Ring::Wrap64 => a.wrapping_add(b),
            Ring::Pow2(mask) => a.wrapping_add(b) & mask,
            Ring::P61 => fp61_add(a, b),
            Ring::Other(m) => ((a as u128 + b as u128) % m as u128) as u64,
        }
    }

    /// `a - b` for reduced `a, b`.
    #[inline(always)]
    fn sub(self, a: u64, b: u64) -> u64 {
        match self {
            Ring::Wrap64 => a.wrapping_sub(b),
            Ring::Pow2(mask) => a.wrapping_sub(b) & mask,
            Ring::P61 => fp61_sub(a, b),
            Ring::Other(m) => ((a as u128 + m as u128 - b as u128) % m as u128) as u64,
        }
    }

    #[inline(always)]
    fn neg(self, a: u64) -> u64 {
        self.sub(0, a)
    }
}

#[inline]
fn convert_leaf(seed: &[u8; 16], ring: Ring) -> [u64; DPF_LEAF_SLOTS] {
    let raw = prg_leaf_words8(seed, DOM_DPF_LEAF);
    std::array::from_fn(|i| ring.convert(raw[i]))
}

/// Reusable `EvalFull` frontier buffers: hoist one per worker and pass it to every gate.
#[derive(Default, Debug)]
pub struct DpfScratch {
    a: Vec<([u8; 16], bool)>,
    b: Vec<([u8; 16], bool)>,
    a4: Vec<[([u8; 16], bool); 4]>,
    b4: Vec<[([u8; 16], bool); 4]>,
}

impl DpfScratch {
    pub fn new() -> Self {
        Self::default()
    }
}

thread_local! {
    static TLS_SCRATCH: std::cell::RefCell<DpfScratch> = std::cell::RefCell::new(DpfScratch::new());
}

#[inline]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] { std::array::from_fn(|i| a[i] ^ b[i]) }

impl DpfKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(20 + 16 * self.s_cw.len() + 8 * DPF_LEAF_SLOTS);
        out.extend_from_slice(&self.root_seed);
        let meta = (self.t_cw_packed & 0x7FFF_FFFF) | ((self.party as u32 & 1) << 31);
        out.extend_from_slice(&meta.to_le_bytes());
        for cw in &self.s_cw { out.extend_from_slice(cw); }
        for &w in &self.leaf_cw { out.extend_from_slice(&w.to_le_bytes()); }
        out
    }

    pub fn from_bytes(bytes: &[u8], domain_bits: usize, modulus: u64) -> Option<Self> {
        let depth = domain_bits.saturating_sub(DPF_LEAF_BITS);
        if bytes.len() != 20 + 16 * depth + 8 * DPF_LEAF_SLOTS { return None; }
        let root_seed: [u8; 16] = bytes[0..16].try_into().ok()?;
        let meta = u32::from_le_bytes(bytes[16..20].try_into().ok()?);
        let mut s_cw = Vec::with_capacity(depth);
        let mut off = 20;
        for _ in 0..depth { s_cw.push(bytes[off..off + 16].try_into().ok()?); off += 16; }
        let mut leaf_cw = [0u64; DPF_LEAF_SLOTS];
        for slot in &mut leaf_cw { *slot = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?); off += 8; }
        Some(Self { domain_bits, party: ((meta >> 31) & 1) as u8, modulus, root_seed, s_cw, t_cw_packed: meta & 0x7FFF_FFFF, leaf_cw })
    }
}

pub fn dpf_gen(domain_bits: usize, alpha: usize, beta: u64, modulus: u64, seed0: [u8; 16], seed1: [u8; 16]) -> (DpfKey, DpfKey) {
    assert!((DPF_LEAF_BITS..=18).contains(&domain_bits));
    assert!(alpha < (1usize << domain_bits));
    let depth = domain_bits - DPF_LEAF_BITS;
    let (mut s0, mut s1, mut t0, mut t1) = (seed0, seed1, false, true);
    let mut s_cw = Vec::with_capacity(depth);
    let mut t_cw_packed = 0u32;
    for lvl in 0..depth {
        let bit = ((alpha >> (domain_bits - 1 - lvl)) & 1) == 1;
        let (s0l, t0l, s0r, t0r, _, _) = prg_ggm_children(&s0, DOM_DPF_TREE);
        let (s1l, t1l, s1r, t1r, _, _) = prg_ggm_children(&s1, DOM_DPF_TREE);
        let cw_s = if bit { xor16(&s0l, &s1l) } else { xor16(&s0r, &s1r) };
        let (cw_tl, cw_tr) = (t0l ^ t1l ^ bit ^ true, t0r ^ t1r ^ bit);
        t_cw_packed |= ((cw_tl as u32) << (2 * lvl)) | ((cw_tr as u32) << (2 * lvl + 1));
        s_cw.push(cw_s);
        let (mut k0s, mut k0t) = if bit { (s0r, t0r) } else { (s0l, t0l) };
        let (mut k1s, mut k1t) = if bit { (s1r, t1r) } else { (s1l, t1l) };
        let cw_tk = if bit { cw_tr } else { cw_tl };
        if t0 { k0s = xor16(&k0s, &cw_s); k0t ^= cw_tk; }
        if t1 { k1s = xor16(&k1s, &cw_s); k1t ^= cw_tk; }
        s0 = k0s; s1 = k1s; t0 = k0t; t1 = k1t;
    }
    let ring = Ring::of(modulus);
    let (c0, c1) = (convert_leaf(&s0, ring), convert_leaf(&s1, ring));
    let low = alpha & (DPF_LEAF_SLOTS - 1);
    let beta_mod = ring.reduce(beta);
    let leaf_cw = std::array::from_fn(|j| {
        let diff = ring.add(ring.sub(if j == low { beta_mod } else { 0 }, c0[j]), c1[j]);
        if t1 { ring.neg(diff) } else { diff }
    });
    (
        DpfKey { domain_bits, party: 0, modulus, root_seed: seed0, s_cw: s_cw.clone(), t_cw_packed, leaf_cw },
        DpfKey { domain_bits, party: 1, modulus, root_seed: seed1, s_cw, t_cw_packed, leaf_cw },
    )
}

pub fn dpf_eval(key: &DpfKey, x: usize) -> u64 {
    let depth = key.domain_bits - DPF_LEAF_BITS;
    let (mut s, mut t) = (key.root_seed, key.party == 1);
    for lvl in 0..depth {
        let bit = ((x >> (key.domain_bits - 1 - lvl)) & 1) == 1;
        let (sl, tl, sr, tr, _, _) = prg_ggm_children(&s, DOM_DPF_TREE);
        let (mut ns, mut nt) = if bit { (sr, tr) } else { (sl, tl) };
        if t {
            ns = xor16(&ns, &key.s_cw[lvl]);
            nt ^= ((key.t_cw_packed >> (2 * lvl + bit as usize)) & 1) != 0;
        }
        s = ns; t = nt;
    }
    let ring = Ring::of(key.modulus);
    let j = x & (DPF_LEAF_SLOTS - 1);
    let mut v = convert_leaf(&s, ring)[j];
    if t { v = ring.add(v, key.leaf_cw[j]); }
    if key.party == 1 { ring.neg(v) } else { v }
}

/// 4-way SIMD `EvalFull` into `out`, reusing this thread's [`DpfScratch`] (no allocation after the first
/// call on a thread at a given depth).
pub fn dpf_eval_full_into(key: &DpfKey, out: &mut [u64]) {
    TLS_SCRATCH.with(|sc| dpf_eval_full_into_scratch(key, out, &mut sc.borrow_mut()));
}

/// 4-way SIMD `EvalFull` into `out` with caller-owned frontier buffers.
pub fn dpf_eval_full_into_scratch(key: &DpfKey, out: &mut [u64], scratch: &mut DpfScratch) {
    let depth = key.domain_bits - DPF_LEAF_BITS;
    let leaves = 1usize << depth;
    assert_eq!(out.len(), leaves * DPF_LEAF_SLOTS);
    let DpfScratch { a: buf_a, b: buf_b, .. } = scratch;
    buf_a.clear();
    buf_a.resize(leaves, ([0u8; 16], false));
    buf_b.clear();
    buf_b.resize(leaves, ([0u8; 16], false));
    buf_a[0] = (key.root_seed, key.party == 1);
    for lvl in 0..depth {
        let len = 1usize << lvl;
        let cwl = ((key.t_cw_packed >> (2 * lvl)) & 1) != 0;
        let cwr = ((key.t_cw_packed >> (2 * lvl + 1)) & 1) != 0;
        let cws = &key.s_cw[lvl];
        if len >= 4 {
            for base in (0..len).step_by(4) {
                let seeds = [buf_a[base].0, buf_a[base + 1].0, buf_a[base + 2].0, buf_a[base + 3].0];
                let ch = prg_ggm_children_x4(&seeds, DOM_DPF_TREE);
                for k in 0..4 {
                    let (mut sl, mut tl, mut sr, mut tr) = ch[k];
                    if buf_a[base + k].1 { sl = xor16(&sl, cws); tl ^= cwl; sr = xor16(&sr, cws); tr ^= cwr; }
                    buf_b[2 * (base + k)] = (sl, tl);
                    buf_b[2 * (base + k) + 1] = (sr, tr);
                }
            }
        } else {
            for i in 0..len {
                let (mut sl, mut tl, mut sr, mut tr, _, _) = prg_ggm_children(&buf_a[i].0, DOM_DPF_TREE);
                if buf_a[i].1 { sl = xor16(&sl, cws); tl ^= cwl; sr = xor16(&sr, cws); tr ^= cwr; }
                buf_b[2 * i] = (sl, tl);
                buf_b[2 * i + 1] = (sr, tr);
            }
        }
        std::mem::swap(buf_a, buf_b);
    }
    let ring = Ring::of(key.modulus);
    let is_p1 = key.party == 1;
    let finish = |raw: &[u128; 8], t: bool, dst: &mut [u64]| {
        for j in 0..DPF_LEAF_SLOTS {
            let mut v = ring.convert(raw[j]);
            if t { v = ring.add(v, key.leaf_cw[j]); }
            dst[j] = if is_p1 { ring.neg(v) } else { v };
        }
    };
    let mut base = 0;
    while base + 4 <= leaves {
        let seeds = [buf_a[base].0, buf_a[base + 1].0, buf_a[base + 2].0, buf_a[base + 3].0];
        let raws = prg_leaf_words8_x4(&seeds, DOM_DPF_LEAF);
        for k in 0..4 {
            finish(&raws[k], buf_a[base + k].1, &mut out[(base + k) * DPF_LEAF_SLOTS..(base + k + 1) * DPF_LEAF_SLOTS]);
        }
        base += 4;
    }
    for idx in base..leaves {
        let raw = prg_leaf_words8(&buf_a[idx].0, DOM_DPF_LEAF);
        finish(&raw, buf_a[idx].1, &mut out[idx * DPF_LEAF_SLOTS..(idx + 1) * DPF_LEAF_SLOTS]);
    }
}

pub fn dpf_eval_full(key: &DpfKey) -> Vec<u64> {
    let mut out = vec![0u64; 1usize << key.domain_bits];
    dpf_eval_full_into(key, &mut out);
    out
}

/// Batched `EvalFull` of four keys sharing `domain_bits` and `modulus`: level `l` of all four GGM trees is
/// expanded node-by-node with one 4-way `Keccak-p[1600, 12]` call per node index, so the 4-way permutation runs
/// from the root down (a single key's [`dpf_eval_full_into`] can only use it once a level has 4 nodes).
/// Output `outs[k]` equals `dpf_eval_full(keys[k])`.
pub fn dpf_eval_full_batch4(keys: [&DpfKey; 4], outs: [&mut [u64]; 4]) {
    TLS_SCRATCH.with(|sc| dpf_eval_full_batch4_scratch(keys, outs, &mut sc.borrow_mut()));
}

/// [`dpf_eval_full_batch4`] with caller-owned frontier buffers (pre-sized, filled in place, no `push`).
pub fn dpf_eval_full_batch4_scratch(keys: [&DpfKey; 4], outs: [&mut [u64]; 4], scratch: &mut DpfScratch) {
    let domain_bits = keys[0].domain_bits;
    let m = keys[0].modulus;
    assert!(keys.iter().all(|k| k.domain_bits == domain_bits && k.modulus == m));
    let depth = domain_bits - DPF_LEAF_BITS;
    let leaves = 1usize << depth;
    assert!(outs.iter().all(|o| o.len() == leaves * DPF_LEAF_SLOTS));
    let DpfScratch { a4: cur, b4: next, .. } = scratch;
    cur.clear();
    cur.resize(leaves, [([0u8; 16], false); 4]);
    next.clear();
    next.resize(leaves, [([0u8; 16], false); 4]);
    cur[0] = std::array::from_fn(|k| (keys[k].root_seed, keys[k].party == 1));
    for lvl in 0..depth {
        let cw: [(bool, bool, &[u8; 16]); 4] = std::array::from_fn(|k| {
            let key = keys[k];
            (((key.t_cw_packed >> (2 * lvl)) & 1) != 0, ((key.t_cw_packed >> (2 * lvl + 1)) & 1) != 0, &key.s_cw[lvl])
        });
        for i in 0..(1usize << lvl) {
            let node = cur[i];
            let ch = prg_ggm_children_x4(&std::array::from_fn(|k| node[k].0), DOM_DPF_TREE);
            let mut left = [([0u8; 16], false); 4];
            let mut right = [([0u8; 16], false); 4];
            for k in 0..4 {
                let (mut sl, mut tl, mut sr, mut tr) = ch[k];
                if node[k].1 {
                    let (cwl, cwr, cws) = cw[k];
                    sl = xor16(&sl, cws);
                    tl ^= cwl;
                    sr = xor16(&sr, cws);
                    tr ^= cwr;
                }
                left[k] = (sl, tl);
                right[k] = (sr, tr);
            }
            next[2 * i] = left;
            next[2 * i + 1] = right;
        }
        std::mem::swap(cur, next);
    }
    let ring = Ring::of(m);
    for (idx, node) in cur.iter().enumerate().take(leaves) {
        let raws = prg_leaf_words8_x4(&std::array::from_fn(|k| node[k].0), DOM_DPF_LEAF);
        for k in 0..4 {
            let (key, t) = (keys[k], node[k].1);
            let dst = &mut outs[k][idx * DPF_LEAF_SLOTS..(idx + 1) * DPF_LEAF_SLOTS];
            for j in 0..DPF_LEAF_SLOTS {
                let mut v = ring.convert(raws[k][j]);
                if t {
                    v = ring.add(v, key.leaf_cw[j]);
                }
                dst[j] = if key.party == 1 { ring.neg(v) } else { v };
            }
        }
    }
}

#[cfg(test)]
mod batch4_tests {
    use super::*;

    #[test]
    fn batch4_eval_full_matches_single_key_eval_full() {
        for &(bits, m) in &[(3usize, 0u64), (6, (1u64 << 61) - (1u64 << 54) + 1), (8, 1u64 << 22), (11, 0)] {
            let keys: Vec<DpfKey> = (0..4)
                .map(|i| {
                    let (k0, k1) = dpf_gen(bits, (i * 37 + 5) % (1 << bits), 1 + i as u64, m, [i as u8; 16], [0x80 | i as u8; 16]);
                    if i % 2 == 0 { k0 } else { k1 }
                })
                .collect();
            let mut outs = vec![vec![0u64; 1 << bits]; 4];
            let [o0, o1, o2, o3] = &mut outs[..] else { unreachable!() };
            dpf_eval_full_batch4([&keys[0], &keys[1], &keys[2], &keys[3]], [o0, o1, o2, o3]);
            for (k, o) in keys.iter().zip(&outs) {
                assert_eq!(o, &dpf_eval_full(k), "bits {bits}");
            }
        }
    }
}
