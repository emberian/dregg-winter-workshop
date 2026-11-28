//! Boyle–Gilboa–Ishai (BGI16) 128-bit `TurboSHAKE128` GGM-Tree Distributed Point Function
//! with Early Termination (`2^3 = 8` group elements per leaf block) & 4-way SIMD `EvalFull`.
//! Key size: `16 + 16*(n - 3) + 4 + 64` bytes = `228 B` (n=12) .. `292 B < 300 B` (n=16).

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

#[inline]
fn ring_add(a: u64, b: u64, m: u64) -> u64 {
    if m == 0 { a.wrapping_add(b) } else { ((a as u128 + b as u128) % m as u128) as u64 }
}

#[inline]
fn ring_sub(a: u64, b: u64, m: u64) -> u64 {
    if m == 0 { a.wrapping_sub(b) } else { ((a as u128 + m as u128 - (b % m) as u128) % m as u128) as u64 }
}

#[inline]
#[allow(unknown_lints, clippy::manual_is_multiple_of)]
fn ring_neg(a: u64, m: u64) -> u64 {
    if m == 0 { a.wrapping_neg() } else if a % m == 0 { 0 } else { m - (a % m) }
}

#[inline]
fn convert_leaf(seed: &[u8; 16], m: u64) -> [u64; DPF_LEAF_SLOTS] {
    let raw = prg_leaf_words8(seed, DOM_DPF_LEAF);
    std::array::from_fn(|i| if m == 0 { raw[i] as u64 } else { (raw[i] % m as u128) as u64 })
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
    let (c0, c1) = (convert_leaf(&s0, modulus), convert_leaf(&s1, modulus));
    let low = alpha & (DPF_LEAF_SLOTS - 1);
    let beta_mod = if modulus == 0 { beta } else { beta % modulus };
    let leaf_cw = std::array::from_fn(|j| {
        let diff = ring_add(ring_sub(if j == low { beta_mod } else { 0 }, c0[j], modulus), c1[j], modulus);
        if t1 { ring_neg(diff, modulus) } else { diff }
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
    let j = x & (DPF_LEAF_SLOTS - 1);
    let mut v = convert_leaf(&s, key.modulus)[j];
    if t { v = ring_add(v, key.leaf_cw[j], key.modulus); }
    if key.party == 1 { ring_neg(v, key.modulus) } else { v }
}

/// 4-way SIMD `EvalFull` (`dpf_eval_full_into` avoids intermediate heap allocations).
pub fn dpf_eval_full_into(key: &DpfKey, out: &mut [u64]) {
    let depth = key.domain_bits - DPF_LEAF_BITS;
    assert_eq!(out.len(), (1usize << depth) * DPF_LEAF_SLOTS);
    let mut buf_a = vec![([0u8; 16], false); 1usize << depth];
    let mut buf_b = vec![([0u8; 16], false); 1usize << depth];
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
        std::mem::swap(&mut buf_a, &mut buf_b);
    }
    let leaves = 1usize << depth;
    let m = key.modulus;
    let is_p1 = key.party == 1;
    for base in (0..leaves).step_by(4) {
        if base + 4 <= leaves {
            let seeds = [buf_a[base].0, buf_a[base + 1].0, buf_a[base + 2].0, buf_a[base + 3].0];
            let raws = prg_leaf_words8_x4(&seeds, DOM_DPF_LEAF);
            for k in 0..4 {
                let t = buf_a[base + k].1;
                let dst = &mut out[(base + k) * DPF_LEAF_SLOTS..(base + k + 1) * DPF_LEAF_SLOTS];
                for j in 0..DPF_LEAF_SLOTS {
                    let mut v = if m == 0 { raws[k][j] as u64 } else { (raws[k][j] % m as u128) as u64 };
                    if t { v = ring_add(v, key.leaf_cw[j], m); }
                    dst[j] = if is_p1 { ring_neg(v, m) } else { v };
                }
            }
        } else {
            for idx in base..leaves {
                let blk = convert_leaf(&buf_a[idx].0, m);
                let t = buf_a[idx].1;
                for j in 0..DPF_LEAF_SLOTS {
                    let mut v = blk[j];
                    if t { v = ring_add(v, key.leaf_cw[j], m); }
                    out[idx * DPF_LEAF_SLOTS + j] = if is_p1 { ring_neg(v, m) } else { v };
                }
            }
        }
    }
}

pub fn dpf_eval_full(key: &DpfKey) -> Vec<u64> {
    let mut out = vec![0u64; 1usize << key.domain_bits];
    dpf_eval_full_into(key, &mut out);
    out
}
