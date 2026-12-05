//! Boyle–Chandran–Gilboa–Gupta–Ishai–Kumar–Rathee (BCG+21) 128-bit `TurboSHAKE128`
//! Distributed Comparison Function (`DCF`) for `f^<_{alpha, beta}(x) = beta * 1[x < alpha]`
//! with Early Termination (`2^3 = 8` leaf slots, `Z_{2^24}` accumulator).
//! Wire key size: `16 + 4 + 19*(n - 3) + 24` bytes = `215 B` (n=12) .. `291 B < 300 B` (n=16).

use crate::turboshake::{prg_ggm_children, prg_leaf_words8};

pub const DCF_LEAF_BITS: usize = 3;
pub const DCF_LEAF_SLOTS: usize = 1 << DCF_LEAF_BITS;
pub const DCF_MOD_MASK: u32 = 0x00FF_FFFF; // Z_{2^24} (modulus 16,777,216)
const DOM_DCF_TREE: u8 = 0x3F;
const DOM_DCF_LEAF: u8 = 0x4F;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DcfKey {
    pub domain_bits: usize,
    pub party: u8,
    pub root_seed: [u8; 16],
    pub s_cw: Vec<[u8; 16]>,
    pub v_cw: Vec<u32>,
    pub t_cw_packed: u32,
    pub leaf_vcw: [u32; DCF_LEAF_SLOTS],
}

#[inline]
fn add24(a: u32, b: u32) -> u32 { a.wrapping_add(b) & DCF_MOD_MASK }

#[inline]
fn sub24(a: u32, b: u32) -> u32 { a.wrapping_sub(b) & DCF_MOD_MASK }

#[inline]
fn neg24(a: u32) -> u32 { 0u32.wrapping_sub(a) & DCF_MOD_MASK }

#[inline]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    let mut c = [0u8; 16];
    for i in 0..16 { c[i] = a[i] ^ b[i]; }
    c
}

#[inline]
fn convert_leaf24(seed: &[u8; 16]) -> [u32; DCF_LEAF_SLOTS] {
    let raw = prg_leaf_words8(seed, DOM_DCF_LEAF);
    let mut out = [0u32; DCF_LEAF_SLOTS];
    for i in 0..DCF_LEAF_SLOTS { out[i] = (raw[i] as u32) & DCF_MOD_MASK; }
    out
}

impl DcfKey {
    /// Compact wire serialization (`215 B` at n=12, `291 B < 300 B` at n=16).
    pub fn to_bytes(&self) -> Vec<u8> {
        let d = self.s_cw.len();
        let mut out = Vec::with_capacity(20 + 19 * d + 3 * DCF_LEAF_SLOTS);
        out.extend_from_slice(&self.root_seed);
        let meta = (self.t_cw_packed & 0x7FFF_FFFF) | ((self.party as u32 & 1) << 31);
        out.extend_from_slice(&meta.to_le_bytes());
        for cw in &self.s_cw { out.extend_from_slice(cw); }
        for &v in &self.v_cw { out.extend_from_slice(&v.to_le_bytes()[0..3]); }
        for &v in &self.leaf_vcw { out.extend_from_slice(&v.to_le_bytes()[0..3]); }
        out
    }

    pub fn from_bytes(bytes: &[u8], domain_bits: usize) -> Option<Self> {
        let d = domain_bits.saturating_sub(DCF_LEAF_BITS);
        if bytes.len() != 20 + 19 * d + 3 * DCF_LEAF_SLOTS { return None; }
        let root_seed: [u8; 16] = bytes[0..16].try_into().ok()?;
        let meta = u32::from_le_bytes(bytes[16..20].try_into().ok()?);
        let mut off = 20;
        let mut s_cw = Vec::with_capacity(d);
        for _ in 0..d { s_cw.push(bytes[off..off + 16].try_into().ok()?); off += 16; }
        let mut v_cw = Vec::with_capacity(d);
        for _ in 0..d {
            v_cw.push(u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], 0]));
            off += 3;
        }
        let mut leaf_vcw = [0u32; DCF_LEAF_SLOTS];
        for slot in &mut leaf_vcw {
            *slot = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], 0]);
            off += 3;
        }
        Some(Self { domain_bits, party: ((meta >> 31) & 1) as u8, root_seed, s_cw, v_cw, t_cw_packed: meta & 0x7FFF_FFFF, leaf_vcw })
    }
}

/// Generate DCF key pair `(k0, k1)` such that `(dcf_eval(k0, x) + dcf_eval(k1, x)) mod 2^24 == beta * 1[x < alpha]`.
pub fn dcf_gen(domain_bits: usize, alpha: usize, beta: u32, seed0: [u8; 16], seed1: [u8; 16]) -> (DcfKey, DcfKey) {
    assert!((DCF_LEAF_BITS..=18).contains(&domain_bits));
    assert!(alpha < (1usize << domain_bits));
    let depth = domain_bits - DCF_LEAF_BITS;
    let beta24 = beta & DCF_MOD_MASK;
    let (mut s0, mut s1) = (seed0, seed1);
    let (mut t0, mut t1) = (false, true);
    let mut v_alpha = 0u32;
    let mut s_cw = Vec::with_capacity(depth);
    let mut v_cw = Vec::with_capacity(depth);
    let mut t_cw_packed = 0u32;

    for lvl in 0..depth {
        let a_bit = ((alpha >> (domain_bits - 1 - lvl)) & 1) == 1;
        let (s0l, t0l, s0r, t0r, raw0l, raw0r) = prg_ggm_children(&s0, DOM_DCF_TREE);
        let (s1l, t1l, s1r, t1r, raw1l, raw1r) = prg_ggm_children(&s1, DOM_DCF_TREE);
        let (v0l, v0r) = ((raw0l as u32) & DCF_MOD_MASK, (raw0r as u32) & DCF_MOD_MASK);
        let (v1l, v1r) = ((raw1l as u32) & DCF_MOD_MASK, (raw1r as u32) & DCF_MOD_MASK);
        let cw_s = if a_bit { xor16(&s0l, &s1l) } else { xor16(&s0r, &s1r) };
        let (v0_lose, v1_lose, v0_keep, v1_keep) = if a_bit { (v0l, v1l, v0r, v1r) } else { (v0r, v1r, v0l, v1l) };
        let target_lose = if a_bit { beta24 } else { 0 };
        let raw_vcw = add24(sub24(sub24(target_lose, v_alpha), v0_lose), v1_lose);
        let vcw = if t1 { neg24(raw_vcw) } else { raw_vcw };
        let signed_vcw = if t1 { neg24(vcw) } else { vcw };
        v_alpha = add24(v_alpha, add24(sub24(v0_keep, v1_keep), signed_vcw));

        let cw_tl = t0l ^ t1l ^ a_bit ^ true;
        let cw_tr = t0r ^ t1r ^ a_bit;
        t_cw_packed |= ((cw_tl as u32) << (2 * lvl)) | ((cw_tr as u32) << (2 * lvl + 1));
        s_cw.push(cw_s);
        v_cw.push(vcw);

        let (mut k0s, mut k0t) = if a_bit { (s0r, t0r) } else { (s0l, t0l) };
        let (mut k1s, mut k1t) = if a_bit { (s1r, t1r) } else { (s1l, t1l) };
        let cw_tk = if a_bit { cw_tr } else { cw_tl };
        if t0 { k0s = xor16(&k0s, &cw_s); k0t ^= cw_tk; }
        if t1 { k1s = xor16(&k1s, &cw_s); k1t ^= cw_tk; }
        s0 = k0s; s1 = k1s; t0 = k0t; t1 = k1t;
    }

    let c0 = convert_leaf24(&s0);
    let c1 = convert_leaf24(&s1);
    let low = alpha & (DCF_LEAF_SLOTS - 1);
    let mut leaf_vcw = [0u32; DCF_LEAF_SLOTS];
    for j in 0..DCF_LEAF_SLOTS {
        let target = if j < low { beta24 } else { 0 };
        let raw = add24(sub24(sub24(target, v_alpha), c0[j]), c1[j]);
        leaf_vcw[j] = if t1 { neg24(raw) } else { raw };
    }
    (
        DcfKey { domain_bits, party: 0, root_seed: seed0, s_cw: s_cw.clone(), v_cw: v_cw.clone(), t_cw_packed, leaf_vcw },
        DcfKey { domain_bits, party: 1, root_seed: seed1, s_cw, v_cw, t_cw_packed, leaf_vcw },
    )
}

pub fn dcf_eval(key: &DcfKey, x: usize) -> u32 {
    let depth = key.domain_bits - DCF_LEAF_BITS;
    let mut s = key.root_seed;
    let mut t = key.party == 1;
    let mut acc = 0u32;
    for lvl in 0..depth {
        let bit = ((x >> (key.domain_bits - 1 - lvl)) & 1) == 1;
        let (sl, tl, sr, tr, rawl, rawr) = prg_ggm_children(&s, DOM_DCF_TREE);
        let mut step_v = ((if bit { rawr } else { rawl }) as u32) & DCF_MOD_MASK;
        if t { step_v = add24(step_v, key.v_cw[lvl]); }
        acc = if key.party == 1 { sub24(acc, step_v) } else { add24(acc, step_v) };
        let (mut ns, mut nt) = if bit { (sr, tr) } else { (sl, tl) };
        if t {
            ns = xor16(&ns, &key.s_cw[lvl]);
            nt ^= ((key.t_cw_packed >> (2 * lvl + bit as usize)) & 1) != 0;
        }
        s = ns; t = nt;
    }
    let j = x & (DCF_LEAF_SLOTS - 1);
    let mut lv = convert_leaf24(&s)[j];
    if t { lv = add24(lv, key.leaf_vcw[j]); }
    if key.party == 1 { sub24(acc, lv) } else { add24(acc, lv) }
}
