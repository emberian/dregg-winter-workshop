//! Two-plane vector-payload distributed point function: one GGM tree, payload over `F_p61^Lp x F_m61^Lq`
//! (`p61 = 2^61 - 2^54 + 1`, `m61 = 2^61 - 1`), for the pair-seeded spline of the two-plane 3-custodian path
//! (`Party::spline_v2`, `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/rnsspline.rs`).
//!
//! [`vdpf2_gen`] shares `f(x) = (beta_p, beta_q) [x == alpha]`. The tree is the one of [`crate::aes_ggm::vdpf_gen`]
//! (fixed-key AES GGM through [`AesGgm`], one seed correction and two control-bit corrections per level), with early
//! termination at `S = 2^leaf_bits` slots per leaf, `leaf_bits` a key parameter (`aes_ggm` fixes `3`). A leaf seed `s`
//! expands to `S (Lp + Lq)` words `w_i = AES_{K_V}(s xor ctr(i)) xor (s xor ctr(i))`: counters `0 .. S Lp` are reduced
//! modulo `p61`, counters `S Lp .. S (Lp + Lq)` modulo `m61`, each from 128 bits (bias `< 2^-67`). There is one leaf
//! correction per plane, `S Lp` words modulo `p61` and `S Lq` modulo `m61`. A leaf correction costs `8 S (Lp + Lq)`
//! bytes and a tree level `16`, so a long payload wants `leaf_bits = 0` (the spline's `Lp = Lq = 2 l` words).
//!
//! An honest dealer puts both planes' payloads at the same point. A corrupt one can do more with the same key format:
//! the leaf corrections are chosen per plane, so it can put plane `q`'s payload in another slot of `alpha`'s leaf,
//! blend slots, or give the planes payloads that name different integers. The spline's checks run per plane and bind
//! each plane's key output separately ([`vdpf2_gen_split`] is what a test uses to deal such a key).
//!
//! Key bytes: `24 + 16 (n - leaf_bits) + 8 S (Lp + Lq)`.

use crate::aes_ggm::{AesGgm, VDPF_LEAF_BITS};

/// Largest tree depth: `2 depth` control-bit corrections fit the 64-bit `t_cw_packed`.
const MAX_DEPTH: usize = 32;
use crate::field61::{fp61_add, fp61_reduce128, fp61_sub, P61};
use crate::rns_trunc::{m61_add, m61_reduce128, m61_sub, M61};

/// One party's key for `(beta_p, beta_q) [x == alpha]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vdpf2Key {
    pub domain_bits: usize,
    /// `log2` of the slots per leaf (`0..=3`).
    pub leaf_bits: usize,
    pub len_p: usize,
    pub len_q: usize,
    pub party: u8,
    pub root_seed: [u8; 16],
    pub s_cw: Vec<[u8; 16]>,
    /// Control-bit corrections, bit `2 lvl` for the left child and `2 lvl + 1` for the right.
    pub t_cw_packed: u64,
    /// `leaf_cw_p[slot * Lp + m]`, modulo `p61`.
    pub leaf_cw_p: Vec<u64>,
    /// `leaf_cw_q[slot * Lq + m]`, modulo `m61`.
    pub leaf_cw_q: Vec<u64>,
}

#[inline(always)]
fn split_t(mut s: [u8; 16]) -> ([u8; 16], bool) {
    let t = (s[0] & 1) != 0;
    s[0] &= 0xfe;
    (s, t)
}

#[inline(always)]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    std::array::from_fn(|i| a[i] ^ b[i])
}

impl Vdpf2Key {
    pub fn key_bytes(domain_bits: usize, leaf_bits: usize, len_p: usize, len_q: usize) -> usize {
        24 + 16 * (domain_bits - leaf_bits) + 8 * (1 << leaf_bits) * (len_p + len_q)
    }

    #[inline(always)]
    pub fn t_cw(&self, lvl: usize) -> (bool, bool) {
        (((self.t_cw_packed >> (2 * lvl)) & 1) != 0, ((self.t_cw_packed >> (2 * lvl + 1)) & 1) != 0)
    }

    /// Correction words only (identical in both parties' keys): what the dealer sends to both evaluators.
    pub fn cw_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + 16 * self.s_cw.len() + 8 * (self.leaf_cw_p.len() + self.leaf_cw_q.len()));
        out.extend_from_slice(&self.t_cw_packed.to_le_bytes());
        for cw in &self.s_cw {
            out.extend_from_slice(cw);
        }
        for &w in self.leaf_cw_p.iter().chain(&self.leaf_cw_q) {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Rebuild a key from a root seed and the dealer's correction words. Refuses more than 3 leaf bits, a domain
    /// below the leaf bits or deeper than 32 levels above them, a party other than 0 or 1, an empty plane, a length that does not match the shape,
    /// control-bit corrections beyond the tree's depth, a root seed with its control bit set, and a leaf word that is
    /// not a reduced element of its plane.
    pub fn from_cw_bytes(domain_bits: usize, leaf_bits: usize, len_p: usize, len_q: usize, party: u8, root_seed: [u8; 16], cw: &[u8]) -> Option<Self> {
        if leaf_bits > VDPF_LEAF_BITS || domain_bits < leaf_bits || domain_bits - leaf_bits > MAX_DEPTH || party > 1 || len_p == 0 || len_q == 0 || root_seed[0] & 1 != 0 {
            return None;
        }
        let depth = domain_bits - leaf_bits;
        let slots = 1usize << leaf_bits;
        if cw.len() != Self::key_bytes(domain_bits, leaf_bits, len_p, len_q) - 16 {
            return None;
        }
        let t_cw_packed = u64::from_le_bytes(cw[0..8].try_into().ok()?);
        if t_cw_packed.checked_shr(2 * depth as u32).unwrap_or(0) != 0 {
            return None;
        }
        let mut off = 8;
        let mut s_cw = Vec::with_capacity(depth);
        for _ in 0..depth {
            s_cw.push(cw[off..off + 16].try_into().ok()?);
            off += 16;
        }
        let mut words = |k: usize, bound: u64| -> Option<Vec<u64>> {
            let mut v = Vec::with_capacity(k);
            for _ in 0..k {
                let w = u64::from_le_bytes(cw[off..off + 8].try_into().ok()?);
                if w >= bound {
                    return None;
                }
                v.push(w);
                off += 8;
            }
            Some(v)
        };
        let leaf_cw_p = words(slots * len_p, P61)?;
        let leaf_cw_q = words(slots * len_q, M61)?;
        Some(Self { domain_bits, leaf_bits, len_p, len_q, party, root_seed, s_cw, t_cw_packed, leaf_cw_p, leaf_cw_q })
    }
}

/// The leaf words of every seed in `seeds`: `8 Lp` words modulo `p61` then `8 Lq` modulo `m61` per seed, appended to
/// `wp` and `wq`.
#[allow(clippy::too_many_arguments)]
fn leaf_words2(g: &AesGgm, seeds: &[[u8; 16]], slots: usize, lp: usize, lq: usize, wp: &mut Vec<u64>, wq: &mut Vec<u64>, blk: &mut Vec<[u8; 16]>, tmp: &mut Vec<[u8; 16]>) {
    let per = slots * (lp + lq);
    blk.clear();
    for s in seeds {
        for i in 0..per {
            let mut b = *s;
            let ctr = (i as u32).to_le_bytes();
            for j in 0..4 {
                b[12 + j] ^= ctr[j];
            }
            blk.push(b);
        }
    }
    g.leaf.mmo_blocks(blk, tmp);
    wp.clear();
    wq.clear();
    for ch in blk.chunks_exact(per) {
        let (bp, bq) = ch.split_at(slots * lp);
        wp.extend(bp.iter().map(|b| fp61_reduce128(u128::from_le_bytes(*b))));
        wq.extend(bq.iter().map(|b| m61_reduce128(u128::from_le_bytes(*b))));
    }
}

/// Dealer: keys for `(beta_p, beta_q) [x == alpha]` on `x in [0, 2^domain_bits)`. Root seeds have their low bit cleared.
pub fn vdpf2_gen(g: &AesGgm, domain_bits: usize, leaf_bits: usize, alpha: usize, beta_p: &[u64], beta_q: &[u64], seed0: [u8; 16], seed1: [u8; 16]) -> (Vdpf2Key, Vdpf2Key) {
    vdpf2_gen_split(g, domain_bits, leaf_bits, alpha, alpha, beta_p, beta_q, seed0, seed1)
}

/// [`vdpf2_gen`] with plane `q`'s payload at `alpha_q`, which must lie in `alpha`'s leaf
/// (`alpha_q >> leaf_bits = alpha >> leaf_bits`): a key whose planes name different points, which one tree still
/// expresses when a leaf has several slots (with `leaf_bits = 0` only `alpha_q = alpha`). An honest dealer has
/// `alpha_q = alpha`.
#[allow(clippy::too_many_arguments)]
pub fn vdpf2_gen_split(g: &AesGgm, domain_bits: usize, leaf_bits: usize, alpha: usize, alpha_q: usize, beta_p: &[u64], beta_q: &[u64], seed0: [u8; 16], seed1: [u8; 16]) -> (Vdpf2Key, Vdpf2Key) {
    assert!(leaf_bits <= VDPF_LEAF_BITS && domain_bits >= leaf_bits && domain_bits - leaf_bits <= MAX_DEPTH);
    assert!(alpha < (1usize << domain_bits) && alpha_q >> leaf_bits == alpha >> leaf_bits);
    let slots = 1usize << leaf_bits;
    assert!(!beta_p.is_empty() && !beta_q.is_empty() && beta_p.iter().all(|&b| b < P61) && beta_q.iter().all(|&b| b < M61));
    let (lp, lq) = (beta_p.len(), beta_q.len());
    let depth = domain_bits - leaf_bits;
    let (r0, _) = split_t(seed0);
    let (r1, _) = split_t(seed1);
    let (mut s0, mut s1, mut t0, mut t1) = (r0, r1, false, true);
    let mut s_cw = Vec::with_capacity(depth);
    let mut t_cw_packed = 0u64;
    for lvl in 0..depth {
        let bit = ((alpha >> (domain_bits - 1 - lvl)) & 1) == 1;
        let (s0l, t0l, s0r, t0r) = g.children(&s0);
        let (s1l, t1l, s1r, t1r) = g.children(&s1);
        let cw_s = if bit { xor16(&s0l, &s1l) } else { xor16(&s0r, &s1r) };
        let (cw_tl, cw_tr) = (t0l ^ t1l ^ bit ^ true, t0r ^ t1r ^ bit);
        t_cw_packed |= ((cw_tl as u64) << (2 * lvl)) | ((cw_tr as u64) << (2 * lvl + 1));
        s_cw.push(cw_s);
        let (mut k0s, mut k0t) = if bit { (s0r, t0r) } else { (s0l, t0l) };
        let (mut k1s, mut k1t) = if bit { (s1r, t1r) } else { (s1l, t1l) };
        let cw_tk = if bit { cw_tr } else { cw_tl };
        if t0 {
            k0s = xor16(&k0s, &cw_s);
            k0t ^= cw_tk;
        }
        if t1 {
            k1s = xor16(&k1s, &cw_s);
            k1t ^= cw_tk;
        }
        (s0, s1, t0, t1) = (k0s, k1s, k0t, k1t);
    }
    let (mut tmp, mut blk) = (Vec::new(), Vec::new());
    let (mut p0, mut q0, mut p1, mut q1) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    leaf_words2(g, &[s0], slots, lp, lq, &mut p0, &mut q0, &mut blk, &mut tmp);
    leaf_words2(g, &[s1], slots, lp, lq, &mut p1, &mut q1, &mut blk, &mut tmp);
    // Party 0 outputs `w0 + t0 cw`, party 1 `-(w1 + t1 cw)`; on `alpha`'s leaf exactly one of `t0`, `t1` is set.
    let (lowp, lowq) = (alpha & (slots - 1), alpha_q & (slots - 1));
    let leaf_cw_p: Vec<u64> = (0..slots * lp)
        .map(|idx| {
            let target = if idx / lp == lowp { beta_p[idx % lp] } else { 0 };
            let diff = fp61_add(fp61_sub(target, p0[idx]), p1[idx]);
            if t1 { fp61_sub(0, diff) } else { diff }
        })
        .collect();
    let leaf_cw_q: Vec<u64> = (0..slots * lq)
        .map(|idx| {
            let target = if idx / lq == lowq { beta_q[idx % lq] } else { 0 };
            let diff = m61_add(m61_sub(target, q0[idx]), q1[idx]);
            if t1 { m61_sub(0, diff) } else { diff }
        })
        .collect();
    let key = |party: u8, root_seed: [u8; 16]| Vdpf2Key { domain_bits, leaf_bits, len_p: lp, len_q: lq, party, root_seed, s_cw: s_cw.clone(), t_cw_packed, leaf_cw_p: leaf_cw_p.clone(), leaf_cw_q: leaf_cw_q.clone() };
    (key(0, r0), key(1, r1))
}

/// Reusable buffers for [`vdpf2_eval_full_into`].
#[derive(Default, Debug)]
pub struct Vdpf2Scratch {
    seeds: Vec<[u8; 16]>,
    ts: Vec<bool>,
    nl: Vec<[u8; 16]>,
    nr: Vec<[u8; 16]>,
    tmp: Vec<[u8; 16]>,
    blk: Vec<[u8; 16]>,
    wp: Vec<u64>,
    wq: Vec<u64>,
}

impl Vdpf2Scratch {
    pub fn new() -> Self {
        Self::default()
    }
}

/// Full-domain evaluation, component-major per plane: `out_p[m * 2^n + x]` (modulo `p61`), `out_q[m * 2^n + x]`
/// (modulo `m61`).
pub fn vdpf2_eval_full_into(g: &AesGgm, key: &Vdpf2Key, out_p: &mut [u64], out_q: &mut [u64], sc: &mut Vdpf2Scratch) {
    let depth = key.domain_bits - key.leaf_bits;
    let slots = 1usize << key.leaf_bits;
    let (leaves, span, lp, lq) = (1usize << depth, 1usize << key.domain_bits, key.len_p, key.len_q);
    assert_eq!(out_p.len(), span * lp);
    assert_eq!(out_q.len(), span * lq);
    let Vdpf2Scratch { seeds, ts, nl, nr, tmp, blk, wp, wq } = sc;
    seeds.clear();
    seeds.push(key.root_seed);
    ts.clear();
    ts.push(key.party == 1);
    for lvl in 0..depth {
        let (cwl, cwr) = key.t_cw(lvl);
        let cws = &key.s_cw[lvl];
        g.expand(seeds, nl, nr, tmp);
        let len = seeds.len();
        seeds.resize(2 * len, [0u8; 16]);
        ts.resize(2 * len, false);
        for i in (0..len).rev() {
            let t_par = ts[i];
            let (mut sl, mut tl) = split_t(nl[i]);
            let (mut sr, mut tr) = split_t(nr[i]);
            if t_par {
                sl = xor16(&sl, cws);
                tl ^= cwl;
                sr = xor16(&sr, cws);
                tr ^= cwr;
            }
            seeds[2 * i] = sl;
            ts[2 * i] = tl;
            seeds[2 * i + 1] = sr;
            ts[2 * i + 1] = tr;
        }
    }
    leaf_words2(g, &seeds[..leaves], slots, lp, lq, wp, wq, blk, tmp);
    let is_p1 = key.party == 1;
    for leaf in 0..leaves {
        let t = ts[leaf];
        for slot in 0..slots {
            let x = leaf * slots + slot;
            for m in 0..lp {
                let idx = slot * lp + m;
                let mut v = wp[leaf * slots * lp + idx];
                if t {
                    v = fp61_add(v, key.leaf_cw_p[idx]);
                }
                out_p[m * span + x] = if is_p1 { fp61_sub(0, v) } else { v };
            }
            for m in 0..lq {
                let idx = slot * lq + m;
                let mut v = wq[leaf * slots * lq + idx];
                if t {
                    v = m61_add(v, key.leaf_cw_q[idx]);
                }
                out_q[m * span + x] = if is_p1 { m61_sub(0, v) } else { v };
            }
        }
    }
}

/// [`vdpf2_eval_full_into`] into fresh vectors `(plane p, plane q)`.
pub fn vdpf2_eval_full(g: &AesGgm, key: &Vdpf2Key) -> (Vec<u64>, Vec<u64>) {
    let span = 1usize << key.domain_bits;
    let (mut op, mut oq) = (vec![0u64; span * key.len_p], vec![0u64; span * key.len_q]);
    vdpf2_eval_full_into(g, key, &mut op, &mut oq, &mut Vdpf2Scratch::new());
    (op, oq)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aes_ggm::{vdpf_eval_full, vdpf_gen};

    fn payloads(l: usize, salt: u64) -> (Vec<u64>, Vec<u64>) {
        let bp = (0..l as u64).map(|m| fp61_reduce128((m as u128 + salt as u128 + 3) * 0x1234_5678_9abc_def1_u128 << 40)).collect();
        let bq = (0..l as u64).map(|m| m61_reduce128((m as u128 + salt as u128 + 7) * 0x0fed_cba9_8765_4321_u128 << 50)).collect();
        (bp, bq)
    }

    /// Both planes reconstruct `beta [x == alpha]` on the whole domain, for several shapes and points, and a key
    /// survives the round trip through its correction words.
    #[test]
    fn vdpf2_reconstructs_both_planes() {
        let g = AesGgm::new();
        for &(bits, l, lb) in &[(3usize, 1usize, 3usize), (6, 4, 3), (8, 6, 3), (12, 6, 3), (3, 1, 0), (6, 4, 0), (8, 6, 0), (12, 2, 0), (8, 6, 1)] {
            let dom = 1usize << bits;
            for alpha in [0usize, 1, dom - 1, (5 * 37) % dom] {
                let (bp, bq) = payloads(l, alpha as u64);
                let (k0, k1) = vdpf2_gen(&g, bits, lb, alpha, &bp, &bq, [alpha as u8; 16], [0x80 ^ bits as u8; 16]);
                assert_eq!(k0.cw_bytes().len() + 16, Vdpf2Key::key_bytes(bits, lb, l, l));
                let ((p0, q0), (p1, q1)) = (vdpf2_eval_full(&g, &k0), vdpf2_eval_full(&g, &k1));
                for m in 0..l {
                    for x in 0..dom {
                        assert_eq!(fp61_add(p0[m * dom + x], p1[m * dom + x]), if x == alpha { bp[m] } else { 0 }, "p: bits {bits} alpha {alpha} m {m} x {x}");
                        assert_eq!(m61_add(q0[m * dom + x], q1[m * dom + x]), if x == alpha { bq[m] } else { 0 }, "q: bits {bits} alpha {alpha} m {m} x {x}");
                    }
                }
                assert_eq!(Vdpf2Key::from_cw_bytes(bits, lb, l, l, 1, k1.root_seed, &k1.cw_bytes()).unwrap(), k1);
            }
        }
    }

    /// The tree is the one-plane tree: the same seeds give the same seed and control-bit corrections as `vdpf_gen`,
    /// and plane `p` of a key with `Lq` extra words reconstructs what the one-plane key reconstructs.
    #[test]
    fn vdpf2_tree_matches_the_one_plane_tree() {
        let g = AesGgm::new();
        let (bits, alpha) = (9usize, 301usize);
        let (bp, bq) = payloads(3, 1);
        let (k0, k1) = vdpf2_gen(&g, bits, 3, alpha, &bp, &bq, [5; 16], [6; 16]);
        let (o0, o1) = vdpf_gen(&g, bits, alpha, &bp, [5; 16], [6; 16]);
        assert_eq!((&k0.s_cw, k0.t_cw_packed), (&o0.s_cw, o0.t_cw_packed));
        let (p0, _) = vdpf2_eval_full(&g, &k0);
        let (p1, _) = vdpf2_eval_full(&g, &k1);
        let (r0, r1) = (vdpf_eval_full(&g, &o0), vdpf_eval_full(&g, &o1));
        let a: Vec<u64> = p0.iter().zip(&p1).map(|(&x, &y)| fp61_add(x, y)).collect();
        let b: Vec<u64> = r0.iter().zip(&r1).map(|(&x, &y)| fp61_add(x, y)).collect();
        assert_eq!(a, b);
    }

    /// A split key puts plane `q` at another slot of the same leaf, and nowhere else.
    #[test]
    fn vdpf2_split_key_moves_plane_q_within_the_leaf() {
        let g = AesGgm::new();
        let (bits, alpha, alpha_q) = (8usize, 0x5d, 0x5a);
        let (bp, bq) = payloads(2, 9);
        let (k0, k1) = vdpf2_gen_split(&g, bits, 3, alpha, alpha_q, &bp, &bq, [1; 16], [2; 16]);
        let ((p0, q0), (p1, q1)) = (vdpf2_eval_full(&g, &k0), vdpf2_eval_full(&g, &k1));
        let dom = 1 << bits;
        for m in 0..2 {
            for x in 0..dom {
                assert_eq!(fp61_add(p0[m * dom + x], p1[m * dom + x]), if x == alpha { bp[m] } else { 0 });
                assert_eq!(m61_add(q0[m * dom + x], q1[m * dom + x]), if x == alpha_q { bq[m] } else { 0 });
            }
        }
    }

    /// `from_cw_bytes` refuses a plane-`q` leaf word that is not reduced modulo `m61` (`m61` itself), a plane-`p` word
    /// at `p61`, a plane shape of the wrong length and a root seed with its control bit set.
    #[test]
    fn vdpf2_from_cw_bytes_refuses_unreduced_words_and_wrong_shapes() {
        let g = AesGgm::new();
        let (bp, bq) = payloads(2, 4);
        let (k0, _) = vdpf2_gen(&g, 6, 3, 17, &bp, &bq, [3; 16], [4; 16]);
        let cw = k0.cw_bytes();
        assert!(Vdpf2Key::from_cw_bytes(6, 3, 2, 2, 0, k0.root_seed, &cw).is_some());
        let last = cw.len() - 8;
        let mut bad = cw.clone();
        bad[last..].copy_from_slice(&M61.to_le_bytes());
        assert!(Vdpf2Key::from_cw_bytes(6, 3, 2, 2, 0, k0.root_seed, &bad).is_none());
        let first_p = 8 + 16 * 3;
        let mut bad = cw.clone();
        bad[first_p..first_p + 8].copy_from_slice(&P61.to_le_bytes());
        assert!(Vdpf2Key::from_cw_bytes(6, 3, 2, 2, 0, k0.root_seed, &bad).is_none());
        assert!(Vdpf2Key::from_cw_bytes(6, 3, 2, 3, 0, k0.root_seed, &cw).is_none());
        let mut seed = k0.root_seed;
        seed[0] |= 1;
        assert!(Vdpf2Key::from_cw_bytes(6, 3, 2, 2, 0, seed, &cw).is_none());
    }
}
