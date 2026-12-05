//! Vector-payload distributed point function over `Z_{2^64}` on the fixed-key AES GGM tree of
//! [`dark_nonlin::aes_ggm`].
//!
//! The two keys share `f(x) = beta * [x == alpha]` for `x in [0, 2^n)` and `beta in Z_{2^64}^L`. The tree is the
//! BGI16 one of `aes_ggm` (MMO children under the public keys `K_L`, `K_R`, control bit = low bit of each
//! child, one seed correction and two control-bit corrections per level) with early termination at
//! [`LEAF_SLOTS`] points per leaf. A leaf seed `s` expands to `LEAF_SLOTS * L` words: block `i` is
//! `AES_{K_V}(s xor ctr(i)) xor (s xor ctr(i))` and gives words `2i` (low 64 bits) and `2i + 1` (high 64 bits).
//! Party `p` outputs `(-1)^p (w + t * cw)` with wrapping arithmetic.
//!
//! The ring is `Z_{2^64}` rather than `Fp61` (as in `aes_ggm::vdpf_gen`) because the oblivious RAM rotates DPF
//! outputs by an opened shift `i - r mod 2^n`, which needs index shares in a ring that `2^n` divides.
//!
//! Evaluation is by aligned blocks ([`eval_subtree_into`]): a domain of `2^30` points is never materialised.

use dark_nonlin::aes_ggm::AesGgm;

pub const LEAF_BITS: usize = 3;
pub const LEAF_SLOTS: usize = 1 << LEAF_BITS;
/// `2 (n - 3)` control-bit corrections fit the 64-bit `t_cw`.
pub const MAX_DOMAIN_BITS: usize = LEAF_BITS + 32;

/// One party's key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpfKey {
    pub domain_bits: usize,
    pub payload_len: usize,
    pub party: u8,
    pub root_seed: [u8; 16],
    pub s_cw: Vec<[u8; 16]>,
    /// Bit `2 lvl` (left) and `2 lvl + 1` (right); zero at and above `2 depth`.
    pub t_cw: u64,
    /// `leaf_cw[slot * L + m]`.
    pub leaf_cw: Vec<u64>,
}

/// Why a serialized key was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeyError {
    Truncated,
    WrongDomain { got: usize, want: usize },
    WrongPayloadLen { got: usize, want: usize },
    DomainOutOfRange(usize),
    BadParty(u8),
    RootControlBitSet,
    /// A seed correction with its control bit set (honest corrections are XORs of control-bit-cleared seeds).
    SeedCorrectionControlBitSet,
    ControlBitsBeyondDepth,
    TrailingBytes,
}

impl DpfKey {
    pub fn depth(&self) -> usize {
        self.domain_bits - LEAF_BITS
    }

    #[inline(always)]
    pub fn t_cw(&self, lvl: usize) -> (bool, bool) {
        (((self.t_cw >> (2 * lvl)) & 1) != 0, ((self.t_cw >> (2 * lvl + 1)) & 1) != 0)
    }

    /// Serialized size: header 4, root seed 16, `t_cw` 8, `16 (n - 3)` seed corrections, `64 L` leaf corrections.
    pub fn wire_bytes(domain_bits: usize, payload_len: usize) -> usize {
        4 + 16 + 8 + 16 * (domain_bits - LEAF_BITS) + 8 * LEAF_SLOTS * payload_len
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::wire_bytes(self.domain_bits, self.payload_len));
        out.push(self.domain_bits as u8);
        out.extend_from_slice(&(self.payload_len as u16).to_le_bytes());
        out.push(self.party);
        out.extend_from_slice(&self.root_seed);
        out.extend_from_slice(&self.t_cw.to_le_bytes());
        for cw in &self.s_cw {
            out.extend_from_slice(cw);
        }
        for w in &self.leaf_cw {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Parse a key for a memory of `2^want_domain_bits` records and payload length `want_payload_len`.
    pub fn from_bytes(b: &[u8], want_domain_bits: usize, want_payload_len: usize) -> Result<Self, KeyError> {
        if b.len() < 4 {
            return Err(KeyError::Truncated);
        }
        let domain_bits = b[0] as usize;
        let payload_len = u16::from_le_bytes([b[1], b[2]]) as usize;
        let party = b[3];
        if domain_bits != want_domain_bits {
            return Err(KeyError::WrongDomain { got: domain_bits, want: want_domain_bits });
        }
        if !(LEAF_BITS..=MAX_DOMAIN_BITS).contains(&domain_bits) {
            return Err(KeyError::DomainOutOfRange(domain_bits));
        }
        if payload_len != want_payload_len || payload_len == 0 {
            return Err(KeyError::WrongPayloadLen { got: payload_len, want: want_payload_len });
        }
        if party > 1 {
            return Err(KeyError::BadParty(party));
        }
        let need = Self::wire_bytes(domain_bits, payload_len);
        if b.len() < need {
            return Err(KeyError::Truncated);
        }
        if b.len() > need {
            return Err(KeyError::TrailingBytes);
        }
        let root_seed: [u8; 16] = b[4..20].try_into().unwrap();
        if root_seed[0] & 1 != 0 {
            return Err(KeyError::RootControlBitSet);
        }
        let t_cw = u64::from_le_bytes(b[20..28].try_into().unwrap());
        let depth = domain_bits - LEAF_BITS;
        if t_cw.checked_shr(2 * depth as u32).unwrap_or(0) != 0 {
            return Err(KeyError::ControlBitsBeyondDepth);
        }
        let mut off = 28;
        let s_cw: Vec<[u8; 16]> = (0..depth)
            .map(|_| {
                let c: [u8; 16] = b[off..off + 16].try_into().unwrap();
                off += 16;
                c
            })
            .collect();
        if s_cw.iter().any(|c| c[0] & 1 != 0) {
            return Err(KeyError::SeedCorrectionControlBitSet);
        }
        let leaf_cw = (0..LEAF_SLOTS * payload_len)
            .map(|_| {
                let w = u64::from_le_bytes(b[off..off + 8].try_into().unwrap());
                off += 8;
                w
            })
            .collect();
        Ok(Self { domain_bits, payload_len, party, root_seed, s_cw, t_cw, leaf_cw })
    }
}

#[inline(always)]
fn split_t(mut s: [u8; 16]) -> ([u8; 16], bool) {
    let t = (s[0] & 1) != 0;
    s[0] &= 0xfe;
    (s, t)
}

#[inline(always)]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    (u128::from_ne_bytes(*a) ^ u128::from_ne_bytes(*b)).to_ne_bytes()
}

/// AES blocks per leaf for payload length `l`.
#[inline]
pub fn leaf_blocks(l: usize) -> usize {
    (LEAF_SLOTS * l).div_ceil(2)
}

#[inline(always)]
pub(crate) fn ctr_block(seed: &[u8; 16], i: usize) -> [u8; 16] {
    let mut b = *seed;
    let c = (i as u32).to_le_bytes();
    for j in 0..4 {
        b[12 + j] ^= c[j];
    }
    b
}

/// Words of one leaf seed (`LEAF_SLOTS * l` of them).
fn leaf_words(g: &AesGgm, seed: &[u8; 16], l: usize, tmp: &mut Vec<[u8; 16]>, blk: &mut Vec<[u8; 16]>) -> Vec<u64> {
    let nb = leaf_blocks(l);
    blk.clear();
    blk.extend((0..nb).map(|i| ctr_block(seed, i)));
    g.leaf.mmo_blocks(blk, tmp);
    let mut w = Vec::with_capacity(2 * nb);
    for b in blk.iter() {
        let v = u128::from_le_bytes(*b);
        w.push(v as u64);
        w.push((v >> 64) as u64);
    }
    w.truncate(LEAF_SLOTS * l);
    w
}

/// Dealer key generation for `beta * [x == alpha]` on `[0, 2^domain_bits)`.
pub fn gen(g: &AesGgm, domain_bits: usize, alpha: u64, beta: &[u64], seed0: [u8; 16], seed1: [u8; 16]) -> (DpfKey, DpfKey) {
    assert!((LEAF_BITS..=MAX_DOMAIN_BITS).contains(&domain_bits), "domain_bits {domain_bits}");
    assert!(alpha >> domain_bits == 0, "alpha {alpha} outside 2^{domain_bits}");
    assert!(!beta.is_empty());
    let l = beta.len();
    let depth = domain_bits - LEAF_BITS;
    let (r0, _) = split_t(seed0);
    let (r1, _) = split_t(seed1);
    let (mut s0, mut s1, mut t0, mut t1) = (r0, r1, false, true);
    let mut s_cw = Vec::with_capacity(depth);
    let mut t_cw = 0u64;
    for lvl in 0..depth {
        let bit = (alpha >> (domain_bits - 1 - lvl)) & 1 == 1;
        let (s0l, t0l, s0r, t0r) = g.children(&s0);
        let (s1l, t1l, s1r, t1r) = g.children(&s1);
        let cw_s = if bit { xor16(&s0l, &s1l) } else { xor16(&s0r, &s1r) };
        let (cw_tl, cw_tr) = (t0l ^ t1l ^ bit ^ true, t0r ^ t1r ^ bit);
        t_cw |= ((cw_tl as u64) << (2 * lvl)) | ((cw_tr as u64) << (2 * lvl + 1));
        s_cw.push(cw_s);
        let cw_tk = if bit { cw_tr } else { cw_tl };
        let (mut k0s, mut k0t) = if bit { (s0r, t0r) } else { (s0l, t0l) };
        let (mut k1s, mut k1t) = if bit { (s1r, t1r) } else { (s1l, t1l) };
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
    debug_assert!(t0 ^ t1);
    let (mut tmp, mut blk) = (Vec::new(), Vec::new());
    let w0 = leaf_words(g, &s0, l, &mut tmp, &mut blk);
    let w1 = leaf_words(g, &s1, l, &mut tmp, &mut blk);
    let low = (alpha as usize) & (LEAF_SLOTS - 1);
    let leaf_cw = (0..LEAF_SLOTS * l)
        .map(|idx| {
            let (slot, m) = (idx / l, idx % l);
            let target = if slot == low { beta[m] } else { 0 };
            // y0 + y1 = w0 - w1 + (t0 - t1) cw at the leaf on the path, with t0 - t1 = +-1.
            let d = target.wrapping_sub(w0[idx]).wrapping_add(w1[idx]);
            if t1 { d.wrapping_neg() } else { d }
        })
        .collect::<Vec<_>>();
    (
        DpfKey { domain_bits, payload_len: l, party: 0, root_seed: r0, s_cw: s_cw.clone(), t_cw, leaf_cw: leaf_cw.clone() },
        DpfKey { domain_bits, payload_len: l, party: 1, root_seed: r1, s_cw, t_cw, leaf_cw },
    )
}

/// Reusable buffers for block evaluation.
#[derive(Default, Debug)]
pub struct DpfScratch {
    seeds: Vec<[u8; 16]>,
    ts: Vec<bool>,
    nl: Vec<[u8; 16]>,
    nr: Vec<[u8; 16]>,
    blk: Vec<[u8; 16]>,
}

impl DpfScratch {
    pub fn new() -> Self {
        Self::default()
    }
}

/// Points per block of `sub_depth`.
#[inline]
pub fn block_points(sub_depth: usize) -> usize {
    1usize << (sub_depth + LEAF_BITS)
}

/// Evaluate the aligned block `x in [node * 2^(sub_depth + 3), (node + 1) * 2^(sub_depth + 3))`. Output is
/// component-major: `out[m * span + j]`, `span = 2^(sub_depth + 3)`.
pub fn eval_subtree_into(g: &AesGgm, key: &DpfKey, sub_depth: usize, node: usize, out: &mut [u64], sc: &mut DpfScratch) {
    let depth = key.depth();
    assert!(sub_depth <= depth, "sub_depth {sub_depth} > depth {depth}");
    let top = depth - sub_depth;
    assert!(top >= usize::BITS as usize || node >> top == 0, "node {node} not on level {top}");
    let (leaves, span, l) = (1usize << sub_depth, block_points(sub_depth), key.payload_len);
    assert_eq!(out.len(), span * l);
    let DpfScratch { seeds, ts, nl, nr, blk, .. } = sc;
    let (mut s, mut t) = (key.root_seed, key.party == 1);
    for lvl in 0..top {
        let bit = (node >> (top - 1 - lvl)) & 1 == 1;
        let (sl, tl, sr, tr) = g.children(&s);
        let (mut cs, mut ct) = if bit { (sr, tr) } else { (sl, tl) };
        if t {
            let (cwl, cwr) = key.t_cw(lvl);
            cs = xor16(&cs, &key.s_cw[lvl]);
            ct ^= if bit { cwr } else { cwl };
        }
        (s, t) = (cs, ct);
    }
    seeds.clear();
    seeds.push(s);
    ts.clear();
    ts.push(t);
    for lvl in top..depth {
        let (cwl, cwr) = key.t_cw(lvl);
        let cws = &key.s_cw[lvl];
        // MMO children `AES_K(s) xor s`: encrypt copies, then XOR the parent in the loop that reads it anyway
        // (no temporary copy and no separate XOR pass, unlike `AesGgm::expand`).
        nl.clear();
        nl.extend_from_slice(seeds);
        g.left.encrypt_blocks(nl);
        nr.clear();
        nr.extend_from_slice(seeds);
        g.right.encrypt_blocks(nr);
        let len = seeds.len();
        seeds.resize(2 * len, [0u8; 16]);
        ts.resize(2 * len, false);
        // Back to front: parent `i` is read before slots `2i`, `2i + 1` (both >= i) are written.
        for i in (0..len).rev() {
            let tp = ts[i];
            let par = u128::from_ne_bytes(seeds[i]);
            let (mut sl, mut tl) = split_t((u128::from_ne_bytes(nl[i]) ^ par).to_ne_bytes());
            let (mut sr, mut tr) = split_t((u128::from_ne_bytes(nr[i]) ^ par).to_ne_bytes());
            if tp {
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
    let nb = leaf_blocks(l);
    blk.clear();
    for seed in seeds.iter().take(leaves) {
        blk.extend((0..nb).map(|i| ctr_block(seed, i)));
    }
    g.leaf.encrypt_blocks(blk);
    let neg = key.party == 1;
    let nw = LEAF_SLOTS * l;
    for leaf in 0..leaves {
        let t = ts[leaf];
        let base = leaf * nb;
        for bi in 0..nb {
            // MMO feed-forward: the block's input is `seed xor ctr(bi)`.
            let v = u128::from_le_bytes(blk[base + bi]) ^ u128::from_le_bytes(ctr_block(&seeds[leaf], bi));
            for (half, idx) in [(v as u64, 2 * bi), ((v >> 64) as u64, 2 * bi + 1)] {
                if idx >= nw {
                    break;
                }
                let mut w = half;
                if t {
                    w = w.wrapping_add(key.leaf_cw[idx]);
                }
                let (slot, m) = (idx / l, idx % l);
                out[m * span + leaf * LEAF_SLOTS + slot] = if neg { w.wrapping_neg() } else { w };
            }
        }
    }
}

/// Full-domain evaluation, component-major (`out[m * 2^n + x]`). For tests and small domains.
pub fn eval_full(g: &AesGgm, key: &DpfKey) -> Vec<u64> {
    let mut out = vec![0u64; (1usize << key.domain_bits) * key.payload_len];
    eval_subtree_into(g, key, key.depth(), 0, &mut out, &mut DpfScratch::new());
    out
}

/// Evaluation at one point: `L` words.
pub fn eval_point(g: &AesGgm, key: &DpfKey, x: u64) -> Vec<u64> {
    assert!(x >> key.domain_bits == 0);
    let node = (x >> LEAF_BITS) as usize;
    let mut out = vec![0u64; LEAF_SLOTS * key.payload_len];
    eval_subtree_into(g, key, 0, node, &mut out, &mut DpfScratch::new());
    let slot = (x as usize) & (LEAF_SLOTS - 1);
    (0..key.payload_len).map(|m| out[m * LEAF_SLOTS + slot]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn recon_block(g: &AesGgm, k0: &DpfKey, k1: &DpfKey, sub: usize, node: usize) -> Vec<u64> {
        let n = block_points(sub) * k0.payload_len;
        let (mut a, mut b) = (vec![0u64; n], vec![0u64; n]);
        let mut sc = DpfScratch::new();
        eval_subtree_into(g, k0, sub, node, &mut a, &mut sc);
        eval_subtree_into(g, k1, sub, node, &mut b, &mut sc);
        a.iter().zip(&b).map(|(x, y)| x.wrapping_add(*y)).collect()
    }

    #[test]
    fn full_evaluation_reconstructs_point_function() {
        let g = AesGgm::new();
        for &(bits, l) in &[(3usize, 1usize), (4, 3), (9, 2), (12, 5)] {
            let dom = 1u64 << bits;
            for alpha in [0, 1, dom - 1, (dom * 5) / 7] {
                let beta: Vec<u64> = (0..l as u64).map(|m| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(m + 1 + alpha)).collect();
                let (k0, k1) = gen(&g, bits, alpha, &beta, [alpha as u8 ^ 0x11; 16], [bits as u8 ^ 0x77; 16]);
                let r = recon_block(&g, &k0, &k1, k0.depth(), 0);
                for m in 0..l {
                    for x in 0..dom {
                        let want = if x == alpha { beta[m] } else { 0 };
                        assert_eq!(r[m * dom as usize + x as usize], want, "bits {bits} alpha {alpha} m {m} x {x}");
                    }
                }
                for x in [0, alpha, dom - 1] {
                    let s: Vec<u64> = eval_point(&g, &k0, x).iter().zip(eval_point(&g, &k1, x)).map(|(a, b)| a.wrapping_add(b)).collect();
                    assert_eq!(s, if x == alpha { beta.clone() } else { vec![0; l] });
                }
            }
        }
    }

    #[test]
    fn blocks_reconstruct_at_every_domain_up_to_max() {
        let g = AesGgm::new();
        let beta = [u64::MAX - 3, 1 << 63];
        for bits in LEAF_BITS..=MAX_DOMAIN_BITS {
            let depth = bits - LEAF_BITS;
            let sub = depth.min(3);
            let span = block_points(sub) as u64;
            let last = (1u64 << bits) - 1;
            for alpha in [0, last, 0xdead_beef_cafe_u64 & last] {
                let (k0, k1) = gen(&g, bits, alpha, &beta, [3; 16], [bits as u8; 16]);
                let nodes = (1u64 << (depth - sub)) - 1;
                let home = alpha / span;
                for node in [home, home ^ 1, nodes - home] {
                    if node > nodes {
                        continue;
                    }
                    let r = recon_block(&g, &k0, &k1, sub, node as usize);
                    for m in 0..2 {
                        for j in 0..span {
                            let want = if node * span + j == alpha { beta[m] } else { 0 };
                            assert_eq!(r[m * span as usize + j as usize], want, "bits {bits} alpha {alpha} node {node}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn key_bytes_round_trip() {
        let g = AesGgm::new();
        let (k0, k1) = gen(&g, 17, 1234, &[5, 6, 7], [1; 16], [2; 16]);
        for k in [k0, k1] {
            let b = k.to_bytes();
            assert_eq!(b.len(), DpfKey::wire_bytes(17, 3));
            assert_eq!(DpfKey::from_bytes(&b, 17, 3).unwrap(), k);
        }
    }

    #[test]
    fn rejects_dpf_key_for_wrong_domain() {
        let g = AesGgm::new();
        let (k0, _) = gen(&g, 17, 1234, &[5], [1; 16], [2; 16]);
        let b = k0.to_bytes();
        assert_eq!(DpfKey::from_bytes(&b, 18, 1), Err(KeyError::WrongDomain { got: 17, want: 18 }));
        assert_eq!(DpfKey::from_bytes(&b, 17, 2), Err(KeyError::WrongPayloadLen { got: 1, want: 2 }));
        // Relabel the header to a larger domain: the length no longer matches the shape.
        let mut relabeled = b.clone();
        relabeled[0] = 18;
        assert_eq!(DpfKey::from_bytes(&relabeled, 18, 1), Err(KeyError::Truncated));
    }

    #[test]
    fn rejects_control_bit_correction_beyond_depth() {
        let g = AesGgm::new();
        let (k0, _) = gen(&g, 10, 77, &[4], [3; 16], [4; 16]);
        let mut b = k0.to_bytes();
        b[20 + 1] |= 1 << 6; // bit 14 = 2 * depth(7)
        assert_eq!(DpfKey::from_bytes(&b, 10, 1), Err(KeyError::ControlBitsBeyondDepth));
    }

    #[test]
    fn from_bytes_refuses_bad_party_root_bit_and_trailing_bytes() {
        let g = AesGgm::new();
        let (k0, _) = gen(&g, 9, 100, &[3], [1; 16], [2; 16]);
        let b = k0.to_bytes();
        let mut x = b.clone();
        x[3] = 2;
        assert_eq!(DpfKey::from_bytes(&x, 9, 1), Err(KeyError::BadParty(2)));
        let mut x = b.clone();
        x[4] |= 1;
        assert_eq!(DpfKey::from_bytes(&x, 9, 1), Err(KeyError::RootControlBitSet));
        let mut x = b.clone();
        x.push(0);
        assert_eq!(DpfKey::from_bytes(&x, 9, 1), Err(KeyError::TrailingBytes));
        assert_eq!(DpfKey::from_bytes(&b[..b.len() - 1], 9, 1), Err(KeyError::Truncated));
        let mut x = b.clone();
        x[28 + 16] |= 1; // second seed correction
        assert_eq!(DpfKey::from_bytes(&x, 9, 1), Err(KeyError::SeedCorrectionControlBitSet));
    }
}

