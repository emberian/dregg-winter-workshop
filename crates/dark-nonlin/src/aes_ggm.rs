//! Fixed-key AES-128 GGM tree and a vector-payload distributed point function over `Fp61`.
//!
//! ## PRG
//! Three public AES-128 keys `K_L`, `K_R`, `K_V` are expanded once. A GGM node with seed `s` has children
//! `s_L = AES_{K_L}(s) xor s` and `s_R = AES_{K_R}(s) xor s` (Matyas–Meyer–Oseas, one block per child); the
//! control bit of a child is its least significant bit, which is then cleared, so every seed carries 127
//! bits. A leaf seed expands to `n` words `w_i = AES_{K_V}(s xor i) xor (s xor i)`, each reduced to `Fp61`
//! from 128 bits (bias `< 2^-67`). Security rests on fixed-key AES behaving as a correlation-robust hash on
//! these inputs (the standard assumption behind fixed-key-AES garbling and DPF libraries); the seeds are
//! secret, the keys are not.
//!
//! ## Back ends
//! - `aarch64` with the `aes` feature: `vaeseq_u8` / `vaesmcq_u8`, eight blocks interleaved per round.
//! - `x86_64` with `aes`: `_mm_aesenc_si128` / `_mm_aesenclast_si128`, eight blocks interleaved.
//! - Otherwise a portable constant-time implementation: the S-box is computed as `x^254` in `GF(2^8)` with
//!   mask-based multiplication (no table lookups indexed by secret data, no secret-dependent branches).
//!   The hardware path is chosen once by runtime detection and the three paths are tested against FIPS-197.
//!
//! ## Vector-payload DPF
//! [`vdpf_gen`] shares `f(x) = beta * [x == alpha]` for a payload vector `beta in Fp61^L` with the BGI16
//! structure of [`crate::dpf`] (early termination at `2^3` slots per leaf, one seed correction word per level,
//! two control-bit corrections per level, one leaf correction of `8 L` field elements). Key bytes:
//! `20 + 16 (n - 3) + 64 L`.

use crate::field61::{fp61_add, fp61_reduce128, fp61_sub, P61};

pub const VDPF_LEAF_BITS: usize = 3;
pub const VDPF_LEAF_SLOTS: usize = 1 << VDPF_LEAF_BITS;

// ------------------------------------------------------------------------------------------------------
// AES-128
// ------------------------------------------------------------------------------------------------------

/// Constant-time `GF(2^8)` multiplication modulo `x^8 + x^4 + x^3 + x + 1`.
#[inline(always)]
fn gmul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        p ^= a & 0u8.wrapping_sub(b & 1);
        let hi = a >> 7;
        a = (a << 1) ^ (0x1b & 0u8.wrapping_sub(hi));
        b >>= 1;
    }
    p
}

/// AES S-box without a table: inversion as `x^254` (`0 -> 0`), then the affine map.
#[inline(always)]
fn sbox_ct(x: u8) -> u8 {
    let x2 = gmul(x, x);
    let x3 = gmul(x2, x);
    let x6 = gmul(x3, x3);
    let x12 = gmul(x6, x6);
    let x15 = gmul(x12, x3);
    let x30 = gmul(x15, x15);
    let x60 = gmul(x30, x30);
    let x120 = gmul(x60, x60);
    let x240 = gmul(x120, x120);
    let inv = gmul(gmul(x240, x12), x2);
    inv ^ inv.rotate_left(1) ^ inv.rotate_left(2) ^ inv.rotate_left(3) ^ inv.rotate_left(4) ^ 0x63
}

#[inline(always)]
fn xtime(a: u8) -> u8 {
    (a << 1) ^ (0x1b & 0u8.wrapping_sub(a >> 7))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AesBackend {
    Aarch64Neon,
    X86AesNi,
    PortableConstTime,
}

/// Expanded AES-128 key.
#[derive(Clone, Debug)]
pub struct Aes128 {
    rk: [[u8; 16]; 11],
    backend: AesBackend,
}

fn detect_backend() -> AesBackend {
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("aes") {
            return AesBackend::Aarch64Neon;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("aes") && std::arch::is_x86_feature_detected!("sse2") {
            return AesBackend::X86AesNi;
        }
    }
    AesBackend::PortableConstTime
}

impl Aes128 {
    /// Key expansion (FIPS-197 §5.2) with the best back end available on this CPU.
    pub fn new(key: &[u8; 16]) -> Self {
        Self::with_backend(key, detect_backend())
    }

    /// Key expansion with an explicit back end (`PortableConstTime` is always available; asking for a
    /// hardware back end the CPU lacks falls back to it).
    pub fn with_backend(key: &[u8; 16], backend: AesBackend) -> Self {
        let backend = if backend == AesBackend::PortableConstTime || detect_backend() == backend { backend } else { AesBackend::PortableConstTime };
        let mut w = [[0u8; 4]; 44];
        for i in 0..4 {
            w[i].copy_from_slice(&key[4 * i..4 * i + 4]);
        }
        let mut rcon = 1u8;
        for i in 4..44 {
            let mut t = w[i - 1];
            if i % 4 == 0 {
                t = [sbox_ct(t[1]) ^ rcon, sbox_ct(t[2]), sbox_ct(t[3]), sbox_ct(t[0])];
                rcon = xtime(rcon);
            }
            w[i] = std::array::from_fn(|j| w[i - 4][j] ^ t[j]);
        }
        let rk = std::array::from_fn(|r| {
            let mut k = [0u8; 16];
            for c in 0..4 {
                k[4 * c..4 * c + 4].copy_from_slice(&w[4 * r + c]);
            }
            k
        });
        Self { rk, backend }
    }

    pub fn backend(&self) -> AesBackend {
        self.backend
    }

    /// Encrypt every block in place.
    pub fn encrypt_blocks(&self, blocks: &mut [[u8; 16]]) {
        match self.backend {
            #[cfg(target_arch = "aarch64")]
            AesBackend::Aarch64Neon => unsafe { enc_neon(&self.rk, blocks) },
            #[cfg(target_arch = "x86_64")]
            AesBackend::X86AesNi => unsafe { enc_aesni(&self.rk, blocks) },
            _ => {
                for b in blocks.iter_mut() {
                    *b = enc_portable(&self.rk, b);
                }
            }
        }
    }

    /// `AES_K(x) xor x` for every block (the MMO compression used by the GGM tree).
    #[inline]
    pub fn mmo_blocks(&self, blocks: &mut [[u8; 16]], tmp: &mut Vec<[u8; 16]>) {
        tmp.clear();
        tmp.extend_from_slice(blocks);
        self.encrypt_blocks(blocks);
        for (b, x) in blocks.iter_mut().zip(tmp.iter()) {
            *b = (u128::from_ne_bytes(*b) ^ u128::from_ne_bytes(*x)).to_ne_bytes();
        }
    }
}

fn enc_portable(rk: &[[u8; 16]; 11], input: &[u8; 16]) -> [u8; 16] {
    let mut s: [u8; 16] = std::array::from_fn(|i| input[i] ^ rk[0][i]);
    for round in 1..=10 {
        for b in s.iter_mut() {
            *b = sbox_ct(*b);
        }
        // ShiftRows: byte (r, c) sits at index r + 4c and moves to column c - r.
        let t = s;
        for c in 0..4 {
            for r in 0..4 {
                s[r + 4 * c] = t[r + 4 * ((c + r) % 4)];
            }
        }
        if round != 10 {
            for c in 0..4 {
                let col = [s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]];
                let all = col[0] ^ col[1] ^ col[2] ^ col[3];
                for r in 0..4 {
                    s[4 * c + r] = col[r] ^ all ^ xtime(col[r] ^ col[(r + 1) % 4]);
                }
            }
        }
        for i in 0..16 {
            s[i] ^= rk[round][i];
        }
    }
    s
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes,neon")]
unsafe fn enc_neon(rk: &[[u8; 16]; 11], blocks: &mut [[u8; 16]]) {
    use core::arch::aarch64::*;
    let k: [uint8x16_t; 11] = std::array::from_fn(|i| vld1q_u8(rk[i].as_ptr()));
    let mut chunks = blocks.chunks_exact_mut(8);
    for ch in &mut chunks {
        let mut s: [uint8x16_t; 8] = std::array::from_fn(|j| vld1q_u8(ch[j].as_ptr()));
        for kr in k.iter().take(9) {
            for sj in s.iter_mut() {
                *sj = vaesmcq_u8(vaeseq_u8(*sj, *kr));
            }
        }
        for (j, sj) in s.iter().enumerate() {
            vst1q_u8(ch[j].as_mut_ptr(), veorq_u8(vaeseq_u8(*sj, k[9]), k[10]));
        }
    }
    for b in chunks.into_remainder() {
        let mut s = vld1q_u8(b.as_ptr());
        for kr in k.iter().take(9) {
            s = vaesmcq_u8(vaeseq_u8(s, *kr));
        }
        vst1q_u8(b.as_mut_ptr(), veorq_u8(vaeseq_u8(s, k[9]), k[10]));
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "aes,sse2")]
unsafe fn enc_aesni(rk: &[[u8; 16]; 11], blocks: &mut [[u8; 16]]) {
    use core::arch::x86_64::*;
    let k: [__m128i; 11] = std::array::from_fn(|i| _mm_loadu_si128(rk[i].as_ptr() as *const __m128i));
    let mut chunks = blocks.chunks_exact_mut(8);
    for ch in &mut chunks {
        let mut s: [__m128i; 8] = std::array::from_fn(|j| _mm_xor_si128(_mm_loadu_si128(ch[j].as_ptr() as *const __m128i), k[0]));
        for kr in k.iter().take(10).skip(1) {
            for sj in s.iter_mut() {
                *sj = _mm_aesenc_si128(*sj, *kr);
            }
        }
        for (j, sj) in s.iter().enumerate() {
            _mm_storeu_si128(ch[j].as_mut_ptr() as *mut __m128i, _mm_aesenclast_si128(*sj, k[10]));
        }
    }
    for b in chunks.into_remainder() {
        let mut s = _mm_xor_si128(_mm_loadu_si128(b.as_ptr() as *const __m128i), k[0]);
        for kr in k.iter().take(10).skip(1) {
            s = _mm_aesenc_si128(s, *kr);
        }
        _mm_storeu_si128(b.as_mut_ptr() as *mut __m128i, _mm_aesenclast_si128(s, k[10]));
    }
}

// ------------------------------------------------------------------------------------------------------
// Fixed-key GGM PRG
// ------------------------------------------------------------------------------------------------------

/// Public fixed keys (ASCII labels; any fixed distinct keys serve, none is secret).
const KEY_L: [u8; 16] = *b"hfhss/vdpf/ggm-L";
const KEY_R: [u8; 16] = *b"hfhss/vdpf/ggm-R";
const KEY_V: [u8; 16] = *b"hfhss/vdpf/leafV";

/// The three expanded fixed keys.
#[derive(Clone, Debug)]
pub struct AesGgm {
    pub left: Aes128,
    pub right: Aes128,
    pub leaf: Aes128,
}

impl Default for AesGgm {
    fn default() -> Self {
        Self::new()
    }
}

impl AesGgm {
    pub fn new() -> Self {
        Self::with_backend(detect_backend())
    }

    pub fn with_backend(b: AesBackend) -> Self {
        Self { left: Aes128::with_backend(&KEY_L, b), right: Aes128::with_backend(&KEY_R, b), leaf: Aes128::with_backend(&KEY_V, b) }
    }

    pub fn backend(&self) -> AesBackend {
        self.left.backend()
    }

    /// Children `(s_L, t_L, s_R, t_R)` of every seed in `seeds`, written to `out_l` / `out_r`.
    pub fn expand(&self, seeds: &[[u8; 16]], out_l: &mut Vec<[u8; 16]>, out_r: &mut Vec<[u8; 16]>, tmp: &mut Vec<[u8; 16]>) {
        out_l.clear();
        out_l.extend_from_slice(seeds);
        out_r.clear();
        out_r.extend_from_slice(seeds);
        self.left.mmo_blocks(out_l, tmp);
        self.right.mmo_blocks(out_r, tmp);
    }

    /// Single-seed children with control bits split off.
    pub fn children(&self, s: &[u8; 16]) -> ([u8; 16], bool, [u8; 16], bool) {
        let (mut l, mut r) = ([*s], [*s]);
        let mut tmp = Vec::with_capacity(1);
        self.left.mmo_blocks(&mut l, &mut tmp);
        self.right.mmo_blocks(&mut r, &mut tmp);
        let (sl, tl) = split_t(l[0]);
        let (sr, tr) = split_t(r[0]);
        (sl, tl, sr, tr)
    }

    /// `n` `Fp61` words from a leaf seed: `AES_{K_V}(s xor i) xor (s xor i)` reduced from 128 bits.
    pub fn leaf_words(&self, s: &[u8; 16], out: &mut [u64], tmp: &mut Vec<[u8; 16]>, blk: &mut Vec<[u8; 16]>) {
        blk.clear();
        for i in 0..out.len() {
            let mut b = *s;
            let ctr = (i as u32).to_le_bytes();
            for j in 0..4 {
                b[12 + j] ^= ctr[j];
            }
            blk.push(b);
        }
        self.leaf.mmo_blocks(blk, tmp);
        for (o, b) in out.iter_mut().zip(blk.iter()) {
            *o = fp61_reduce128(u128::from_le_bytes(*b));
        }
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
    std::array::from_fn(|i| a[i] ^ b[i])
}

// ------------------------------------------------------------------------------------------------------
// Vector-payload DPF over Fp61
// ------------------------------------------------------------------------------------------------------

/// One party's key for `beta * [x == alpha]`, `beta in Fp61^L`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VdpfKey {
    pub domain_bits: usize,
    pub payload_len: usize,
    pub party: u8,
    pub root_seed: [u8; 16],
    pub s_cw: Vec<[u8; 16]>,
    pub t_cw_packed: u32,
    /// `leaf_cw[slot * L + m]`.
    pub leaf_cw: Vec<u64>,
}

impl VdpfKey {
    pub fn key_bytes(domain_bits: usize, payload_len: usize) -> usize {
        20 + 16 * (domain_bits - VDPF_LEAF_BITS) + 8 * VDPF_LEAF_SLOTS * payload_len
    }

    /// Correction words only (identical in both parties' keys): what the dealer sends to both evaluators.
    pub fn cw_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(4 + 16 * self.s_cw.len() + 8 * self.leaf_cw.len());
        out.extend_from_slice(&self.t_cw_packed.to_le_bytes());
        for cw in &self.s_cw {
            out.extend_from_slice(cw);
        }
        for &w in &self.leaf_cw {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Rebuild a key from a root seed and the dealer's correction words.
    pub fn from_cw_bytes(domain_bits: usize, payload_len: usize, party: u8, root_seed: [u8; 16], cw: &[u8]) -> Option<Self> {
        let depth = domain_bits.checked_sub(VDPF_LEAF_BITS)?;
        if cw.len() != 4 + 16 * depth + 8 * VDPF_LEAF_SLOTS * payload_len {
            return None;
        }
        let t_cw_packed = u32::from_le_bytes(cw[0..4].try_into().ok()?);
        let mut off = 4;
        let mut s_cw = Vec::with_capacity(depth);
        for _ in 0..depth {
            s_cw.push(cw[off..off + 16].try_into().ok()?);
            off += 16;
        }
        let mut leaf_cw = Vec::with_capacity(VDPF_LEAF_SLOTS * payload_len);
        for _ in 0..VDPF_LEAF_SLOTS * payload_len {
            let w = u64::from_le_bytes(cw[off..off + 8].try_into().ok()?);
            if w >= P61 {
                return None;
            }
            leaf_cw.push(w);
            off += 8;
        }
        Some(Self { domain_bits, payload_len, party, root_seed, s_cw, t_cw_packed, leaf_cw })
    }
}

/// Dealer: keys for `beta * [x == alpha]` on `x in [0, 2^domain_bits)`. Root seeds have their low bit cleared.
pub fn vdpf_gen(g: &AesGgm, domain_bits: usize, alpha: usize, beta: &[u64], seed0: [u8; 16], seed1: [u8; 16]) -> (VdpfKey, VdpfKey) {
    assert!((VDPF_LEAF_BITS..=20).contains(&domain_bits));
    assert!(alpha < (1usize << domain_bits));
    assert!(!beta.is_empty() && beta.iter().all(|&b| b < P61));
    let l = beta.len();
    let depth = domain_bits - VDPF_LEAF_BITS;
    let (r0, _) = split_t(seed0);
    let (r1, _) = split_t(seed1);
    let (mut s0, mut s1, mut t0, mut t1) = (r0, r1, false, true);
    let mut s_cw = Vec::with_capacity(depth);
    let mut t_cw_packed = 0u32;
    for lvl in 0..depth {
        let bit = ((alpha >> (domain_bits - 1 - lvl)) & 1) == 1;
        let (s0l, t0l, s0r, t0r) = g.children(&s0);
        let (s1l, t1l, s1r, t1r) = g.children(&s1);
        let cw_s = if bit { xor16(&s0l, &s1l) } else { xor16(&s0r, &s1r) };
        let (cw_tl, cw_tr) = (t0l ^ t1l ^ bit ^ true, t0r ^ t1r ^ bit);
        t_cw_packed |= ((cw_tl as u32) << (2 * lvl)) | ((cw_tr as u32) << (2 * lvl + 1));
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
        s0 = k0s;
        s1 = k1s;
        t0 = k0t;
        t1 = k1t;
    }
    let n = VDPF_LEAF_SLOTS * l;
    let (mut c0, mut c1) = (vec![0u64; n], vec![0u64; n]);
    let (mut tmp, mut blk) = (Vec::new(), Vec::new());
    g.leaf_words(&s0, &mut c0, &mut tmp, &mut blk);
    g.leaf_words(&s1, &mut c1, &mut tmp, &mut blk);
    let low = alpha & (VDPF_LEAF_SLOTS - 1);
    let leaf_cw: Vec<u64> = (0..n)
        .map(|idx| {
            let (slot, m) = (idx / l, idx % l);
            let target = if slot == low { beta[m] } else { 0 };
            let diff = fp61_add(fp61_sub(target, c0[idx]), c1[idx]);
            if t1 { fp61_sub(0, diff) } else { diff }
        })
        .collect();
    (
        VdpfKey { domain_bits, payload_len: l, party: 0, root_seed: r0, s_cw: s_cw.clone(), t_cw_packed, leaf_cw: leaf_cw.clone() },
        VdpfKey { domain_bits, payload_len: l, party: 1, root_seed: r1, s_cw, t_cw_packed, leaf_cw },
    )
}

/// Reusable buffers for [`vdpf_eval_full_into`].
#[derive(Default, Debug)]
pub struct VdpfScratch {
    seeds: Vec<[u8; 16]>,
    ts: Vec<bool>,
    nl: Vec<[u8; 16]>,
    nr: Vec<[u8; 16]>,
    tmp: Vec<[u8; 16]>,
    blk: Vec<[u8; 16]>,
    words: Vec<u64>,
}

impl VdpfScratch {
    pub fn new() -> Self {
        Self::default()
    }
}

/// Full-domain evaluation. Output layout is component-major: `out[m * 2^domain_bits + x]`.
pub fn vdpf_eval_full_into(g: &AesGgm, key: &VdpfKey, out: &mut [u64], sc: &mut VdpfScratch) {
    let depth = key.domain_bits - VDPF_LEAF_BITS;
    let (leaves, dom, l) = (1usize << depth, 1usize << key.domain_bits, key.payload_len);
    assert_eq!(out.len(), dom * l);
    let VdpfScratch { seeds, ts, nl, nr, tmp, blk, words } = sc;
    seeds.clear();
    seeds.push(key.root_seed);
    ts.clear();
    ts.push(key.party == 1);
    for lvl in 0..depth {
        let cwl = ((key.t_cw_packed >> (2 * lvl)) & 1) != 0;
        let cwr = ((key.t_cw_packed >> (2 * lvl + 1)) & 1) != 0;
        let cws = &key.s_cw[lvl];
        g.expand(seeds, nl, nr, tmp);
        let len = seeds.len();
        seeds.resize(2 * len, [0u8; 16]);
        ts.resize(2 * len, false);
        // Fill back to front so parent `i` is read before slots `2i`, `2i + 1` are overwritten.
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
    // All leaves in one AES batch: block `(leaf, i)` is `seed_leaf xor ctr(i)`, MMO-compressed.
    let n = VDPF_LEAF_SLOTS * l;
    blk.clear();
    for seed in seeds.iter().take(leaves) {
        for i in 0..n {
            let mut b = *seed;
            let ctr = (i as u32).to_le_bytes();
            for j in 0..4 {
                b[12 + j] ^= ctr[j];
            }
            blk.push(b);
        }
    }
    g.leaf.mmo_blocks(blk, tmp);
    words.clear();
    words.extend(blk.iter().map(|b| fp61_reduce128(u128::from_le_bytes(*b))));
    let is_p1 = key.party == 1;
    for leaf in 0..leaves {
        let t = ts[leaf];
        let w = &words[leaf * n..(leaf + 1) * n];
        for slot in 0..VDPF_LEAF_SLOTS {
            let x = leaf * VDPF_LEAF_SLOTS + slot;
            for m in 0..l {
                let idx = slot * l + m;
                let mut v = w[idx];
                if t {
                    v = fp61_add(v, key.leaf_cw[idx]);
                }
                out[m * dom + x] = if is_p1 { fp61_sub(0, v) } else { v };
            }
        }
    }
}

pub fn vdpf_eval_full(g: &AesGgm, key: &VdpfKey) -> Vec<u64> {
    let mut out = vec![0u64; (1usize << key.domain_bits) * key.payload_len];
    vdpf_eval_full_into(g, key, &mut out, &mut VdpfScratch::new());
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex16(s: &str) -> [u8; 16] {
        std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
    }

    #[test]
    fn aes128_fips197_vector_on_every_backend() {
        let key = hex16("000102030405060708090a0b0c0d0e0f");
        let pt = hex16("00112233445566778899aabbccddeeff");
        let ct = hex16("69c4e0d86a7b0430d8cdb78070b4c55a");
        let key2 = hex16("2b7e151628aed2a6abf7158809cf4f3c");
        let pt2 = hex16("3243f6a8885a308d313198a2e0370734");
        let ct2 = hex16("3925841d02dc09fbdc118597196a0b32");
        for be in [AesBackend::PortableConstTime, detect_backend()] {
            let a = Aes128::with_backend(&key, be);
            let mut blocks = vec![pt; 11];
            a.encrypt_blocks(&mut blocks);
            assert!(blocks.iter().all(|b| *b == ct), "{be:?}");
            let mut b2 = [pt2];
            Aes128::with_backend(&key2, be).encrypt_blocks(&mut b2);
            assert_eq!(b2[0], ct2, "{be:?}");
        }
    }

    #[test]
    fn hardware_and_portable_ggm_agree() {
        let (hw, sw) = (AesGgm::new(), AesGgm::with_backend(AesBackend::PortableConstTime));
        let mut s = [7u8; 16];
        for i in 0..64 {
            s[i % 16] ^= i as u8;
            assert_eq!(hw.children(&s), sw.children(&s));
        }
    }

    #[test]
    fn vdpf_reconstructs_vector_point_function() {
        let g = AesGgm::new();
        for &(bits, l) in &[(3usize, 1usize), (6, 4), (8, 3), (11, 2)] {
            for alpha in [0usize, 1, (1 << bits) - 1, (5 * 37) % (1 << bits)] {
                let beta: Vec<u64> = (0..l as u64).map(|m| fp61_reduce128((m as u128 + 3) * 0x1234_5678_9abc_def1)).collect();
                let (k0, k1) = vdpf_gen(&g, bits, alpha, &beta, [alpha as u8; 16], [0x80 ^ bits as u8; 16]);
                assert_eq!(k0.cw_bytes().len() + 16, VdpfKey::key_bytes(bits, l));
                let (o0, o1) = (vdpf_eval_full(&g, &k0), vdpf_eval_full(&g, &k1));
                let dom = 1 << bits;
                for m in 0..l {
                    for x in 0..dom {
                        let v = fp61_add(o0[m * dom + x], o1[m * dom + x]);
                        assert_eq!(v, if x == alpha { beta[m] } else { 0 }, "bits {bits} alpha {alpha} m {m} x {x}");
                    }
                }
                let k0b = VdpfKey::from_cw_bytes(bits, l, 0, k0.root_seed, &k0.cw_bytes()).unwrap();
                assert_eq!(k0b, k0);
            }
        }
    }
}
