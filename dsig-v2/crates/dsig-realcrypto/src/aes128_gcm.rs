//! FIPS 197 AES-128 and NIST SP 800-38D GCM.
//!
//! The S-box is derived from its definition (inversion in `GF(2^8) = GF(2)[x]/(x^8+x^4+x^3+x+1)`
//! followed by the affine map, FIPS 197 §5.1.1) rather than pasted, and every S-box evaluation
//! and every GHASH multiplication can be recorded: [`SboxEval`] rows are the witness of an
//! 8-bit lookup argument against the 256-row table [`sbox_table`], and [`GhashMul`] rows are
//! the witness of `GF(2^128)` products.
//!
//! This is the witness generator of [`crate::aes128_gcm_circuit`]. S-box lookups are indexed by
//! key-dependent bytes, so it does not belong where an attacker can time it.

use subtle::ConstantTimeEq;

/// `GF(2^8)` product modulo `x^8 + x^4 + x^3 + x + 1`.
pub fn gf256_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    while b != 0 {
        if b & 1 != 0 {
            p ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    p
}

/// FIPS 197 §5.1.1: `b = A * x^-1 + 0x63` (with `0^-1 = 0`).
const fn sbox_entry(x: u8) -> u8 {
    // x^254 = x^-1 by square-and-multiply, in a const-evaluable form.
    const fn mul(mut a: u8, mut b: u8) -> u8 {
        let mut p = 0u8;
        while b != 0 {
            if b & 1 != 0 {
                p ^= a;
            }
            let hi = a & 0x80;
            a <<= 1;
            if hi != 0 {
                a ^= 0x1b;
            }
            b >>= 1;
        }
        p
    }
    let mut inv = 1u8;
    let mut base = x;
    let mut e = 254u32;
    while e > 0 {
        if e & 1 != 0 {
            inv = mul(inv, base);
        }
        base = mul(base, base);
        e >>= 1;
    }
    inv ^ inv.rotate_left(1) ^ inv.rotate_left(2) ^ inv.rotate_left(3) ^ inv.rotate_left(4) ^ 0x63
}

const SBOX: [u8; 256] = {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        t[i] = sbox_entry(i as u8);
        i += 1;
    }
    t
};

/// The 256-row S-box table `(x, S(x))`.
pub fn sbox_table() -> &'static [u8; 256] {
    &SBOX
}

/// One S-box evaluation, in evaluation order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SboxEval {
    pub input: u8,
    pub output: u8,
}

/// One `GF(2^128)` product `x * h = z` in GCM bit order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GhashMul {
    pub x: u128,
    pub h: u128,
    pub z: u128,
}

/// Witness recorder; `None` fields record nothing.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    pub sbox: Vec<SboxEval>,
    pub ghash: Vec<GhashMul>,
}

fn sub(t: &mut Option<&mut Trace>, x: u8) -> u8 {
    let y = SBOX[x as usize];
    if let Some(t) = t {
        t.sbox.push(SboxEval { input: x, output: y });
    }
    y
}

/// FIPS 197 §5.2 key expansion: 11 round keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Aes128 {
    round_keys: [[u8; 16]; 11],
}

impl Aes128 {
    pub fn new(key: &[u8; 16]) -> Self {
        Self::new_traced(key, &mut None)
    }

    pub fn new_traced(key: &[u8; 16], tr: &mut Option<&mut Trace>) -> Self {
        let mut w = [[0u8; 4]; 44];
        for i in 0..4 {
            w[i].copy_from_slice(&key[4 * i..4 * i + 4]);
        }
        let mut rcon = 1u8;
        for i in 4..44 {
            let mut t = w[i - 1];
            if i % 4 == 0 {
                t.rotate_left(1);
                for b in &mut t {
                    *b = sub(tr, *b);
                }
                t[0] ^= rcon;
                rcon = gf256_mul(rcon, 2);
            }
            for j in 0..4 {
                w[i][j] = w[i - 4][j] ^ t[j];
            }
        }
        let mut round_keys = [[0u8; 16]; 11];
        for (r, rk) in round_keys.iter_mut().enumerate() {
            for c in 0..4 {
                rk[4 * c..4 * c + 4].copy_from_slice(&w[4 * r + c]);
            }
        }
        Self { round_keys }
    }

    pub fn round_keys(&self) -> &[[u8; 16]; 11] {
        &self.round_keys
    }

    pub fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        self.encrypt_block_traced(block, &mut None)
    }

    /// FIPS 197 §5.1 Cipher; the state is column-major (`s[r + 4c]`).
    pub fn encrypt_block_traced(&self, block: &[u8; 16], tr: &mut Option<&mut Trace>) -> [u8; 16] {
        let mut s = *block;
        xor16(&mut s, &self.round_keys[0]);
        for round in 1..=10 {
            for b in &mut s {
                *b = sub(tr, *b);
            }
            // ShiftRows: row r rotates left by r.
            let old = s;
            for r in 1..4 {
                for c in 0..4 {
                    s[r + 4 * c] = old[r + 4 * ((c + r) % 4)];
                }
            }
            if round != 10 {
                for c in 0..4 {
                    let col = [s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]];
                    for r in 0..4 {
                        s[4 * c + r] = gf256_mul(col[r], 2)
                            ^ gf256_mul(col[(r + 1) % 4], 3)
                            ^ col[(r + 2) % 4]
                            ^ col[(r + 3) % 4];
                    }
                }
            }
            xor16(&mut s, &self.round_keys[round]);
        }
        s
    }
}

fn xor16(a: &mut [u8; 16], b: &[u8; 16]) {
    for i in 0..16 {
        a[i] ^= b[i];
    }
}

/// SP 800-38D §6.3 Algorithm 1: `X * Y` in `GF(2^128)` with `R = 11100001 || 0^120`, bit 0
/// being the most significant bit of the big-endian `u128`.
pub fn gf128_mul(x: u128, y: u128) -> u128 {
    const R: u128 = 0xe1 << 120;
    let mut z = 0u128;
    let mut v = y;
    for i in 0..128 {
        if (x >> (127 - i)) & 1 == 1 {
            z ^= v;
        }
        v = if v & 1 == 1 { (v >> 1) ^ R } else { v >> 1 };
    }
    z
}

fn be(b: &[u8]) -> u128 {
    let mut a = [0u8; 16];
    a[..b.len()].copy_from_slice(b);
    u128::from_be_bytes(a)
}

/// SP 800-38D §6.4 GHASH over `A || 0* || C || 0* || [len(A)]64 || [len(C)]64`.
pub fn ghash(h: u128, aad: &[u8], ct: &[u8], tr: &mut Option<&mut Trace>) -> u128 {
    let mut y = 0u128;
    let mut absorb = |block: u128, tr: &mut Option<&mut Trace>| {
        let x = y ^ block;
        y = gf128_mul(x, h);
        if let Some(t) = tr {
            t.ghash.push(GhashMul { x, h, z: y });
        }
    };
    for c in aad.chunks(16) {
        absorb(be(c), tr);
    }
    for c in ct.chunks(16) {
        absorb(be(c), tr);
    }
    absorb(((aad.len() as u128 * 8) << 64) | (ct.len() as u128 * 8), tr);
    y
}

/// SP 800-38D §6.5 GCTR starting at counter block `icb` (32-bit big-endian increment).
fn gctr(aes: &Aes128, icb: [u8; 16], data: &[u8], tr: &mut Option<&mut Trace>) -> Vec<u8> {
    let mut cb = icb;
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        let ks = aes.encrypt_block_traced(&cb, tr);
        out.extend(chunk.iter().zip(ks.iter()).map(|(a, b)| a ^ b));
        let ctr = u32::from_be_bytes(cb[12..].try_into().expect("4 bytes")).wrapping_add(1);
        cb[12..].copy_from_slice(&ctr.to_be_bytes());
    }
    out
}

/// AES-128-GCM with a 96-bit IV (SP 800-38D §7.1, `J0 = IV || 0^31 || 1`).
#[derive(Clone, Debug)]
pub struct Aes128Gcm {
    aes: Aes128,
    h: u128,
}

pub const TAG_BYTES: usize = 16;

impl Aes128Gcm {
    pub fn new(key: &[u8; 16]) -> Self {
        let aes = Aes128::new(key);
        let h = u128::from_be_bytes(aes.encrypt_block(&[0; 16]));
        Self { aes, h }
    }

    pub fn hash_subkey(&self) -> u128 {
        self.h
    }

    fn j0(iv: &[u8; 12]) -> [u8; 16] {
        let mut j = [0u8; 16];
        j[..12].copy_from_slice(iv);
        j[15] = 1;
        j
    }

    fn inc32(mut cb: [u8; 16]) -> [u8; 16] {
        let ctr = u32::from_be_bytes(cb[12..].try_into().expect("4 bytes")).wrapping_add(1);
        cb[12..].copy_from_slice(&ctr.to_be_bytes());
        cb
    }

    fn tag(&self, iv: &[u8; 12], aad: &[u8], ct: &[u8], tr: &mut Option<&mut Trace>) -> [u8; 16] {
        let s = ghash(self.h, aad, ct, tr);
        let ek = self.aes.encrypt_block_traced(&Self::j0(iv), tr);
        (u128::from_be_bytes(ek) ^ s).to_be_bytes()
    }

    /// GCM-AE: returns `(C, T)`.
    pub fn seal(&self, iv: &[u8; 12], aad: &[u8], pt: &[u8]) -> (Vec<u8>, [u8; 16]) {
        let ct = gctr(&self.aes, Self::inc32(Self::j0(iv)), pt, &mut None);
        let tag = self.tag(iv, aad, &ct, &mut None);
        (ct, tag)
    }

    /// GCM-AD: `Some(P)` iff the tag verifies.
    pub fn open(&self, iv: &[u8; 12], aad: &[u8], ct: &[u8], tag: &[u8; 16]) -> Option<Vec<u8>> {
        self.open_traced(iv, aad, ct, tag, &mut None)
    }

    /// GCM-AD recording the witness of the whole check (tag S-box rows, GHASH products, then
    /// the keystream S-box rows).
    pub fn open_traced(
        &self,
        iv: &[u8; 12],
        aad: &[u8],
        ct: &[u8],
        tag: &[u8; 16],
        tr: &mut Option<&mut Trace>,
    ) -> Option<Vec<u8>> {
        let expect = self.tag(iv, aad, ct, tr);
        if !bool::from(expect.ct_eq(tag)) {
            return None;
        }
        Some(gctr(&self.aes, Self::inc32(Self::j0(iv)), ct, tr))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hex;

    #[test]
    fn sbox_matches_fips197_spot_values() {
        // FIPS 197 Figure 7.
        assert_eq!(SBOX[0x00], 0x63);
        assert_eq!(SBOX[0x53], 0xed);
        assert_eq!(SBOX[0xff], 0x16);
        assert_eq!(SBOX[0x10], 0xca);
        let mut seen = [false; 256];
        for &y in SBOX.iter() {
            seen[y as usize] = true;
        }
        assert!(seen.iter().all(|&s| s), "S-box is a permutation");
    }

    #[test]
    fn aes128_fips197_appendix_c1() {
        let key: [u8; 16] = hex("000102030405060708090a0b0c0d0e0f").try_into().expect("16");
        let pt: [u8; 16] = hex("00112233445566778899aabbccddeeff").try_into().expect("16");
        assert_eq!(Aes128::new(&key).encrypt_block(&pt).to_vec(), hex("69c4e0d86a7b0430d8cdb78070b4c55a"));
    }

    #[test]
    fn aes128_fips197_appendix_a1_last_round_key() {
        let key: [u8; 16] = hex("2b7e151628aed2a6abf7158809cf4f3c").try_into().expect("16");
        assert_eq!(Aes128::new(&key).round_keys()[10].to_vec(), hex("d014f9a8c9ee2589e13f0cc8b6630ca6"));
    }

    #[test]
    fn traced_lookups_are_all_table_rows() {
        let mut t = Trace::default();
        let gcm = Aes128Gcm::new(&[7; 16]);
        let (ct, tag) = gcm.seal(&[1; 12], b"hdr", b"a redacted TLS 1.3 record body");
        let pt = gcm.open_traced(&[1; 12], b"hdr", &ct, &tag, &mut Some(&mut t)).expect("opens");
        assert_eq!(pt, b"a redacted TLS 1.3 record body");
        // Tag block + 2 keystream blocks, 160 lookups each; 1 AAD + 2 CT + 1 length GHASH block.
        assert_eq!(t.sbox.len(), 3 * 160);
        assert_eq!(t.ghash.len(), 4);
        assert!(t.sbox.iter().all(|l| SBOX[l.input as usize] == l.output));
        assert!(t.ghash.iter().all(|m| gf128_mul(m.x, m.h) == m.z));
    }
}
