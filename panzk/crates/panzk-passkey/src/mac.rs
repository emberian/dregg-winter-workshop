//! The MAC that links the passkey's binary half (on the `ZkSlab` spine) to its P-256 proof over `F_p`
//! (`lean/PanZk/Passkey/MacLink.lean`; Frigo and shelat, ePrint 2024/2010, Protocol 3.8).
//!
//! Both proofs commit the 768 bits P-256 reads (`x`, `y`, `e`, each 256 bits least significant
//! first: [`crate::binary_half::BinaryHalf::instance`]'s shared forms) and a 128-bit mask `b`. After
//! both commitments, `a_1 .. a_6 ∈ GF(2^128)` come from the link challenge; the prover reveals
//!
//! ```text
//!     m = sum_j a_j X_j + b,    X_j = bits 128 j .. 128 j + 127 of the shared bits
//! ```
//!
//! in `GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`, bit `i` the coefficient of `X^i`. Bit
//! `t` of `a_j X_j` is the XOR of the bits `k` of `X_j` for which bit `t` of `a_j X^k` is set, so
//! each bit of `m` is a `GF(2)`-linear form of committed bits ([`mac_forms`]), which the binary
//! half checks in its one batched linear sumcheck. Binding is `mac_change_one`, hiding `mac_hiding`.
//!
//! **Repetitions.** The link challenge is a Fiat-Shamir round of its own, and one MAC over
//! `GF(2^128)` lets a forger succeed with probability `2^-128` per query, short of the `2^-265`
//! per-round bound of the `Standard128` tier. So the link runs [`REPS`] independent MACs, each with its own six
//! challenges and its own 128-bit mask: different bits survive all of them with probability
//! `2^-128 REPS = 2^-384` per query (the repetitions' challenges are independent).

use dsig_binfield::clmul::clmul_u64;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};
use panzk_xorand::Lin;

/// Shared bits: `x`, `y`, `e`.
pub const SHARED_BITS: usize = 768;
/// Blocks of 128 bits.
pub const BLOCKS: usize = SHARED_BITS / 128;
/// Independent MACs.
pub const REPS: usize = 3;
/// Mask bits: one 128-bit mask per MAC.
pub const MASK_BITS: usize = 128 * REPS;

/// `a · X` in `GF(2^128)`.
fn mul_x(a: u128) -> u128 {
    let carry = a >> 127;
    (a << 1) ^ (carry * 0x87)
}

/// Constant-time product in `GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` via carryless
/// 64×64 multiplication (`clmul_u64`, Karatsuba) and branch-free reduction.
#[inline]
pub fn mul(a: u128, b: u128) -> u128 {
    let (a0, a1) = (a as u64, (a >> 64) as u64);
    let (b0, b1) = (b as u64, (b >> 64) as u64);
    let p0 = clmul_u64(a0, b0);
    let p2 = clmul_u64(a1, b1);
    let pm = clmul_u64(a0 ^ a1, b0 ^ b1) ^ p0 ^ p2;
    let lo = p0 ^ (pm << 64);
    let hi = p2 ^ (pm >> 64);
    let top = (hi >> 121) ^ (hi >> 126) ^ (hi >> 127);
    let red_top = top ^ (top << 1) ^ (top << 2) ^ (top << 7);
    lo ^ hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7) ^ red_top
}

/// The challenges from the link challenge, six per MAC, via 400-bit `TurboSHAKE256`
/// (`DOMAIN_IDEAL_ORACLE`) for full 128-bit QROM consistency.
pub fn challenges(link: &[u8]) -> [[u128; BLOCKS]; REPS] {
    let mut pre = Vec::with_capacity(28 + link.len());
    pre.extend_from_slice(b"panzk-passkey/mac/v2");
    pre.extend_from_slice(&(link.len() as u64).to_le_bytes());
    pre.extend_from_slice(link);
    let mut seed = [0u8; 50];
    turboshake256(&pre, DOMAIN_IDEAL_ORACLE, &mut seed);
    core::array::from_fn(|r| {
        core::array::from_fn(|j| {
            let mut buf = [0u8; 52];
            buf[..50].copy_from_slice(&seed);
            buf[50] = r as u8;
            buf[51] = j as u8;
            let mut out = [0u8; 16];
            turboshake256(&buf, DOMAIN_IDEAL_ORACLE, &mut out);
            u128::from_le_bytes(out)
        })
    })
}

/// The forms of every MAC's bits, MAC `r` bit `t` at `128 r + t`, with mask bits `128 r ..`.
pub fn all_forms(a: &[[u128; BLOCKS]; REPS], shared: &[Lin], mask: &[Lin]) -> Vec<Lin> {
    assert_eq!(mask.len(), MASK_BITS);
    a.iter().enumerate().flat_map(|(r, ar)| mac_forms(ar, shared, &mask[128 * r..128 * (r + 1)])).collect()
}

/// The words the linear coprocessor of a link absorbs before its batch weights: the link challenge,
/// then each revealed MAC.
pub fn link_header(link: &[u8; 40], macs: &[u128; REPS]) -> Vec<Vec<u64>> {
    let link = link.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    core::iter::once(link).chain(macs.iter().map(|&m| vec![m as u64, (m >> 64) as u64])).collect()
}

/// Every MAC's value, under the mask `b` (MAC `r`'s mask is `b[r]`).
pub fn all_macs(a: &[[u128; BLOCKS]; REPS], x: &[bool], b: &[u128; REPS]) -> [u128; REPS] {
    core::array::from_fn(|r| mac(&a[r], x, b[r]))
}

/// The 128 bits of `sum_j a_j X_j`, each as the XOR of the shared bits it selects, plus the
/// mask's bit `t`: bit `t` of the MAC as a form.
pub fn mac_forms(a: &[u128; BLOCKS], shared: &[Lin], mask: &[Lin]) -> Vec<Lin> {
    assert!(shared.len() == SHARED_BITS && mask.len() == 128, "768 shared bits and a 128-bit mask");
    let mut forms: Vec<Lin> = mask.to_vec();
    for (j, &aj) in a.iter().enumerate() {
        let mut p = aj;
        for k in 0..128 {
            let x = &shared[128 * j + k];
            for (t, f) in forms.iter_mut().enumerate() {
                if (p >> t) & 1 == 1 {
                    f.c ^= x.c;
                    f.ws.extend_from_slice(&x.ws);
                }
            }
            p = mul_x(p);
        }
    }
    forms
}

/// The MAC of the shared bits `x` (768, least significant first per number) under mask `b`.
pub fn mac(a: &[u128; BLOCKS], x: &[bool], b: u128) -> u128 {
    assert_eq!(x.len(), SHARED_BITS);
    a.iter().enumerate().fold(b, |acc, (j, &aj)| {
        let xj = (0..128).fold(0u128, |v, k| v | ((x[128 * j + k] as u128) << k));
        acc ^ mul(aj, xj)
    })
}

/// The shared bits of a key `(x, y)` and digest `e`, each a big-endian 32-byte number.
pub fn shared_bits(x: &[u8; 32], y: &[u8; 32], e: &[u8; 32]) -> Vec<bool> {
    [x, y, e].iter().flat_map(|n| (0..256).map(move |k| (n[31 - k / 8] >> (k % 8)) & 1 == 1)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `X^128 = X^7 + X^2 + X + 1`, and multiplication distributes.
    #[test]
    fn the_field_is_gf2_128() {
        let x127 = 1u128 << 127;
        assert_eq!(mul(x127, 2), 0x87);
        let (a, b, c) = (0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128, 0xdead_beef_u128 << 70, 0x55u128);
        assert_eq!(mul(a, b ^ c), mul(a, b) ^ mul(a, c));
        assert_eq!(mul(a, b), mul(b, a));
        assert_eq!(mul(mul(a, b), c), mul(a, mul(b, c)));
    }

    /// The forms evaluate to the MAC.
    #[test]
    fn the_forms_compute_the_mac() {
        let shared: Vec<Lin> = (0..SHARED_BITS as u32).map(|i| Lin { c: false, ws: vec![i] }).collect();
        let mask: Vec<Lin> = (0..128u32).map(|i| Lin { c: false, ws: vec![SHARED_BITS as u32 + i] }).collect();
        let a = challenges(b"some link challenge")[1];
        let forms = mac_forms(&a, &shared, &mask);
        let x: Vec<bool> = (0..SHARED_BITS).map(|i| (i * 7 + i / 5) % 3 == 0).collect();
        let b = 0x0f0f_1234_u128 << 40;
        let mut w = x.clone();
        w.extend((0..128).map(|i| (b >> i) & 1 == 1));
        let m = mac(&a, &x, b);
        assert!(forms.iter().enumerate().all(|(t, f)| f.eval(&w) == ((m >> t) & 1 == 1)));
    }
}
