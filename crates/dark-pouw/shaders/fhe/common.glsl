// SPDX-License-Identifier: Apache-2.0 OR MIT
// 64-bit modular arithmetic for the C127 RNS primes (p < 2^55), shared by the fhe/*.comp kernels.
//
// Table buffer (`tab`), one block per prime at offset `pb` (u64 units):
//   +0 p   +1 -p^{-1} mod 2^64   +2 2^128 mod p   +3,+4 n^{-1} and its Shoup quotient
//   +8  .. +90   forward slot transform as CRT leaf matrices (Montgomery): l1[2], l2[2][2][2], l6[2][6][6]
//   +90 .. +172  inverse slot transform, same layout
//   +176 .. +176+2n     forward twiddles (w, w') = (w, floor(w 2^64 / p)) at index m + i
//   +176+2n .. +176+4n  inverse twiddles
#extension GL_ARB_gpu_shader_int64 : require

#define TAB_P 0u
#define TAB_MU 1u
#define TAB_R2 2u
#define TAB_NINV 3u
#define TAB_SLOT_FWD 8u
#define TAB_SLOT_INV 90u
#define TAB_TW 176u

uint64_t mulhi64(uint64_t a, uint64_t b) {
    uint a0 = uint(a), a1 = uint(a >> 32), b0 = uint(b), b1 = uint(b >> 32);
    uint l00, h00, l01, h01, l10, h10, l11, h11;
    umulExtended(a0, b0, h00, l00);
    umulExtended(a0, b1, h01, l01);
    umulExtended(a1, b0, h10, l10);
    umulExtended(a1, b1, h11, l11);
    uint64_t cross = uint64_t(h00) + uint64_t(l01) + uint64_t(l10);
    return ((uint64_t(h11) << 32) | uint64_t(l11)) + uint64_t(h01) + uint64_t(h10) + (cross >> 32);
}

// hi 2^64 + lo = a b.
void mul128(uint64_t a, uint64_t b, out uint64_t hi, out uint64_t lo) {
    uint a0 = uint(a), a1 = uint(a >> 32), b0 = uint(b), b1 = uint(b >> 32);
    uint l00, h00, l01, h01, l10, h10, l11, h11;
    umulExtended(a0, b0, h00, l00);
    umulExtended(a0, b1, h01, l01);
    umulExtended(a1, b0, h10, l10);
    umulExtended(a1, b1, h11, l11);
    uint64_t cross = uint64_t(h00) + uint64_t(l01) + uint64_t(l10);
    lo = (cross << 32) | uint64_t(l00);
    hi = ((uint64_t(h11) << 32) | uint64_t(l11)) + uint64_t(h01) + uint64_t(h10) + (cross >> 32);
}

// (hi, lo) += a b.
void mac128(inout uint64_t hi, inout uint64_t lo, uint64_t a, uint64_t b) {
    uint64_t ph, pl;
    mul128(a, b, ph, pl);
    lo += pl;
    hi += ph + (lo < pl ? 1ul : 0ul);
}

// x w mod p in [0, 2p) for any x < 2^64, with ws = floor(w 2^64 / p) (Shoup).
uint64_t mul_lazy(uint64_t x, uint64_t w, uint64_t ws, uint64_t p) {
    return x * w - mulhi64(x, ws) * p;
}

// Montgomery reduction of hi 2^64 + lo < p 2^64: canonical (hi 2^64 + lo) 2^-64 mod p.
uint64_t redc(uint64_t hi, uint64_t lo, uint64_t p, uint64_t mu) {
    uint64_t m = lo * mu;
    // lo + low64(m p) = 0 mod 2^64, so the carry out of the low word is [lo != 0].
    uint64_t u = hi + mulhi64(m, p) + (lo != 0ul ? 1ul : 0ul);
    return u >= p ? u - p : u;
}

uint64_t montmul(uint64_t a, uint64_t b, uint64_t p, uint64_t mu) {
    uint64_t hi, lo;
    mul128(a, b, hi, lo);
    return redc(hi, lo, p, mu);
}

uint64_t addmod(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return s >= p ? s - p : s;
}

uint64_t submod(uint64_t a, uint64_t b, uint64_t p) {
    return a >= b ? a - b : a + p - b;
}

// Montgomery residue mod p_i -> centered integer (sign, magnitude), magnitude <= p_i / 2.
void centered(uint64_t v, uint64_t pi, uint64_t mui, out bool neg, out uint64_t mag) {
    uint64_t r = redc(0ul, v, pi, mui);
    neg = r > (pi >> 1);
    mag = neg ? pi - r : r;
}

// Signed integer (sign, magnitude < 2^64 with mag r2 < p 2^64) -> Montgomery residue mod p.
uint64_t from_signed(bool neg, uint64_t mag, uint64_t p, uint64_t mu, uint64_t r2) {
    uint64_t m = montmul(mag, r2, p, mu);
    return (neg && m != 0ul) ? p - m : m;
}

// Linear invocation index of a 2-D dispatch with `gx` workgroups per row of `ls` invocations each.
#define LINEAR_ID(gx, ls) ((gl_WorkGroupID.y * (gx) + gl_WorkGroupID.x) * (ls) + gl_LocalInvocationID.x)
