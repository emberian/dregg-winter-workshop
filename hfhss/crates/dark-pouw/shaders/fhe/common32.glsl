// SPDX-License-Identifier: Apache-2.0 OR MIT
// Native 32-bit modular arithmetic for 30-bit C127 RNS primes (p < 2^30, p odd).
// Zero 64-bit integer emulation: every Montgomery product is 2 `umulExtended` instructions
// and every Shoup NTT butterfly is 1 `umulExtended` + 2 `u32` multiplies.
//
// Table buffer (`tab32`), one block per prime at offset `pb` (u32 units):
//   +0 p   +1 -p^{-1} mod 2^32   +2 2^64 mod p   +3,+4 n^{-1} and its 32-bit Shoup quotient
//   +8  .. +90   forward slot transform CRT leaf matrices (32-bit Montgomery): l1[2], l2[8], l6[72]
//   +90 .. +172  inverse slot transform, same layout
//   +176 .. +176+2n     forward twiddles (w, floor(w 2^32 / p))
//   +176+2n .. +176+4n  inverse twiddles

#define TAB32_P 0u
#define TAB32_MU 1u
#define TAB32_R2 2u
#define TAB32_NINV 3u
#define TAB32_SLOT_FWD 8u
#define TAB32_SLOT_INV 90u
#define TAB32_TW 176u

// (hi 2^32 + lo) 2^-32 mod p, canonical in [0, p), for hi < p < 2^30.
uint redc32(uint hi, uint lo, uint p, uint mu) {
    uint m = lo * mu;
    uint mh, ml;
    umulExtended(m, p, mh, ml);
    uint u = hi + mh + (lo != 0u ? 1u : 0u);
    return u >= p ? u - p : u;
}

uint montmul32(uint a, uint b, uint p, uint mu) {
    uint hi, lo;
    umulExtended(a, b, hi, lo);
    return redc32(hi, lo, p, mu);
}

// x w mod p in [0, 2p) for any x < 2^32, with ws = floor(w 2^32 / p) (Shoup 32-bit).
uint mul_lazy32(uint x, uint w, uint ws, uint p) {
    uint q, ql;
    umulExtended(x, ws, q, ql);
    return x * w - q * p;
}

void mac64(inout uint hi, inout uint lo, uint a, uint b) {
    uint ph, pl;
    umulExtended(a, b, ph, pl);
    uint prev = lo;
    lo += pl;
    hi += ph + (lo < prev ? 1u : 0u);
}

uint addmod32(uint a, uint b, uint p) {
    uint s = a + b;
    return s >= p ? s - p : s;
}

uint submod32(uint a, uint b, uint p) {
    return a >= b ? a - b : a + p - b;
}

#define LINEAR_ID32(gx, ls) ((gl_WorkGroupID.y * (gx) + gl_WorkGroupID.x) * (ls) + gl_LocalInvocationID.x)
