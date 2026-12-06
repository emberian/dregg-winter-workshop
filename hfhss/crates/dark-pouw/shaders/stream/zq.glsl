// SPDX-License-Identifier: Apache-2.0 OR MIT
// Arithmetic over the 58-bit Delta-aligned Proth prime Q_STREAM = 2^58 - QC (needs common.glsl's mul128).
const uint64_t QS = 288230373735792641ul;
const uint64_t QC = 2415919103ul;  // 2^58 - QS = 9 * 2^28 - 1
const uint64_t M58 = (1ul << 58) - 1ul;
const uint64_t M29 = (1ul << 29) - 1ul;

// ---- Z_Q arithmetic (Q = 2^58 - QC) ----
uint64_t addq(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= QS ? s - QS : s; }

// m mod Q for m < 2^64. Since m >> 58 <= 63, (m >> 58) * QC + M58 < QS + 64 * QC < 2 * QS.
uint64_t fold64(uint64_t m) {
    uint64_t t = (m >> 58) * QC + (m & M58);
    return t >= QS ? t - QS : t;
}

uint64_t signed_to_q(int64_t v) {
    bool neg = v < 0l;
    uint64_t r = fold64(neg ? uint64_t(-v) : uint64_t(v));
    return (neg && r != 0ul) ? QS - r : r;
}

// Exact h * 2^29 mod QS for h < QS.
uint64_t mulq29(uint64_t h) {
    uint64_t t = (h >> 29) * QC + ((h & M29) << 29); // < 2^61
    uint64_t t2 = (t >> 58) * QC + (t & M58);        // < 2 * QS
    return (t2 >= QS) ? (t2 - QS) : t2;
}

// Exact product a * b mod QS for a, b < QS (< 2^58 => prod < 2^116).
uint64_t mulq(uint64_t a, uint64_t b) {
    uint64_t hi, lo;
    mul128(a, b, hi, lo);
    uint64_t x1 = (hi << 6) | (lo >> 58);
    uint64_t x0 = lo & M58;
    uint64_t yh, yl;
    mul128(x1, QC, yh, yl);
    uint64_t y_hi = (yh << 6) | (yl >> 58);
    uint64_t t = y_hi * QC + (yl & M58) + x0; // max 6.41e18 < 2^63 (zero u64 overflow)
    uint64_t t2 = (t >> 58) * QC + (t & M58); // < 2 * QS
    return (t2 >= QS) ? (t2 - QS) : t2;
}

int64_t cen_q(uint64_t v) { return v > (QS >> 1) ? int64_t(v) - int64_t(QS) : int64_t(v); }

// Centered 29-bit limbs: c = lo + 2^29 hi, lo in [-2^28, 2^28).
void split_limbs(int64_t c, out int64_t lo, out int64_t hi) {
    int64_t half_w = 1l << 28;
    lo = int64_t(uint64_t(c + half_w) & M29) - half_w;
    hi = (c - lo) >> 29;
}
