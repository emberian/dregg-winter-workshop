// SPDX-License-Identifier: Apache-2.0 OR MIT
// Arithmetic over the 54-bit ciphertext prime Q_STREAM = 2^54 - QC (needs common.glsl's mul128).
const uint64_t QS = 18014398508400641ul;
const uint64_t QC = 1081343ul;  // 2^54 - QS
const uint64_t M54 = (1ul << 54) - 1ul;
const uint64_t M27 = (1ul << 27) - 1ul;

// ---- Z_Q arithmetic (Q = 2^54 - QC) ----
uint64_t addq(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= QS ? s - QS : s; }

// m mod Q for m < 2^64.
uint64_t fold64(uint64_t m) {
    uint64_t t = (m >> 54) * QC + (m & M54);
    return t >= QS ? t - QS : t;
}

uint64_t signed_to_q(int64_t v) {
    bool neg = v < 0l;
    uint64_t r = fold64(neg ? uint64_t(-v) : uint64_t(v));
    return (neg && r != 0ul) ? QS - r : r;
}

// h 2^27 mod Q for h < Q.
uint64_t mulq27(uint64_t h) {
    uint64_t t = (h >> 27) * QC + ((h & M27) << 27);
    return t >= QS ? t - QS : t;
}

// a b mod Q for a, b < Q.
uint64_t mulq(uint64_t a, uint64_t b) {
    uint64_t hi, lo;
    mul128(a, b, hi, lo);
    uint64_t x1 = (hi << 10) | (lo >> 54);
    uint64_t x0 = lo & M54;
    uint64_t yh, yl;
    mul128(x1, QC, yh, yl);
    uint64_t t = (((yh << 10) | (yl >> 54)) * QC) + (yl & M54) + x0;
    [[unroll]] for (uint i = 0u; i < 3u; ++i) {
        t = t >= QS ? t - QS : t;
    }
    return t;
}

int64_t cen_q(uint64_t v) { return v > (QS >> 1) ? int64_t(v) - int64_t(QS) : int64_t(v); }

// Centered 27-bit limbs: c = lo + 2^27 hi, lo in [-2^26, 2^26).
void split_limbs(int64_t c, out int64_t lo, out int64_t hi) {
    int64_t half_w = 1l << 26;
    lo = int64_t(uint64_t(c + half_w) & M27) - half_w;
    hi = (c - lo) >> 27;
}
