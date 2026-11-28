// F_p, p = 2^61 - 2^54 + 1, canonical u64 residues; matches dsig_field::fp exactly.

const uint64_t FP_P = 0x1FC0000000000001ul;
const uint64_t FP_TWO_P = 0x3F80000000000002ul;
const uint64_t FP_MASK54 = 0x003FFFFFFFFFFFFFul;
const uint64_t FP_MASK61 = 0x1FFFFFFFFFFFFFFFul;

// Full 64x64 -> 128 product as (hi, lo).
void mul_wide(uint64_t a, uint64_t b, out uint64_t hi, out uint64_t lo) {
    uint a0 = uint(a), a1 = uint(a >> 32);
    uint b0 = uint(b), b1 = uint(b >> 32);
    uint h00, l00, h01, l01, h10, l10, h11, l11;
    umulExtended(a0, b0, h00, l00);
    umulExtended(a0, b1, h01, l01);
    umulExtended(a1, b0, h10, l10);
    umulExtended(a1, b1, h11, l11);
    uint64_t p00 = (uint64_t(h00) << 32) | uint64_t(l00);
    uint64_t p01 = (uint64_t(h01) << 32) | uint64_t(l01);
    uint64_t p10 = (uint64_t(h10) << 32) | uint64_t(l10);
    uint64_t p11 = (uint64_t(h11) << 32) | uint64_t(l11);
    uint64_t mid = p01 + p10;
    uint64_t mid_carry = mid < p01 ? 1ul : 0ul;
    lo = p00 + (mid << 32);
    uint64_t lo_carry = lo < p00 ? 1ul : 0ul;
    hi = p11 + (mid >> 32) + (mid_carry << 32) + lo_carry;
}

// reduce122 of dsig_field::fp for x = hi * 2^64 + lo < 2^122.
uint64_t fp_reduce122(uint64_t hi, uint64_t lo) {
    uint64_t c0 = lo & FP_MASK54;
    uint64_t c1 = (lo >> 54) & 0x7ful;
    uint64_t u = (hi << 3) | (lo >> 61);
    uint64_t s = u + c1;
    uint64_t t1 = s + (s >> 7);
    uint64_t t2 = t1 + (t1 >> 14);
    uint64_t t3 = t2 + (t2 >> 28);
    uint64_t q_sub = (t3 + (t3 >> 56)) >> 7;
    uint64_t q = u + q_sub;
    uint64_t r = s + q_sub - (q_sub << 7);
    uint64_t z = (r << 54) + c0 + FP_TWO_P - q;
    if (z >= FP_TWO_P) { z -= FP_TWO_P; }
    if (z >= FP_TWO_P) { z -= FP_TWO_P; }
    if (z >= FP_P) { z -= FP_P; }
    return z;
}

// reduce128 of dsig_field::fp: fold 2^61 = 2^54 - 1 once, then reduce122.
uint64_t fp_reduce128(uint64_t hi, uint64_t lo) {
    // h = x >> 61 (up to 67 bits) as (h_hi, h_lo).
    uint64_t h_lo = (hi << 3) | (lo >> 61);
    uint64_t h_hi = hi >> 61;
    // y = (x & MASK61) + (h << 54) - h, a 128-bit value below 2^122.
    uint64_t s_lo = h_lo << 54;
    uint64_t s_hi = (h_hi << 54) | (h_lo >> 10);
    uint64_t base = lo & FP_MASK61;
    uint64_t y_lo = base + s_lo;
    uint64_t y_hi = s_hi + (y_lo < base ? 1ul : 0ul);
    uint64_t borrow = y_lo < h_lo ? 1ul : 0ul;
    y_lo = y_lo - h_lo;
    y_hi = y_hi - h_hi - borrow;
    return fp_reduce122(y_hi, y_lo);
}

uint64_t fp_mul(uint64_t a, uint64_t b) {
    uint64_t hi, lo;
    mul_wide(a, b, hi, lo);
    return fp_reduce122(hi, lo);
}

uint64_t fp_add(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return s >= FP_P ? s - FP_P : s;
}

uint64_t fp_sub(uint64_t a, uint64_t b) {
    return a >= b ? a - b : a + FP_P - b;
}

// 128-bit accumulator add: (acc_hi, acc_lo) += (hi, lo).
void acc128_add(inout uint64_t acc_hi, inout uint64_t acc_lo, uint64_t hi, uint64_t lo) {
    uint64_t n = acc_lo + lo;
    acc_hi += hi + (n < lo ? 1ul : 0ul);
    acc_lo = n;
}
