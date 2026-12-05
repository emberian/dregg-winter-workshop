// F_p, p = 2^61 - 2^54 + 1, canonical u64 residues; matches dsig_field::fp exactly.

const uint64_t FP_P = 0x1FC0000000000001ul;
const uint64_t FP_TWO_P = 0x3F80000000000002ul;
const uint64_t FP_MASK54 = 0x003FFFFFFFFFFFFFul;
const uint64_t FP_MASK61 = 0x1FFFFFFFFFFFFFFFul;
const uint64_t FP_INV_TWO = 0x0FE0000000000001ul;

// Fp::two_adic_generator(0..=54).
const uint64_t FP_TWO_ADIC_GEN[55] = uint64_t[55](
    0x0000000000000001ul, 0x1FC0000000000000ul, 0x1F3C9519FC8BC162ul, 0x0231AE626EE41E20ul,
    0x1993238FF0E221F4ul, 0x13BC775F252E1B44ul, 0x1B2332B33BB52956ul, 0x006A8B3DFE35EF79ul,
    0x02E099837A1A4971ul, 0x1A2A004F1A8874F6ul, 0x1DDAB8E767EEEA00ul, 0x073670CA81B2738Cul,
    0x079F5969E893AAD6ul, 0x0548FC3488D523A2ul, 0x066926BC1C19583Aul, 0x0FD964EDC00941D8ul,
    0x1487E7EB5D31D402ul, 0x1005BC694DC69A03ul, 0x130A2835FE4F9549ul, 0x103BCE218A7EC1E1ul,
    0x1DB5E70CD2079F91ul, 0x0C24ACC94FA93817ul, 0x15CC3AFCB33DBE1Ful, 0x10C1B4F1F89DB1B3ul,
    0x0EC3D5091B38211Dul, 0x11F9F9109E936C76ul, 0x03FDD30C3045AAAAul, 0x1543F0291BECB38Aul,
    0x05214CD96050DC40ul, 0x087289C720864F0Dul, 0x039EE219EE3A9F91ul, 0x16383F5FB494E82Cul,
    0x152AC01874117D11ul, 0x0D70EE0CD22B21A0ul, 0x02E8983F329BB16Eul, 0x0FBE0F3F8E47BA2Ful,
    0x0ABD3481A654BEA2ul, 0x07AA7A94BBE02D94ul, 0x1A84DAAB36D725FEul, 0x0EF1CB2F19C39B55ul,
    0x1004ADE5C95956A0ul, 0x07A6EA7FF404476Aul, 0x1621A633E5ADAFDEul, 0x0704A0074CD1A6E2ul,
    0x0649851694076DE3ul, 0x1AFD5DB452F9319Bul, 0x09A5CB52631E8BC2ul, 0x119CF71290EBB459ul,
    0x08B9A18C52D1F466ul, 0x0A7A6DEAEBFA0BD6ul, 0x0602BA9FBCCBE40Eul, 0x0A68D2C28E4922C7ul,
    0x11EBD9CDE604CBC0ul, 0x19D587B84EBE6C36ul, 0x0C326F940646601Aul
);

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

uint64_t fp_pow(uint64_t base, uint exp) {
    uint64_t acc = 1ul;
    uint e = exp;
    uint64_t b = base;
    while (e > 0u) {
        if ((e & 1u) != 0u) {
            acc = fp_mul(acc, b);
        }
        e >>= 1;
        if (e > 0u) {
            b = fp_mul(b, b);
        }
    }
    return acc;
}

// 128-bit accumulator add: (acc_hi, acc_lo) += (hi, lo).
void acc128_add(inout uint64_t acc_hi, inout uint64_t acc_lo, uint64_t hi, uint64_t lo) {
    uint64_t n = acc_lo + lo;
    acc_hi += hi + (n < lo ? 1ul : 0ul);
    acc_lo = n;
}

// 128-bit subtraction: (acc_hi, acc_lo) -= (hi, lo), assuming acc >= rhs.
void acc128_sub(inout uint64_t acc_hi, inout uint64_t acc_lo, uint64_t hi, uint64_t lo) {
    uint64_t borrow = acc_lo < lo ? 1ul : 0ul;
    acc_lo -= lo;
    acc_hi -= hi + borrow;
}

// 128-bit multiply by 5: 5 * z = (z << 2) + z, assuming 5 * z < 2^128.
void mul5_128(uint64_t hi, uint64_t lo, out uint64_t o_hi, out uint64_t o_lo) {
    uint64_t s_lo = lo << 2;
    uint64_t s_hi = (hi << 2) | (lo >> 62);
    o_lo = s_lo + lo;
    o_hi = s_hi + hi + (o_lo < s_lo ? 1ul : 0ul);
}
