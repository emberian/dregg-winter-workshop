// Products of two witness elements of the challenge field E (include/bx_width.glsl), one element
// per invocation (natural layout: limb c = uint64 word c), bit-identical to dsig_binfield::{ext,
// ext192}. RDNA2 has no carry-less multiply. Each of the Karatsuba GF(2^64) products (15 over five
// limbs, 6 over three) takes a 4-bit
// window table of one factor (16 x 64-bit entries in LDS, owned by one invocation: no barrier) and
// a Lopez-Dahab comb over the other factor's nibbles. Products are added unreduced (BX_L x 128
// bits) and reduced once (bx_reduce).
//
// The includer defines BX_LANES (its workgroup size) before including; invocation `slot` (its
// local index) owns one 16-entry table (8 KiB a 64-invocation workgroup), laid out entry-major so
// a subgroup's reads of one entry index spread over the LDS banks. A comb issues its 16 table
// reads before combining. Measured alone (field_bench, hbox AMDVLK) this one-slot, read-first
// form runs 1.60 G products/s; two slots alternating per point ran 1.02, one slot with each read
// waited for in turn 1.50.

#include "bx_width.glsl"

shared uint64_t bx_tab[16u * BX_LANES];

// Karatsuba points: point k is limb BX_PI[k] + limb BX_PJ[k] (one limb when equal); BX_TO[k]
// has bit c set when the point's product is a term of output coefficient c (Y^5 = Y^2 + 1, or
// Z^3 = Z + 1, folded).
#if BX_LIMBS == 5
#define BX_POINTS 15u
const uint BX_PI[15] = uint[15](0u, 1u, 2u, 3u, 4u, 0u, 0u, 0u, 0u, 1u, 1u, 1u, 2u, 2u, 3u);
const uint BX_PJ[15] = uint[15](0u, 1u, 2u, 3u, 4u, 1u, 2u, 3u, 4u, 2u, 3u, 4u, 3u, 4u, 4u);
const uint BX_TO[15] = uint[15](0x1Fu, 0x1Bu, 0x13u, 0x03u, 0x06u, 0x02u, 0x04u, 0x08u, 0x10u, 0x08u, 0x10u, 0x05u, 0x05u, 0x0Au, 0x14u);
#else
#define BX_POINTS 6u
const uint BX_PI[6] = uint[6](0u, 1u, 2u, 0u, 0u, 1u);
const uint BX_PJ[6] = uint[6](0u, 1u, 2u, 1u, 2u, 2u);
const uint BX_TO[6] = uint[6](0x7u, 0x5u, 0x1u, 0x2u, 0x4u, 0x3u);
#endif

struct BxAcc {
    uvec4 o[BX_L];
};

void bx_zero(out BxAcc acc) {
    [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
        acc.o[c] = uvec4(0u);
    }
}

uint64_t bx_point(uint64_t x[BX_L], uint k) {
    return BX_PI[k] == BX_PJ[k] ? x[BX_PI[k]] : x[BX_PI[k]] ^ x[BX_PJ[k]];
}

// Table of `a` (bits 0..60) in `slot`'s table; returns a's bits 61..63.
uint bx_build(uint slot, uint64_t a) {
    uint base = slot;
    uint64_t t1 = a & 0x1FFFFFFFFFFFFFFFul;
    uint64_t t2 = t1 << 1;
    uint64_t t4 = t1 << 2;
    uint64_t t8 = t1 << 3;
    uint64_t t3 = t1 ^ t2;
    uint64_t t5 = t4 ^ t1;
    uint64_t t6 = t4 ^ t2;
    uint64_t t7 = t4 ^ t3;
    bx_tab[base] = 0ul;
    bx_tab[base + 1u * BX_LANES] = t1;
    bx_tab[base + 2u * BX_LANES] = t2;
    bx_tab[base + 3u * BX_LANES] = t3;
    bx_tab[base + 4u * BX_LANES] = t4;
    bx_tab[base + 5u * BX_LANES] = t5;
    bx_tab[base + 6u * BX_LANES] = t6;
    bx_tab[base + 7u * BX_LANES] = t7;
    bx_tab[base + 8u * BX_LANES] = t8;
    bx_tab[base + 9u * BX_LANES] = t8 ^ t1;
    bx_tab[base + 10u * BX_LANES] = t8 ^ t2;
    bx_tab[base + 11u * BX_LANES] = t8 ^ t3;
    bx_tab[base + 12u * BX_LANES] = t8 ^ t4;
    bx_tab[base + 13u * BX_LANES] = t8 ^ t5;
    bx_tab[base + 14u * BX_LANES] = t8 ^ t6;
    bx_tab[base + 15u * BX_LANES] = t8 ^ t7;
    return uint(a >> 61);
}

// Unreduced 128-bit a b for the `a` whose table is `slot`'s and whose top bits are `top`.
uvec4 bx_comb(uint slot, uint top, uint64_t b) {
    uint base = slot;
    uint bl = uint(b);
    uint bh = uint(b >> 32);
    // All 16 table reads first (one wait for the lot), then the comb's shifts and adds.
    uvec2 tl[8], th[8];
    [[unroll]] for (int k = 0; k < 8; ++k) {
        tl[k] = unpackUint2x32(bx_tab[base + bitfieldExtract(bl, 4 * k, 4) * BX_LANES]);
        th[k] = unpackUint2x32(bx_tab[base + bitfieldExtract(bh, 4 * k, 4) * BX_LANES]);
    }
    uint d0 = tl[7].x, d1 = tl[7].y ^ th[7].x, d2 = th[7].y, d3 = 0u;
    [[unroll]] for (int k = 6; k >= 0; --k) {
        d3 = uint(packUint2x32(uvec2(d2, d3)) >> 28);
        d2 = uint(packUint2x32(uvec2(d1, d2)) >> 28);
        d1 = uint(packUint2x32(uvec2(d0, d1)) >> 28);
        d0 = (d0 << 4) ^ tl[k].x;
        d1 ^= tl[k].y ^ th[k].x;
        d2 ^= th[k].y;
    }
    // a's bits 61, 62, 63: b X^(61 + i).
    [[unroll]] for (uint i = 0u; i < 3u; ++i) {
        uint m = 0u - ((top >> i) & 1u);
        uint sh = 29u + i;
        d1 ^= (bl << sh) & m;
        d2 ^= uint(packUint2x32(uvec2(bl, bh)) >> (32u - sh)) & m;
        d3 ^= (bh >> (32u - sh)) & m;
    }
    return uvec4(d0, d1, d2, d3);
}

void bx_add_point(inout BxAcc acc, uint k, uvec4 p) {
    [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
        if (((BX_TO[k] >> c) & 1u) != 0u) {
            acc.o[c] ^= p;
        }
    }
}

// acc += a b.
void bx_mul_accum(uint slot, uint64_t a[BX_L], uint64_t b[BX_L], inout BxAcc acc) {
    [[unroll]] for (uint k = 0u; k < BX_POINTS; ++k) {
        uint top = bx_build(slot, bx_point(a, k));
        bx_add_point(acc, k, bx_comb(slot, top, bx_point(b, k)));
    }
}

// acc0 += a b0, acc1 += a b1: one table of each point of `a` for both.
void bx_mul_accum2(uint slot, uint64_t a[BX_L], uint64_t b0[BX_L], uint64_t b1[BX_L], inout BxAcc acc0, inout BxAcc acc1) {
    [[unroll]] for (uint k = 0u; k < BX_POINTS; ++k) {
        uint top = bx_build(slot, bx_point(a, k));
        bx_add_point(acc0, k, bx_comb(slot, top, bx_point(b0, k)));
        bx_add_point(acc1, k, bx_comb(slot, top, bx_point(b1, k)));
    }
}

// acc_i += a b_i for i < 3.
void bx_mul_accum3(
    uint slot, uint64_t a[BX_L], uint64_t b0[BX_L], uint64_t b1[BX_L], uint64_t b2[BX_L],
    inout BxAcc acc0, inout BxAcc acc1, inout BxAcc acc2
) {
    [[unroll]] for (uint k = 0u; k < BX_POINTS; ++k) {
        uint top = bx_build(slot, bx_point(a, k));
        bx_add_point(acc0, k, bx_comb(slot, top, bx_point(b0, k)));
        bx_add_point(acc1, k, bx_comb(slot, top, bx_point(b1, k)));
        bx_add_point(acc2, k, bx_comb(slot, top, bx_point(b2, k)));
    }
}

// `lo + X^64 hi` modulo X^64 + X^4 + X^3 + X + 1.
uint64_t bx_reduce128(uint64_t lo, uint64_t hi) {
    uint64_t mid = hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4);
    uint64_t ov = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    return lo ^ mid ^ ov ^ (ov << 1) ^ (ov << 3) ^ (ov << 4);
}

void bx_reduce(BxAcc acc, out uint64_t o[BX_L]) {
    [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
        uvec4 v = acc.o[c];
        o[c] = bx_reduce128(packUint2x32(v.xy), packUint2x32(v.zw));
    }
}

void bx_mul(uint slot, uint64_t a[BX_L], uint64_t b[BX_L], out uint64_t o[BX_L]) {
    BxAcc acc;
    bx_zero(acc);
    bx_mul_accum(slot, a, b, acc);
    bx_reduce(acc, o);
}
