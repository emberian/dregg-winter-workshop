// GF(2^320) = GF(2^64)[Y]/(Y^5 + Y^2 + 1) products of two witness elements, one element per
// invocation (natural layout: limb c = uint64 word c), bit-identical to dsig_binfield::ext.
// RDNA2 has no carry-less multiply. Each of the 15 Karatsuba-5 GF(2^64) products takes a 4-bit
// window table of one factor (16 x 64-bit entries in LDS, owned by one invocation: no barrier) and
// a Lopez-Dahab comb over the other factor's nibbles. Products are added unreduced (5 x 128 bits)
// and reduced once (bx_reduce).
//
// The includer defines BX_LANES (its workgroup size) before including; invocation `slot` (its
// local index) owns BX_SLOTS tables (default 1: 8 KiB a 64-invocation workgroup), laid out
// entry-major so a subgroup's loads of one entry index spread over the LDS banks. With two,
// successive points alternate tables so one table's build can overlap the other's comb, at twice
// the LDS and half the workgroups a compute unit holds; measured alone (field_bench) one slot is
// faster on both drivers (1.41 against 1.02 G products/s on AMDVLK, 1.24 against 1.03 on RADV).

#ifndef BX_SLOTS
#define BX_SLOTS 1u
#endif

shared uint64_t bx_tab[BX_SLOTS * 16u * BX_LANES];

// The comb's 8 nibble steps are unrolled unless the includer defines BX_COMB_LOOP (e.g. as
// [[dont_unroll]]) to bound code size in kernels with many products.
#ifndef BX_COMB_LOOP
#define BX_COMB_LOOP [[unroll]]
#endif

// Karatsuba-5 points: point k is limb BX_PI[k] + limb BX_PJ[k] (one limb when equal); BX_TO[k]
// has bit c set when the point's product is a term of output coefficient c (Y^5 = Y^2 + 1 folded).
const uint BX_PI[15] = uint[15](0u, 1u, 2u, 3u, 4u, 0u, 0u, 0u, 0u, 1u, 1u, 1u, 2u, 2u, 3u);
const uint BX_PJ[15] = uint[15](0u, 1u, 2u, 3u, 4u, 1u, 2u, 3u, 4u, 2u, 3u, 4u, 3u, 4u, 4u);
const uint BX_TO[15] = uint[15](0x1Fu, 0x1Bu, 0x13u, 0x03u, 0x06u, 0x02u, 0x04u, 0x08u, 0x10u, 0x08u, 0x10u, 0x05u, 0x05u, 0x0Au, 0x14u);

struct BxAcc {
    uvec4 o[5];
};

void bx_zero(out BxAcc acc) {
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        acc.o[c] = uvec4(0u);
    }
}

uint64_t bx_point(uint64_t x[5], uint k) {
    return BX_PI[k] == BX_PJ[k] ? x[BX_PI[k]] : x[BX_PI[k]] ^ x[BX_PJ[k]];
}

// Table of `a` (bits 0..60) in table `t` of `slot`; returns a's bits 61..63.
uint bx_build(uint t, uint slot, uint64_t a) {
    uint base = (16u * t) * BX_LANES + slot;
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

// Unreduced 128-bit a b for the `a` whose table is `t` of `slot` and whose top bits are `top`.
uvec4 bx_comb(uint t, uint slot, uint top, uint64_t b) {
    uint base = (16u * t) * BX_LANES + slot;
    uint bl = uint(b);
    uint bh = uint(b >> 32);
    uint d0 = 0u, d1 = 0u, d2 = 0u, d3 = 0u;
    BX_COMB_LOOP for (int k = 7; k >= 0; --k) {
        d3 = uint(packUint2x32(uvec2(d2, d3)) >> 28);
        d2 = uint(packUint2x32(uvec2(d1, d2)) >> 28);
        d1 = uint(packUint2x32(uvec2(d0, d1)) >> 28);
        d0 <<= 4;
        uvec2 tl = unpackUint2x32(bx_tab[base + bitfieldExtract(bl, 4 * k, 4) * BX_LANES]);
        uvec2 th = unpackUint2x32(bx_tab[base + bitfieldExtract(bh, 4 * k, 4) * BX_LANES]);
        d0 ^= tl.x;
        d1 ^= tl.y ^ th.x;
        d2 ^= th.y;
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
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        if (((BX_TO[k] >> c) & 1u) != 0u) {
            acc.o[c] ^= p;
        }
    }
}

// acc += a b.
void bx_mul_accum(uint slot, uint64_t a[5], uint64_t b[5], inout BxAcc acc) {
    [[unroll]] for (uint k = 0u; k < 15u; ++k) {
        uint top = bx_build(k % BX_SLOTS, slot, bx_point(a, k));
        bx_add_point(acc, k, bx_comb(k % BX_SLOTS, slot, top, bx_point(b, k)));
    }
}

// acc0 += a b0, acc1 += a b1: one table of each point of `a` for both.
void bx_mul_accum2(uint slot, uint64_t a[5], uint64_t b0[5], uint64_t b1[5], inout BxAcc acc0, inout BxAcc acc1) {
    [[unroll]] for (uint k = 0u; k < 15u; ++k) {
        uint top = bx_build(k % BX_SLOTS, slot, bx_point(a, k));
        bx_add_point(acc0, k, bx_comb(k % BX_SLOTS, slot, top, bx_point(b0, k)));
        bx_add_point(acc1, k, bx_comb(k % BX_SLOTS, slot, top, bx_point(b1, k)));
    }
}

// acc_i += a b_i for i < 3.
void bx_mul_accum3(
    uint slot, uint64_t a[5], uint64_t b0[5], uint64_t b1[5], uint64_t b2[5],
    inout BxAcc acc0, inout BxAcc acc1, inout BxAcc acc2
) {
    [[unroll]] for (uint k = 0u; k < 15u; ++k) {
        uint top = bx_build(k % BX_SLOTS, slot, bx_point(a, k));
        bx_add_point(acc0, k, bx_comb(k % BX_SLOTS, slot, top, bx_point(b0, k)));
        bx_add_point(acc1, k, bx_comb(k % BX_SLOTS, slot, top, bx_point(b1, k)));
        bx_add_point(acc2, k, bx_comb(k % BX_SLOTS, slot, top, bx_point(b2, k)));
    }
}

// `lo + X^64 hi` modulo X^64 + X^4 + X^3 + X + 1.
uint64_t bx_reduce128(uint64_t lo, uint64_t hi) {
    uint64_t mid = hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4);
    uint64_t ov = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    return lo ^ mid ^ ov ^ (ov << 1) ^ (ov << 3) ^ (ov << 4);
}

void bx_reduce(BxAcc acc, out uint64_t o[5]) {
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        uvec4 v = acc.o[c];
        o[c] = bx_reduce128(packUint2x32(v.xy), packUint2x32(v.zw));
    }
}

void bx_mul(uint slot, uint64_t a[5], uint64_t b[5], out uint64_t o[5]) {
    BxAcc acc;
    bx_zero(acc);
    bx_mul_accum(slot, a, b, acc);
    bx_reduce(acc, o);
}
