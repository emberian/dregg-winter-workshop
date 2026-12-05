// E = F_p[X] / (X^5 - X - 5), bit-identical to dsig_field::ext5.

#include "fp61.glsl"

void ext5_add(uint64_t a[5], uint64_t b[5], out uint64_t o[5]) {
    [[unroll]] for (uint i = 0u; i < 5u; ++i) {
        o[i] = fp_add(a[i], b[i]);
    }
}

void ext5_sub(uint64_t a[5], uint64_t b[5], out uint64_t o[5]) {
    [[unroll]] for (uint i = 0u; i < 5u; ++i) {
        o[i] = fp_sub(a[i], b[i]);
    }
}

// Branchless a * FP_INV_TWO = a / 2 mod p for canonical a < p: an even a halves by the shift, an odd
// a takes (a + p) / 2 = (a >> 1) + (p + 1) / 2 with no multiply and no reduction. Bit-identical to
// ext5_mul_base(x, FP_INV_TWO, out) on canonical inputs.
uint64_t fp_half(uint64_t a) {
    return (a >> 1u) + (a & 1ul) * ((FP_P + 1ul) >> 1u);
}

void ext5_half(uint64_t a[5], out uint64_t o[5]) {
    [[unroll]] for (uint i = 0u; i < 5u; ++i) {
        o[i] = fp_half(a[i]);
    }
}

void ext5_mul_base(uint64_t a[5], uint64_t s, out uint64_t o[5]) {
    [[unroll]] for (uint i = 0u; i < 5u; ++i) {
        o[i] = fp_mul(a[i], s);
    }
}

// 15-product Karatsuba with X^5 = X + 5 fold on lazy u128 accumulators, matching ext5::mul_unreduced.
void ext5_mul(uint64_t a[5], uint64_t b[5], out uint64_t o[5]) {
    uint64_t dh[5], dl[5];
    [[unroll]] for (uint i = 0u; i < 5u; ++i) {
        mul_wide(a[i], b[i], dh[i], dl[i]);
    }
    const uint KI[10] = uint[10](0u, 0u, 0u, 0u, 1u, 1u, 1u, 2u, 2u, 3u);
    const uint KJ[10] = uint[10](1u, 2u, 3u, 4u, 2u, 3u, 4u, 3u, 4u, 4u);
    uint64_t kh[10], kl[10];
    [[unroll]] for (uint p = 0u; p < 10u; ++p) {
        uint i = KI[p];
        uint j = KJ[p];
        mul_wide(a[i] + a[j], b[i] + b[j], kh[p], kl[p]);
        acc128_sub(kh[p], kl[p], dh[i], dl[i]);
        acc128_sub(kh[p], kl[p], dh[j], dl[j]);
    }
    // c0..c8
    uint64_t ch[9], cl[9];
    ch[0] = dh[0]; cl[0] = dl[0];
    ch[1] = kh[0]; cl[1] = kl[0];
    ch[2] = kh[1]; cl[2] = kl[1]; acc128_add(ch[2], cl[2], dh[1], dl[1]);
    ch[3] = kh[2]; cl[3] = kl[2]; acc128_add(ch[3], cl[3], kh[4], kl[4]);
    ch[4] = kh[3]; cl[4] = kl[3]; acc128_add(ch[4], cl[4], kh[5], kl[5]); acc128_add(ch[4], cl[4], dh[2], dl[2]);
    ch[5] = kh[6]; cl[5] = kl[6]; acc128_add(ch[5], cl[5], kh[7], kl[7]);
    ch[6] = kh[8]; cl[6] = kl[8]; acc128_add(ch[6], cl[6], dh[3], dl[3]);
    ch[7] = kh[9]; cl[7] = kl[9];
    ch[8] = dh[4]; cl[8] = dl[4];

    uint64_t t5h, t5l;
    // [0] = c0 + 5*c5
    mul5_128(ch[5], cl[5], t5h, t5l);
    acc128_add(t5h, t5l, ch[0], cl[0]);
    o[0] = fp_reduce128(t5h, t5l);

    // [1] = c1 + c5 + 5*c6
    mul5_128(ch[6], cl[6], t5h, t5l);
    acc128_add(t5h, t5l, ch[1], cl[1]);
    acc128_add(t5h, t5l, ch[5], cl[5]);
    o[1] = fp_reduce128(t5h, t5l);

    // [2] = c2 + c6 + 5*c7
    mul5_128(ch[7], cl[7], t5h, t5l);
    acc128_add(t5h, t5l, ch[2], cl[2]);
    acc128_add(t5h, t5l, ch[6], cl[6]);
    o[2] = fp_reduce128(t5h, t5l);

    // [3] = c3 + c7 + 5*c8
    mul5_128(ch[8], cl[8], t5h, t5l);
    acc128_add(t5h, t5l, ch[3], cl[3]);
    acc128_add(t5h, t5l, ch[7], cl[7]);
    o[3] = fp_reduce128(t5h, t5l);

    // [4] = c4 + c8
    t5h = ch[4]; t5l = cl[4];
    acc128_add(t5h, t5l, ch[8], cl[8]);
    o[4] = fp_reduce128(t5h, t5l);
}
