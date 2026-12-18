// 32-invocation subgroup-bitsliced GF(2^64) = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) and
// BinExt = GF(2^64)[Y]/(Y^5 + Y^2 + 1), bit-identical to dsig_binfield::{gf64, ext}.
// 183 VALU + 10 ds_bpermute a rotation step, 32 steps a product (0.85-0.93 G GF(2^320) products/s
// on the RX 6750 XT); one element an invocation with LDS window tables (include/binext_tab.glsl,
// include/binext_ctab.glsl) runs 1.6 and 2.4 G/s and needs no transposes.
//
// Requires gl_SubgroupSize == 32 (enforced by VK_EXT_subgroup_size_control).
//
// Representation across a 32-invocation subgroup (lid = gl_SubgroupInvocationID in 0..31):
//   * Natural element layout: invocation `e` holds 32-bit half-limbs `(lo[0..4], hi[0..4])`
//     of element `e` (bit `b` of `lo[c]` is coeff of X^b, bit `b` of `hi[c]` is coeff of X^(32+b)).
//   * Bitsliced layout (after bs_transpose32 on all 10 words, 0 B LDS):
//     invocation `t` holds `lo[c]` = [bit t of elem 0..31] and `hi[c]` = [bit (32+t) of elem 0..31].

// 5-step in-register 32x32 bit-matrix transpose across 32 subgroup invocations (0 B LDS).
// Involution: bs_transpose32(bs_transpose32(x)) == x.
uint bs_transpose32(uint x) {
    uint lid = gl_SubgroupInvocationID;
    uint p;
    p = subgroupShuffleXor(((lid & 1u) == 0u) ? ((x >> 1u) & 0x55555555u) : (x & 0x55555555u), 1u);
    x = ((lid & 1u) == 0u) ? ((x & 0x55555555u) | (p << 1u)) : ((x & 0xAAAAAAAAu) | p);
    p = subgroupShuffleXor(((lid & 2u) == 0u) ? ((x >> 2u) & 0x33333333u) : (x & 0x33333333u), 2u);
    x = ((lid & 2u) == 0u) ? ((x & 0x33333333u) | (p << 2u)) : ((x & 0xCCCCCCCCu) | p);
    p = subgroupShuffleXor(((lid & 4u) == 0u) ? ((x >> 4u) & 0x0F0F0F0Fu) : (x & 0x0F0F0F0Fu), 4u);
    x = ((lid & 4u) == 0u) ? ((x & 0x0F0F0F0Fu) | (p << 4u)) : ((x & 0xF0F0F0F0u) | p);
    p = subgroupShuffleXor(((lid & 8u) == 0u) ? ((x >> 8u) & 0x00FF00FFu) : (x & 0x00FF00FFu), 8u);
    x = ((lid & 8u) == 0u) ? ((x & 0x00FF00FFu) | (p << 8u)) : ((x & 0xFF00FF00u) | p);
    p = subgroupShuffleXor(((lid & 16u) == 0u) ? (x >> 16u) : (x & 0x0000FFFFu), 16u);
    x = ((lid & 16u) == 0u) ? ((x & 0x0000FFFFu) | (p << 16u)) : ((x & 0xFFFF0000u) | p);
    return x;
}

void bs_transpose_binext(inout uint lo[5], inout uint hi[5]) {
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        lo[c] = bs_transpose32(lo[c]);
        hi[c] = bs_transpose32(hi[c]);
    }
}

// 15-AND Karatsuba over GF(2)[Y]/(Y^5 + Y^2 + 1) on one bit-slice plane, with diagonal
// cancellations folded into 5 limbs directly.
void bs_ext5_step(uint a[5], uint b[5], out uint o[5]) {
    uint d0 = a[0] & b[0];
    uint d1 = a[1] & b[1];
    uint d2 = a[2] & b[2];
    uint d3 = a[3] & b[3];
    uint d4 = a[4] & b[4];

    uint p01 = (a[0] ^ a[1]) & (b[0] ^ b[1]);
    uint p02 = (a[0] ^ a[2]) & (b[0] ^ b[2]);
    uint p03 = (a[0] ^ a[3]) & (b[0] ^ b[3]);
    uint p04 = (a[0] ^ a[4]) & (b[0] ^ b[4]);
    uint p12 = (a[1] ^ a[2]) & (b[1] ^ b[2]);
    uint p13 = (a[1] ^ a[3]) & (b[1] ^ b[3]);
    uint p14 = (a[1] ^ a[4]) & (b[1] ^ b[4]);
    uint p23 = (a[2] ^ a[3]) & (b[2] ^ b[3]);
    uint p24 = (a[2] ^ a[4]) & (b[2] ^ b[4]);
    uint p34 = (a[3] ^ a[4]) & (b[3] ^ b[4]);

    uint d01 = d0 ^ d1;
    uint d012 = d01 ^ d2;
    uint d0123 = d012 ^ d3;

    o[0] = p14 ^ p23 ^ d0123;
    o[1] = p01 ^ p24 ^ d0123 ^ d4;
    o[2] = p02 ^ p14 ^ p23 ^ p34 ^ d0 ^ d4;
    o[3] = p03 ^ p12 ^ p24 ^ d01;
    o[4] = p04 ^ p13 ^ p34 ^ d012;
}

void bs_accum_step(
    uint al[5], uint ah[5], uint bl[5], uint bh[5], uint lo_mask,
    inout uint acc0[5], inout uint acc1[5], inout uint acc2[5], inout uint acc3[5]
) {
    uint am[5], bm[5], tl[5], th[5], tm[5];
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        am[c] = al[c] ^ ah[c];
        bm[c] = bl[c] ^ bh[c];
    }
    bs_ext5_step(al, bl, tl);
    bs_ext5_step(ah, bh, th);
    bs_ext5_step(am, bm, tm);
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        uint mid = tm[c] ^ tl[c] ^ th[c];
        uint lo_l = tl[c] & lo_mask;
        uint md_l = mid & lo_mask;
        uint hi_l = th[c] & lo_mask;
        acc0[c] ^= lo_l;
        acc1[c] ^= (tl[c] ^ lo_l) ^ md_l;
        acc2[c] ^= (mid ^ md_l) ^ hi_l;
        acc3[c] ^= (th[c] ^ hi_l);
    }
}

// Accumulate unreduced 128-bit product of bitsliced BinExt `a * b` into `(acc0..acc3)[0..4]`.
void bs_binext_mul_accum(
    uint a_lo[5], uint a_hi[5],
    uint b_lo[5], uint b_hi[5],
    inout uint acc0[5], inout uint acc1[5], inout uint acc2[5], inout uint acc3[5]
) {
    uint lid = gl_SubgroupInvocationID;
    [[dont_unroll]] for (uint j = 0u; j < 32u; ++j) {
        uint src = (lid - j) & 31u;
        uint lo_mask = ~uint(int(lid - j) >> 31);
        uint al[5], ah[5], bl[5], bh[5];
        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            al[c] = subgroupShuffle(a_lo[c], src);
            ah[c] = subgroupShuffle(a_hi[c], src);
            bl[c] = subgroupShuffle(b_lo[c], j);
            bh[c] = subgroupShuffle(b_hi[c], j);
        }
        bs_accum_step(al, ah, bl, bh, lo_mask, acc0, acc1, acc2, acc3);
    }
}

// Accumulate unreduced 128-bit product of bitsliced `a` by uniform scalar `r = (r_lo[5], r_hi[5])`.
void bs_binext_mul_scalar_accum(
    uint a_lo[5], uint a_hi[5],
    uint r_lo[5], uint r_hi[5],
    inout uint acc0[5], inout uint acc1[5], inout uint acc2[5], inout uint acc3[5]
) {
    uint lid = gl_SubgroupInvocationID;
    [[dont_unroll]] for (uint j = 0u; j < 32u; ++j) {
        uint src = (lid - j) & 31u;
        uint lo_mask = ~uint(int(lid - j) >> 31);
        uint al[5], ah[5], bl[5], bh[5];
        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            al[c] = subgroupShuffle(a_lo[c], src);
            ah[c] = subgroupShuffle(a_hi[c], src);
            bl[c] = 0u - ((r_lo[c] >> j) & 1u);
            bh[c] = 0u - ((r_hi[c] >> j) & 1u);
        }
        bs_accum_step(al, ah, bl, bh, lo_mask, acc0, acc1, acc2, acc3);
    }
}

// Lean-VGPR shared-rotation degree-2 pair_products accumulation for 32 bitsliced pairs:
//   c0 += w0 * m0,  c1 += w1 * m1,  c2 += (w0 ^ w1) * (m0 ^ m1).
// Shares rotations of w0 and w1 across all three products (saving 1/3 of shuffles) while
// keeping live temporaries minimal so the register allocator stays well under spill limits.
void bs_binext_pair_products_accum(
    uint w0_lo[5], uint w0_hi[5],
    uint w1_lo[5], uint w1_hi[5],
    uint m0_lo[5], uint m0_hi[5],
    uint m1_lo[5], uint m1_hi[5],
    inout uint c0_0[5], inout uint c0_1[5], inout uint c0_2[5], inout uint c0_3[5],
    inout uint c1_0[5], inout uint c1_1[5], inout uint c1_2[5], inout uint c1_3[5],
    inout uint c2_0[5], inout uint c2_1[5], inout uint c2_2[5], inout uint c2_3[5]
) {
    uint lid = gl_SubgroupInvocationID;
    [[dont_unroll]] for (uint j = 0u; j < 32u; ++j) {
        uint src = (lid - j) & 31u;
        uint lo_mask = ~uint(int(lid - j) >> 31);

        uint a0l[5], a0h[5], a1l[5], a1h[5];
        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            a0l[c] = subgroupShuffle(w0_lo[c], src);
            a0h[c] = subgroupShuffle(w0_hi[c], src);
            a1l[c] = subgroupShuffle(w1_lo[c], src);
            a1h[c] = subgroupShuffle(w1_hi[c], src);
        }

        uint b0l[5], b0h[5], b1l[5], b1h[5];
        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            b0l[c] = subgroupShuffle(m0_lo[c], j);
            b0h[c] = subgroupShuffle(m0_hi[c], j);
            b1l[c] = subgroupShuffle(m1_lo[c], j);
            b1h[c] = subgroupShuffle(m1_hi[c], j);
        }

        bs_accum_step(a0l, a0h, b0l, b0h, lo_mask, c0_0, c0_1, c0_2, c0_3);
        bs_accum_step(a1l, a1h, b1l, b1h, lo_mask, c1_0, c1_1, c1_2, c1_3);

        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            a0l[c] ^= a1l[c];
            a0h[c] ^= a1h[c];
            b0l[c] ^= b1l[c];
            b0h[c] ^= b1h[c];
        }
        bs_accum_step(a0l, a0h, b0l, b0h, lo_mask, c2_0, c2_1, c2_2, c2_3);
    }
}

// Bitsliced reduction modulo X^64 + X^4 + X^3 + X + 1 across 32 elements simultaneously.
void bs_gf64_reduce(inout uint a0, inout uint a1, uint a2, uint a3) {
    uint lid = gl_SubgroupInvocationID;
    uint s1 = (lid - 1u) & 31u;
    uint s3 = (lid - 3u) & 31u;
    uint s4 = (lid - 4u) & 31u;

    a1 ^= a3;
    {
        uint v = subgroupShuffle(a3, s1);
        if (lid >= 1u) a1 ^= v; else a2 ^= v;
    }
    {
        uint v = subgroupShuffle(a3, s3);
        if (lid >= 3u) a1 ^= v; else a2 ^= v;
    }
    {
        uint v = subgroupShuffle(a3, s4);
        if (lid >= 4u) a1 ^= v; else a2 ^= v;
    }

    a0 ^= a2;
    {
        uint v = subgroupShuffle(a2, s1);
        if (lid >= 1u) a0 ^= v; else a1 ^= v;
    }
    {
        uint v = subgroupShuffle(a2, s3);
        if (lid >= 3u) a0 ^= v; else a1 ^= v;
    }
    {
        uint v = subgroupShuffle(a2, s4);
        if (lid >= 4u) a0 ^= v; else a1 ^= v;
    }
}

void bs_binext_reduce(
    uint acc0[5], uint acc1[5], uint acc2[5], uint acc3[5],
    out uint o_lo[5], out uint o_hi[5]
) {
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        uint a0 = acc0[c];
        uint a1 = acc1[c];
        bs_gf64_reduce(a0, a1, acc2[c], acc3[c]);
        o_lo[c] = a0;
        o_hi[c] = a1;
    }
}

void bs_binext_mul(
    uint a_lo[5], uint a_hi[5],
    uint b_lo[5], uint b_hi[5],
    out uint o_lo[5], out uint o_hi[5]
) {
    uint acc0[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc1[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc2[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc3[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    bs_binext_mul_accum(a_lo, a_hi, b_lo, b_hi, acc0, acc1, acc2, acc3);
    bs_binext_reduce(acc0, acc1, acc2, acc3, o_lo, o_hi);
}

void bs_binext_mul_scalar(
    uint a_lo[5], uint a_hi[5],
    uint r_lo[5], uint r_hi[5],
    out uint o_lo[5], out uint o_hi[5]
) {
    uint acc0[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc1[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc2[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc3[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    bs_binext_mul_scalar_accum(a_lo, a_hi, r_lo, r_hi, acc0, acc1, acc2, acc3);
    bs_binext_reduce(acc0, acc1, acc2, acc3, o_lo, o_hi);
}

// XOR-sum all 32 elements of a bitsliced BinExt without an output transpose.
void bs_subgroup_xor_sum(uint lo[5], uint hi[5], out uint sum_lo[5], out uint sum_hi[5]) {
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        sum_lo[c] = subgroupBallot((bitCount(lo[c]) & 1) != 0).x;
        sum_hi[c] = subgroupBallot((bitCount(hi[c]) & 1) != 0).x;
    }
}

// Bitsliced GF(2^64) multiply across 32 elements simultaneously (Karatsuba over 32-bit halves).
void bs_gf64_mul(uint a_lo, uint a_hi, uint b_lo, uint b_hi, out uint o_lo, out uint o_hi) {
    uint lid = gl_SubgroupInvocationID;
    uint acc0 = 0u, acc1 = 0u, acc2 = 0u, acc3 = 0u;
    [[dont_unroll]] for (uint j = 0u; j < 32u; ++j) {
        uint src = (lid - j) & 31u;
        uint lo_mask = ~uint(int(lid - j) >> 31);
        uint al = subgroupShuffle(a_lo, src);
        uint ah = subgroupShuffle(a_hi, src);
        uint bl = subgroupShuffle(b_lo, j);
        uint bh = subgroupShuffle(b_hi, j);
        uint tl = al & bl;
        uint th = ah & bh;
        uint mid = ((al ^ ah) & (bl ^ bh)) ^ tl ^ th;
        uint lo_l = tl & lo_mask;
        uint md_l = mid & lo_mask;
        uint hi_l = th & lo_mask;
        acc0 ^= lo_l;
        acc1 ^= (tl ^ lo_l) ^ md_l;
        acc2 ^= (mid ^ md_l) ^ hi_l;
        acc3 ^= (th ^ hi_l);
    }
    bs_gf64_reduce(acc0, acc1, acc2, acc3);
    o_lo = acc0;
    o_hi = acc1;
}

// Accumulate unreduced 128-bit product of bitsliced BinExt `a` by bitsliced GF(2^64) `b`.
void bs_binext_mul_gf64_accum(
    uint a_lo[5], uint a_hi[5],
    uint b_lo, uint b_hi,
    inout uint acc0[5], inout uint acc1[5], inout uint acc2[5], inout uint acc3[5]
) {
    uint lid = gl_SubgroupInvocationID;
    [[dont_unroll]] for (uint j = 0u; j < 32u; ++j) {
        uint src = (lid - j) & 31u;
        uint lo_mask = ~uint(int(lid - j) >> 31);
        uint bl = subgroupShuffle(b_lo, j);
        uint bh = subgroupShuffle(b_hi, j);
        uint bm = bl ^ bh;
        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            uint al = subgroupShuffle(a_lo[c], src);
            uint ah = subgroupShuffle(a_hi[c], src);
            uint tl = al & bl;
            uint th = ah & bh;
            uint mid = ((al ^ ah) & bm) ^ tl ^ th;
            uint lo_l = tl & lo_mask;
            uint md_l = mid & lo_mask;
            uint hi_l = th & lo_mask;
            acc0[c] ^= lo_l;
            acc1[c] ^= (tl ^ lo_l) ^ md_l;
            acc2[c] ^= (mid ^ md_l) ^ hi_l;
            acc3[c] ^= (th ^ hi_l);
        }
    }
}

void bs_binext_mul_gf64(
    uint a_lo[5], uint a_hi[5],
    uint b_lo, uint b_hi,
    out uint o_lo[5], out uint o_hi[5]
) {
    uint acc0[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc1[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc2[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc3[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    bs_binext_mul_gf64_accum(a_lo, a_hi, b_lo, b_hi, acc0, acc1, acc2, acc3);
    bs_binext_reduce(acc0, acc1, acc2, acc3, o_lo, o_hi);
}

// Multiply uniform natural-layout BinExt scalar `s` by 32 varying bitsliced GF(2^64) values `b`.
void bs_binext_scalar_mul_gf64(
    uint s_lo[5], uint s_hi[5],
    uint b_lo, uint b_hi,
    out uint o_lo[5], out uint o_hi[5]
) {
    uint lid = gl_SubgroupInvocationID;
    uint acc0[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc1[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc2[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    uint acc3[5] = uint[5](0u, 0u, 0u, 0u, 0u);
    [[dont_unroll]] for (uint j = 0u; j < 32u; ++j) {
        uint src = (lid - j) & 31u;
        uint lo_mask = ~uint(int(lid - j) >> 31);
        uint bl = subgroupShuffle(b_lo, src);
        uint bh = subgroupShuffle(b_hi, src);
        uint bm = bl ^ bh;
        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            uint sl = 0u - ((s_lo[c] >> j) & 1u);
            uint sh = 0u - ((s_hi[c] >> j) & 1u);
            uint tl = bl & sl;
            uint th = bh & sh;
            uint mid = (bm & (sl ^ sh)) ^ tl ^ th;
            uint lo_l = tl & lo_mask;
            uint md_l = mid & lo_mask;
            uint hi_l = th & lo_mask;
            acc0[c] ^= lo_l;
            acc1[c] ^= (tl ^ lo_l) ^ md_l;
            acc2[c] ^= (mid ^ md_l) ^ hi_l;
            acc3[c] ^= (th ^ hi_l);
        }
    }
    bs_binext_reduce(acc0, acc1, acc2, acc3, o_lo, o_hi);
}
