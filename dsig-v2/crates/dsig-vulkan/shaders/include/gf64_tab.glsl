// GF(2^64) = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) products by a per-invocation 4-bit window table,
// bit-identical to dsig_binfield::gf64. RDNA2 has no carry-less multiply; this replaces the
// emulated or subgroup-bitsliced product (~1000 integer ops and 128 subgroup shuffles per product)
// by one table build per multiplicand (~30 ops, 16 LDS stores) and a comb over the other operand's
// nibbles (~100 ops, 16 LDS loads, no shuffles), so a multiplicand used by several products (an
// FFT twiddle, a fold challenge) is paid once.
//
// `gf64_reduce128` is always defined. The per-invocation tables are defined when the includer
// defines GF64_TAB_LANES (its workgroup size) before including; every invocation owns
// slot `slot < GF64_TAB_LANES` of `gf64_tab`, laid out entry-major (`gf64_tab[x * LANES + slot]`)
// so a subgroup's loads of one entry index spread over all LDS banks. A slot is read only by the
// invocation that wrote it: no barrier is needed between a build and its products.
//
// Table of `a`: `gf64_tab[x][slot] = x * (a mod X^61)` for x < 16 (64-bit, no overflow), plus the
// three top bits of `a` kept in a register (`Gf64Tab.top`) and added as shifted copies of `b`.

// `lo + X^64 hi` modulo X^64 + X^4 + X^3 + X + 1.
uint64_t gf64_reduce128(uint64_t lo, uint64_t hi) {
    uint64_t mid = hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4);
    uint64_t ov = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    return lo ^ mid ^ ov ^ (ov << 1) ^ (ov << 3) ^ (ov << 4);
}

// `c X^k` for `k < 64`.
uint64_t gf64_mul_xk(uint64_t c, uint k) {
    return k == 0u ? c : gf64_reduce128(c << k, c >> (64u - k));
}

#ifdef GF64_TAB_LANES
shared uint64_t gf64_tab[16u * GF64_TAB_LANES];

struct Gf64Tab {
    uint slot;
    uint top;
};

Gf64Tab gf64_tab_build(uint slot, uint64_t a) {
    uint64_t t1 = a & 0x1FFFFFFFFFFFFFFFul;
    uint64_t t2 = t1 << 1;
    uint64_t t4 = t1 << 2;
    uint64_t t8 = t1 << 3;
    uint64_t t3 = t1 ^ t2;
    uint64_t t5 = t4 ^ t1;
    uint64_t t6 = t4 ^ t2;
    uint64_t t7 = t4 ^ t3;
    gf64_tab[0u * GF64_TAB_LANES + slot] = 0ul;
    gf64_tab[1u * GF64_TAB_LANES + slot] = t1;
    gf64_tab[2u * GF64_TAB_LANES + slot] = t2;
    gf64_tab[3u * GF64_TAB_LANES + slot] = t3;
    gf64_tab[4u * GF64_TAB_LANES + slot] = t4;
    gf64_tab[5u * GF64_TAB_LANES + slot] = t5;
    gf64_tab[6u * GF64_TAB_LANES + slot] = t6;
    gf64_tab[7u * GF64_TAB_LANES + slot] = t7;
    gf64_tab[8u * GF64_TAB_LANES + slot] = t8;
    gf64_tab[9u * GF64_TAB_LANES + slot] = t8 ^ t1;
    gf64_tab[10u * GF64_TAB_LANES + slot] = t8 ^ t2;
    gf64_tab[11u * GF64_TAB_LANES + slot] = t8 ^ t3;
    gf64_tab[12u * GF64_TAB_LANES + slot] = t8 ^ t4;
    gf64_tab[13u * GF64_TAB_LANES + slot] = t8 ^ t5;
    gf64_tab[14u * GF64_TAB_LANES + slot] = t8 ^ t6;
    gf64_tab[15u * GF64_TAB_LANES + slot] = t8 ^ t7;
    Gf64Tab t;
    t.slot = slot;
    t.top = uint(a >> 61);
    return t;
}

// `a * b` for the `a` whose table `t` describes.
uint64_t gf64_tab_mul(Gf64Tab t, uint64_t b) {
    uint bl = uint(b);
    uint bh = uint(b >> 32);
    uint c0 = 0u, c1 = 0u, c2 = 0u, c3 = 0u;
    // Lopez-Dahab comb: nibble k of both 32-bit words of `b` at once, word-aligned table adds,
    // one 4-bit shift of the accumulator per nibble position.
    [[unroll]] for (int k = 7; k >= 0; --k) {
        if (k != 7) {
            c3 = (c3 << 4) | (c2 >> 28);
            c2 = (c2 << 4) | (c1 >> 28);
            c1 = (c1 << 4) | (c0 >> 28);
            c0 <<= 4;
        }
        uint nl = bitfieldExtract(bl, 4 * k, 4);
        uint nh = bitfieldExtract(bh, 4 * k, 4);
        uvec2 tl = unpackUint2x32(gf64_tab[nl * GF64_TAB_LANES + t.slot]);
        uvec2 th = unpackUint2x32(gf64_tab[nh * GF64_TAB_LANES + t.slot]);
        c0 ^= tl.x;
        c1 ^= tl.y ^ th.x;
        c2 ^= th.y;
    }
    // a's bits 61, 62, 63: b << (61 + i).
    [[unroll]] for (uint i = 0u; i < 3u; ++i) {
        uint m = 0u - ((t.top >> i) & 1u);
        uint sh = 29u + i;
        c1 ^= (bl << sh) & m;
        c2 ^= ((bh << sh) | (bl >> (32u - sh))) & m;
        c3 ^= (bh >> (32u - sh)) & m;
    }
    return gf64_reduce128(uint64_t(c0) | (uint64_t(c1) << 32), uint64_t(c2) | (uint64_t(c3) << 32));
}
#endif
