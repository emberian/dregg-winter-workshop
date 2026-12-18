// Exploration: natural-layout GF(2^320) product, one element per invocation. Each of the 15
// Karatsuba-5 GF(2^64) products is a 4-bit window table of one factor built per invocation in LDS
// and a comb over the other factor's nibbles (gf64_tab.glsl's product, unreduced).
// The includer defines BT_LANES (its workgroup size).

shared uint64_t bt_tab[16u * BT_LANES];

// Unreduced 128-bit a b, added into (c0, c1, c2, c3).
void bt_clmul_acc(uint slot, uint64_t a, uint64_t b, inout uint c0, inout uint c1, inout uint c2, inout uint c3) {
    uint64_t t1 = a & 0x1FFFFFFFFFFFFFFFul;
    uint64_t t2 = t1 << 1;
    uint64_t t4 = t1 << 2;
    uint64_t t8 = t1 << 3;
    uint64_t t3 = t1 ^ t2;
    uint64_t t5 = t4 ^ t1;
    uint64_t t6 = t4 ^ t2;
    uint64_t t7 = t4 ^ t3;
    bt_tab[slot] = 0ul;
    bt_tab[1u * BT_LANES + slot] = t1;
    bt_tab[2u * BT_LANES + slot] = t2;
    bt_tab[3u * BT_LANES + slot] = t3;
    bt_tab[4u * BT_LANES + slot] = t4;
    bt_tab[5u * BT_LANES + slot] = t5;
    bt_tab[6u * BT_LANES + slot] = t6;
    bt_tab[7u * BT_LANES + slot] = t7;
    bt_tab[8u * BT_LANES + slot] = t8;
    bt_tab[9u * BT_LANES + slot] = t8 ^ t1;
    bt_tab[10u * BT_LANES + slot] = t8 ^ t2;
    bt_tab[11u * BT_LANES + slot] = t8 ^ t3;
    bt_tab[12u * BT_LANES + slot] = t8 ^ t4;
    bt_tab[13u * BT_LANES + slot] = t8 ^ t5;
    bt_tab[14u * BT_LANES + slot] = t8 ^ t6;
    bt_tab[15u * BT_LANES + slot] = t8 ^ t7;
    uint bl = uint(b);
    uint bh = uint(b >> 32);
    uint d0 = 0u, d1 = 0u, d2 = 0u, d3 = 0u;
    [[unroll]] for (int k = 7; k >= 0; --k) {
        if (k != 7) {
            d3 = (d3 << 4) | (d2 >> 28);
            d2 = (d2 << 4) | (d1 >> 28);
            d1 = (d1 << 4) | (d0 >> 28);
            d0 <<= 4;
        }
        uvec2 tl = unpackUint2x32(bt_tab[bitfieldExtract(bl, 4 * k, 4) * BT_LANES + slot]);
        uvec2 th = unpackUint2x32(bt_tab[bitfieldExtract(bh, 4 * k, 4) * BT_LANES + slot]);
        d0 ^= tl.x;
        d1 ^= tl.y ^ th.x;
        d2 ^= th.y;
    }
    uint top = uint(a >> 61);
    [[unroll]] for (uint i = 0u; i < 3u; ++i) {
        uint m = 0u - ((top >> i) & 1u);
        uint sh = 29u + i;
        d1 ^= (bl << sh) & m;
        d2 ^= ((bh << sh) | (bl >> (32u - sh))) & m;
        d3 ^= (bh >> (32u - sh)) & m;
    }
    c0 ^= d0; c1 ^= d1; c2 ^= d2; c3 ^= d3;
}

struct BtAcc {
    uvec4 o[5];
};

void bt_zero(out BtAcc acc) {
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        acc.o[c] = uvec4(0u);
    }
}

uvec4 bt_prod(uint slot, uint64_t a, uint64_t b) {
    uint c0 = 0u, c1 = 0u, c2 = 0u, c3 = 0u;
    bt_clmul_acc(slot, a, b, c0, c1, c2, c3);
    return uvec4(c0, c1, c2, c3);
}

// acc += a b (Karatsuba-5 over GF(2^64)[Y]/(Y^5 + Y^2 + 1), unreduced in X).
void bt_mul_accum(uint slot, uint al[5], uint ah[5], uint bl[5], uint bh[5], inout BtAcc acc) {
    uint64_t a[5], b[5];
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        a[c] = uint64_t(al[c]) | (uint64_t(ah[c]) << 32);
        b[c] = uint64_t(bl[c]) | (uint64_t(bh[c]) << 32);
    }
    uvec4 d0 = bt_prod(slot, a[0], b[0]);
    uvec4 d1 = bt_prod(slot, a[1], b[1]);
    uvec4 d2 = bt_prod(slot, a[2], b[2]);
    uvec4 d3 = bt_prod(slot, a[3], b[3]);
    uvec4 d4 = bt_prod(slot, a[4], b[4]);
    uvec4 d01 = d0 ^ d1;
    uvec4 d012 = d01 ^ d2;
    uvec4 d0123 = d012 ^ d3;
    uvec4 q = bt_prod(slot, a[1] ^ a[4], b[1] ^ b[4]) ^ bt_prod(slot, a[2] ^ a[3], b[2] ^ b[3]);
    uvec4 p24 = bt_prod(slot, a[2] ^ a[4], b[2] ^ b[4]);
    uvec4 p34 = bt_prod(slot, a[3] ^ a[4], b[3] ^ b[4]);
    acc.o[0] ^= q ^ d0123;
    acc.o[1] ^= bt_prod(slot, a[0] ^ a[1], b[0] ^ b[1]) ^ p24 ^ d0123 ^ d4;
    acc.o[2] ^= bt_prod(slot, a[0] ^ a[2], b[0] ^ b[2]) ^ q ^ p34 ^ d0 ^ d4;
    acc.o[3] ^= bt_prod(slot, a[0] ^ a[3], b[0] ^ b[3]) ^ bt_prod(slot, a[1] ^ a[2], b[1] ^ b[2]) ^ p24 ^ d01;
    acc.o[4] ^= bt_prod(slot, a[0] ^ a[4], b[0] ^ b[4]) ^ bt_prod(slot, a[1] ^ a[3], b[1] ^ b[3]) ^ p34 ^ d012;
}

void bt_reduce(BtAcc acc, out uint ol[5], out uint oh[5]) {
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        uvec4 v = acc.o[c];
        uint64_t r = gf64_reduce128(uint64_t(v.x) | (uint64_t(v.y) << 32), uint64_t(v.z) | (uint64_t(v.w) << 32));
        ol[c] = uint(r);
        oh[c] = uint(r >> 32);
    }
}

void bt_mul(uint slot, uint al[5], uint ah[5], uint bl[5], uint bh[5], out uint ol[5], out uint oh[5]) {
    BtAcc acc;
    bt_zero(acc);
    bt_mul_accum(slot, al, ah, bl, bh, acc);
    bt_reduce(acc, ol, oh);
}
