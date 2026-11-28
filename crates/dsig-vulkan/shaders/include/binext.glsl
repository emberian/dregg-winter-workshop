// GF(2^64) = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) and BinExt = GF(2^64)[Y]/(Y^5 + Y^2 + 1),
// bit-identical to dsig_binfield::{gf64, ext}. RDNA2 has no carryless multiply, so clmul is a
// branch-free shift/mask loop.

void clmul64(uint64_t a, uint64_t b, out uint64_t lo, out uint64_t hi) {
    lo = 0ul;
    hi = 0ul;
    for (uint i = 0u; i < 64u; ++i) {
        uint64_t m = 0ul - ((b >> i) & 1ul);
        lo ^= (a << i) & m;
        hi ^= ((a >> 1u) >> (63u - i)) & m;
    }
}

uint64_t gf64_reduce(uint64_t lo, uint64_t hi) {
    uint64_t mid_lo = (hi << 4) ^ (hi << 3) ^ (hi << 1) ^ hi;
    uint64_t ov = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    uint64_t top_fold = (ov << 4) ^ (ov << 3) ^ (ov << 1) ^ ov;
    return lo ^ mid_lo ^ top_fold;
}

// out = a * b in BinExt (Karatsuba: 15 carryless products, as dsig_binfield::ext::mul_unreduced).
void binext_mul(uint64_t a[5], uint64_t b[5], out uint64_t o[5]) {
    uint64_t dl[5], dh[5];
    [[unroll]] for (uint i = 0u; i < 5u; ++i) {
        clmul64(a[i], b[i], dl[i], dh[i]);
    }
    // k(i, j) = clmul(a_i ^ a_j, b_i ^ b_j) ^ d_i ^ d_j
    uint64_t kl[10], kh[10];
    const uint KI[10] = uint[10](0u, 0u, 0u, 0u, 1u, 1u, 1u, 2u, 2u, 3u);
    const uint KJ[10] = uint[10](1u, 2u, 3u, 4u, 2u, 3u, 4u, 3u, 4u, 4u);
    [[unroll]] for (uint p = 0u; p < 10u; ++p) {
        uint i = KI[p];
        uint j = KJ[p];
        clmul64(a[i] ^ a[j], b[i] ^ b[j], kl[p], kh[p]);
        kl[p] ^= dl[i] ^ dl[j];
        kh[p] ^= dh[i] ^ dh[j];
    }
    // pair index: (0,1)=0 (0,2)=1 (0,3)=2 (0,4)=3 (1,2)=4 (1,3)=5 (1,4)=6 (2,3)=7 (2,4)=8 (3,4)=9
    uint64_t cl[9], ch[9];
    cl[0] = dl[0];                 ch[0] = dh[0];
    cl[1] = kl[0];                 ch[1] = kh[0];
    cl[2] = kl[1] ^ dl[1];         ch[2] = kh[1] ^ dh[1];
    cl[3] = kl[2] ^ kl[4];         ch[3] = kh[2] ^ kh[4];
    cl[4] = kl[3] ^ kl[5] ^ dl[2]; ch[4] = kh[3] ^ kh[5] ^ dh[2];
    cl[5] = kl[6] ^ kl[7];         ch[5] = kh[6] ^ kh[7];
    cl[6] = kl[8] ^ dl[3];         ch[6] = kh[8] ^ dh[3];
    cl[7] = kl[9];                 ch[7] = kh[9];
    cl[8] = dl[4];                 ch[8] = dh[4];
    // Y^5 = Y^2 + 1; Y^6 = Y^3 + Y; Y^7 = Y^4 + Y^2; Y^8 = Y^3 + Y^2 + 1.
    uint64_t fl[5], fh[5];
    fl[0] = cl[0] ^ cl[5] ^ cl[8];          fh[0] = ch[0] ^ ch[5] ^ ch[8];
    fl[1] = cl[1] ^ cl[6];                  fh[1] = ch[1] ^ ch[6];
    fl[2] = cl[2] ^ cl[5] ^ cl[7] ^ cl[8];  fh[2] = ch[2] ^ ch[5] ^ ch[7] ^ ch[8];
    fl[3] = cl[3] ^ cl[6] ^ cl[8];          fh[3] = ch[3] ^ ch[6] ^ ch[8];
    fl[4] = cl[4] ^ cl[7];                  fh[4] = ch[4] ^ ch[7];
    [[unroll]] for (uint i = 0u; i < 5u; ++i) {
        o[i] = gf64_reduce(fl[i], fh[i]);
    }
}
