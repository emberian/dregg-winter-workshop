// SPDX-License-Identifier: Apache-2.0 OR MIT
// Ed25519 worker identity, signed WorkerReceipt, column-oriented Y Merkle trees,
// and bounded Y ring buffer (see dpw-receipt.h).
#include "dpw-receipt.h"

#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdio>
#include <cstring>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <CommonCrypto/CommonDigest.h>
#else
#include <openssl/evp.h>
#endif

namespace dpw {

namespace {

using u128 = unsigned __int128;

inline void write_u32_le(uint8_t * dst, uint32_t v) {
    dst[0] = (uint8_t) (v & 0xffu);
    dst[1] = (uint8_t) ((v >> 8) & 0xffu);
    dst[2] = (uint8_t) ((v >> 16) & 0xffu);
    dst[3] = (uint8_t) ((v >> 24) & 0xffu);
}

inline void write_u64_le(uint8_t * dst, uint64_t v) {
    for (int i = 0; i < 8; ++i) dst[i] = (uint8_t) ((v >> (8 * i)) & 0xffu);
}

inline uint32_t read_u32_le(const uint8_t * src) {
    return (uint32_t) src[0] | ((uint32_t) src[1] << 8) | ((uint32_t) src[2] << 16) | ((uint32_t) src[3] << 24);
}

inline uint64_t read_u64_le(const uint8_t * src) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) v |= (uint64_t) src[i] << (8 * i);
    return v;
}

inline void secure_zero(void * ptr, size_t len) {
    volatile uint8_t * p = (volatile uint8_t *) ptr;
    for (size_t i = 0; i < len; ++i) p[i] = 0;
}

// ---------------------------------------------------------------- Strict RFC 8032 Ed25519
// Direct port of hfhss-wire/src/ed25519_strict.rs (radix-2^51 GF(2^255 - 19)).

constexpr uint64_t MASK51 = (1ull << 51) - 1ull;

struct fe {
    uint64_t l[5];
};

constexpr fe FE_ZERO = {{0, 0, 0, 0, 0}};
constexpr fe FE_ONE = {{1, 0, 0, 0, 0}};

constexpr fe FE_D = {{
    0x00034dca135978a3ull,
    0x0001a8283b156ebdull,
    0x0005e7a26001c029ull,
    0x000739c663a03cbbull,
    0x00052036cee2b6ffull,
}};

constexpr fe FE_2D = {{
    0x00069b9426b2f159ull,
    0x00035050762add7aull,
    0x0003cf44c0038052ull,
    0x0006738cc7407977ull,
    0x0002406d9dc56dffull,
}};

constexpr fe FE_SQRT_M1 = {{
    0x00061b274a0ea0b0ull,
    0x0000d5a5fc8f189dull,
    0x0007ef5e9cbd0c60ull,
    0x00078595a6804c9eull,
    0x0002b8324804fc1dull,
}};

constexpr uint8_t BASEPOINT_X_LE[32] = {
    0x1a, 0xd5, 0x25, 0x8f, 0x60, 0x2d, 0x56, 0xc9, 0xb2, 0xa7, 0x25, 0x95, 0x60, 0xc7, 0x2c, 0x69,
    0x5c, 0xdc, 0xd6, 0xfd, 0x31, 0xe2, 0xa4, 0xc0, 0xfe, 0x53, 0x6e, 0xcd, 0xd3, 0x36, 0x69, 0x21,
};

constexpr uint8_t BASEPOINT_Y_LE[32] = {
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
};

// Group order L = 2^252 + 27742317777372353535851937790883648493 in little-endian u64 limbs.
constexpr uint64_t ORDER_L[4] = {
    0x5812631a5cf5d3edull,
    0x14def9dea2f79cd6ull,
    0x0000000000000000ull,
    0x1000000000000000ull,
};

fe fe_from_le_unchecked(const uint8_t bytes[32]) {
    const uint64_t w0 = read_u64_le(bytes + 0);
    const uint64_t w1 = read_u64_le(bytes + 8);
    const uint64_t w2 = read_u64_le(bytes + 16);
    const uint64_t w3 = read_u64_le(bytes + 24);
    return {{
        w0 & MASK51,
        ((w0 >> 51) | (w1 << 13)) & MASK51,
        ((w1 >> 38) | (w2 << 26)) & MASK51,
        ((w2 >> 25) | (w3 << 39)) & MASK51,
        (w3 >> 12) & MASK51,
    }};
}

inline fe fe_add(fe a, fe b) {
    return {{a.l[0] + b.l[0], a.l[1] + b.l[1], a.l[2] + b.l[2], a.l[3] + b.l[3], a.l[4] + b.l[4]}};
}

inline fe fe_sub(fe a, fe b) {
    constexpr uint64_t BIAS0 = 8ull * ((1ull << 51) - 19ull);
    constexpr uint64_t BIAS  = 8ull * ((1ull << 51) - 1ull);
    uint64_t t0 = (a.l[0] + BIAS0) - b.l[0];
    uint64_t t1 = (a.l[1] + BIAS) - b.l[1];
    uint64_t t2 = (a.l[2] + BIAS) - b.l[2];
    uint64_t t3 = (a.l[3] + BIAS) - b.l[3];
    uint64_t t4 = (a.l[4] + BIAS) - b.l[4];
    t1 += t0 >> 51; t0 &= MASK51;
    t2 += t1 >> 51; t1 &= MASK51;
    t3 += t2 >> 51; t2 &= MASK51;
    t4 += t3 >> 51; t3 &= MASK51;
    t0 += 19ull * (t4 >> 51); t4 &= MASK51;
    t1 += t0 >> 51; t0 &= MASK51;
    return {{t0, t1, t2, t3, t4}};
}

inline fe fe_neg(fe a) { return fe_sub(FE_ZERO, a); }

fe fe_mul(fe a, fe b) {
    const u128 b1_19 = (u128) b.l[1] * 19;
    const u128 b2_19 = (u128) b.l[2] * 19;
    const u128 b3_19 = (u128) b.l[3] * 19;
    const u128 b4_19 = (u128) b.l[4] * 19;

    const u128 c0 = (u128) a.l[0] * b.l[0] + (u128) a.l[1] * b4_19 + (u128) a.l[2] * b3_19 + (u128) a.l[3] * b2_19 + (u128) a.l[4] * b1_19;
    u128 c1       = (u128) a.l[0] * b.l[1] + (u128) a.l[1] * b.l[0] + (u128) a.l[2] * b4_19 + (u128) a.l[3] * b3_19 + (u128) a.l[4] * b2_19;
    u128 c2       = (u128) a.l[0] * b.l[2] + (u128) a.l[1] * b.l[1] + (u128) a.l[2] * b.l[0] + (u128) a.l[3] * b4_19 + (u128) a.l[4] * b3_19;
    u128 c3       = (u128) a.l[0] * b.l[3] + (u128) a.l[1] * b.l[2] + (u128) a.l[2] * b.l[1] + (u128) a.l[3] * b.l[0] + (u128) a.l[4] * b4_19;
    u128 c4       = (u128) a.l[0] * b.l[4] + (u128) a.l[1] * b.l[3] + (u128) a.l[2] * b.l[2] + (u128) a.l[3] * b.l[1] + (u128) a.l[4] * b.l[0];

    c1 += c0 >> 51;
    const uint64_t r0_pre = (uint64_t) c0 & MASK51;
    c2 += c1 >> 51;
    uint64_t r1 = (uint64_t) c1 & MASK51;
    c3 += c2 >> 51;
    uint64_t r2 = (uint64_t) c2 & MASK51;
    c4 += c3 >> 51;
    const uint64_t r3 = (uint64_t) c3 & MASK51;
    const uint64_t carry = (uint64_t) (c4 >> 51);
    const uint64_t r4 = (uint64_t) c4 & MASK51;

    const uint64_t r0_wide = r0_pre + carry * 19ull;
    const uint64_t r0 = r0_wide & MASK51;
    const uint64_t r1_wide = r1 + (r0_wide >> 51);
    r1 = r1_wide & MASK51;
    r2 += r1_wide >> 51;
    return {{r0, r1, r2, r3, r4}};
}

fe fe_sq(fe a) {
    const u128 a0_2  = (u128) a.l[0] << 1;
    const u128 a1_2  = (u128) a.l[1] << 1;
    const u128 a1_38 = (u128) a.l[1] * 38;
    const u128 a2_38 = (u128) a.l[2] * 38;
    const u128 a3_38 = (u128) a.l[3] * 38;
    const u128 a3_19 = (u128) a.l[3] * 19;
    const u128 a4_19 = (u128) a.l[4] * 19;

    const u128 c0 = (u128) a.l[0] * a.l[0] + a1_38 * a.l[4] + a2_38 * a.l[3];
    u128 c1       = a0_2 * a.l[1] + a2_38 * a.l[4] + a3_19 * a.l[3];
    u128 c2       = a0_2 * a.l[2] + (u128) a.l[1] * a.l[1] + a3_38 * a.l[4];
    u128 c3       = a0_2 * a.l[3] + a1_2 * a.l[2] + a4_19 * a.l[4];
    u128 c4       = a0_2 * a.l[4] + a1_2 * a.l[3] + (u128) a.l[2] * a.l[2];

    c1 += c0 >> 51;
    const uint64_t r0_pre = (uint64_t) c0 & MASK51;
    c2 += c1 >> 51;
    uint64_t r1 = (uint64_t) c1 & MASK51;
    c3 += c2 >> 51;
    uint64_t r2 = (uint64_t) c2 & MASK51;
    c4 += c3 >> 51;
    const uint64_t r3 = (uint64_t) c3 & MASK51;
    const uint64_t carry = (uint64_t) (c4 >> 51);
    const uint64_t r4 = (uint64_t) c4 & MASK51;

    const uint64_t r0_wide = r0_pre + carry * 19ull;
    const uint64_t r0 = r0_wide & MASK51;
    const uint64_t r1_wide = r1 + (r0_wide >> 51);
    r1 = r1_wide & MASK51;
    r2 += r1_wide >> 51;
    return {{r0, r1, r2, r3, r4}};
}

fe fe_sq_n(fe x, int n) {
    for (int i = 0; i < n; ++i) x = fe_sq(x);
    return x;
}

fe fe_pow_p58(fe x) {
    const fe x2   = fe_mul(fe_sq_n(x, 1), x);
    const fe x4   = fe_mul(fe_sq_n(x2, 2), x2);
    const fe x5   = fe_mul(fe_sq_n(x4, 1), x);
    const fe x10  = fe_mul(fe_sq_n(x5, 5), x5);
    const fe x20  = fe_mul(fe_sq_n(x10, 10), x10);
    const fe x25  = fe_mul(fe_sq_n(x20, 5), x5);
    const fe x50  = fe_mul(fe_sq_n(x25, 25), x25);
    const fe x100 = fe_mul(fe_sq_n(x50, 50), x50);
    const fe x200 = fe_mul(fe_sq_n(x100, 100), x100);
    const fe x250 = fe_mul(fe_sq_n(x200, 50), x50);
    return fe_mul(fe_sq_n(x250, 2), x);
}

fe fe_inv(fe x) {
    const fe x3 = fe_mul(fe_sq(x), x);
    return fe_mul(fe_sq_n(fe_pow_p58(x), 3), x3);
}

digest fe_to_bytes(fe a) {
    uint64_t l[5] = {a.l[0], a.l[1], a.l[2], a.l[3], a.l[4]};
    for (int pass = 0; pass < 2; ++pass) {
        l[1] += l[0] >> 51; l[0] &= MASK51;
        l[2] += l[1] >> 51; l[1] &= MASK51;
        l[3] += l[2] >> 51; l[2] &= MASK51;
        l[4] += l[3] >> 51; l[3] &= MASK51;
        l[0] += 19ull * (l[4] >> 51); l[4] &= MASK51;
    }
    uint64_t q = (l[0] + 19ull) >> 51;
    q = (l[1] + q) >> 51;
    q = (l[2] + q) >> 51;
    q = (l[3] + q) >> 51;
    q = (l[4] + q) >> 51;

    l[0] += 19ull * q;
    l[1] += l[0] >> 51; l[0] &= MASK51;
    l[2] += l[1] >> 51; l[1] &= MASK51;
    l[3] += l[2] >> 51; l[2] &= MASK51;
    l[4] += l[3] >> 51; l[3] &= MASK51;
    l[4] &= MASK51;

    digest out{};
    const uint64_t w0 = l[0] | (l[1] << 51);
    const uint64_t w1 = (l[1] >> 13) | (l[2] << 38);
    const uint64_t w2 = (l[2] >> 26) | (l[3] << 25);
    const uint64_t w3 = (l[3] >> 39) | (l[4] << 12);
    write_u64_le(out.data() + 0, w0);
    write_u64_le(out.data() + 8, w1);
    write_u64_le(out.data() + 16, w2);
    write_u64_le(out.data() + 24, w3);
    return out;
}

bool fe_from_canonical_bytes(const uint8_t bytes[32], fe & out) {
    if ((bytes[31] >> 7) != 0) return false;
    const fe candidate = fe_from_le_unchecked(bytes);
    const digest back = fe_to_bytes(candidate);
    if (memcmp(back.data(), bytes, 32) != 0) return false;
    out = candidate;
    return true;
}

bool fe_is_zero(fe a) {
    const digest b = fe_to_bytes(a);
    uint8_t acc = 0;
    for (uint8_t v : b) acc |= v;
    return acc == 0;
}

bool fe_eq(fe a, fe b) { return fe_is_zero(fe_sub(a, b)); }

struct ext_point {
    fe x, y, z, t;
};

struct cached_point {
    fe y_plus_x, y_minus_x, z2, t2d;
};

constexpr ext_point EXT_IDENTITY = {FE_ZERO, FE_ONE, FE_ONE, FE_ZERO};

ext_point ext_basepoint() {
    const fe bx = fe_from_le_unchecked(BASEPOINT_X_LE);
    const fe by = fe_from_le_unchecked(BASEPOINT_Y_LE);
    return {bx, by, FE_ONE, fe_mul(bx, by)};
}

ext_point ext_neg(const ext_point & p) { return {fe_neg(p.x), p.y, p.z, fe_neg(p.t)}; }

cached_point ext_to_cached(const ext_point & p) {
    return {fe_add(p.y, p.x), fe_sub(p.y, p.x), fe_add(p.z, p.z), fe_mul(p.t, FE_2D)};
}

ext_point ext_add_cached(const ext_point & p, const cached_point & rhs) {
    const fe a = fe_mul(fe_sub(p.y, p.x), rhs.y_minus_x);
    const fe b = fe_mul(fe_add(p.y, p.x), rhs.y_plus_x);
    const fe c = fe_mul(p.t, rhs.t2d);
    const fe d = fe_mul(p.z, rhs.z2);
    const fe e = fe_sub(b, a);
    const fe f = fe_sub(d, c);
    const fe g = fe_add(d, c);
    const fe h = fe_add(b, a);
    return {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
}

ext_point ext_add(const ext_point & p, const ext_point & q) {
    return ext_add_cached(p, ext_to_cached(q));
}

ext_point ext_double(const ext_point & p) {
    const fe a   = fe_sq(p.x);
    const fe b   = fe_sq(p.y);
    const fe c   = fe_sq(p.z);
    const fe c2  = fe_add(c, c);
    const fe xpy = fe_sq(fe_add(p.x, p.y));
    const fe ab  = fe_add(a, b);
    const fe e   = fe_sub(xpy, ab);
    const fe g   = fe_sub(b, a);
    const fe f   = fe_sub(g, c2);
    const fe h   = fe_sub(FE_ZERO, ab);
    return {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), fe_mul(e, h)};
}

ext_point ext_double_no_t(const ext_point & p) {
    const fe a   = fe_sq(p.x);
    const fe b   = fe_sq(p.y);
    const fe c   = fe_sq(p.z);
    const fe c2  = fe_add(c, c);
    const fe xpy = fe_sq(fe_add(p.x, p.y));
    const fe ab  = fe_add(a, b);
    const fe e   = fe_sub(xpy, ab);
    const fe g   = fe_sub(b, a);
    const fe f   = fe_sub(g, c2);
    const fe h   = fe_sub(FE_ZERO, ab);
    return {fe_mul(e, f), fe_mul(g, h), fe_mul(f, g), FE_ZERO};
}

bool ext_is_identity(const ext_point & p) { return fe_is_zero(p.x) && fe_eq(p.y, p.z); }

bool ext_is_small_order(const ext_point & p) {
    return ext_is_identity(ext_double_no_t(ext_double_no_t(ext_double_no_t(p))));
}

bool ext_eq_point(const ext_point & a, const ext_point & b) {
    return fe_eq(fe_mul(a.x, b.z), fe_mul(b.x, a.z)) && fe_eq(fe_mul(a.y, b.z), fe_mul(b.y, a.z));
}

digest ext_compress(const ext_point & p) {
    const fe z_inv = fe_inv(p.z);
    const digest x = fe_to_bytes(fe_mul(p.x, z_inv));
    digest y = fe_to_bytes(fe_mul(p.y, z_inv));
    y[31] |= (uint8_t) ((x[0] & 1u) << 7);
    return y;
}

bool ext_decompress_canonical(const uint8_t bytes[32], ext_point & out) {
    const uint8_t sign = (bytes[31] >> 7) & 1u;
    uint8_t y_bytes[32];
    memcpy(y_bytes, bytes, 32);
    y_bytes[31] &= 0x7fu;
    fe y;
    if (!fe_from_canonical_bytes(y_bytes, y)) return false;

    const fe y2  = fe_sq(y);
    const fe u   = fe_sub(y2, FE_ONE);
    const fe v   = fe_add(fe_mul(y2, FE_D), FE_ONE);
    const fe v3  = fe_mul(fe_sq(v), v);
    const fe v7  = fe_mul(fe_sq(v3), v);
    const fe uv7 = fe_mul(u, v7);
    fe x         = fe_mul(fe_mul(u, v3), fe_pow_p58(uv7));

    const fe vx2 = fe_mul(v, fe_sq(x));
    if (!fe_eq(vx2, u)) {
        if (fe_eq(vx2, fe_neg(u))) {
            x = fe_mul(x, FE_SQRT_M1);
        } else {
            return false;
        }
    }
    const digest xb = fe_to_bytes(x);
    uint8_t any = 0;
    for (uint8_t b : xb) any |= b;
    if (any == 0 && sign == 1) return false;
    if ((xb[0] & 1u) != sign) x = fe_neg(x);
    out = {x, y, FE_ONE, fe_mul(x, y)};
    return true;
}

bool scalar_is_canonical(const uint8_t s[32]) {
    const uint64_t w[4] = {
        read_u64_le(s + 0), read_u64_le(s + 8), read_u64_le(s + 16), read_u64_le(s + 24),
    };
    for (int i = 3; i >= 0; --i) {
        if (w[i] < ORDER_L[i]) return true;
        if (w[i] > ORDER_L[i]) return false;
    }
    return false;
}

digest reduce_512_mod_l(const uint8_t wide[64]) {
    uint64_t rem[5] = {0, 0, 0, 0, 0};
    for (int byte_idx = 63; byte_idx >= 0; --byte_idx) {
        uint64_t carry = wide[byte_idx];
        for (int i = 0; i < 5; ++i) {
            const uint64_t next_carry = rem[i] >> 56;
            rem[i] = (rem[i] << 8) | carry;
            carry = next_carry;
        }
        const u128 top = ((u128) rem[4] << 64) | (u128) rem[3];
        const u128 q = top / (((u128) 1 << 60) + 1);
        if (q > 0) {
            const u128 p0 = q * (u128) ORDER_L[0];
            const u128 p1 = q * (u128) ORDER_L[1] + (p0 >> 64);
            const u128 p2 = p1 >> 64;
            const u128 p3 = q * (u128) ORDER_L[3] + (p2 >> 64);
            const uint64_t sub_limbs[5] = {
                (uint64_t) p0, (uint64_t) p1, (uint64_t) p2, (uint64_t) p3, (uint64_t) (p3 >> 64),
            };
            u128 borrow = 0;
            for (int i = 0; i < 5; ++i) {
                const u128 s = (u128) sub_limbs[i] + borrow;
                if ((u128) rem[i] >= s) {
                    rem[i] = (uint64_t) ((u128) rem[i] - s);
                    borrow = 0;
                } else {
                    rem[i] = (uint64_t) (((u128) 1 << 64) + (u128) rem[i] - s);
                    borrow = 1;
                }
            }
        }
        auto ge_l = [&]() -> bool {
            if (rem[4] > 0) return true;
            for (int i = 3; i >= 0; --i) {
                if (rem[i] > ORDER_L[i]) return true;
                if (rem[i] < ORDER_L[i]) return false;
            }
            return true;
        };
        if (ge_l()) {
            u128 borrow = 0;
            for (int i = 0; i < 4; ++i) {
                const u128 s = (u128) ORDER_L[i] + borrow;
                if ((u128) rem[i] >= s) {
                    rem[i] = (uint64_t) ((u128) rem[i] - s);
                    borrow = 0;
                } else {
                    rem[i] = (uint64_t) (((u128) 1 << 64) + (u128) rem[i] - s);
                    borrow = 1;
                }
            }
            rem[4] -= (uint64_t) borrow;
        }
    }
    digest out{};
    for (int i = 0; i < 4; ++i) write_u64_le(out.data() + 8 * i, rem[i]);
    return out;
}

inline unsigned two_bits_at(const uint8_t scalar[32], int win_idx) {
    const int bit_pos = 2 * win_idx;
    return (unsigned) ((scalar[bit_pos / 8] >> (bit_pos % 8)) & 0x03u);
}

ext_point shamir_mul2(const uint8_t s[32], const ext_point & b_pt, const uint8_t k[32], const ext_point & q_pt) {
    cached_point table[4][4];
    const ext_point b2 = ext_double(b_pt);
    const ext_point b3 = ext_add(b2, b_pt);
    const ext_point bs[4] = {EXT_IDENTITY, b_pt, b2, b3};

    const ext_point q2 = ext_double(q_pt);
    const ext_point q3 = ext_add(q2, q_pt);
    const ext_point qs[4] = {EXT_IDENTITY, q_pt, q2, q3};

    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            ext_point pt = (i == 0) ? qs[j] : (j == 0 ? bs[i] : ext_add(bs[i], qs[j]));
            table[i][j] = ext_to_cached(pt);
        }
    }

    ext_point acc = EXT_IDENTITY;
    for (int win = 127; win >= 0; --win) {
        const unsigned si = two_bits_at(s, win);
        const unsigned ki = two_bits_at(k, win);
        if (si != 0 || ki != 0) {
            acc = ext_add_cached(ext_double(ext_double_no_t(acc)), table[si][ki]);
        } else {
            acc = ext_double_no_t(ext_double_no_t(acc));
        }
    }
    return acc;
}

ext_point scalar_mul_base(const uint8_t scalar[32]) {
    const uint8_t zero[32] = {};
    return shamir_mul2(scalar, ext_basepoint(), zero, EXT_IDENTITY);
}

} // namespace

// ---------------------------------------------------------------- SHA-256 / SHA-512

struct sha256_hasher::state {
#if defined(__APPLE__)
    CC_SHA256_CTX ctx;
#else
    EVP_MD_CTX * ctx = nullptr;
#endif
};

sha256_hasher::sha256_hasher() : st(new state()) {
#if defined(__APPLE__)
    CC_SHA256_Init(&st->ctx);
#else
    st->ctx = EVP_MD_CTX_new();
    EVP_DigestInit_ex(st->ctx, EVP_sha256(), nullptr);
#endif
}

sha256_hasher::~sha256_hasher() {
    if (st) {
#if !defined(__APPLE__)
        if (st->ctx) EVP_MD_CTX_free(st->ctx);
#endif
        delete st;
    }
}

sha256_hasher & sha256_hasher::update(const void * data, size_t len) {
    if (len == 0) return *this;
#if defined(__APPLE__)
    CC_SHA256_Update(&st->ctx, data, (CC_LONG) len);
#else
    EVP_DigestUpdate(st->ctx, data, len);
#endif
    return *this;
}

sha256_hasher & sha256_hasher::update_str(const char * s) { return update(s, strlen(s)); }
sha256_hasher & sha256_hasher::update_u8(uint8_t v) { return update(&v, 1); }

sha256_hasher & sha256_hasher::update_u32(uint32_t v) {
    uint8_t b[4];
    write_u32_le(b, v);
    return update(b, 4);
}

sha256_hasher & sha256_hasher::update_u64(uint64_t v) {
    uint8_t b[8];
    write_u64_le(b, v);
    return update(b, 8);
}

digest sha256_hasher::finalize() {
    digest out{};
#if defined(__APPLE__)
    CC_SHA256_Final(out.data(), &st->ctx);
#else
    unsigned int olen = 0;
    EVP_DigestFinal_ex(st->ctx, out.data(), &olen);
#endif
    return out;
}

digest sha256_bytes(const void * data, size_t len) {
    sha256_hasher h;
    h.update(data, len);
    return h.finalize();
}

std::array<uint8_t, 64> sha512_bytes(const void * data, size_t len) {
    std::array<uint8_t, 64> out{};
#if defined(__APPLE__)
    CC_SHA512(data, (CC_LONG) len, out.data());
#else
    unsigned int olen = 0;
    EVP_Digest(data, len, out.data(), &olen, EVP_sha512(), nullptr);
#endif
    return out;
}

// ---------------------------------------------------------------- Ed25519 API

digest ed25519_pubkey_from_seed(const digest & seed) {
    auto h = sha512_bytes(seed.data(), seed.size());
    uint8_t scalar[32];
    memcpy(scalar, h.data(), 32);
    scalar[0] &= 248u;
    scalar[31] &= 127u;
    scalar[31] |= 64u;
    const digest pk = ext_compress(scalar_mul_base(scalar));
    secure_zero(scalar, sizeof(scalar));
    secure_zero(h.data(), h.size());
    return pk;
}

ed25519_sig ed25519_sign(const digest & seed, const void * msg, size_t msg_len) {
    auto h = sha512_bytes(seed.data(), seed.size());
    uint8_t a[32];
    memcpy(a, h.data(), 32);
    a[0] &= 248u;
    a[31] &= 127u;
    a[31] |= 64u;
    const digest pk = ext_compress(scalar_mul_base(a));

    // r = SHA-512(prefix || msg) mod L
    std::vector<uint8_t> buf(32 + msg_len);
    memcpy(buf.data(), h.data() + 32, 32);
    if (msg_len) memcpy(buf.data() + 32, msg, msg_len);
    auto r_wide = sha512_bytes(buf.data(), buf.size());
    secure_zero(buf.data(), buf.size());
    const digest r_scalar = reduce_512_mod_l(r_wide.data());
    const digest r_enc = ext_compress(scalar_mul_base(r_scalar.data()));

    // k = SHA-512(R || A || msg) mod L
    std::vector<uint8_t> kbuf(64 + msg_len);
    memcpy(kbuf.data(), r_enc.data(), 32);
    memcpy(kbuf.data() + 32, pk.data(), 32);
    if (msg_len) memcpy(kbuf.data() + 64, msg, msg_len);
    const auto k_wide = sha512_bytes(kbuf.data(), kbuf.size());
    const digest k_scalar = reduce_512_mod_l(k_wide.data());

    // s = (r + k * a) mod L
    uint64_t prod[8] = {};
    uint64_t kw[4], aw[4], rw[4];
    for (int i = 0; i < 4; ++i) {
        kw[i] = read_u64_le(k_scalar.data() + 8 * i);
        aw[i] = read_u64_le(a + 8 * i);
        rw[i] = read_u64_le(r_scalar.data() + 8 * i);
    }
    for (int i = 0; i < 4; ++i) {
        u128 carry = 0;
        for (int j = 0; j < 4; ++j) {
            const u128 acc = (u128) prod[i + j] + (u128) kw[i] * (u128) aw[j] + carry;
            prod[i + j] = (uint64_t) acc;
            carry = acc >> 64;
        }
        prod[i + 4] += (uint64_t) carry;
    }
    u128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        const u128 acc = (u128) prod[i] + (u128) rw[i] + carry;
        prod[i] = (uint64_t) acc;
        carry = acc >> 64;
    }
    for (int i = 4; i < 8; ++i) {
        const u128 acc = (u128) prod[i] + carry;
        prod[i] = (uint64_t) acc;
        carry = acc >> 64;
    }
    uint8_t s_wide[64];
    for (int i = 0; i < 8; ++i) write_u64_le(s_wide + 8 * i, prod[i]);
    const digest s_scalar = reduce_512_mod_l(s_wide);

    secure_zero(a, sizeof(a));
    secure_zero(aw, sizeof(aw));
    secure_zero(h.data(), h.size());
    secure_zero(r_wide.data(), r_wide.size());

    ed25519_sig sig{};
    memcpy(sig.data(), r_enc.data(), 32);
    memcpy(sig.data() + 32, s_scalar.data(), 32);
    return sig;
}

bool ed25519_verify_strict(const digest & pubkey, const void * msg, size_t msg_len, const ed25519_sig & sig) {
    ext_point a_pt;
    if (!ext_decompress_canonical(pubkey.data(), a_pt) || ext_is_small_order(a_pt)) return false;

    const uint8_t * r_bytes = sig.data();
    const uint8_t * s_bytes = sig.data() + 32;
    if (!scalar_is_canonical(s_bytes)) return false;

    ext_point r_pt;
    if (!ext_decompress_canonical(r_bytes, r_pt) || ext_is_small_order(r_pt)) return false;

    std::vector<uint8_t> kbuf(64 + msg_len);
    memcpy(kbuf.data(), r_bytes, 32);
    memcpy(kbuf.data() + 32, pubkey.data(), 32);
    if (msg_len) memcpy(kbuf.data() + 64, msg, msg_len);
    const auto k_wide = sha512_bytes(kbuf.data(), kbuf.size());
    const digest k_scalar = reduce_512_mod_l(k_wide.data());

    const ext_point check_pt = shamir_mul2(s_bytes, ext_basepoint(), k_scalar.data(), ext_neg(a_pt));
    return ext_eq_point(check_pt, r_pt);
}

// ---------------------------------------------------------------- worker_identity

worker_identity::~worker_identity() {
    secure_zero(seed.data(), seed.size());
}

worker_identity worker_identity::from_seed(const digest & s) {
    worker_identity id;
    id.seed = s;
    id.pubkey = ed25519_pubkey_from_seed(s);
    return id;
}

bool worker_identity::generate(worker_identity & out, std::string & err) {
    digest s{};
    FILE * f = fopen("/dev/urandom", "rb");
    if (!f) {
        err = "cannot open /dev/urandom";
        return false;
    }
    const size_t n = fread(s.data(), 1, s.size(), f);
    fclose(f);
    if (n != s.size()) {
        err = "short read from /dev/urandom";
        return false;
    }
    out = from_seed(s);
    secure_zero(s.data(), s.size());
    return true;
}

bool worker_identity::load_or_create(const std::string & path, worker_identity & out, std::string & err) {
    const int fd = ::open(path.c_str(), O_RDONLY);
    if (fd >= 0) {
        std::vector<uint8_t> raw;
        uint8_t chunk[256];
        for (;;) {
            const ssize_t r = ::read(fd, chunk, sizeof(chunk));
            if (r < 0 && errno == EINTR) continue;
            if (r < 0) {
                ::close(fd);
                err = "failed to read key file: " + path;
                return false;
            }
            if (r == 0) break;
            raw.insert(raw.end(), chunk, chunk + r);
            if (raw.size() > 256) break;
        }
        ::close(fd);
        digest s{};
        if (raw.size() == 32) {
            memcpy(s.data(), raw.data(), 32);
        } else {
            std::string trimmed((const char *) raw.data(), raw.size());
            while (!trimmed.empty() && (trimmed.back() == '\n' || trimmed.back() == '\r' || trimmed.back() == ' ' || trimmed.back() == '\t')) {
                trimmed.pop_back();
            }
            if (!parse_hex32(trimmed, s)) {
                err = "key file must be 32 raw bytes or 64 hex chars: " + path;
                return false;
            }
        }
        out = from_seed(s);
        secure_zero(s.data(), s.size());
        secure_zero(raw.data(), raw.size());
        return true;
    }
    if (errno != ENOENT) {
        err = "cannot open key file " + path + ": " + strerror(errno);
        return false;
    }
    if (!generate(out, err)) return false;
    const std::string tmp = path + ".tmp";
    const int wfd = ::open(tmp.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (wfd < 0) {
        err = "cannot create key file " + tmp + ": " + strerror(errno);
        return false;
    }
    const ssize_t w = ::write(wfd, out.seed.data(), out.seed.size());
    const int close_rc = ::close(wfd);
    if (w != (ssize_t) out.seed.size() || close_rc != 0 || ::rename(tmp.c_str(), path.c_str()) != 0) {
        ::unlink(tmp.c_str());
        err = "failed to persist key file " + path;
        return false;
    }
    return true;
}

ed25519_sig worker_identity::sign(const void * msg, size_t len) const {
    return ed25519_sign(seed, msg, len);
}

// ---------------------------------------------------------------- worker_receipt

std::array<uint8_t, WORKER_RECEIPT_SIGNING_BYTES> worker_receipt::signing_bytes() const {
    std::array<uint8_t, WORKER_RECEIPT_SIGNING_BYTES> out{};
    size_t off = 0;
    memcpy(out.data() + off, WORKER_RECEIPT_DOMAIN, 14); off += 14;
    memcpy(out.data() + off, manifest_root.data(), 32); off += 32;
    write_u64_le(out.data() + off, layer_idx); off += 8;
    memcpy(out.data() + off, query_sha256.data(), 32); off += 32;
    memcpy(out.data() + off, b_star_sha256.data(), 32); off += 32;
    memcpy(out.data() + off, y_col_merkle_root.data(), 32); off += 32;
    write_u64_le(out.data() + off, seq); off += 8;
    return out;
}

std::array<uint8_t, WORKER_RECEIPT_WIRE_BYTES> worker_receipt::to_bytes() const {
    std::array<uint8_t, WORKER_RECEIPT_WIRE_BYTES> out{};
    size_t off = 0;
    memcpy(out.data() + off, manifest_root.data(), 32); off += 32;
    write_u64_le(out.data() + off, layer_idx); off += 8;
    memcpy(out.data() + off, query_sha256.data(), 32); off += 32;
    memcpy(out.data() + off, b_star_sha256.data(), 32); off += 32;
    memcpy(out.data() + off, y_col_merkle_root.data(), 32); off += 32;
    write_u64_le(out.data() + off, seq); off += 8;
    memcpy(out.data() + off, worker_pubkey.data(), 32); off += 32;
    memcpy(out.data() + off, signature.data(), 64); off += 64;
    return out;
}

bool worker_receipt::from_bytes(const uint8_t * data, size_t len, worker_receipt & out) {
    if (!data || len != WORKER_RECEIPT_WIRE_BYTES) return false;
    size_t off = 0;
    memcpy(out.manifest_root.data(), data + off, 32); off += 32;
    out.layer_idx = read_u64_le(data + off); off += 8;
    memcpy(out.query_sha256.data(), data + off, 32); off += 32;
    memcpy(out.b_star_sha256.data(), data + off, 32); off += 32;
    memcpy(out.y_col_merkle_root.data(), data + off, 32); off += 32;
    out.seq = read_u64_le(data + off); off += 8;
    memcpy(out.worker_pubkey.data(), data + off, 32); off += 32;
    memcpy(out.signature.data(), data + off, 64); off += 64;
    return true;
}

void worker_receipt::sign_with(const worker_identity & id) {
    worker_pubkey = id.pubkey;
    const auto payload = signing_bytes();
    signature = id.sign(payload.data(), payload.size());
}

bool worker_receipt::verify_strict() const {
    const auto payload = signing_bytes();
    return ed25519_verify_strict(worker_pubkey, payload.data(), payload.size(), signature);
}

// ---------------------------------------------------------------- y_col_tree

digest y_col_tree::leaf_digest(uint32_t col, uint32_t rows, const uint64_t * col_vals) {
    sha256_hasher h;
    h.update_str(WORKER_YCOL_LEAF_DOMAIN);
    h.update_u32(col);
    h.update_u32(rows);
    for (uint32_t r = 0; r < rows; ++r) h.update_u64(col_vals[r]);
    return h.finalize();
}

digest y_col_tree::node_digest(const digest & left, const digest & right) {
    sha256_hasher h;
    h.update_str(WORKER_YCOL_NODE_DOMAIN);
    h.update(left.data(), left.size());
    h.update(right.data(), right.size());
    return h.finalize();
}

y_col_tree y_col_tree::build(size_t rows, size_t total_cols, std::vector<uint64_t> y_row_major) {
    y_col_tree t;
    t.n_rows = rows;
    t.n_cols = total_cols;
    t.y_rm = std::move(y_row_major);
    if (total_cols == 0) {
        t.tree_size = 0;
        t.root_digest = sha256_bytes(WORKER_YCOL_NODE_DOMAIN, strlen(WORKER_YCOL_NODE_DOMAIN));
        return t;
    }
    size_t sz = 1;
    while (sz < total_cols) sz <<= 1;
    t.tree_size = sz;
    t.nodes.assign(2 * sz, digest{});
    std::vector<uint64_t> col_buf(rows);
    for (size_t c = 0; c < total_cols; ++c) {
        for (size_t r = 0; r < rows; ++r) col_buf[r] = t.y_rm[r * total_cols + c];
        t.nodes[sz + c] = leaf_digest((uint32_t) c, (uint32_t) rows, col_buf.data());
    }
    for (size_t i = sz; --i >= 1;) {
        t.nodes[i] = node_digest(t.nodes[2 * i], t.nodes[2 * i + 1]);
    }
    t.root_digest = t.nodes[1];
    return t;
}

y_col_tree y_col_tree::build_units(size_t rows, const std::vector<size_t> & unit_cols,
                                   const std::vector<std::vector<uint64_t>> & unit_y) {
    size_t total_cols = 0;
    for (size_t nc : unit_cols) total_cols += nc;
    std::vector<uint64_t> merged(rows * total_cols, 0);
    size_t col_off = 0;
    for (size_t u = 0; u < unit_cols.size(); ++u) {
        const size_t nc = unit_cols[u];
        for (size_t r = 0; r < rows; ++r) {
            memcpy(merged.data() + r * total_cols + col_off, unit_y[u].data() + r * nc, nc * sizeof(uint64_t));
        }
        col_off += nc;
    }
    return build(rows, total_cols, std::move(merged));
}

bool y_col_tree::open_col(uint64_t seq, uint32_t col, y_col_opening & out) const {
    if (n_cols == 0 || (size_t) col >= n_cols || tree_size == 0) return false;
    out.seq = seq;
    out.col = col;
    out.rows = (uint32_t) n_rows;
    out.total_cols = (uint32_t) n_cols;
    out.values.resize(n_rows);
    for (size_t r = 0; r < n_rows; ++r) out.values[r] = y_rm[r * n_cols + col];
    out.siblings.clear();
    for (size_t idx = tree_size + col; idx > 1; idx >>= 1) {
        out.siblings.push_back(nodes[idx ^ 1]);
    }
    return true;
}

bool y_col_tree::verify_opening(const digest & root, const y_col_opening & op) {
    if (op.total_cols == 0 || op.col >= op.total_cols || op.rows == 0 || op.values.size() != op.rows) return false;
    for (uint64_t v : op.values) {
        if (v >= STREAM_Q) return false;
    }
    size_t sz = 1, depth = 0;
    while (sz < op.total_cols) {
        sz <<= 1;
        ++depth;
    }
    if (op.siblings.size() != depth) return false;
    digest cur = leaf_digest(op.col, op.rows, op.values.data());
    uint32_t idx = op.col;
    for (size_t lvl = 0; lvl < depth; ++lvl) {
        if ((idx & 1u) == 0u) {
            cur = node_digest(cur, op.siblings[lvl]);
        } else {
            cur = node_digest(op.siblings[lvl], cur);
        }
        idx >>= 1;
    }
    return cur == root;
}

// ---------------------------------------------------------------- y_ring_buffer

void y_ring_buffer::set_capacity(size_t capacity) {
    std::lock_guard<std::mutex> lk(mu);
    cap = capacity;
    while (entries.size() > cap) entries.pop_front();
}

size_t y_ring_buffer::capacity() const {
    std::lock_guard<std::mutex> lk(mu);
    return cap;
}

size_t y_ring_buffer::size() const {
    std::lock_guard<std::mutex> lk(mu);
    return entries.size();
}

void y_ring_buffer::push(uint64_t seq, y_col_tree tree) {
    std::lock_guard<std::mutex> lk(mu);
    if (cap == 0) return;
    while (entries.size() >= cap) entries.pop_front();
    entries.push_back({seq, std::move(tree)});
}

bool y_ring_buffer::open(uint64_t seq, uint32_t col, y_col_opening & out) const {
    std::lock_guard<std::mutex> lk(mu);
    for (auto it = entries.rbegin(); it != entries.rend(); ++it) {
        if (it->seq == seq) return it->tree.open_col(seq, col, out);
    }
    return false;
}

// ---------------------------------------------------------------- hex helpers

std::string hex_encode(const uint8_t * data, size_t len) {
    static constexpr char HEX[] = "0123456789abcdef";
    std::string out(len * 2, '0');
    for (size_t i = 0; i < len; ++i) {
        out[2 * i] = HEX[data[i] >> 4];
        out[2 * i + 1] = HEX[data[i] & 0x0fu];
    }
    return out;
}

bool parse_hex32(const std::string & hex, digest & out) {
    size_t start = 0;
    if (hex.size() == 66 && hex[0] == '0' && (hex[1] == 'x' || hex[1] == 'X')) start = 2;
    if (hex.size() - start != 64) return false;
    auto nib = [](char c) -> int {
        if (c >= '0' && c <= '9') return c - '0';
        if (c >= 'a' && c <= 'f') return c - 'a' + 10;
        if (c >= 'A' && c <= 'F') return c - 'A' + 10;
        return -1;
    };
    for (size_t i = 0; i < 32; ++i) {
        const int hi = nib(hex[start + 2 * i]);
        const int lo = nib(hex[start + 2 * i + 1]);
        if (hi < 0 || lo < 0) return false;
        out[i] = (uint8_t) ((hi << 4) | lo);
    }
    return true;
}

} // namespace dpw
