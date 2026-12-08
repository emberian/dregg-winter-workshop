// SPDX-License-Identifier: Apache-2.0 OR MIT
// Ed448 worker identity, signed WorkerReceipt, column-oriented Y Merkle trees,
// and bounded Y ring buffer (see dpw-receipt.h).
#include "dpw-receipt.h"

#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdio>
#include <cstring>
#include <memory>
#include <stdexcept>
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

// ---------------------------------------------------------------- SHAKE256 (FIPS 202)

// SHAKE256 sponge: rate 136 bytes, domain padding 0x1f || ... || 0x80. The state is zeroized on destruction.
class shake256_xof {
  public:
    ~shake256_xof() { secure_zero(st, sizeof(st)); }

    shake256_xof & absorb(const void * data, size_t len) {
        const uint8_t * p = (const uint8_t *) data;
        for (size_t i = 0; i < len; ++i) {
            xor_byte(pos++, p[i]);
            if (pos == RATE) {
                keccak_f1600(st);
                pos = 0;
            }
        }
        return *this;
    }

    void squeeze(uint8_t * out, size_t len) {
        if (!squeezing) {
            xor_byte(pos, 0x1f);
            xor_byte(RATE - 1, 0x80);
            keccak_f1600(st);
            pos = 0;
            squeezing = true;
        }
        for (size_t i = 0; i < len; ++i) {
            if (pos == RATE) {
                keccak_f1600(st);
                pos = 0;
            }
            out[i] = (uint8_t) (st[pos / 8] >> (8 * (pos % 8)));
            ++pos;
        }
    }

  private:
    static constexpr size_t RATE = 136;
    uint64_t st[25] = {};
    size_t pos = 0;
    bool squeezing = false;

    void xor_byte(size_t i, uint8_t b) { st[i / 8] ^= (uint64_t) b << (8 * (i % 8)); }
};

// ---------------------------------------------------------------- GF(p), p = 2^448 - 2^224 - 1
// Eight 56-bit limbs, value = sum l[i] 2^(56 i). 2^448 = 2^224 + 1 (mod p) folds the high half of a product into
// limbs (k - 8) and (k - 4). Every operation returns limbs <= 2^56; fe_to_bytes produces the canonical residue.

constexpr uint64_t M56 = (1ull << 56) - 1ull;

struct fe448 {
    uint64_t l[8];
};

constexpr fe448 FE_ZERO = {{0, 0, 0, 0, 0, 0, 0, 0}};
constexpr fe448 FE_ONE = {{1, 0, 0, 0, 0, 0, 0, 0}};

// Two carry passes with the 2^448 fold; input limbs < 2^63, output limbs <= 2^56.
inline void fe_carry(uint64_t l[8]) {
    for (int pass = 0; pass < 2; ++pass) {
        for (int i = 0; i < 7; ++i) {
            l[i + 1] += l[i] >> 56;
            l[i] &= M56;
        }
        const uint64_t top = l[7] >> 56;
        l[7] &= M56;
        l[0] += top;
        l[4] += top;
    }
}

inline fe448 fe_add(const fe448 & a, const fe448 & b) {
    fe448 r;
    for (int i = 0; i < 8; ++i) r.l[i] = a.l[i] + b.l[i];
    fe_carry(r.l);
    return r;
}

// a - b + 4p, limbwise non-negative for limbs <= 2^56.
inline fe448 fe_sub(const fe448 & a, const fe448 & b) {
    fe448 r;
    for (int i = 0; i < 8; ++i) {
        const uint64_t four_p = i == 4 ? 4 * (M56 - 1) : 4 * M56;
        r.l[i] = a.l[i] + four_p - b.l[i];
    }
    fe_carry(r.l);
    return r;
}

inline fe448 fe_neg(const fe448 & a) {
    return fe_sub(FE_ZERO, a);
}

fe448 fe_reduce_wide(u128 c[15]) {
    for (int k = 14; k >= 8; --k) {
        c[k - 8] += c[k];
        c[k - 4] += c[k];
    }
    for (int i = 0; i < 7; ++i) {
        c[i + 1] += c[i] >> 56;
        c[i] &= M56;
    }
    const u128 top = c[7] >> 56;
    c[7] &= M56;
    c[0] += top;
    c[4] += top;
    fe448 r;
    for (int i = 0; i < 8; ++i) r.l[i] = (uint64_t) c[i];
    fe_carry(r.l);
    return r;
}

fe448 fe_mul(const fe448 & a, const fe448 & b) {
    u128 c[15] = {};
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) c[i + j] += (u128) a.l[i] * (u128) b.l[j];
    }
    return fe_reduce_wide(c);
}

inline fe448 fe_sq(const fe448 & a) {
    return fe_mul(a, a);
}

fe448 fe_mul_small(const fe448 & a, uint64_t s) {
    u128 c[15] = {};
    for (int i = 0; i < 8; ++i) c[i] = (u128) a.l[i] * (u128) s;
    return fe_reduce_wide(c);
}

// Canonical 56-byte little-endian encoding of the residue in [0, p).
void fe_to_bytes(const fe448 & a, uint8_t out[56]) {
    uint64_t l[8];
    memcpy(l, a.l, sizeof(l));
    // Three exact carry-and-fold rounds: the first leaves an overflow of at most one, after which the low part is
    // below 2^233, so the third round cannot overflow and every limb ends below 2^56.
    for (int round = 0; round < 3; ++round) {
        for (int i = 0; i < 7; ++i) {
            l[i + 1] += l[i] >> 56;
            l[i] &= M56;
        }
        const uint64_t top = l[7] >> 56;
        l[7] &= M56;
        l[0] += top;
        l[4] += top;
    }
    for (int i = 0; i < 7; ++i) {
        l[i + 1] += l[i] >> 56;
        l[i] &= M56;
    }
    // l < 2^448 < 2 p; subtract p once when l >= p.
    uint64_t t[8];
    uint64_t borrow = 0;
    for (int i = 0; i < 8; ++i) {
        const uint64_t pi = i == 4 ? M56 - 1 : M56;
        const uint64_t d = l[i] - pi - borrow;
        borrow = d >> 63;
        t[i] = d & M56;
    }
    const uint64_t keep_t = borrow - 1; // all ones when l >= p
    for (int i = 0; i < 8; ++i) l[i] = (t[i] & keep_t) | (l[i] & ~keep_t);
    for (int i = 0; i < 8; ++i) {
        for (int b = 0; b < 7; ++b) out[7 * i + b] = (uint8_t) (l[i] >> (8 * b));
    }
}

// Decodes 56 little-endian bytes; false when the value is not below p.
bool fe_from_bytes_canonical(const uint8_t in[56], fe448 & out) {
    uint64_t borrow = 0;
    for (int i = 0; i < 8; ++i) {
        uint64_t v = 0;
        for (int b = 0; b < 7; ++b) v |= (uint64_t) in[7 * i + b] << (8 * b);
        out.l[i] = v;
        const uint64_t pi = i == 4 ? M56 - 1 : M56;
        borrow = (v - pi - borrow) >> 63;
    }
    return borrow == 1;
}

bool fe_is_zero(const fe448 & a) {
    uint8_t b[56];
    fe_to_bytes(a, b);
    uint8_t acc = 0;
    for (uint8_t v : b) acc |= v;
    return acc == 0;
}

bool fe_eq(const fe448 & a, const fe448 & b) {
    return fe_is_zero(fe_sub(a, b));
}

uint8_t fe_parity(const fe448 & a) {
    uint8_t b[56];
    fe_to_bytes(a, b);
    return b[0] & 1u;
}

// a^e for a public little-endian 448-bit exponent (fixed square-and-multiply schedule per exponent).
fe448 fe_pow(const fe448 & a, const uint8_t e[56]) {
    fe448 r = FE_ONE;
    for (int i = 447; i >= 0; --i) {
        r = fe_sq(r);
        if ((e[i >> 3] >> (i & 7)) & 1u) r = fe_mul(r, a);
    }
    return r;
}

// p - 2 and (p - 3) / 4 as little-endian bytes. p = 2^448 - 2^224 - 1: every bit set except bit 224.
struct fe_exponents {
    uint8_t p_minus_2[56];
    uint8_t p_minus_3_div_4[56];
    fe_exponents() {
        uint8_t p[56];
        memset(p, 0xff, sizeof(p));
        p[28] = 0xfe;
        memcpy(p_minus_2, p, 56);
        p_minus_2[0] = 0xfd;
        uint8_t pm3[56];
        memcpy(pm3, p, 56);
        pm3[0] = 0xfc;
        for (int i = 0; i < 56; ++i) {
            const uint8_t hi = i + 1 < 56 ? pm3[i + 1] : 0;
            p_minus_3_div_4[i] = (uint8_t) ((pm3[i] >> 2) | (hi << 6));
        }
    }
};

const fe_exponents & exponents() {
    static const fe_exponents e;
    return e;
}

inline fe448 fe_inv(const fe448 & a) {
    return fe_pow(a, exponents().p_minus_2);
}

// ---------------------------------------------------------------- Edwards448: x^2 + y^2 = 1 + d x^2 y^2, d = -39081
// Projective (X : Y : Z) with the RFC 8032 section 5.2.4 formulas, complete because d is not a square.

constexpr uint64_t ED448_NEG_D = 39081;

struct pt448 {
    fe448 X, Y, Z;
};

constexpr pt448 PT_IDENTITY = {FE_ZERO, FE_ONE, FE_ONE};

pt448 pt_add(const pt448 & p, const pt448 & q) {
    const fe448 a = fe_mul(p.Z, q.Z);
    const fe448 b = fe_sq(a);
    const fe448 c = fe_mul(p.X, q.X);
    const fe448 d = fe_mul(p.Y, q.Y);
    const fe448 e = fe_neg(fe_mul_small(fe_mul(c, d), ED448_NEG_D));
    const fe448 f = fe_sub(b, e);
    const fe448 g = fe_add(b, e);
    const fe448 h = fe_mul(fe_add(p.X, p.Y), fe_add(q.X, q.Y));
    pt448 r;
    r.X = fe_mul(fe_mul(a, f), fe_sub(fe_sub(h, c), d));
    r.Y = fe_mul(fe_mul(a, g), fe_sub(d, c));
    r.Z = fe_mul(f, g);
    return r;
}

pt448 pt_double(const pt448 & p) {
    const fe448 b = fe_sq(fe_add(p.X, p.Y));
    const fe448 c = fe_sq(p.X);
    const fe448 d = fe_sq(p.Y);
    const fe448 e = fe_add(c, d);
    const fe448 h = fe_sq(p.Z);
    const fe448 j = fe_sub(e, fe_add(h, h));
    pt448 r;
    r.X = fe_mul(fe_sub(b, e), j);
    r.Y = fe_mul(e, fe_sub(c, d));
    r.Z = fe_mul(e, j);
    return r;
}

inline void fe_cswap(fe448 & a, fe448 & b, uint64_t mask) {
    for (int i = 0; i < 8; ++i) {
        const uint64_t t = mask & (a.l[i] ^ b.l[i]);
        a.l[i] ^= t;
        b.l[i] ^= t;
    }
}

inline void pt_cswap(pt448 & a, pt448 & b, uint64_t mask) {
    fe_cswap(a.X, b.X, mask);
    fe_cswap(a.Y, b.Y, mask);
    fe_cswap(a.Z, b.Z, mask);
}

// [k] P for a 448-bit little-endian scalar: Montgomery ladder over complete additions with masked swaps, so the
// sequence of field operations does not depend on k.
pt448 pt_mul(const pt448 & p, const uint8_t k[56]) {
    pt448 r0 = PT_IDENTITY, r1 = p;
    for (int i = 447; i >= 0; --i) {
        const uint64_t mask = 0ull - (uint64_t) ((k[i >> 3] >> (i & 7)) & 1u);
        pt_cswap(r0, r1, mask);
        r1 = pt_add(r0, r1);
        r0 = pt_double(r0);
        pt_cswap(r0, r1, mask);
    }
    secure_zero(&r1, sizeof(r1));
    return r0;
}

void pt_encode(const pt448 & p, uint8_t out[57]) {
    const fe448 zi = fe_inv(p.Z);
    const fe448 x = fe_mul(p.X, zi);
    const fe448 y = fe_mul(p.Y, zi);
    fe_to_bytes(y, out);
    out[56] = (uint8_t) (fe_parity(x) << 7);
}

// RFC 8032 section 5.2.3 decoding, strict: the low seven bits of byte 56 must be zero, y < p, and x = 0 with the sign
// bit set is refused.
bool pt_decode_strict(const uint8_t in[57], pt448 & out) {
    if (in[56] & 0x7fu) return false;
    const uint8_t sign = in[56] >> 7;
    fe448 y;
    if (!fe_from_bytes_canonical(in, y)) return false;
    const fe448 yy = fe_sq(y);
    const fe448 u = fe_sub(FE_ONE, yy);                               // 1 - y^2
    const fe448 v = fe_add(FE_ONE, fe_mul_small(yy, ED448_NEG_D));   // 1 - d y^2
    // x = u^3 v (u^5 v^3)^((p - 3) / 4)
    const fe448 u2 = fe_sq(u);
    const fe448 u3 = fe_mul(u2, u);
    const fe448 u5 = fe_mul(u3, u2);
    const fe448 v3 = fe_mul(fe_sq(v), v);
    fe448 x = fe_mul(fe_mul(u3, v), fe_pow(fe_mul(u5, v3), exponents().p_minus_3_div_4));
    if (!fe_eq(fe_mul(v, fe_sq(x)), u)) return false;
    if (fe_is_zero(x)) {
        if (sign) return false;
    } else if (fe_parity(x) != sign) {
        x = fe_neg(x);
    }
    out.X = x;
    out.Y = y;
    out.Z = FE_ONE;
    return true;
}

bool pt_eq(const pt448 & a, const pt448 & b) {
    return fe_eq(fe_mul(a.X, b.Z), fe_mul(b.X, a.Z)) && fe_eq(fe_mul(a.Y, b.Z), fe_mul(b.Y, a.Z));
}

inline pt448 pt_times4(const pt448 & p) {
    return pt_double(pt_double(p));
}

// [4] P == identity, i.e. P lies in the 4-torsion E[4].
bool pt_is_small_order(const pt448 & p) {
    const pt448 q = pt_times4(p);
    return fe_is_zero(q.X) && fe_eq(q.Y, q.Z);
}

// RFC 8032 Ed448 base point B (canonical encoding).
constexpr uint8_t ED448_BASE_ENC[57] = {
    0x14, 0xfa, 0x30, 0xf2, 0x5b, 0x79, 0x08, 0x98, 0xad, 0xc8, 0xd7, 0x4e, 0x2c, 0x13, 0xbd, 0xfd, 0xc4, 0x39, 0x7c,
    0xe6, 0x1c, 0xff, 0xd3, 0x3a, 0xd7, 0xc2, 0xa0, 0x05, 0x1e, 0x9c, 0x78, 0x87, 0x40, 0x98, 0xa3, 0x6c, 0x73, 0x73,
    0xea, 0x4b, 0x62, 0xc7, 0xc9, 0x56, 0x37, 0x20, 0x76, 0x88, 0x24, 0xbc, 0xb6, 0x6e, 0x71, 0x46, 0x3f, 0x69, 0x00,
};

const pt448 & pt_base() {
    static const pt448 b = [] {
        pt448 p{};
        const bool ok = pt_decode_strict(ED448_BASE_ENC, p);
        (void) ok;
        return p;
    }();
    return b;
}

// ---------------------------------------------------------------- scalars mod L = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885

constexpr uint64_t ED448_L[7] = {
    0x2378c292ab5844f3ull, 0x216cc2728dc58f55ull, 0xc44edb49aed63690ull, 0xffffffff7cca23e9ull,
    0xffffffffffffffffull, 0xffffffffffffffffull, 0x3fffffffffffffffull,
};

// r = (little-endian integer in[0..len)) mod L, bit-serial with a masked conditional subtraction per bit.
void sc_reduce(const uint8_t * in, size_t len, uint64_t r[7]) {
    for (int i = 0; i < 7; ++i) r[i] = 0;
    for (size_t bit = len * 8; bit-- > 0;) {
        // r < L < 2^446, so 2 r + 1 < 2^447 fits in seven words.
        for (int i = 6; i > 0; --i) r[i] = (r[i] << 1) | (r[i - 1] >> 63);
        r[0] = (r[0] << 1) | (uint64_t) ((in[bit >> 3] >> (bit & 7)) & 1u);
        uint64_t t[7];
        uint64_t borrow = 0;
        for (int i = 0; i < 7; ++i) {
            const u128 d = (u128) r[i] - (u128) ED448_L[i] - (u128) borrow;
            t[i] = (uint64_t) d;
            borrow = (uint64_t) (d >> 64) & 1u;
        }
        const uint64_t keep_t = borrow - 1; // all ones when r >= L
        for (int i = 0; i < 7; ++i) r[i] = (t[i] & keep_t) | (r[i] & ~keep_t);
        secure_zero(t, sizeof(t));
    }
}

void sc_to_bytes(const uint64_t s[7], uint8_t out[57]) {
    for (int i = 0; i < 7; ++i) write_u64_le(out + 8 * i, s[i]);
    out[56] = 0;
}

// S < L for the 57-byte little-endian S of a signature (byte 56 must be zero).
bool sc_is_canonical(const uint8_t s[57]) {
    if (s[56] != 0) return false;
    uint64_t borrow = 0;
    for (int i = 0; i < 7; ++i) {
        const u128 d = (u128) read_u64_le(s + 8 * i) - (u128) ED448_L[i] - (u128) borrow;
        borrow = (uint64_t) (d >> 64) & 1u;
    }
    return borrow == 1;
}

// (r + k a) mod L for 56-byte little-endian k, a and r.
void sc_muladd(const uint8_t k[56], const uint8_t a[56], const uint8_t r[56], uint64_t out[7]) {
    uint64_t kw[7], aw[7], prod[15] = {};
    for (int i = 0; i < 7; ++i) {
        kw[i] = read_u64_le(k + 8 * i);
        aw[i] = read_u64_le(a + 8 * i);
    }
    for (int i = 0; i < 7; ++i) {
        u128 carry = 0;
        for (int j = 0; j < 7; ++j) {
            const u128 acc = (u128) prod[i + j] + (u128) kw[i] * (u128) aw[j] + carry;
            prod[i + j] = (uint64_t) acc;
            carry = acc >> 64;
        }
        prod[i + 7] = (uint64_t) carry;
    }
    u128 carry = 0;
    for (int i = 0; i < 15; ++i) {
        const u128 acc = (u128) prod[i] + (u128) (i < 7 ? read_u64_le(r + 8 * i) : 0) + carry;
        prod[i] = (uint64_t) acc;
        carry = acc >> 64;
    }
    uint8_t wide[120];
    for (int i = 0; i < 15; ++i) write_u64_le(wide + 8 * i, prod[i]);
    sc_reduce(wide, sizeof(wide), out);
    secure_zero(wide, sizeof(wide));
    secure_zero(prod, sizeof(prod));
    secure_zero(aw, sizeof(aw));
}

// ---------------------------------------------------------------- RFC 8032 Ed448 (empty context)

constexpr uint8_t ED448_DOM4_EMPTY[10] = {'S', 'i', 'g', 'E', 'd', '4', '4', '8', 0x00, 0x00};

struct ed448_expanded {
    uint8_t a[57];      // clamped secret scalar, byte 56 zero
    uint8_t prefix[57]; // nonce prefix
    ~ed448_expanded() {
        secure_zero(a, sizeof(a));
        secure_zero(prefix, sizeof(prefix));
    }
};

void ed448_expand(const ed448_seed & seed, ed448_expanded & out) {
    uint8_t h[114];
    shake256_xof().absorb(seed.data(), seed.size()).squeeze(h, sizeof(h));
    memcpy(out.a, h, 57);
    out.a[0] &= 0xfcu;
    out.a[55] |= 0x80u;
    out.a[56] = 0;
    memcpy(out.prefix, h + 57, 57);
    secure_zero(h, sizeof(h));
}

// SHAKE256(dom4(0, "") || parts... , 114) mod L, as 56 little-endian bytes.
void ed448_hash_mod_l(const uint8_t * p0, size_t n0, const uint8_t * p1, size_t n1, const void * msg, size_t msg_len,
                      uint8_t out[56]) {
    shake256_xof x;
    x.absorb(ED448_DOM4_EMPTY, sizeof(ED448_DOM4_EMPTY)).absorb(p0, n0).absorb(p1, n1).absorb(msg, msg_len);
    uint8_t wide[114];
    x.squeeze(wide, sizeof(wide));
    uint64_t r[7];
    sc_reduce(wide, sizeof(wide), r);
    for (int i = 0; i < 7; ++i) write_u64_le(out + 8 * i, r[i]);
    secure_zero(wide, sizeof(wide));
    secure_zero(r, sizeof(r));
}

} // namespace

// ---------------------------------------------------------------- SHA-256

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

// ---------------------------------------------------------------- SHAKE256 / Ed448 API

void shake256(const void * data, size_t len, uint8_t * out, size_t out_len) {
    shake256_xof().absorb(data, len).squeeze(out, out_len);
}

ed448_pub ed448_pubkey_from_seed(const ed448_seed & seed) {
    ed448_expanded ex;
    ed448_expand(seed, ex);
    pt448 a_pt = pt_mul(pt_base(), ex.a);
    ed448_pub pk{};
    pt_encode(a_pt, pk.data());
    secure_zero(&a_pt, sizeof(a_pt));
    return pk;
}

ed448_sig ed448_sign(const ed448_seed & seed, const void * msg, size_t msg_len) {
    ed448_expanded ex;
    ed448_expand(seed, ex);
    pt448 a_pt = pt_mul(pt_base(), ex.a);
    uint8_t a_enc[57];
    pt_encode(a_pt, a_enc);

    // r = SHAKE256(dom4 || prefix || M, 114) mod L, R = [r] B
    uint8_t r[56];
    ed448_hash_mod_l(ex.prefix, sizeof(ex.prefix), nullptr, 0, msg, msg_len, r);
    pt448 r_pt = pt_mul(pt_base(), r);
    ed448_sig sig{};
    pt_encode(r_pt, sig.data());

    // k = SHAKE256(dom4 || R || A || M, 114) mod L, S = (r + k a) mod L
    uint8_t k[56];
    ed448_hash_mod_l(sig.data(), 57, a_enc, 57, msg, msg_len, k);
    uint64_t s[7];
    sc_muladd(k, ex.a, r, s);
    sc_to_bytes(s, sig.data() + 57);

    secure_zero(r, sizeof(r));
    secure_zero(s, sizeof(s));
    secure_zero(&a_pt, sizeof(a_pt));
    secure_zero(&r_pt, sizeof(r_pt));
    return sig;
}

bool ed448_verify_strict(const ed448_pub & pubkey, const void * msg, size_t msg_len, const ed448_sig & sig) {
    const uint8_t * r_bytes = sig.data();
    const uint8_t * s_bytes = sig.data() + 57;
    if (!sc_is_canonical(s_bytes)) return false;
    pt448 a_pt, r_pt;
    if (!pt_decode_strict(pubkey.data(), a_pt) || pt_is_small_order(a_pt)) return false;
    if (!pt_decode_strict(r_bytes, r_pt) || pt_is_small_order(r_pt)) return false;

    uint8_t k[56];
    ed448_hash_mod_l(r_bytes, 57, pubkey.data(), 57, msg, msg_len, k);
    // [4] S B == [4] R + [4 k] A
    const pt448 lhs = pt_times4(pt_mul(pt_base(), s_bytes));
    const pt448 rhs = pt_times4(pt_add(r_pt, pt_mul(a_pt, k)));
    return pt_eq(lhs, rhs);
}

// ---------------------------------------------------------------- worker_identity

worker_identity::~worker_identity() {
    secure_zero(seed.data(), seed.size());
}

worker_identity worker_identity::from_seed(const ed448_seed & s) {
    worker_identity id;
    id.seed = s;
    id.pubkey = ed448_pubkey_from_seed(s);
    std::array<uint8_t, 32> xi =
        mldsa44_derive_seed(WORKER_MLDSA44_SEED_DOMAIN, sizeof(WORKER_MLDSA44_SEED_DOMAIN) - 1, s.data(), s.size());
    auto key = std::make_shared<mldsa44_key>();
    mldsa44_keygen(xi.data(), *key);
    secure_zero(xi.data(), xi.size());
    id.mldsa44_pk_hash = sha256_bytes(key->pk.data(), key->pk.size());
    id.mldsa44 = std::move(key);
    return id;
}

bool worker_identity::generate(worker_identity & out, std::string & err) {
    ed448_seed s{};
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
        ed448_seed s{};
        if (raw.size() == s.size()) {
            memcpy(s.data(), raw.data(), s.size());
        } else {
            std::string trimmed((const char *) raw.data(), raw.size());
            while (!trimmed.empty() && (trimmed.back() == '\n' || trimmed.back() == '\r' || trimmed.back() == ' ' || trimmed.back() == '\t')) {
                trimmed.pop_back();
            }
            const bool ok = parse_hex(trimmed, s.data(), s.size());
            secure_zero(&trimmed[0], trimmed.size());
            if (!ok) {
                secure_zero(raw.data(), raw.size());
                err = "key file must be 57 raw bytes or 114 hex chars: " + path;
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

ed448_sig worker_identity::sign(const void * msg, size_t len) const {
    return ed448_sign(seed, msg, len);
}

mldsa44_sig worker_identity::sign_mldsa44(const void * msg, size_t len, const char * ctx) const {
    mldsa44_sig sig{};
    if (!mldsa44 || !mldsa44_sign(*mldsa44, msg, len, ctx, std::strlen(ctx), sig)) {
        throw std::runtime_error("worker ML-DSA-44 signing failed");
    }
    return sig;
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
    memcpy(out.data() + off, worker_pubkey.data(), worker_pubkey.size()); off += worker_pubkey.size();
    memcpy(out.data() + off, signature.data(), signature.size());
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
    memcpy(out.worker_pubkey.data(), data + off, out.worker_pubkey.size()); off += out.worker_pubkey.size();
    memcpy(out.signature.data(), data + off, out.signature.size());
    return true;
}

void worker_receipt::sign_with(const worker_identity & id) {
    worker_pubkey = id.pubkey;
    const auto payload = signing_bytes();
    signature = id.sign(payload.data(), payload.size());
}

bool worker_receipt::verify_strict() const {
    const auto payload = signing_bytes();
    return ed448_verify_strict(worker_pubkey, payload.data(), payload.size(), signature);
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

size_t y_col_tree::footprint_bytes() const {
    return sizeof(y_col_tree) + y_rm.capacity() * sizeof(uint64_t) + nodes.capacity() * sizeof(digest);
}

uint64_t y_ring_buffer::open_session() {
    std::lock_guard<std::mutex> lk(mu);
    const uint64_t id = next_session++;
    sessions[id];
    return id;
}

void y_ring_buffer::close_session(uint64_t session) {
    std::lock_guard<std::mutex> lk(mu);
    const auto it = sessions.find(session);
    if (it == sessions.end() || it->second.closed) return;
    if (it->second.entries.empty()) {
        sessions.erase(it);
        return;
    }
    it->second.closed = true;
    closed_order.emplace(next_close++, session);
}

void y_ring_buffer::evict_front(session_entries & s) {
    entry & e = s.entries.front();
    used -= e.bytes;
    seq_session.erase(e.seq);
    s.entries.pop_front();
}

bool y_ring_buffer::push(uint64_t session, uint64_t seq, y_col_tree tree) {
    const size_t nb = tree.footprint_bytes();
    std::lock_guard<std::mutex> lk(mu);
    if (quota == 0 || nb > budget) return false;
    const auto it = sessions.find(session);
    if (it == sessions.end() || it->second.closed || seq_session.count(seq)) return false;
    session_entries & s = it->second;
    while (s.entries.size() >= quota) evict_front(s);
    while (used + nb > budget && !closed_order.empty()) {
        const auto oldest = closed_order.begin();
        const auto cit = sessions.find(oldest->second);
        evict_front(cit->second);
        if (cit->second.entries.empty()) {
            sessions.erase(cit);
            closed_order.erase(oldest);
        }
    }
    while (used + nb > budget && !s.entries.empty()) evict_front(s);
    if (used + nb > budget) return false;
    used += nb;
    seq_session.emplace(seq, session);
    s.entries.push_back({seq, nb, std::move(tree)});
    return true;
}

bool y_ring_buffer::open(uint64_t seq, uint32_t col, y_col_opening & out) const {
    std::lock_guard<std::mutex> lk(mu);
    const auto sit = seq_session.find(seq);
    if (sit == seq_session.end()) return false;
    const auto & entries = sessions.at(sit->second).entries;
    for (auto it = entries.rbegin(); it != entries.rend(); ++it) {
        if (it->seq == seq) return it->tree.open_col(seq, col, out);
    }
    return false;
}

void y_ring_buffer::set_session_quota(size_t session_quota) {
    std::lock_guard<std::mutex> lk(mu);
    quota = session_quota;
    for (auto & kv : sessions) {
        while (kv.second.entries.size() > quota) evict_front(kv.second);
    }
    for (auto it = closed_order.begin(); it != closed_order.end();) {
        if (sessions.at(it->second).entries.empty()) {
            sessions.erase(it->second);
            it = closed_order.erase(it);
        } else {
            ++it;
        }
    }
}

size_t y_ring_buffer::session_quota() const {
    std::lock_guard<std::mutex> lk(mu);
    return quota;
}

size_t y_ring_buffer::budget_bytes() const {
    std::lock_guard<std::mutex> lk(mu);
    return budget;
}

size_t y_ring_buffer::size() const {
    std::lock_guard<std::mutex> lk(mu);
    return seq_session.size();
}

size_t y_ring_buffer::session_size(uint64_t session) const {
    std::lock_guard<std::mutex> lk(mu);
    const auto it = sessions.find(session);
    return it == sessions.end() ? 0 : it->second.entries.size();
}

size_t y_ring_buffer::retained_bytes() const {
    std::lock_guard<std::mutex> lk(mu);
    return used;
}

// ---------------------------------------------------------------- tab_open_attestation

std::array<uint8_t, TAB_OPEN_ATTEST_SIGNING_BYTES_CONST> tab_open_attestation::signing_bytes(
    const ed448_pub & worker_pubkey, const tab_terms & t) const {
    std::array<uint8_t, TAB_OPEN_ATTEST_SIGNING_BYTES_CONST> out{};
    size_t o = 0;
    auto put = [&](const void * p, size_t n) {
        std::memcpy(out.data() + o, p, n);
        o += n;
    };
    auto put_u64 = [&](uint64_t v) {
        for (int i = 0; i < 8; ++i) out[o++] = (uint8_t) (v >> (8 * i));
    };
    put(TAB_OPEN_ATTEST_DOMAIN_CONST, sizeof(TAB_OPEN_ATTEST_DOMAIN_CONST) - 1);
    put(worker_pubkey.data(), worker_pubkey.size());
    put(escrow_id.data(), 32);
    put(t.tab_id.data(), 32);
    put(t.allowance_id.data(), 32);
    put(t.chain_id.data(), 32);
    put(t.pay_root.data(), 32);
    for (int i = 0; i < 4; ++i) out[o++] = (uint8_t) (t.max_ticks >> (8 * i));
    put_u64(t.unit_price);
    put_u64(funded_cap);
    put_u64(expiry_slot);
    put_u64(not_after_unix_s);
    return out;
}

std::array<uint8_t, TAB_OPEN_ATTEST_BYTES_CONST> tab_open_attestation::to_bytes() const {
    std::array<uint8_t, TAB_OPEN_ATTEST_BYTES_CONST> out{};
    std::memcpy(out.data(), escrow_id.data(), 32);
    for (int i = 0; i < 8; ++i) {
        out[32 + i] = (uint8_t) (funded_cap >> (8 * i));
        out[40 + i] = (uint8_t) (expiry_slot >> (8 * i));
        out[48 + i] = (uint8_t) (not_after_unix_s >> (8 * i));
    }
    std::memcpy(out.data() + 56, attestor.data(), attestor.size());
    std::memcpy(out.data() + 113, signature.data(), signature.size());
    return out;
}

bool tab_open_attestation::from_bytes(const uint8_t * data, size_t len, tab_open_attestation & out) {
    if (len != TAB_OPEN_ATTEST_BYTES_CONST) return false;
    auto u64_at = [&](size_t off) {
        uint64_t v = 0;
        for (int i = 0; i < 8; ++i) v |= (uint64_t) data[off + i] << (8 * i);
        return v;
    };
    std::memcpy(out.escrow_id.data(), data, 32);
    out.funded_cap = u64_at(32);
    out.expiry_slot = u64_at(40);
    out.not_after_unix_s = u64_at(48);
    std::memcpy(out.attestor.data(), data + 56, out.attestor.size());
    std::memcpy(out.signature.data(), data + 113, out.signature.size());
    return true;
}

std::string tab_open_attestation::check(const ed448_pub & worker_pubkey, const tab_terms & t,
                                        const std::vector<ed448_pub> & pinned, uint64_t now_unix_s) const {
    if (std::find(pinned.begin(), pinned.end(), attestor) == pinned.end()) {
        return "TabOpenAttestation attestor is not pinned by this worker";
    }
    if (escrow_id == digest{}) return "TabOpenAttestation names no escrow";
    const unsigned __int128 owed = (unsigned __int128) t.max_ticks * t.unit_price;
    if (funded_cap == 0 || (unsigned __int128) funded_cap < owed) {
        return "TabOpenAttestation funded_cap does not cover max_ticks * unit_price";
    }
    if (now_unix_s >= not_after_unix_s) return "TabOpenAttestation expired";
    const auto msg = signing_bytes(worker_pubkey, t);
    if (!ed448_verify_strict(attestor, msg.data(), msg.size(), signature)) {
        return "TabOpenAttestation Ed448 signature invalid";
    }
    return {};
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

bool parse_hex(const std::string & hex, uint8_t * out, size_t n) {
    size_t start = 0;
    if (hex.size() == 2 * n + 2 && hex[0] == '0' && (hex[1] == 'x' || hex[1] == 'X')) start = 2;
    if (hex.size() - start != 2 * n) return false;
    auto nib = [](char c) -> int {
        if (c >= '0' && c <= '9') return c - '0';
        if (c >= 'a' && c <= 'f') return c - 'a' + 10;
        if (c >= 'A' && c <= 'F') return c - 'A' + 10;
        return -1;
    };
    for (size_t i = 0; i < n; ++i) {
        const int hi = nib(hex[start + 2 * i]);
        const int lo = nib(hex[start + 2 * i + 1]);
        if (hi < 0 || lo < 0) return false;
        out[i] = (uint8_t) ((hi << 4) | lo);
    }
    return true;
}

bool parse_hex32(const std::string & hex, digest & out) {
    return parse_hex(hex, out.data(), out.size());
}

} // namespace dpw
