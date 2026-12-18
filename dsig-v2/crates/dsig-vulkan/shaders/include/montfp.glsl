// Prime-field arithmetic on 32-bit limbs, the values of dsig_sidecar::field::MontFp. An element
// is held fully reduced to [0, p) as FP_LIMBS little-endian 32-bit limbs, in its device form:
//   * FP_CANONICAL (2^255 - 19): the value a itself. The product reduces the 512-bit a b by
//     2^256 = 38 and 2^255 = 19 (mod p): 64 limb products and 8 small ones, against 136 for a
//     Montgomery product.
//   * otherwise: Montgomery form a R mod p, R = 2^(32 * FP_LIMBS) (= 2^(64 N) of MontFp<N, _>),
//     the u64 limbs of MontFp split in halves; the product is the CIOS Montgomery product with one
//     final conditional subtraction, the unique a b R^-1 mod p in [0, p), MontFp's.
// fp_to_device and fp_from_device convert from and to MontFp's Montgomery words, fp_canonical
// gives the value a (the bytes a proof writes).
//
// The field is chosen at compile time:
//   FIELD_FP25519   p = 2^255 - 19 (dsig_sidecar::fields::Fp25519), canonical form
//   FIELD_BLS381    the BLS12-381 base field (dsig_sidecar::fields::FpBls381), Montgomery form

#ifdef FIELD_FP25519
#define FP_LIMBS 8
#define FP_CANONICAL 1
const uint FP_P[8] = uint[8](0xffffffedu, 0xffffffffu, 0xffffffffu, 0xffffffffu,
                             0xffffffffu, 0xffffffffu, 0xffffffffu, 0x7fffffffu);
const uint FP_ONE[8] = uint[8](1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u);
// MontFp's R = 2^256 mod p = 38, and R^-1 = 38^-1 mod p.
const uint FP_R[8] = uint[8](38u, 0u, 0u, 0u, 0u, 0u, 0u, 0u);
const uint FP_RINV[8] = uint[8](0x9435e50au, 0x435e50d7u, 0x35e50d79u, 0x5e50d794u,
                                0xe50d7943u, 0x50d79435u, 0x0d79435eu, 0x179435e5u);
#endif

#ifdef FIELD_BLS381
#define FP_LIMBS 12
const uint FP_P[12] = uint[12](0xffffaaabu, 0xb9feffffu, 0xb153ffffu, 0x1eabfffeu, 0xf6b0f624u, 0x6730d2a0u,
                               0xf38512bfu, 0x64774b84u, 0x434bacd7u, 0x4b1ba7b6u, 0x397fe69au, 0x1a0111eau);
// -p^-1 mod 2^32.
const uint FP_INV = 0xfffcfffdu;
// R mod p = 2^384 mod p.
const uint FP_ONE[12] = uint[12](0x0002fffdu, 0x76090000u, 0xc40c0002u, 0xebf4000bu, 0x53c758bau, 0x5f489857u,
                                 0x70525745u, 0x77ce5853u, 0xa256ec6du, 0x5c071a97u, 0xfa80e493u, 0x15f65ec3u);
#endif

#ifndef FP_LIMBS
#error "select a field: -DFIELD_FP25519 or -DFIELD_BLS381"
#endif

#define FP uint[FP_LIMBS]

// a >= p.
bool fp_ge_p(uint a[FP_LIMBS]) {
    bool ge = true;
    bool decided = false;
    [[unroll]] for (int i = FP_LIMBS - 1; i >= 0; --i) {
        if (!decided && a[i] != FP_P[i]) {
            ge = a[i] > FP_P[i];
            decided = true;
        }
    }
    return ge;
}

// a - p (wrapping), the borrow discarded.
void fp_sub_p(inout uint a[FP_LIMBS]) {
    uint borrow = 0u;
    [[unroll]] for (int i = 0; i < FP_LIMBS; ++i) {
        uint d = a[i] - FP_P[i];
        uint b1 = a[i] < FP_P[i] ? 1u : 0u;
        uint d2 = d - borrow;
        uint b2 = d < borrow ? 1u : 0u;
        a[i] = d2;
        borrow = b1 | b2;
    }
}

#ifdef FP_CANONICAL

// a b mod (2^255 - 19).
void fp_mul(uint a[FP_LIMBS], uint b[FP_LIMBS], out uint r[FP_LIMBS]) {
    // The 512-bit product, row by row: t[0 .. 8] start at zero, t[i + 8] is row i's carry.
    uint t[16];
    [[unroll]] for (int j = 0; j < 8; ++j) {
        t[j] = 0u;
    }
    [[unroll]] for (int i = 0; i < 8; ++i) {
        uint64_t c = 0ul;
        uint64_t bi = uint64_t(b[i]);
        [[unroll]] for (int j = 0; j < 8; ++j) {
            uint64_t s = uint64_t(a[j]) * bi + uint64_t(t[i + j]) + c;
            t[i + j] = uint(s);
            c = s >> 32;
        }
        t[i + 8] = uint(c);
    }
    // lo + 38 hi: eight limbs and a top word below 39.
    uint u[8];
    uint64_t c = 0ul;
    [[unroll]] for (int j = 0; j < 8; ++j) {
        uint64_t s = uint64_t(t[j + 8]) * 38ul + uint64_t(t[j]) + c;
        u[j] = uint(s);
        c = s >> 32;
    }
    // Bits 255 and up, at most 77, fold back by 19: the sum is below 2^255 + 1463 < 2p.
    uint top = uint(c) * 2u + (u[7] >> 31);
    u[7] &= 0x7fffffffu;
    uint64_t s0 = uint64_t(u[0]) + uint64_t(19u * top);
    u[0] = uint(s0);
    uint carry = uint(s0 >> 32);
    [[unroll]] for (int j = 1; j < 8; ++j) {
        uint64_t s = uint64_t(u[j]) + uint64_t(carry);
        u[j] = uint(s);
        carry = uint(s >> 32);
    }
    if (fp_ge_p(u)) {
        fp_sub_p(u);
    }
    r = u;
}

// The value a of a device element: the element itself.
void fp_canonical(uint a[FP_LIMBS], out uint r[FP_LIMBS]) {
    r = a;
}

// MontFp's Montgomery word m = a R to the device form a = m R^-1, and back.
void fp_to_device(uint m[FP_LIMBS], out uint r[FP_LIMBS]) {
    fp_mul(m, FP_RINV, r);
}

void fp_from_device(uint a[FP_LIMBS], out uint r[FP_LIMBS]) {
    fp_mul(a, FP_R, r);
}

#else

// CIOS Montgomery product a b R^-1 mod p.
void fp_mul(uint a[FP_LIMBS], uint b[FP_LIMBS], out uint r[FP_LIMBS]) {
    uint t[FP_LIMBS];
    [[unroll]] for (int j = 0; j < FP_LIMBS; ++j) {
        t[j] = 0u;
    }
    uint tn = 0u;
    [[unroll]] for (int i = 0; i < FP_LIMBS; ++i) {
        uint64_t c = 0ul;
        uint64_t bi = uint64_t(b[i]);
        [[unroll]] for (int j = 0; j < FP_LIMBS; ++j) {
            uint64_t s = uint64_t(a[j]) * bi + uint64_t(t[j]) + c;
            t[j] = uint(s);
            c = s >> 32;
        }
        uint64_t s0 = uint64_t(tn) + c;
        tn = uint(s0);
        uint tn1 = uint(s0 >> 32);
        uint m = t[0] * FP_INV;
        uint64_t mm = uint64_t(m);
        uint64_t s1 = mm * uint64_t(FP_P[0]) + uint64_t(t[0]);
        uint64_t c2 = s1 >> 32;
        [[unroll]] for (int j = 1; j < FP_LIMBS; ++j) {
            uint64_t s2 = mm * uint64_t(FP_P[j]) + uint64_t(t[j]) + c2;
            t[j - 1] = uint(s2);
            c2 = s2 >> 32;
        }
        uint64_t s3 = uint64_t(tn) + c2;
        t[FP_LIMBS - 1] = uint(s3);
        tn = tn1 + uint(s3 >> 32);
    }
    if (tn != 0u || fp_ge_p(t)) {
        fp_sub_p(t);
    }
    r = t;
}

// The value a of a device element a R: a R R^-1 mod p (the product by 1).
void fp_canonical(uint a[FP_LIMBS], out uint r[FP_LIMBS]) {
    uint t[FP_LIMBS] = a;
    [[unroll]] for (int i = 0; i < FP_LIMBS; ++i) {
        uint m = t[0] * FP_INV;
        uint64_t mm = uint64_t(m);
        uint64_t s1 = mm * uint64_t(FP_P[0]) + uint64_t(t[0]);
        uint64_t c2 = s1 >> 32;
        [[unroll]] for (int j = 1; j < FP_LIMBS; ++j) {
            uint64_t s2 = mm * uint64_t(FP_P[j]) + uint64_t(t[j]) + c2;
            t[j - 1] = uint(s2);
            c2 = s2 >> 32;
        }
        t[FP_LIMBS - 1] = uint(c2);
    }
    if (fp_ge_p(t)) {
        fp_sub_p(t);
    }
    r = t;
}

// The device form is MontFp's Montgomery form.
void fp_to_device(uint m[FP_LIMBS], out uint r[FP_LIMBS]) {
    r = m;
}

void fp_from_device(uint a[FP_LIMBS], out uint r[FP_LIMBS]) {
    r = a;
}

#endif

// a + b mod p.
void fp_add(uint a[FP_LIMBS], uint b[FP_LIMBS], out uint r[FP_LIMBS]) {
    uint t[FP_LIMBS];
    uint carry = 0u;
    [[unroll]] for (int i = 0; i < FP_LIMBS; ++i) {
        uint64_t s = uint64_t(a[i]) + uint64_t(b[i]) + uint64_t(carry);
        t[i] = uint(s);
        carry = uint(s >> 32);
    }
    if (carry != 0u || fp_ge_p(t)) {
        fp_sub_p(t);
    }
    r = t;
}

// a - b mod p.
void fp_sub(uint a[FP_LIMBS], uint b[FP_LIMBS], out uint r[FP_LIMBS]) {
    uint t[FP_LIMBS];
    uint borrow = 0u;
    [[unroll]] for (int i = 0; i < FP_LIMBS; ++i) {
        uint d = a[i] - b[i];
        uint b1 = a[i] < b[i] ? 1u : 0u;
        uint d2 = d - borrow;
        uint b2 = d < borrow ? 1u : 0u;
        t[i] = d2;
        borrow = b1 | b2;
    }
    if (borrow != 0u) {
        uint carry = 0u;
        [[unroll]] for (int i = 0; i < FP_LIMBS; ++i) {
            uint64_t s = uint64_t(t[i]) + uint64_t(FP_P[i]) + uint64_t(carry);
            t[i] = uint(s);
            carry = uint(s >> 32);
        }
    }
    r = t;
}

// a^(p - 2) = a^-1 (0 for 0), by square and multiply over the bits of p - 2 from the top.
void fp_inv(uint a[FP_LIMBS], out uint r[FP_LIMBS]) {
    uint e[FP_LIMBS] = FP_P;
    e[0] -= 2u;
    uint acc[FP_LIMBS] = FP_ONE;
    for (int i = FP_LIMBS * 32 - 1; i >= 0; --i) {
        fp_mul(acc, acc, acc);
        if (((e[i >> 5] >> uint(i & 31)) & 1u) != 0u) {
            fp_mul(acc, a, acc);
        }
    }
    r = acc;
}
