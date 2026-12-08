// SPDX-License-Identifier: Apache-2.0 OR MIT
// FIPS 204 ML-DSA-44: key generation from a 32-byte seed, deterministic signing (rnd = 0^32) and verification of
// pure messages with a context string (M' = 0 || |ctx| || ctx || M). Self-contained over dark-pouw's
// Keccak-f[1600]; byte-for-byte equal to qsag-cred's fips204_ntt and to the NIST ACVP vectors in
// qa/mldsa44-kat.txt (llama-dark-pouw-test-mldsa44).
#pragma once

#include <array>
#include <cstddef>
#include <cstdint>

namespace dpw {

constexpr size_t MLDSA44_PK_BYTES   = 1312;
constexpr size_t MLDSA44_SIG_BYTES  = 2420;
constexpr size_t MLDSA44_SEED_BYTES = 32;

using mldsa44_pk  = std::array<uint8_t, MLDSA44_PK_BYTES>;
using mldsa44_sig = std::array<uint8_t, MLDSA44_SIG_BYTES>;

// Expanded signing key: the public key, the NTT-domain matrix and secret vectors. The secret parts are
// volatile-zeroized on destruction. About 34 KiB; keep it on the heap.
struct mldsa44_key {
    mldsa44_pk pk{};
    uint8_t    rho[32]{};
    uint8_t    k_seed[32]{};
    uint8_t    tr[64]{};
    uint32_t   a_hat[4][4][256]{};
    uint32_t   s1_hat[4][256]{};
    uint32_t   s2_hat[4][256]{};
    uint32_t   t0_hat[4][256]{};

    mldsa44_key() = default;
    mldsa44_key(const mldsa44_key &) = delete;
    mldsa44_key & operator=(const mldsa44_key &) = delete;
    ~mldsa44_key();
};

// ML-DSA.KeyGen_internal(xi) (FIPS 204 Algorithm 6).
void mldsa44_keygen(const uint8_t xi[MLDSA44_SEED_BYTES], mldsa44_key & out);

// ML-DSA.Sign with rnd = 0^32. False only when ctx_len > 255.
bool mldsa44_sign(const mldsa44_key & key, const void * msg, size_t msg_len, const void * ctx, size_t ctx_len,
                  mldsa44_sig & out);

// ML-DSA.Verify (FIPS 204 Algorithm 3), including the strict hint encoding of Algorithm 21.
bool mldsa44_verify(const mldsa44_pk & pk, const void * msg, size_t msg_len, const void * ctx, size_t ctx_len,
                    const mldsa44_sig & sig);

// SHAKE256(domain || seed, 32): an ML-DSA-44 seed xi derived from another secret seed.
std::array<uint8_t, 32> mldsa44_derive_seed(const void * domain, size_t domain_len, const void * seed, size_t seed_len);

} // namespace dpw
