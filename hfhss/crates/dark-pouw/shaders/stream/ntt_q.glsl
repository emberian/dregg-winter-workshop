// SPDX-License-Identifier: Apache-2.0 OR MIT
// Shared definitions of q_mask.comp and q_rows.comp: the native negacyclic NTT over Z_{Q_STREAM}[X] / (X^N + 1) in
// workgroup memory, in the slot order of the CPU NttQ (slot r = value at psi^(2r + 1)). One modulus, no limbs.
//
// Compile-time: N (ring degree), LOGN = log2 N and WGS invocations per workgroup (default 256); invocation t owns the
// elements t + WG q (q < EPC) of every length-N vector it touches.
//
// Table buffer (`tab`, u64 words), built by the host from the CPU NttQ:
//   [0, 2N)            (w, floor(w 2^64 / Q)) for w = psi^brv(i), i < N      (word 2 i, 2 i + 1)
//   [2N, 2N + N/2)     5^-k mod 2N, k < N / 2
//   [2N + N/2, +2)     (n^-1 mod Q, its Shoup quotient)
#extension GL_GOOGLE_include_directive : require
#extension GL_EXT_control_flow_attributes : require
#include "common.glsl"
#include "zq.glsl"

#ifndef N
#error "N (ring degree) must be defined"
#endif
#ifndef LOGN
#error "LOGN must be defined"
#endif
#ifndef WGS
#define WGS 256
#endif
#define WG uint(WGS)
#define EPC ((N) >= WG ? (N) / WG : 1u)
#define BFPT ((N) >= 2u * WG ? (N) / (2u * WG) : 1u)

const uint TAB_HK = 2u * N;
const uint TAB_NINV = 2u * N + N / 2u;

layout(set = 0, binding = 0) readonly buffer Tab { uint64_t tab[]; };

shared uint64_t sh[N];

uint rev(uint i) { return bitfieldReverse(i) >> (32u - LOGN); }

uint64_t subq(uint64_t a, uint64_t b) { return a >= b ? a - b : a + QS - b; }

// a w mod Q for canonical a, ws = floor(w 2^64 / Q) (Shoup); canonical.
uint64_t mul_shoup(uint64_t a, uint64_t w, uint64_t ws) {
    uint64_t r = a * w - mulhi64(a, ws) * QS;
    return r >= QS ? r - QS : r;
}

uint64_t res_small(int v) { return v < 0 ? QS - uint64_t(-v) : uint64_t(v); }

// Forward transform of the natural-order coefficients in `sh` (Cooley-Tukey, psi twist merged into the twiddles).
// On return, after a barrier, slot r is at sh[rev(r)].
void ntt_fwd(uint t) {
    memoryBarrierShared();
    barrier();
    [[dont_unroll]] for (uint s = 0u; s < LOGN; ++s) {
        uint lt = LOGN - 1u - s; // log2 of the half block
        [[unroll]] for (uint q = 0u; q < BFPT; ++q) {
            uint bf = t + WG * q;
            if (bf < N / 2u) {
                uint i = bf >> lt;
                uint lo = (i << (lt + 1u)) + (bf & ((1u << lt) - 1u));
                uint hi = lo + (1u << lt);
                uint wi = 2u * ((1u << s) + i);
                uint64_t u = sh[lo];
                uint64_t v = mul_shoup(sh[hi], tab[wi], tab[wi + 1u]);
                sh[lo] = addq(u, v);
                sh[hi] = subq(u, v);
            }
        }
        memoryBarrierShared();
        barrier();
    }
}
