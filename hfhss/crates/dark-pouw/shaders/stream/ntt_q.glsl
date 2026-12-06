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

const uint64_t TWO_Q = 2ul * QS;
const uint TAB_HK = 2u * N;
const uint TAB_NINV = 2u * N + N / 2u;

layout(set = 0, binding = 0) readonly buffer Tab { uint64_t tab[]; };

shared uint64_t sh[N];

uint rev(uint i) { return bitfieldReverse(i) >> (32u - LOGN); }

uint64_t red_q(uint64_t x) { return x >= QS ? x - QS : x; }
uint64_t red_2q(uint64_t x) { return x >= TWO_Q ? x - TWO_Q : x; }

// Lazy Shoup product: result in [0, 2Q) for any u64 `a` and `ws = floor(w 2^64 / Q)`.
uint64_t mul_shoup_lazy(uint64_t a, uint64_t w, uint64_t ws) {
    return a * w - mulhi64(a, ws) * QS;
}

// Canonical Shoup product: result in [0, Q).
uint64_t mul_shoup(uint64_t a, uint64_t w, uint64_t ws) {
    return red_q(mul_shoup_lazy(a, w, ws));
}

uint64_t res_small(int v) { return v < 0 ? QS - uint64_t(-v) : uint64_t(v); }

// Forward transform of natural-order coefficients in `sh` using Harvey lazy butterflies ([0, 4Q))
// with a single canonical reduction into [0, Q) at the end. On return, slot r is at sh[rev(r)].
void ntt_fwd(uint t) {
    memoryBarrierShared();
    barrier();
    [[dont_unroll]] for (uint s = 0u; s < LOGN; ++s) {
        uint lt = LOGN - 1u - s; // log2 of the half block
        uint half_blk = 1u << lt;
        uint mask = half_blk - 1u;
        uint tw_base = 1u << s;
        [[unroll]] for (uint q = 0u; q < BFPT; ++q) {
            uint bf = t + WG * q;
            if (bf < N / 2u) {
                uint i = bf >> lt;
                uint lo = (i << (lt + 1u)) + (bf & mask);
                uint hi = lo + half_blk;
                uint wi = 2u * (tw_base + i);
                uint64_t u = red_2q(sh[lo]);
                uint64_t v = mul_shoup_lazy(sh[hi], tab[wi], tab[wi + 1u]);
                sh[lo] = u + v;
                sh[hi] = u + TWO_Q - v;
            }
        }
        memoryBarrierShared();
        barrier();
    }
    [[unroll]] for (uint q = 0u; q < EPC; ++q) {
        uint idx = t + WG * q;
        sh[idx] = red_q(red_2q(sh[idx]));
    }
    memoryBarrierShared();
    barrier();
}
