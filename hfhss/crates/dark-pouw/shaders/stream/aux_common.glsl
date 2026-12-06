// SPDX-License-Identifier: Apache-2.0 OR MIT
// Shared definitions of the stream/*.comp kernels: arithmetic over the 61-bit auxiliary prime P_AUX, the
// 58-bit ciphertext prime Q_STREAM, and one workgroup-resident cyclic NTT of length N.
//
// Compile-time: N (ring degree) and LOGN = log2 N. WG = 256 invocations; invocation t owns the elements
// t + WG q (q < EPC) of every length-N vector it touches.
//
// Table buffer (`tab`, u64 words), built by the host from the CPU `Aux`:
//   [0, 4N)        (w, floor(w 2^64 / P)) for w = psi^idx, idx < 2N         (word 2 idx, 2 idx + 1)
//   [4N, 6N)       the same pair for n^{-1} psi^{-i} mod P, i < N            (inverse-transform post scale)
//   [6N, 6N + N/2) 5^{-k} mod 2N, k < N / 2
//   [6N + N/2]     n^{-1} mod Q_STREAM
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
#define WG 256u
#define EPC ((N) >= WG ? (N) / WG : 1u)
#define BFPT ((N) >= 2u * WG ? (N) / (2u * WG) : 1u)

const uint64_t P = 2104331932528386049ul;
const uint64_t MU = 0x21d528a0abdd9ffful;  // -P^{-1} mod 2^64
const uint TW_POST = 4u * N;
const uint TW_HK = 6u * N;
const uint TW_NINVQ = 6u * N + N / 2u;

layout(set = 0, binding = 0) readonly buffer Tab { uint64_t tab[]; };

shared uint64_t sh[N];

uint rev(uint i) { return bitfieldReverse(i) >> (32u - LOGN); }

// x psi-table entry at word index w2 (value, Shoup quotient), canonical.
uint64_t mul_tw(uint64_t x, uint w2) {
    uint64_t r = mul_lazy(x, tab[w2], tab[w2 + 1u], P);
    return r >= P ? r - P : r;
}

uint64_t to_aux(int64_t v) { return v >= 0l ? uint64_t(v) : P - uint64_t(-v); }
int64_t cen_aux(uint64_t v) { return v > (P >> 1) ? int64_t(v) - int64_t(P) : int64_t(v); }

// Cyclic transform of the data placed in `sh` in bit-reversed order: out[j] = sum_i a[i] w^(ij) with
// w = psi^2 (forward) or w = psi^-2 (inverse; no 1/N scale). Natural order in `sh` on return, after a barrier.
void cyc(bool inv, uint t) {
    memoryBarrierShared();
    barrier();
    [[dont_unroll]] for (uint s = 0u; s < LOGN; ++s) {
        uint half_len = 1u << s;
        [[unroll]] for (uint q = 0u; q < BFPT; ++q) {
            uint bf = t + WG * q;
            if (bf < N / 2u) {
                uint j = bf & (half_len - 1u);
                uint x = ((bf >> s) << (s + 1u)) + j;
                uint idx = j * (N >> s);
                if (inv) {
                    idx = (2u * N - idx) & (2u * N - 1u);
                }
                uint64_t u = sh[x];
                uint64_t v = mul_tw(sh[x + half_len], 2u * idx);
                sh[x] = addmod(u, v, P);
                sh[x + half_len] = submod(u, v, P);
            }
        }
        memoryBarrierShared();
        barrier();
    }
}

