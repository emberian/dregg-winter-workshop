// SPDX-License-Identifier: Apache-2.0 OR MIT
// Body of ntt.comp, ntt_from.comp and ntt_md.comp.
// Negacyclic NTT / INTT over one RNS prime, Harvey lazy butterflies with Shoup twiddles: the same butterfly
// network, twiddle order and lazy ranges ([0, 4p) until the final reduction) as the CPU `FastNtt`.
//
// One workgroup owns S = 2^logs adjacent length-n lines (n S <= 4096) and keeps them in workgroup memory for
// all log2(n) stages, so the device buffer is read once and written once per line. Group g, line c < S:
//   row mode:    element e  ->  base + (g S + c) n + e                              (contiguous)
//   column mode: g = l (n / S) + zs, element e  ->  base + (l n + e) n + zs S + c   (stride n inside plane l;
//                the S columns of a group are adjacent words, so each stride step reads one run of S)
//
// Variants, compiled as separate modules so the plain transform carries no extra branches (ntt.comp,
// ntt_from.comp, ntt_md.comp define NTT_FROM / NTT_EPILOGUE before including this body):
//   NTT_FROM      read the input from `aux` (out of place, result to `d`)
//   NTT_EPILOGUE  the ModDown epilogue: the transformed value x is not stored; aux[a] = (aux[a] - x) k mod p
//                 instead (k Montgomery)
// Mode bits: 1 inverse, 2 column mode.

layout(local_size_x = 256) in;
layout(set = 0, binding = 0) buffer Data { uint64_t d[]; };
layout(set = 0, binding = 1) readonly buffer Tab { uint64_t tab[]; };
layout(set = 0, binding = 2) buffer Aux { uint64_t aux[]; };
layout(push_constant) uniform Push {
    uint n;
    uint logn;
    uint mode; // bit 0: inverse, bit 1: column mode
    uint pb;
    uint base;
    uint gx;
    uint groups;
    uint logs;
    uint64_t k;
} pc;

shared uint64_t sm[4096];

#include "ntt_fwd_stages.glsl"

// One Gentleman-Sande butterfly: (u, v) -> (u + v reduced below 2p, (u + 2p - v) w).
void ntt_bfly_inv(inout uint64_t u, inout uint64_t v, uint64_t w, uint64_t ws, uint64_t p, uint64_t p2) {
    uint64_t s = u + v;
    uint64_t d = u + p2 - v;
    u = s >= p2 ? s - p2 : s;
    v = NTT_MUL(d, w, ws, p);
}

void store(uint a, uint64_t x, uint64_t p) {
#ifdef NTT_EPILOGUE
    aux[a] = montmul(submod(aux[a], x, p), pc.k, p, tab[pc.pb + TAB_MU]);
#else
    d[a] = x;
#endif
}

void main() {
    uint tid = gl_LocalInvocationID.x;
    uint g = gl_WorkGroupID.y * pc.gx + gl_WorkGroupID.x;
    if (g >= pc.groups) {
        return;
    }
    uint n = pc.n, hn = n >> 1, S = 1u << pc.logs, cm = S - 1u;
    bool inverse = (pc.mode & 1u) != 0u;
    // Element e of line c lives at a0 + e estride + c cstride, and at sm[(e << logs) + c].
    uint a0, estride, cstride;
    if ((pc.mode & 2u) != 0u) {
        uint per = n >> pc.logs;
        uint l = g / per, zs = g - l * per;
        a0 = pc.base + l * n * n + (zs << pc.logs);
        estride = n;
        cstride = 1u;
    } else {
        a0 = pc.base + (g << pc.logs) * n;
        estride = 1u;
        cstride = n;
    }
    uint total = n << pc.logs, bfs = hn << pc.logs;
    uint64_t p = tab[pc.pb + TAB_P], p2 = p << 1;
    for (uint q = tid; q < total; q += 256u) {
        uint a = a0 + (q >> pc.logs) * estride + (q & cm) * cstride;
#ifdef NTT_FROM
        sm[q] = aux[a];
#else
        sm[q] = d[a];
#endif
    }
    memoryBarrierShared();
    barrier();
    if (!inverse) {
        ntt_fwd_stages(tid, n, pc.logn, pc.logs, pc.pb + TAB_TW, p);
        for (uint q = tid; q < total; q += 256u) {
            uint64_t x = sm[q];
            x = x >= p2 ? x - p2 : x;
            store(a0 + (q >> pc.logs) * estride + (q & cm) * cstride, x >= p ? x - p : x, p);
        }
    } else {
        // Gentleman-Sande stages (m, t) and (m / 2, 2t) in pairs over e0, e0 + t, e0 + 2t, e0 + 3t (e0 = 4 I t + j,
        // j < t), in registers, the same butterflies in the same order as one stage at a time; an odd last stage
        // (m = 1) runs alone.
        uint tw = pc.pb + TAB_TW + 2u * n;
        uint lt = 0u, m = hn, quads = (n >> 2) << pc.logs;
        for (; m >= 2u; m >>= 2) {
            uint t = 1u << lt;
            for (uint q = tid; q < quads; q += 256u) {
                uint b = q >> pc.logs, c = q & cm;
                uint I = b >> lt, j = b & (t - 1u);
                uint e0 = 4u * I * t + j;
                uint i0 = (e0 << pc.logs) + c, i1 = ((e0 + t) << pc.logs) + c, i2 = ((e0 + 2u * t) << pc.logs) + c, i3 = ((e0 + 3u * t) << pc.logs) + c;
                uint64_t x0 = sm[i0], x1 = sm[i1], x2 = sm[i2], x3 = sm[i3];
                uint ma = m + 2u * I, mb = (m >> 1) + I;
                ntt_bfly_inv(x0, x1, tab[tw + 2u * ma], tab[tw + 2u * ma + 1u], p, p2);
                ntt_bfly_inv(x2, x3, tab[tw + 2u * (ma + 1u)], tab[tw + 2u * (ma + 1u) + 1u], p, p2);
                ntt_bfly_inv(x0, x2, tab[tw + 2u * mb], tab[tw + 2u * mb + 1u], p, p2);
                ntt_bfly_inv(x1, x3, tab[tw + 2u * mb], tab[tw + 2u * mb + 1u], p, p2);
                sm[i0] = x0;
                sm[i1] = x1;
                sm[i2] = x2;
                sm[i3] = x3;
            }
            memoryBarrierShared();
            barrier();
            lt += 2u;
        }
        if (m == 1u) {
            uint t = 1u << lt;
            for (uint q = tid; q < bfs; q += 256u) {
                uint b = q >> pc.logs, c = q & cm;
                uint j = b & (t - 1u);
                uint iu = (j << pc.logs) + c, iv = iu + (t << pc.logs);
                uint64_t u = sm[iu], v = sm[iv];
                ntt_bfly_inv(u, v, tab[tw + 2u], tab[tw + 3u], p, p2);
                sm[iu] = u;
                sm[iv] = v;
            }
            memoryBarrierShared();
            barrier();
        }
        uint64_t ni = tab[pc.pb + TAB_NINV], nis = tab[pc.pb + TAB_NINV + 1u];
        for (uint q = tid; q < total; q += 256u) {
            uint64_t x = NTT_MUL(sm[q], ni, nis, p);
            x = x >= p2 ? x - p2 : x;
            store(a0 + (q >> pc.logs) * estride + (q & cm) * cstride, x >= p ? x - p : x, p);
        }
    }
}
