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
        uint tw = pc.pb + TAB_TW;
        uint lt = pc.logn - 1u;
        for (uint m = 1u; m < n; m <<= 1) {
            uint t = 1u << lt;
            for (uint q = tid; q < bfs; q += 256u) {
                uint b = q >> pc.logs, c = q & cm;
                uint i = b >> lt, j = b & (t - 1u);
                uint iu = ((2u * i * t + j) << pc.logs) + c, iv = iu + (t << pc.logs);
                uint64_t w = tab[tw + 2u * (m + i)], ws = tab[tw + 2u * (m + i) + 1u];
                uint64_t u = sm[iu], v = sm[iv];
                uint64_t uu = u >= p2 ? u - p2 : u;
                uint64_t vv = mul_lazy(v, w, ws, p);
                sm[iu] = uu + vv;
                sm[iv] = uu + p2 - vv;
            }
            memoryBarrierShared();
            barrier();
            lt -= 1u;
        }
        for (uint q = tid; q < total; q += 256u) {
            uint64_t x = sm[q];
            x = x >= p2 ? x - p2 : x;
            store(a0 + (q >> pc.logs) * estride + (q & cm) * cstride, x >= p ? x - p : x, p);
        }
    } else {
        uint tw = pc.pb + TAB_TW + 2u * n;
        uint lt = 0u;
        for (uint m = hn; m >= 1u; m >>= 1) {
            uint t = 1u << lt;
            for (uint q = tid; q < bfs; q += 256u) {
                uint b = q >> pc.logs, c = q & cm;
                uint i = b >> lt, j = b & (t - 1u);
                uint iu = ((2u * i * t + j) << pc.logs) + c, iv = iu + (t << pc.logs);
                uint64_t w = tab[tw + 2u * (m + i)], ws = tab[tw + 2u * (m + i) + 1u];
                uint64_t u = sm[iu], v = sm[iv];
                uint64_t s = u + v;
                sm[iu] = s >= p2 ? s - p2 : s;
                sm[iv] = mul_lazy(u + p2 - v, w, ws, p);
            }
            memoryBarrierShared();
            barrier();
            lt += 1u;
        }
        uint64_t ni = tab[pc.pb + TAB_NINV], nis = tab[pc.pb + TAB_NINV + 1u];
        for (uint q = tid; q < total; q += 256u) {
            uint64_t x = mul_lazy(sm[q], ni, nis, p);
            x = x >= p2 ? x - p2 : x;
            store(a0 + (q >> pc.logs) * estride + (q & cm) * cstride, x >= p ? x - p : x, p);
        }
    }
}
