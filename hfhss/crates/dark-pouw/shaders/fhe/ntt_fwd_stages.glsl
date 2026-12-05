// SPDX-License-Identifier: Apache-2.0 OR MIT
// The log2(n) forward stages of the negacyclic NTT on S = 2^logs lines held in workgroup memory, element e of
// line c at sm[(e << logs) + c] (the layout of ntt_body.glsl): Harvey lazy butterflies with Shoup twiddles
// from tab[tw ..], values in [0, 4p) on entry and exit. Expects `sm` and `tab` declared and a workgroup of
// NTT_LS invocations (default 256); ends with a workgroup barrier.
// NTT_MUL is the twiddle product (mul_lazy); a timing experiment may define it as something cheaper.
#ifndef NTT_MUL
#define NTT_MUL mul_lazy
#endif
#ifndef NTT_LS
#define NTT_LS 256u
#endif
// One Harvey butterfly: (u, v) -> (u' + v w, u' + 2p - v w), u' = u reduced below 2p.
void ntt_bfly_fwd(inout uint64_t u, inout uint64_t v, uint64_t w, uint64_t ws, uint64_t p, uint64_t p2) {
    uint64_t uu = u >= p2 ? u - p2 : u;
    uint64_t vv = NTT_MUL(v, w, ws, p);
    u = uu + vv;
    v = uu + p2 - vv;
}

// Stages are taken in pairs: stage (m, t) and stage (2m, t / 2) close over the four elements
// e0, e0 + t/2, e0 + t, e0 + 3t/2 (e0 = 2 i t + j, j < t / 2), so one invocation applies both stages to them in
// registers: the same butterflies with the same twiddles in the same order as one stage at a time, hence the
// same words, with half the workgroup-memory traffic and barriers. An odd last stage runs alone.
void ntt_fwd_stages(uint tid, uint n, uint logn, uint logs, uint tw, uint64_t p) {
    uint cm = (1u << logs) - 1u, bfs = (n >> 1) << logs, quads = (n >> 2) << logs;
    uint64_t p2 = p << 1;
    uint lt = logn - 1u;
    uint m = 1u;
    for (; lt >= 1u && m < n; m <<= 2) {
        uint t = 1u << lt, h = t >> 1, lh = lt - 1u;
        for (uint q = tid; q < quads; q += NTT_LS) {
            uint b = q >> logs, c = q & cm;
            uint i = b >> lh, j = b & (h - 1u);
            uint e0 = 2u * i * t + j;
            uint i0 = (e0 << logs) + c, i1 = ((e0 + h) << logs) + c, i2 = ((e0 + t) << logs) + c, i3 = ((e0 + t + h) << logs) + c;
            uint64_t x0 = sm[i0], x1 = sm[i1], x2 = sm[i2], x3 = sm[i3];
            uint64_t w = tab[tw + 2u * (m + i)], ws = tab[tw + 2u * (m + i) + 1u];
            ntt_bfly_fwd(x0, x2, w, ws, p, p2);
            ntt_bfly_fwd(x1, x3, w, ws, p, p2);
            uint mb = 2u * m + 2u * i;
            ntt_bfly_fwd(x0, x1, tab[tw + 2u * mb], tab[tw + 2u * mb + 1u], p, p2);
            ntt_bfly_fwd(x2, x3, tab[tw + 2u * (mb + 1u)], tab[tw + 2u * (mb + 1u) + 1u], p, p2);
            sm[i0] = x0;
            sm[i1] = x1;
            sm[i2] = x2;
            sm[i3] = x3;
        }
        memoryBarrierShared();
        barrier();
        if (lt < 2u) {
            lt = 0u;
            m <<= 2;
            break;
        }
        lt -= 2u;
    }
    if (m < n) {
        // the one remaining stage (logn odd): t = 1
        uint t = 1u << lt;
        for (uint q = tid; q < bfs; q += NTT_LS) {
            uint b = q >> logs, c = q & cm;
            uint i = b >> lt, j = b & (t - 1u);
            uint iu = ((2u * i * t + j) << logs) + c, iv = iu + (t << logs);
            uint64_t u = sm[iu], v = sm[iv];
            ntt_bfly_fwd(u, v, tab[tw + 2u * (m + i)], tab[tw + 2u * (m + i) + 1u], p, p2);
            sm[iu] = u;
            sm[iv] = v;
        }
        memoryBarrierShared();
        barrier();
    }
}
