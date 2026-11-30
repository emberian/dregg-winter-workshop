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
void ntt_fwd_stages(uint tid, uint n, uint logn, uint logs, uint tw, uint64_t p) {
    uint cm = (1u << logs) - 1u, bfs = (n >> 1) << logs;
    uint64_t p2 = p << 1;
    uint lt = logn - 1u;
    for (uint m = 1u; m < n; m <<= 1) {
        uint t = 1u << lt;
        for (uint q = tid; q < bfs; q += NTT_LS) {
            uint b = q >> logs, c = q & cm;
            uint i = b >> lt, j = b & (t - 1u);
            uint iu = ((2u * i * t + j) << logs) + c, iv = iu + (t << logs);
            uint64_t w = tab[tw + 2u * (m + i)], ws = tab[tw + 2u * (m + i) + 1u];
            uint64_t u = sm[iu], v = sm[iv];
            uint64_t uu = u >= p2 ? u - p2 : u;
            uint64_t vv = NTT_MUL(v, w, ws, p);
            sm[iu] = uu + vv;
            sm[iv] = uu + p2 - vv;
        }
        memoryBarrierShared();
        barrier();
        lt -= 1u;
    }
}
