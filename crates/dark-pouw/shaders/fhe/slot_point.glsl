// SPDX-License-Identifier: Apache-2.0 OR MIT
// The W-slot transform of one point as a function, shared by slot.comp and slot_conv.comp: y_l =
// sum_w h[(l + w) mod 18] x_w mod p by the 82-multiplication CRT convolution of `SlotConv::apply` (see
// slot.comp). Leaf matrices at tab[hoff ..] (Montgomery); inputs canonical, outputs canonical. Include after the
// declaration of the `tab` buffer.

void slot_point(inout uint64_t xs[18], uint hoff, uint64_t p, uint64_t mu) {
    uint64_t p2 = 2ul * p, p6 = 6ul * p;
    // xt[v] = x[-v mod 18].
    uint64_t xt[18];
    for (uint v = 0u; v < 18u; v++) {
        xt[v] = xs[v == 0u ? 0u : 18u - v];
    }
    // Reduce modulo x^9 -/+ 1 (each < 2p).
    uint64_t a[9], b[9];
    for (uint k = 0u; k < 9u; k++) {
        a[k] = xt[k] + xt[k + 9u];
        b[k] = xt[k] + p - xt[k + 9u];
    }
    // y = x^3: modulo y -/+ 1 (< 6p) and y^2 +/- y + 1 (< 4p).
    uint64_t sa[3], sb[3], t6[12];
    for (uint k = 0u; k < 3u; k++) {
        sa[k] = a[k] + a[k + 3u] + a[k + 6u];
        sb[k] = b[k] + p2 - b[k + 3u] + b[k + 6u];
        t6[k] = a[k] + p2 - a[k + 6u];
        t6[k + 3u] = a[k + 3u] + p2 - a[k + 6u];
        t6[6u + k] = b[k] + p2 - b[k + 6u];
        t6[9u + k] = b[k + 3u] + b[k + 6u];
    }
    // Modulo x -/+ 1 (< 18p) and x^2 +/- x + 1 (< 12p).
    uint64_t r1[2] = uint64_t[2](sa[0] + sa[1] + sa[2], sb[0] + p6 - sb[1] + sb[2]);
    uint64_t r2[4] = uint64_t[4](sa[0] + p6 - sa[2], sa[1] + p6 - sa[2], sb[0] + p6 - sb[2], sb[1] + sb[2]);
    // Leaf products: at most 6 terms of (18p) p < p 2^64, reduced once each.
    uint64_t o1[2], o2[4], o6[12];
    for (uint i = 0u; i < 2u; i++) {
        uint64_t hi = 0ul, lo = 0ul;
        mac128(hi, lo, tab[hoff + i], r1[i]);
        o1[i] = redc(hi, lo, p, mu);
        for (uint r = 0u; r < 2u; r++) {
            hi = 0ul;
            lo = 0ul;
            mac128(hi, lo, tab[hoff + 2u + i * 4u + r * 2u], r2[i * 2u]);
            mac128(hi, lo, tab[hoff + 2u + i * 4u + r * 2u + 1u], r2[i * 2u + 1u]);
            o2[i * 2u + r] = redc(hi, lo, p, mu);
        }
        for (uint r = 0u; r < 6u; r++) {
            hi = 0ul;
            lo = 0ul;
            for (uint c = 0u; c < 6u; c++) {
                mac128(hi, lo, tab[hoff + 10u + i * 36u + r * 6u + c], t6[i * 6u + c]);
            }
            o6[i * 6u + r] = redc(hi, lo, p, mu);
        }
    }
    // Reconstruct modulo x^3 -/+ 1 (< 6p).
    uint64_t s2a = o1[0] + p2 - o2[0] - o2[1];
    uint64_t ra[3] = uint64_t[3](3ul * o2[0] + s2a, 3ul * o2[1] + s2a, s2a);
    uint64_t s2b = o1[1] + p - o2[2] + o2[3];
    uint64_t rb[3] = uint64_t[3](3ul * o2[2] + s2b, 3ul * o2[3] + 3ul * p - s2b, s2b);
    // Modulo x^9 -/+ 1 (< 11p), then x^18 - 1 (< 22p), then canonical.
    for (uint k = 0u; k < 3u; k++) {
        uint64_t a2 = ra[k] + p2 - o6[k] - o6[k + 3u];
        a[k] = 3ul * o6[k] + a2;
        a[k + 3u] = 3ul * o6[k + 3u] + a2;
        a[k + 6u] = a2;
        uint64_t b2 = rb[k] + p - o6[6u + k] + o6[9u + k];
        b[k] = 3ul * o6[6u + k] + b2;
        b[k + 3u] = 3ul * o6[9u + k] + 8ul * p - b2;
        b[k + 6u] = b2;
    }
    for (uint l = 0u; l < 18u; l++) {
        uint64_t v = l < 9u ? a[l] + b[l] : a[l - 9u] + 11ul * p - b[l - 9u];
        for (uint s = 5u; s > 0u; s--) {
            uint64_t mp = p << (s - 1u);
            v = v >= mp ? v - mp : v;
        }
        xs[l] = v;
    }
}
