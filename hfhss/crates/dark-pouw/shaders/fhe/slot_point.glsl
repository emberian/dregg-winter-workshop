// SPDX-License-Identifier: Apache-2.0 OR MIT
// Zero-spill scalarized W-slot transform of one point (`SlotConv::apply`), shared by slot.comp and
// slot_conv.comp. Every fixed-count loop is `[[unroll]]`ed and intermediate arrays are reused in place
// so AMDVLK and RADV keep all state in VGPRs with 0 bytes of scratch VRAM spill.

void slot_point(inout uint64_t xs[18], uint hoff, uint64_t p, uint64_t mu) {
    uint64_t p2 = 2ul * p, p6 = 6ul * p;
    // Reduce x~_v = x[-v mod 18] modulo x^9 -/+ 1 directly into a[9], b[9] (no xt[18] copy!).
    uint64_t a[9], b[9];
    a[0] = xs[0] + xs[9];
    b[0] = xs[0] + p - xs[9];
    [[unroll]] for (uint k = 1u; k < 9u; k++) {
        uint64_t lo = xs[18u - k];
        uint64_t hi = xs[9u - k];
        a[k] = lo + hi;
        b[k] = lo + p - hi;
    }

    // Positive branch (mod x^9 - 1): sa[3], r1_0, r2_0 -> ra[3], then o6_0[6] -> overwrite a[0..9].
    uint64_t sa0 = a[0] + a[3] + a[6];
    uint64_t sa1 = a[1] + a[4] + a[7];
    uint64_t sa2 = a[2] + a[5] + a[8];
    uint64_t hi = 0ul, lo = 0ul;
    mac128(hi, lo, tab[hoff], sa0 + sa1 + sa2);
    uint64_t o1a = redc(hi, lo, p, mu);
    uint64_t r2a0 = sa0 + p6 - sa2;
    uint64_t r2a1 = sa1 + p6 - sa2;
    hi = 0ul; lo = 0ul;
    mac128(hi, lo, tab[hoff + 2u], r2a0);
    mac128(hi, lo, tab[hoff + 3u], r2a1);
    uint64_t o2a0 = redc(hi, lo, p, mu);
    hi = 0ul; lo = 0ul;
    mac128(hi, lo, tab[hoff + 4u], r2a0);
    mac128(hi, lo, tab[hoff + 5u], r2a1);
    uint64_t o2a1 = redc(hi, lo, p, mu);
    uint64_t s2a = o1a + p2 - o2a0 - o2a1;
    uint64_t ra[3] = uint64_t[3](3ul * o2a0 + s2a, 3ul * o2a1 + s2a, s2a);

    uint64_t t6[6];
    [[unroll]] for (uint k = 0u; k < 3u; k++) {
        t6[k] = a[k] + p2 - a[k + 6u];
        t6[k + 3u] = a[k + 3u] + p2 - a[k + 6u];
    }
    uint64_t o6[6];
    [[unroll]] for (uint r = 0u; r < 6u; r++) {
        hi = 0ul; lo = 0ul;
        [[unroll]] for (uint c = 0u; c < 6u; c++) {
            mac128(hi, lo, tab[hoff + 10u + r * 6u + c], t6[c]);
        }
        o6[r] = redc(hi, lo, p, mu);
    }
    [[unroll]] for (uint k = 0u; k < 3u; k++) {
        uint64_t a2 = ra[k] + p2 - o6[k] - o6[k + 3u];
        a[k] = 3ul * o6[k] + a2;
        a[k + 3u] = 3ul * o6[k + 3u] + a2;
        a[k + 6u] = a2;
    }

    // Negative branch (mod x^9 + 1): reuse t6[6] and o6[6], overwrite b[0..9].
    uint64_t sb0 = b[0] + p2 - b[3] + b[6];
    uint64_t sb1 = b[1] + p2 - b[4] + b[7];
    uint64_t sb2 = b[2] + p2 - b[5] + b[8];
    hi = 0ul; lo = 0ul;
    mac128(hi, lo, tab[hoff + 1u], sb0 + p6 - sb1 + sb2);
    uint64_t o1b = redc(hi, lo, p, mu);
    uint64_t r2b0 = sb0 + p6 - sb2;
    uint64_t r2b1 = sb1 + sb2;
    hi = 0ul; lo = 0ul;
    mac128(hi, lo, tab[hoff + 6u], r2b0);
    mac128(hi, lo, tab[hoff + 7u], r2b1);
    uint64_t o2b0 = redc(hi, lo, p, mu);
    hi = 0ul; lo = 0ul;
    mac128(hi, lo, tab[hoff + 8u], r2b0);
    mac128(hi, lo, tab[hoff + 9u], r2b1);
    uint64_t o2b1 = redc(hi, lo, p, mu);
    uint64_t s2b = o1b + p - o2b0 + o2b1;
    uint64_t rb[3] = uint64_t[3](3ul * o2b0 + s2b, 3ul * o2b1 + 3ul * p - s2b, s2b);

    [[unroll]] for (uint k = 0u; k < 3u; k++) {
        t6[k] = b[k] + p2 - b[k + 6u];
        t6[k + 3u] = b[k + 3u] + b[k + 6u];
    }
    [[unroll]] for (uint r = 0u; r < 6u; r++) {
        hi = 0ul; lo = 0ul;
        [[unroll]] for (uint c = 0u; c < 6u; c++) {
            mac128(hi, lo, tab[hoff + 46u + r * 6u + c], t6[c]);
        }
        o6[r] = redc(hi, lo, p, mu);
    }
    [[unroll]] for (uint k = 0u; k < 3u; k++) {
        uint64_t b2 = rb[k] + p - o6[k] + o6[k + 3u];
        b[k] = 3ul * o6[k] + b2;
        b[k + 3u] = 3ul * o6[k + 3u] + 8ul * p - b2;
        b[k + 6u] = b2;
    }

    // Reconstruct mod x^18 - 1 (< 22p), reduce to canonical [0, p).
    uint64_t p11 = 11ul * p;
    [[unroll]] for (uint l = 0u; l < 18u; l++) {
        uint64_t v = l < 9u ? (a[l] + b[l]) : (a[l - 9u] + p11 - b[l - 9u]);
        [[unroll]] for (uint s = 5u; s > 0u; s--) {
            uint64_t mp = p << (s - 1u);
            v = v >= mp ? v - mp : v;
        }
        xs[l] = v;
    }
}
