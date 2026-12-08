// StreamReinsPIRe server kernels, the Metal form of stream_common.glsl and stream_*.comp (see those for the layouts).
// Compiled at run time once per ring degree with DPW_N and DPW_LOGN.
#include <metal_stdlib>
using namespace metal;

#ifndef DPW_N
#define DPW_N 256
#define DPW_LOGN 8
#endif
#define N    uint(DPW_N)
#define LOGN uint(DPW_LOGN)
#define WG   256u
#define EPC  ((DPW_N) >= 256 ? (DPW_N) / 256 : 1)
#define BFPT ((DPW_N) >= 512 ? (DPW_N) / 512 : 1)

constant ulong QS = 288230373735792641UL;
constant ulong QC = 2415919103UL;
constant ulong M58 = (1UL << 58) - 1UL;
constant ulong M29 = (1UL << 29) - 1UL;
constant ulong PAUX = 2104331932528386049UL;
constant ulong MU = 0x21d528a0abdd9fffUL;

inline void mul128(ulong a, ulong b, thread ulong & hi, thread ulong & lo) {
    const uint a0 = uint(a), a1 = uint(a >> 32), b0 = uint(b), b1 = uint(b >> 32);
    const ulong p00 = ulong(a0) * ulong(b0), p01 = ulong(a0) * ulong(b1), p10 = ulong(a1) * ulong(b0), p11 = ulong(a1) * ulong(b1);
    const ulong cross = (p00 >> 32) + (p01 & 0xFFFFFFFFUL) + (p10 & 0xFFFFFFFFUL);
    lo = (cross << 32) | (p00 & 0xFFFFFFFFUL);
    hi = p11 + (p01 >> 32) + (p10 >> 32) + (cross >> 32);
}
inline ulong mulhi64(ulong a, ulong b) {
    ulong hi, lo;
    mul128(a, b, hi, lo);
    return hi;
}
inline ulong addq(ulong a, ulong b) { const ulong s = a + b; return s >= QS ? s - QS : s; }
inline ulong fold64(ulong m) { const ulong t = (m >> 58) * QC + (m & M58); return t >= QS ? t - QS : t; }
inline ulong signed_to_q(long v) {
    const bool neg = v < 0;
    const ulong r = fold64(neg ? ulong(-v) : ulong(v));
    return (neg && r != 0) ? QS - r : r;
}
inline ulong mulq29(ulong h) {
    const ulong t = (h >> 29) * QC + ((h & M29) << 29);
    const ulong t2 = (t >> 58) * QC + (t & M58);
    return t2 >= QS ? t2 - QS : t2;
}
inline ulong mulq(ulong a, ulong b) {
    ulong hi, lo, yh, yl;
    mul128(a, b, hi, lo);
    const ulong x1 = (hi << 6) | (lo >> 58), x0 = lo & M58;
    mul128(x1, QC, yh, yl);
    const ulong y_hi = (yh << 6) | (yl >> 58);
    const ulong t = y_hi * QC + (yl & M58) + x0;
    const ulong t2 = (t >> 58) * QC + (t & M58);
    return t2 >= QS ? t2 - QS : t2;
}

inline uint rev(uint i) { return reverse_bits(i) >> (32u - LOGN); }
inline ulong addp(ulong a, ulong b) { const ulong s = a + b; return s >= PAUX ? s - PAUX : s; }
inline ulong subp(ulong a, ulong b) { return a >= b ? a - b : a + PAUX - b; }
inline ulong montmul(ulong a, ulong b) {
    ulong hi, lo;
    mul128(a, b, hi, lo);
    const ulong m = lo * MU;
    const ulong u = hi + mulhi64(m, PAUX) + (lo != 0 ? 1UL : 0UL);
    return u >= PAUX ? u - PAUX : u;
}
inline ulong mul_tw(device const ulong * tab, ulong x, uint w2) {
    const ulong r = x * tab[w2] - mulhi64(x, tab[w2 + 1]) * PAUX;
    return r >= PAUX ? r - PAUX : r;
}
inline ulong to_aux(long v) { return v >= 0 ? ulong(v) : PAUX - ulong(-v); }
inline long cen_aux(ulong v) { return v > (PAUX >> 1) ? long(v) - long(PAUX) : long(v); }

inline void cyc(device const ulong * tab, threadgroup ulong * sh, bool inv, uint t) {
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint s = 0; s < LOGN; ++s) {
        const uint half_len = 1u << s;
        for (uint q = 0; q < BFPT; ++q) {
            const uint bf = t + WG * q;
            if (bf < N / 2) {
                const uint j = bf & (half_len - 1);
                const uint x = ((bf >> s) << (s + 1)) + j;
                uint idx = j * (N >> s);
                if (inv) idx = (2 * N - idx) & (2 * N - 1);
                const ulong u = sh[x];
                const ulong v = mul_tw(tab, sh[x + half_len], 2 * idx);
                sh[x] = addp(u, v);
                sh[x + half_len] = subp(u, v);
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
}

struct stream_push { uint a, b, c, d; };

// f_{shift / bc, col} mod q, coefficient t + WG q in fq[q] (stream_aux_col.comp mask_poly).
inline void mask_poly(device const ulong * tab, threadgroup ulong * sh, device const uint * wp, device const ulong * aspec,
                      uint ncols, uint kdim, uint mode, uint col, uint shift, uint bc, uint t, thread ulong * fq) {
    const uint nb = (kdim + bc - 1) / bc;
    ulong alo[EPC], ahi[EPC];
    for (uint q = 0; q < EPC; ++q) { alo[q] = 0; ahi[q] = 0; }
    for (uint b = 0; b < nb; ++b) {
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint q = 0; q < EPC; ++q) {
            const uint idx = t + WG * q;
            const uint pos = idx == 0 ? 0 : N - idx;
            int w = 0;
            if (pos >= shift && pos < shift + bc) {
                const uint k = b * bc + (pos - shift);
                if (k < kdim) {
                    w = (mode & 2u) != 0 ? extract_bits(int(wp[(k >> 1) * ncols + col]), (k & 1u) * 16u, 16u)
                                         : extract_bits(int(wp[(k >> 2) * ncols + col]), (k & 3u) * 8u, 8u);
                }
            }
            sh[rev(idx)] = mul_tw(tab, to_aux(idx == 0 ? long(w) : -long(w)), 2 * idx);
        }
        cyc(tab, sh, false, t);
        for (uint q = 0; q < EPC; ++q) {
            const uint j = t + WG * q;
            const ulong w = sh[j];
            alo[q] = addp(alo[q], montmul(aspec[(2 * b) * N + j], w));
            ahi[q] = addp(ahi[q], montmul(aspec[(2 * b + 1) * N + j], w));
        }
    }
    for (uint limb = 0; limb < 2; ++limb) {
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint q = 0; q < EPC; ++q) sh[rev(t + WG * q)] = limb == 0 ? alo[q] : ahi[q];
        cyc(tab, sh, true, t);
        for (uint q = 0; q < EPC; ++q) {
            const uint idx = t + WG * q;
            const ulong c = ulong(cen_aux(mul_tw(tab, sh[idx], 4 * N + 2 * idx)));
            if (limb == 0) alo[q] = c; else ahi[q] = c;
        }
    }
    const ulong ninv = tab[6 * N + N / 2];
    for (uint q = 0; q < EPC; ++q) fq[q] = mulq(addq(signed_to_q(long(alo[q])), mulq29(signed_to_q(long(ahi[q])))), ninv);
}

// See stream_aux_col.comp: op (mode bits 30..31) 0 = direct, 1 = column spectra into F, 2 = rotated out of F.
kernel void stream_aux_col(constant stream_push & pc [[buffer(0)]], device const ulong * tab [[buffer(1)]], device ulong * S [[buffer(2)]],
                           device const uint * wp [[buffer(3)]], device const ulong * aspec [[buffer(4)]], device ulong * F [[buffer(5)]],
                           uint t [[thread_index_in_threadgroup]], uint i [[threadgroup_position_in_grid]]) {
    threadgroup ulong sh[DPW_N];
    const uint jb = pc.a, ncols = pc.b, kdim = pc.c, mode = pc.d;
    const uint op = mode >> 30;
    const uint raw_bc = (mode >> 2) & 0x3FFFu;
    const uint raw_pr = (mode >> 16) & 0x3FFFu;
    const uint bc = raw_bc == 0u ? N : raw_bc;
    const uint pr = raw_pr == 0u ? 1u : raw_pr;
    ulong fq[EPC];
    if (op == 1u) {
        const uint col = jb + i;
        if (col >= ncols) return;
        mask_poly(tab, sh, wp, aspec, ncols, kdim, mode, col, 0, bc, t, fq);
        for (uint q = 0; q < EPC; ++q) F[ulong(col) * N + t + WG * q] = fq[q];
        return;
    }
    const uint flat_idx = jb * N + i;
    if (flat_idx >= pr * ncols) {
        for (uint q = 0; q < EPC; ++q) fq[q] = 0;
    } else {
        const uint row_slot = pr == 1u ? 0u : (flat_idx / ncols);
        const uint col = pr == 1u ? flat_idx : (flat_idx - row_slot * ncols);
        const uint shift = row_slot * bc;
        if (op == 2u) {
            for (uint q = 0; q < EPC; ++q) {
                const uint src = t + WG * q + shift;
                if (src < N) {
                    fq[q] = F[ulong(col) * N + src];
                } else {
                    const ulong v = F[ulong(col) * N + src - N];
                    fq[q] = v == 0 ? 0 : QS - v;
                }
            }
        } else {
            mask_poly(tab, sh, wp, aspec, ncols, kdim, mode, col, shift, bc, t, fq);
        }
    }
    for (uint limb = 0; limb < 2; ++limb) {
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint q = 0; q < EPC; ++q) {
            const uint idx = t + WG * q;
            const long c = fq[q] > (QS >> 1) ? long(fq[q]) - long(QS) : long(fq[q]);
            const long lo = long(ulong(c + (1L << 28)) & M29) - (1L << 28);
            sh[rev(idx)] = mul_tw(tab, to_aux(limb == 0 ? lo : (c - lo) >> 29), 2 * idx);
        }
        cyc(tab, sh, false, t);
        for (uint q = 0; q < EPC; ++q) {
            const uint j = t + WG * q;
            S[ulong(limb) * N * N + ulong(j) * N + i] = sh[j];
        }
    }
}

kernel void stream_aux_dft(constant stream_push & pc [[buffer(0)]], device const ulong * tab [[buffer(1)]], device ulong * S [[buffer(2)]],
                           uint t [[thread_index_in_threadgroup]], uint r [[threadgroup_position_in_grid]]) {
    threadgroup ulong sh[DPW_N];
    for (uint q = 0; q < EPC; ++q) {
        const uint i = t + WG * q;
        sh[rev(i)] = mul_tw(tab, S[ulong(r) * N + i], 2 * i);
    }
    cyc(tab, sh, false, t);
    for (uint q = 0; q < EPC; ++q) {
        const uint j = t + WG * q;
        S[ulong(r) * N + j] = sh[j];
    }
}

kernel void stream_aux_out(constant stream_push & pc [[buffer(0)]], device const ulong * tab [[buffer(1)]], device const ulong * S [[buffer(2)]],
                           device ulong * O [[buffer(3)]], uint t [[thread_index_in_threadgroup]], uint p [[threadgroup_position_in_grid]]) {
    threadgroup ulong sh[DPW_N];
    const bool minus = p >= N / 2;
    const uint k = minus ? p - N / 2 : p;
    const uint hk = uint(tab[6 * N + k]);
    ulong vlo[EPC];
    for (uint limb = 0; limb < 2; ++limb) {
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for (uint q = 0; q < EPC; ++q) {
            const uint s = t + WG * q;
            const uint r = minus ? N - 1 - s : s;
            uint e = ((2 * r + 1) * hk) & (2 * N - 1);
            if (minus) e = (2 * N - e) & (2 * N - 1);
            sh[rev(s)] = S[ulong(limb) * N * N + ulong(r) * N + ((e - 1) >> 1)];
        }
        cyc(tab, sh, true, t);
        for (uint q = 0; q < EPC; ++q) {
            const uint idx = t + WG * q;
            const ulong v = signed_to_q(cen_aux(mul_tw(tab, sh[idx], 4 * N + 2 * idx)));
            if (limb == 0) vlo[q] = v; else O[ulong(p) * N + idx] = addq(vlo[q], mulq29(v));
        }
    }
}

kernel void stream_scan(constant stream_push & pc [[buffer(0)]], device const uint * wp [[buffer(1)]], device const uint * bp [[buffer(2)]],
                        device ulong * outv [[buffer(3)]], uint3 gid [[thread_position_in_grid]], uint3 wg [[threadgroup_position_in_grid]]) {
    const uint rows = pc.a, k4n = pc.b, ncols = pc.c, planes = pc.d & 15u;
    const bool wide16 = (pc.d & 0x80u) != 0u;
    const uint col = gid.x, row0 = (pc.d >> 8) + wg.y * 4u;
    if (col >= ncols) return;
    if (wide16) {
        long acc64[4][8];
        for (uint r = 0; r < 4; ++r) for (uint u = 0; u < 8; ++u) acc64[r][u] = 0;
        for (uint k4 = 0; k4 < k4n; ++k4) {
            const short2 w01 = as_type<short2>(wp[ulong(2u * k4) * ncols + col]);
            const short2 w23 = as_type<short2>(wp[ulong(2u * k4 + 1u) * ncols + col]);
            const long w0 = long(w01.x), w1 = long(w01.y), w2 = long(w23.x), w3 = long(w23.y);
            for (uint r = 0; r < 4; ++r) {
                if (row0 + r >= rows) continue;
                for (uint u = 0; u < planes; ++u) {
                    const char4 a = as_type<char4>(bp[(ulong(u) * rows + row0 + r) * k4n + k4]);
                    acc64[r][u] += long(a.x) * w0 + long(a.y) * w1 + long(a.z) * w2 + long(a.w) * w3;
                }
            }
        }
        for (uint r = 0; r < 4; ++r) {
            if (row0 + r >= rows) continue;
            ulong s = 0;
            for (uint u = 0; u < planes; ++u) s = addq(s, mulq(signed_to_q(acc64[r][u]), 1UL << (8 * u)));
            outv[ulong(row0 + r) * ncols + col] = s;
        }
        return;
    }
    int acc[4][8];
    for (uint r = 0; r < 4; ++r) for (uint u = 0; u < 8; ++u) acc[r][u] = 0;
    for (uint k4 = 0; k4 < k4n; ++k4) {
        const char4 w = as_type<char4>(wp[ulong(k4) * ncols + col]);
        const int4 wi = int4(w);
        for (uint r = 0; r < 4; ++r) {
            if (row0 + r >= rows) continue;
            for (uint u = 0; u < planes; ++u) {
                const int4 a = int4(as_type<char4>(bp[(ulong(u) * rows + row0 + r) * k4n + k4]));
                const int4 m = a * wi;
                acc[r][u] += m.x + m.y + m.z + m.w;
            }
        }
    }
    for (uint r = 0; r < 4; ++r) {
        if (row0 + r >= rows) continue;
        ulong s = 0;
        for (uint u = 0; u < planes; ++u) s = addq(s, mulq(signed_to_q(long(acc[r][u])), 1UL << (8 * u)));
        outv[ulong(row0 + r) * ncols + col] = s;
    }
}
