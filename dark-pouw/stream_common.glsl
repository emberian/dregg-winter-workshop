// Arithmetic of the stream_*.comp kernels: the 61-bit auxiliary prime P (ZC_Q_RLWE), the 58-bit ciphertext prime
// STREAM_Q = 2^58 - QC, and for ring kernels one workgroup-resident cyclic NTT of length N.
//
// Table buffer (`tab`, u64 words), built by the host (stream-gpu.cpp):
//   [0, 4N)                        (w, floor(w 2^64 / P)) for w = psi_P^idx, idx < 2N      (word 2 idx, 2 idx + 1)
//   [4N, 6N)                       the same pair for n^{-1} psi_P^{-i} mod P, i < N         (inverse-transform post scale)
//   [6N, 6N + N/2)                 5^{-k} mod 2N, k < N / 2
//   [6N + N/2]                     n^{-1} mod STREAM_Q
//   [6N + N/2 + 1, 10N + N/2 + 1)  (w, floor(w 2^64 / QS)) for w = psi_Q^idx, idx < 2N
//   [10N + N/2 + 1, 12N + N/2 + 1) the same pair for n^{-1} psi_Q^{-i} mod QS, i < N
#extension GL_ARB_gpu_shader_int64 : require
#extension GL_EXT_control_flow_attributes : require

const uint64_t QS = 288230373735792641ul;
const uint64_t QC = 2415919103ul;
const uint64_t M58 = (1ul << 58) - 1ul;
const uint64_t M29 = (1ul << 29) - 1ul;

uint64_t mulhi64(uint64_t a, uint64_t b) {
    uint a0 = uint(a), a1 = uint(a >> 32), b0 = uint(b), b1 = uint(b >> 32);
    uint l00, h00, l01, h01, l10, h10, l11, h11;
    umulExtended(a0, b0, h00, l00);
    umulExtended(a0, b1, h01, l01);
    umulExtended(a1, b0, h10, l10);
    umulExtended(a1, b1, h11, l11);
    uint64_t cross = uint64_t(h00) + uint64_t(l01) + uint64_t(l10);
    return ((uint64_t(h11) << 32) | uint64_t(l11)) + uint64_t(h01) + uint64_t(h10) + (cross >> 32);
}

void mul128(uint64_t a, uint64_t b, out uint64_t hi, out uint64_t lo) {
    uint a0 = uint(a), a1 = uint(a >> 32), b0 = uint(b), b1 = uint(b >> 32);
    uint l00, h00, l01, h01, l10, h10, l11, h11;
    umulExtended(a0, b0, h00, l00);
    umulExtended(a0, b1, h01, l01);
    umulExtended(a1, b0, h10, l10);
    umulExtended(a1, b1, h11, l11);
    uint64_t cross = uint64_t(h00) + uint64_t(l01) + uint64_t(l10);
    lo = (cross << 32) | uint64_t(l00);
    hi = ((uint64_t(h11) << 32) | uint64_t(l11)) + uint64_t(h01) + uint64_t(h10) + (cross >> 32);
}

void mul128_u32(uint64_t a, uint b, out uint64_t hi, out uint64_t lo) {
    uint a0 = uint(a), a1 = uint(a >> 32);
    uint l0, h0, l1, h1;
    umulExtended(a0, b, h0, l0);
    umulExtended(a1, b, h1, l1);
    uint64_t cross = uint64_t(h0) + uint64_t(l1);
    lo = (cross << 32) | uint64_t(l0);
    hi = uint64_t(h1) + (cross >> 32);
}

void u128_mac(inout uint64_t hi, inout uint64_t lo, uint64_t a, uint64_t b) {
    uint64_t ph, pl;
    mul128(a, b, ph, pl);
    uint64_t nlo = lo + pl;
    uint64_t carry = nlo < lo ? 1ul : 0ul;
    lo = nlo;
    hi = hi + ph + carry;
}

uint64_t addq(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= QS ? s - QS : s; }
uint64_t subq(uint64_t a, uint64_t b) { return a >= b ? a - b : a + QS - b; }
uint64_t negq(uint64_t a) { return a == 0ul ? 0ul : QS - a; }
int64_t center_q(uint64_t a) { return a > (QS >> 1) ? int64_t(a) - int64_t(QS) : int64_t(a); }

// Exact reduction mod QS for any 128-bit integer with hi < 2^58 (x < 2^122).
uint64_t mod_q_128(uint64_t hi, uint64_t lo) {
    uint64_t x1 = (hi << 6) | (lo >> 58);
    uint64_t x0 = lo & M58;
    uint64_t yh, yl;
    mul128_u32(x1, uint(QC), yh, yl);
    uint64_t y1 = (yh << 6) | (yl >> 58);
    uint64_t zh, zl;
    mul128_u32(y1, uint(QC), zh, zl);
    uint64_t z1 = (zh << 6) | (zl >> 58);
    uint64_t t = z1 * QC + (zl & M58) + (yl & M58) + x0;
    uint64_t t2 = (t >> 58) * QC + (t & M58);
    return t2 >= QS ? t2 - QS : t2;
}

// m mod Q for m < 2^64. Since m >> 58 <= 63, (m >> 58) * QC + M58 < QS + 64 * QC < 2 * QS.
uint64_t fold64(uint64_t m) {
    uint64_t t = (m >> 58) * QC + (m & M58);
    return t >= QS ? t - QS : t;
}

uint64_t signed_to_q(int64_t v) {
    bool neg = v < 0l;
    uint64_t r = fold64(neg ? uint64_t(-v) : uint64_t(v));
    return (neg && r != 0ul) ? QS - r : r;
}

// Exact h * 2^29 mod QS for h < QS.
uint64_t mulq29(uint64_t h) {
    uint64_t t = (h >> 29) * QC + ((h & M29) << 29); // < 2^61
    uint64_t t2 = (t >> 58) * QC + (t & M58);        // < 2 * QS
    return (t2 >= QS) ? (t2 - QS) : t2;
}

// Exact product a * b mod QS for a, b < QS (< 2^58 => prod < 2^116).
uint64_t mulq(uint64_t a, uint64_t b) {
    uint64_t hi, lo;
    mul128(a, b, hi, lo);
    uint64_t x1 = (hi << 6) | (lo >> 58);
    uint64_t x0 = lo & M58;
    uint64_t yh, yl;
    mul128_u32(x1, uint(QC), yh, yl);
    uint64_t y_hi = (yh << 6) | (yl >> 58);
    uint64_t t = y_hi * QC + (yl & M58) + x0; // max 6.41e18 < 2^63 (zero u64 overflow)
    uint64_t t2 = (t >> 58) * QC + (t & M58); // < 2 * QS
    return (t2 >= QS) ? (t2 - QS) : t2;
}

#ifdef N

#define WG 256u
#define EPC ((N) >= WG ? (N) / WG : 1u)
#define BFPT ((N) >= 2u * WG ? (N) / (2u * WG) : 1u)
#define BF4PT ((N) >= 4u * WG ? (N) / (4u * WG) : 1u)
#define BF8PT ((N) >= 8u * WG ? (N) / (8u * WG) : 1u)

const uint64_t P = 2104331932528386049ul;
const uint64_t MU = 0x21d528a0abdd9ffful; // -P^{-1} mod 2^64
const uint TW_POST = 4u * N;
const uint TW_HK = 6u * N;
const uint TW_NINVQ = 6u * N + N / 2u;
const uint TWQ_POW = 6u * N + N / 2u + 1u;
const uint TWQ_POST = 10u * N + N / 2u + 1u;

layout(set = 0, binding = 0) readonly buffer Tab { uint64_t tab[]; };

shared uint64_t sh[N];

uint rev(uint i) { return bitfieldReverse(i) >> (32u - LOGN); }

uint64_t addp(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= P ? s - P : s; }
uint64_t subp(uint64_t a, uint64_t b) { return a >= b ? a - b : a + P - b; }

// Montgomery product a b 2^-64 mod P.
uint64_t montmul(uint64_t a, uint64_t b) {
    uint64_t hi, lo;
    mul128(a, b, hi, lo);
    uint64_t m = lo * MU;
    uint64_t u = hi + mulhi64(m, P) + (lo != 0ul ? 1ul : 0ul);
    return u >= P ? u - P : u;
}

uint64_t mul_shoup_p(uint64_t x, uint64_t w, uint64_t ws) {
    uint64_t r = x * w - mulhi64(x, ws) * P;
    return r >= P ? r - P : r;
}

// x times the P-table entry at word index w2 (value, Shoup quotient), canonical.
uint64_t mul_tw(uint64_t x, uint w2) {
    return mul_shoup_p(x, tab[w2], tab[w2 + 1u]);
}

uint64_t mul_shoup_q(uint64_t x, uint64_t w, uint64_t ws) {
    uint64_t r = x * w - mulhi64(x, ws) * QS;
    return r >= QS ? r - QS : r;
}

// x times the QS-table entry at word index w2 (value, Shoup quotient), canonical.
uint64_t mul_tw_q(uint64_t x, uint w2) {
    return mul_shoup_q(x, tab[w2], tab[w2 + 1u]);
}

uint64_t to_aux(int64_t v) { return v >= 0l ? uint64_t(v) : P - uint64_t(-v); }
int64_t cen_aux(uint64_t v) { return v > (P >> 1) ? int64_t(v) - int64_t(P) : int64_t(v); }

// Fused 2-stage radix-4 DIT butterfly pass over `sh` mod P (stages s and s+1).
void stage_radix4_p(uint s, bool inv, uint t) {
    uint L = 1u << s;
    uint mask = L - 1u;
    [[unroll]] for (uint q = 0u; q < BF4PT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 4u) {
            uint j = bf & mask;
            uint base = ((bf >> s) << (s + 2u)) + j;
            uint64_t a0 = sh[base];
            uint64_t a1 = sh[base + L];
            uint64_t a2 = sh[base + 2u * L];
            uint64_t a3 = sh[base + 3u * L];

            uint64_t b0, b1, b2, b3;
            if (s == 0u) {
                b0 = addp(a0, a1); b1 = subp(a0, a1);
                b2 = addp(a2, a3); b3 = subp(a2, a3);
            } else {
                uint e0 = j * (N >> s);
                if (inv) e0 = (2u * N - e0) & (2u * N - 1u);
                uint64_t w0 = tab[2u * e0], w0s = tab[2u * e0 + 1u];
                uint64_t t1 = mul_shoup_p(a1, w0, w0s);
                uint64_t t3 = mul_shoup_p(a3, w0, w0s);
                b0 = addp(a0, t1); b1 = subp(a0, t1);
                b2 = addp(a2, t3); b3 = subp(a2, t3);
            }

            uint e1_0 = j * (N >> (s + 1u));
            uint e1_1 = e1_0 + (N >> 1u);
            if (inv) {
                e1_0 = (2u * N - e1_0) & (2u * N - 1u);
                e1_1 = (2u * N - e1_1) & (2u * N - 1u);
            }
            uint64_t u2 = (s == 0u) ? b2 : mul_tw(b2, 2u * e1_0);
            uint64_t u3 = mul_tw(b3, 2u * e1_1);
            sh[base]          = addp(b0, u2);
            sh[base + 2u * L] = subp(b0, u2);
            sh[base + L]      = addp(b1, u3);
            sh[base + 3u * L] = subp(b1, u3);
        }
    }
}

// Fused 3-stage radix-8 DIT butterfly pass over `sh` mod P (stages s, s+1, s+2).
void stage_radix8_p(uint s, bool inv, uint t) {
    uint L = 1u << s;
    uint mask = L - 1u;
    [[unroll]] for (uint q = 0u; q < BF8PT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 8u) {
            uint j = bf & mask;
            uint base = ((bf >> s) << (s + 3u)) + j;
            uint64_t a0 = sh[base];
            uint64_t a1 = sh[base + L];
            uint64_t a2 = sh[base + 2u * L];
            uint64_t a3 = sh[base + 3u * L];
            uint64_t a4 = sh[base + 4u * L];
            uint64_t a5 = sh[base + 5u * L];
            uint64_t a6 = sh[base + 6u * L];
            uint64_t a7 = sh[base + 7u * L];

            uint64_t b0, b1, b2, b3, b4, b5, b6, b7;
            if (s == 0u) {
                b0 = addp(a0, a1); b1 = subp(a0, a1);
                b2 = addp(a2, a3); b3 = subp(a2, a3);
                b4 = addp(a4, a5); b5 = subp(a4, a5);
                b6 = addp(a6, a7); b7 = subp(a6, a7);
            } else {
                uint e0 = j * (N >> s);
                if (inv) e0 = (2u * N - e0) & (2u * N - 1u);
                uint64_t w0 = tab[2u * e0], w0s = tab[2u * e0 + 1u];
                uint64_t t1 = mul_shoup_p(a1, w0, w0s);
                uint64_t t3 = mul_shoup_p(a3, w0, w0s);
                uint64_t t5 = mul_shoup_p(a5, w0, w0s);
                uint64_t t7 = mul_shoup_p(a7, w0, w0s);
                b0 = addp(a0, t1); b1 = subp(a0, t1);
                b2 = addp(a2, t3); b3 = subp(a2, t3);
                b4 = addp(a4, t5); b5 = subp(a4, t5);
                b6 = addp(a6, t7); b7 = subp(a6, t7);
            }

            uint e1_0 = j * (N >> (s + 1u));
            uint e1_1 = e1_0 + (N >> 1u);
            if (inv) {
                e1_0 = (2u * N - e1_0) & (2u * N - 1u);
                e1_1 = (2u * N - e1_1) & (2u * N - 1u);
            }
            uint64_t c0, c1, c2, c3, c4, c5, c6, c7;
            if (s == 0u) {
                c0 = addp(b0, b2); c2 = subp(b0, b2);
                c4 = addp(b4, b6); c6 = subp(b4, b6);
            } else {
                uint64_t w10 = tab[2u * e1_0], w10s = tab[2u * e1_0 + 1u];
                uint64_t u2 = mul_shoup_p(b2, w10, w10s);
                uint64_t u6 = mul_shoup_p(b6, w10, w10s);
                c0 = addp(b0, u2); c2 = subp(b0, u2);
                c4 = addp(b4, u6); c6 = subp(b4, u6);
            }
            {
                uint64_t w11 = tab[2u * e1_1], w11s = tab[2u * e1_1 + 1u];
                uint64_t u3 = mul_shoup_p(b3, w11, w11s);
                uint64_t u7 = mul_shoup_p(b7, w11, w11s);
                c1 = addp(b1, u3); c3 = subp(b1, u3);
                c5 = addp(b5, u7); c7 = subp(b5, u7);
            }

            uint e2_0 = j * (N >> (s + 2u));
            uint e2_1 = e2_0 + (N >> 2u);
            uint e2_2 = e2_0 + (N >> 1u);
            uint e2_3 = e2_0 + 3u * (N >> 2u);
            if (inv) {
                e2_0 = (2u * N - e2_0) & (2u * N - 1u);
                e2_1 = (2u * N - e2_1) & (2u * N - 1u);
                e2_2 = (2u * N - e2_2) & (2u * N - 1u);
                e2_3 = (2u * N - e2_3) & (2u * N - 1u);
            }
            uint64_t v4 = (s == 0u) ? c4 : mul_tw(c4, 2u * e2_0);
            uint64_t v5 = mul_tw(c5, 2u * e2_1);
            uint64_t v6 = mul_tw(c6, 2u * e2_2);
            uint64_t v7 = mul_tw(c7, 2u * e2_3);
            sh[base]          = addp(c0, v4); sh[base + 4u * L] = subp(c0, v4);
            sh[base + L]      = addp(c1, v5); sh[base + 5u * L] = subp(c1, v5);
            sh[base + 2u * L] = addp(c2, v6); sh[base + 6u * L] = subp(c2, v6);
            sh[base + 3u * L] = addp(c3, v7); sh[base + 7u * L] = subp(c3, v7);
        }
    }
}

// Cyclic transform of the data placed in `sh` in bit-reversed order: out[j] = sum_i a[i] w^(ij) with w = psi^2
// (forward) or w = psi^-2 (inverse, no 1/N scale). Natural order in `sh` on return, after a barrier.
// Uses register-tiled radix-8 / radix-4 passes (4 inter-stage barriers for N = 256, 2048, 4096).
void cyc(bool inv, uint t) {
    memoryBarrierShared();
    barrier();
#if LOGN == 11
    stage_radix8_p(0u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix8_p(3u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix8_p(6u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_p(9u, inv, t);
    memoryBarrierShared(); barrier();
#elif LOGN == 12
    stage_radix8_p(0u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix8_p(3u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix8_p(6u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix8_p(9u, inv, t);
    memoryBarrierShared(); barrier();
#elif LOGN == 8
    stage_radix4_p(0u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_p(2u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_p(4u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_p(6u, inv, t);
    memoryBarrierShared(); barrier();
#else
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
                sh[x] = addp(u, v);
                sh[x + half_len] = subp(u, v);
            }
        }
        memoryBarrierShared();
        barrier();
    }
#endif
}

// Fused 2-stage radix-4 DIT butterfly pass over `sh` mod QS (stages s and s+1).
void stage_radix4_q(uint s, bool inv, uint t) {
    uint L = 1u << s;
    uint mask = L - 1u;
    [[unroll]] for (uint q = 0u; q < BF4PT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 4u) {
            uint j = bf & mask;
            uint base = ((bf >> s) << (s + 2u)) + j;
            uint64_t a0 = sh[base];
            uint64_t a1 = sh[base + L];
            uint64_t a2 = sh[base + 2u * L];
            uint64_t a3 = sh[base + 3u * L];

            uint64_t b0, b1, b2, b3;
            if (s == 0u) {
                b0 = addq(a0, a1); b1 = subq(a0, a1);
                b2 = addq(a2, a3); b3 = subq(a2, a3);
            } else {
                uint e0 = j * (N >> s);
                if (inv) e0 = (2u * N - e0) & (2u * N - 1u);
                uint64_t w0 = tab[TWQ_POW + 2u * e0], w0s = tab[TWQ_POW + 2u * e0 + 1u];
                uint64_t t1 = mul_shoup_q(a1, w0, w0s);
                uint64_t t3 = mul_shoup_q(a3, w0, w0s);
                b0 = addq(a0, t1); b1 = subq(a0, t1);
                b2 = addq(a2, t3); b3 = subq(a2, t3);
            }

            uint e1_0 = j * (N >> (s + 1u));
            uint e1_1 = e1_0 + (N >> 1u);
            if (inv) {
                e1_0 = (2u * N - e1_0) & (2u * N - 1u);
                e1_1 = (2u * N - e1_1) & (2u * N - 1u);
            }
            uint64_t u2 = (s == 0u) ? b2 : mul_tw_q(b2, TWQ_POW + 2u * e1_0);
            uint64_t u3 = mul_tw_q(b3, TWQ_POW + 2u * e1_1);
            sh[base]          = addq(b0, u2);
            sh[base + 2u * L] = subq(b0, u2);
            sh[base + L]      = addq(b1, u3);
            sh[base + 3u * L] = subq(b1, u3);
        }
    }
}

// Fused 3-stage radix-8 DIT butterfly pass over `sh` mod QS (stages s, s+1, s+2).
void stage_radix8_q(uint s, bool inv, uint t) {
    uint L = 1u << s;
    uint mask = L - 1u;
    [[unroll]] for (uint q = 0u; q < BF8PT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 8u) {
            uint j = bf & mask;
            uint base = ((bf >> s) << (s + 3u)) + j;
            uint64_t a0 = sh[base];
            uint64_t a1 = sh[base + L];
            uint64_t a2 = sh[base + 2u * L];
            uint64_t a3 = sh[base + 3u * L];
            uint64_t a4 = sh[base + 4u * L];
            uint64_t a5 = sh[base + 5u * L];
            uint64_t a6 = sh[base + 6u * L];
            uint64_t a7 = sh[base + 7u * L];

            uint64_t b0, b1, b2, b3, b4, b5, b6, b7;
            if (s == 0u) {
                b0 = addq(a0, a1); b1 = subq(a0, a1);
                b2 = addq(a2, a3); b3 = subq(a2, a3);
                b4 = addq(a4, a5); b5 = subq(a4, a5);
                b6 = addq(a6, a7); b7 = subq(a6, a7);
            } else {
                uint e0 = j * (N >> s);
                if (inv) e0 = (2u * N - e0) & (2u * N - 1u);
                uint64_t w0 = tab[TWQ_POW + 2u * e0], w0s = tab[TWQ_POW + 2u * e0 + 1u];
                uint64_t t1 = mul_shoup_q(a1, w0, w0s);
                uint64_t t3 = mul_shoup_q(a3, w0, w0s);
                uint64_t t5 = mul_shoup_q(a5, w0, w0s);
                uint64_t t7 = mul_shoup_q(a7, w0, w0s);
                b0 = addq(a0, t1); b1 = subq(a0, t1);
                b2 = addq(a2, t3); b3 = subq(a2, t3);
                b4 = addq(a4, t5); b5 = subq(a4, t5);
                b6 = addq(a6, t7); b7 = subq(a6, t7);
            }

            uint e1_0 = j * (N >> (s + 1u));
            uint e1_1 = e1_0 + (N >> 1u);
            if (inv) {
                e1_0 = (2u * N - e1_0) & (2u * N - 1u);
                e1_1 = (2u * N - e1_1) & (2u * N - 1u);
            }
            uint64_t c0, c1, c2, c3, c4, c5, c6, c7;
            if (s == 0u) {
                c0 = addq(b0, b2); c2 = subq(b0, b2);
                c4 = addq(b4, b6); c6 = subq(b4, b6);
            } else {
                uint64_t w10 = tab[TWQ_POW + 2u * e1_0], w10s = tab[TWQ_POW + 2u * e1_0 + 1u];
                uint64_t u2 = mul_shoup_q(b2, w10, w10s);
                uint64_t u6 = mul_shoup_q(b6, w10, w10s);
                c0 = addq(b0, u2); c2 = subq(b0, u2);
                c4 = addq(b4, u6); c6 = subq(b4, u6);
            }
            {
                uint64_t w11 = tab[TWQ_POW + 2u * e1_1], w11s = tab[TWQ_POW + 2u * e1_1 + 1u];
                uint64_t u3 = mul_shoup_q(b3, w11, w11s);
                uint64_t u7 = mul_shoup_q(b7, w11, w11s);
                c1 = addq(b1, u3); c3 = subq(b1, u3);
                c5 = addq(b5, u7); c7 = subq(b5, u7);
            }

            uint e2_0 = j * (N >> (s + 2u));
            uint e2_1 = e2_0 + (N >> 2u);
            uint e2_2 = e2_0 + (N >> 1u);
            uint e2_3 = e2_0 + 3u * (N >> 2u);
            if (inv) {
                e2_0 = (2u * N - e2_0) & (2u * N - 1u);
                e2_1 = (2u * N - e2_1) & (2u * N - 1u);
                e2_2 = (2u * N - e2_2) & (2u * N - 1u);
                e2_3 = (2u * N - e2_3) & (2u * N - 1u);
            }
            uint64_t v4 = (s == 0u) ? c4 : mul_tw_q(c4, TWQ_POW + 2u * e2_0);
            uint64_t v5 = mul_tw_q(c5, TWQ_POW + 2u * e2_1);
            uint64_t v6 = mul_tw_q(c6, TWQ_POW + 2u * e2_2);
            uint64_t v7 = mul_tw_q(c7, TWQ_POW + 2u * e2_3);
            sh[base]          = addq(c0, v4); sh[base + 4u * L] = subq(c0, v4);
            sh[base + L]      = addq(c1, v5); sh[base + 5u * L] = subq(c1, v5);
            sh[base + 2u * L] = addq(c2, v6); sh[base + 6u * L] = subq(c2, v6);
            sh[base + 3u * L] = addq(c3, v7); sh[base + 7u * L] = subq(c3, v7);
        }
    }
}

// Single radix-2 DIT butterfly pass over `sh` mod QS (used as the final odd stage when LOGN is odd).
void stage_radix2_q(uint s, bool inv, uint t) {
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
            uint64_t v = mul_tw_q(sh[x + half_len], TWQ_POW + 2u * idx);
            sh[x] = addq(u, v);
            sh[x + half_len] = subq(u, v);
        }
    }
}

// Cyclic transform over Z_{QS} of the data placed in `sh` in bit-reversed order.
// Uses low-VGPR register-tiled radix-4 passes (6 barriers for N=2048/4096, 4 for N=256) so SK_CHAIN_PACK stays
// below the 128-VGPR occupancy boundary with 80 live Horner accumulator registers.
void cyc_q(bool inv, uint t) {
    memoryBarrierShared();
    barrier();
#if LOGN == 11
    stage_radix4_q(0u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(2u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(4u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(6u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(8u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix2_q(10u, inv, t);
    memoryBarrierShared(); barrier();
#elif LOGN == 12
    stage_radix4_q(0u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(2u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(4u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(6u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(8u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(10u, inv, t);
    memoryBarrierShared(); barrier();
#elif LOGN == 8
    stage_radix4_q(0u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(2u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(4u, inv, t);
    memoryBarrierShared(); barrier();
    stage_radix4_q(6u, inv, t);
    memoryBarrierShared(); barrier();
#else
    [[dont_unroll]] for (uint s = 0u; s < LOGN; ++s) {
        stage_radix2_q(s, inv, t);
        memoryBarrierShared();
        barrier();
    }
#endif
}

#endif
