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
//   [12N + N/2 + 1, 14N + N/2 + 1) compact (w, floor(w 2^64 / QS)) for psi_Q^(2k), k < N     (TWQ_W2)
//   [14N + N/2 + 1, 15N + N/2 + 1) compact psi_Q^i mod QS, i < N                             (TWQ_PSI)
#extension GL_ARB_gpu_shader_int64 : require
#extension GL_EXT_control_flow_attributes : require

const uint64_t QS = 288230373735792641ul;
const uint64_t Q2 = 2ul * QS;
const uint64_t Q4 = 4ul * QS;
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
    uvec2 av = unpackUint2x32(a);
    uint l0, h0, l1, h1;
    umulExtended(av.x, b, h0, l0);
    umulExtended(av.y, b, h1, l1);
    uint64_t top = packUint2x32(uvec2(l1, h1)) + uint64_t(h0);
    uvec2 tv = unpackUint2x32(top);
    lo = packUint2x32(uvec2(l0, tv.x));
    hi = uint64_t(tv.y);
}

// Fast 128-bit MAC for canonical inputs a, b < QS (< 2^58 => a1, b1 < 2^26 => cross < 2^59 < 2^64).
// Uses native 64-bit carries (zero uaddCarry duplicate ALU ops and zero 64-bit shifts).
void u128_mac(inout uint64_t hi, inout uint64_t lo, uint64_t a, uint64_t b) {
    uvec2 av = unpackUint2x32(a);
    uvec2 bv = unpackUint2x32(b);
    uint h00, l00, h01, l01, h10, l10, h11, l11;
    umulExtended(av.x, bv.x, h00, l00);
    umulExtended(av.x, bv.y, h01, l01);
    umulExtended(av.y, bv.x, h10, l10);
    umulExtended(av.y, bv.y, h11, l11);
    uint64_t cross = packUint2x32(uvec2(l01, h01)) + packUint2x32(uvec2(l10, h10)) + uint64_t(h00);
    uvec2 cv = unpackUint2x32(cross);
    uint64_t prod_lo = packUint2x32(uvec2(l00, cv.x));
    uint64_t prod_hi = packUint2x32(uvec2(l11, h11)) + uint64_t(cv.y);
    uint64_t new_lo = lo + prod_lo;
    hi = hi + prod_hi + uint64_t(new_lo < lo);
    lo = new_lo;
}

uint64_t addq(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= QS ? s - QS : s; }
uint64_t subq(uint64_t a, uint64_t b) { uint64_t d = a - b; return a >= b ? d : d + QS; }
uint64_t negq(uint64_t a) { return a == 0ul ? 0ul : QS - a; }
int64_t center_q(uint64_t a) { return a > (QS >> 1) ? int64_t(a) - int64_t(QS) : int64_t(a); }

// Zero-multiply lazy reduction mod QS into [0, QS + 64 * QC) (< 1.000001 * 2^58) for any m < 2^64.
// Safe as input to u128_mac (cross < 2^60, hi < 2^58 for all ell <= 63).
uint64_t fold64_lazy(uint64_t m) {
    uvec2 mv = unpackUint2x32(m);
    uint x1 = mv.y >> 26u;
    uint x9 = x1 + (x1 << 3u);
    uint64_t lo58 = packUint2x32(uvec2(mv.x, mv.y & 0x03FFFFFFu));
    uint64_t x1_qc = packUint2x32(uvec2(x9 << 28u, x9 >> 4u)) - uint64_t(x1);
    return lo58 + x1_qc;
}

// Zero-multiply canonical reduction m mod QS for any m < 2^64 (pure 32-bit shift/pack, zero 64-bit shifts).
// Since x1 = m >> 58 <= 63, x1 * QC = ((x1 * 9) << 28) - x1 and (m & M58) + x1 * QC < QS + 64 * QC < 2 * QS.
uint64_t fold64(uint64_t m) {
    uint64_t t = fold64_lazy(m);
    return t >= QS ? t - QS : t;
}

// Exact reduction mod QS for any 128-bit integer with hi < 2^58 (x < 2^122; zero 64-bit shifts).
uint64_t mod_q_128(uint64_t hi, uint64_t lo) {
    uvec2 hv = unpackUint2x32(hi);
    uvec2 lv = unpackUint2x32(lo);
    uint64_t x0 = packUint2x32(uvec2(lv.x, lv.y & 0x03FFFFFFu));
    uint64_t x1 = packUint2x32(uvec2((hv.x << 6u) | (lv.y >> 26u), (hv.y << 6u) | (hv.x >> 26u)));
    uint64_t yh, yl;
    mul128_u32(x1, uint(QC), yh, yl);
    uvec2 ylv = unpackUint2x32(yl);
    uint yh0 = uint(yh);
    uint64_t y1 = packUint2x32(uvec2((yh0 << 6u) | (ylv.y >> 26u), yh0 >> 26u));
    uint64_t zh, zl;
    mul128_u32(y1, uint(QC), zh, zl);
    uvec2 zlv = unpackUint2x32(zl);
    uint z1 = (uint(zh) << 6u) | (zlv.y >> 26u);
    uint z9 = z1 + (z1 << 3u);
    uint64_t z1_qc = packUint2x32(uvec2(z9 << 28u, z9 >> 4u)) - uint64_t(z1);
    uint64_t t = z1_qc + packUint2x32(uvec2(zlv.x, zlv.y & 0x03FFFFFFu)) +
                 packUint2x32(uvec2(ylv.x, ylv.y & 0x03FFFFFFu)) + x0;
    return fold64(t);
}

uint64_t signed_to_q(int64_t v) {
    bool neg = v < 0l;
    uint64_t r = fold64(neg ? uint64_t(-v) : uint64_t(v));
    return (neg && r != 0ul) ? QS - r : r;
}

// Exact h * 2^29 mod QS for h < QS.
uint64_t mulq29(uint64_t h) {
    uint64_t t = (h >> 29) * QC + ((h & M29) << 29); // < 2^61
    return fold64(t);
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
    return fold64(t);
}

// Ultra-fast exact (ad * tw) mod QS for 0 <= ad <= 512 and 0 <= tw < QS: 3 full-rate u24 ops + 0-mul Proth fold.
uint64_t mul_u9_q_u24(uint ad, uint64_t tw) {
    uvec2 tv = unpackUint2x32(tw);
    uint t0 = tv.x & 0xFFFFFu;
    uint t1 = ((tv.x >> 20u) | (tv.y << 12u)) & 0xFFFFFu;
    uint t2 = (tv.y >> 8u) & 0x3FFFFu;
    uint ad9 = ad & 0x3FFu;
    uint p0 = ad9 * t0;
    uint p1 = ad9 * t1 + (p0 >> 20u);
    uint p2 = ad9 * t2 + (p1 >> 20u);
    uint lo32 = (p0 & 0xFFFFFu) | ((p1 & 0xFFFu) << 20u);
    uint hi32 = ((p1 & 0xFFFFFu) >> 12u) | ((p2 & 0x3FFFFu) << 8u);
    uint x1 = p2 >> 18u;
    uint x9 = x1 + (x1 << 3u);
    uint64_t x1_qc = packUint2x32(uvec2(x9 << 28u, x9 >> 4u)) - uint64_t(x1);
    uint64_t r = packUint2x32(uvec2(lo32, hi32)) + x1_qc;
    return r >= QS ? r - QS : r;
}

uint64_t mul_signed_u9_q(int64_t d, uint64_t tw) {
    bool neg = d < 0l;
    uint ad = uint(neg ? -d : d);
    uint64_t r = mul_u9_q_u24(ad, tw);
    return (neg && r != 0ul) ? QS - r : r;
}

// Fast exact product (ad * tw) mod QS for 0 <= ad < 2^26 and 0 <= tw < QS (2 umulExtended + zero-mul Proth fold).
uint64_t mul_u26_q(uint ad, uint64_t tw) {
    uvec2 tv = unpackUint2x32(tw);
    uint h0, l0, h1, l1;
    umulExtended(tv.x, ad, h0, l0);
    umulExtended(tv.y, ad, h1, l1);
    uint c0;
    uint pl1 = uaddCarry(h0, l1, c0);
    uint64_t pl = packUint2x32(uvec2(l0, pl1));
    uint64_t ph = uint64_t(h1 + c0);
    uint x1 = uint((ph << 6) | (pl >> 58));
    uint64_t r = (pl & M58) + uint64_t(x1) * QC;
    return r >= QS ? r - QS : r;
}

uint64_t mul_signed_u26_q(int64_t d, uint64_t tw) {
    bool neg = d < 0l;
    uint ad = uint(neg ? -d : d);
    uint64_t r = mul_u26_q(ad, tw);
    return (neg && r != 0ul) ? QS - r : r;
}

// Fast signed gadget-digit pre-twist: 0 multiplies for |d| <= 2 on final digit (z_bits * (ell - 1) >= 56),
// 2 umulExtended for |d| < 2^26 (all l < ell - 1 since z_bits <= 16), exact mulq fallback otherwise.
uint64_t mul_digit_tw_q(int64_t d, uint64_t tw, bool last_l, bool tiny_last) {
    bool neg = d < 0l;
    uint64_t mag = neg ? uint64_t(-d) : uint64_t(d);
    uint64_t r;
    if (last_l) {
        if (tiny_last) {
            uint ad = uint(mag);
            r = (ad == 0u) ? 0ul : ((ad == 1u) ? tw : addq(tw, tw));
        } else if (mag < (1ul << 26)) {
            r = mul_u26_q(uint(mag), tw);
        } else {
            r = mulq(mag, tw);
        }
    } else {
        r = mul_u26_q(uint(mag), tw);
    }
    return (neg && r != 0ul) ? QS - r : r;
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
const uint TWQ_W2 = 12u * N + N / 2u + 1u;
const uint TWQ_PSI = 14u * N + N / 2u + 1u;

layout(set = 0, binding = 0) readonly buffer Tab { uint64_t tab[]; };

shared uint64_t sh[N];

uint rev(uint i) { return bitfieldReverse(i) >> (32u - LOGN); }
// Cheap 1-shift involution swizzle on [0, N) for N >= 2048: eliminates the 64-way bank collision on bit-reversed
// stage-0 writes in 2 full-rate VALU ops while keeping s6/s9 ideal.
uint swiz(uint i) { return i ^ ((i >> 7u) & 15u); }
uint twq_w2_off(uint k, bool inv) {
    if (inv) k = (N - k) & (N - 1u);
    return TWQ_W2 + 2u * k;
}

// K-tiled layout of O for fused SK_SLOT_DFT -> SK_CHAIN_PACK (eliminates standalone SK_TRANSPOSE round-trip):
// O_TK consecutive Horner steps k for a given slot s are contiguous in VRAM so SK_SLOT_DFT writes coalesced
// lines directly into O while SK_CHAIN_PACK reuses cached lines across O_TK consecutive steps.
#ifndef O_TK_BITS
#define O_TK_BITS 2u
#endif
#define O_TK (1u << (O_TK_BITS))
#define O_TK_MASK (O_TK - 1u)

uint o_tile_off(uint k, uint s) {
    return (((k >> O_TK_BITS) * N + s) << O_TK_BITS) | (k & O_TK_MASK);
}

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

// Fast 8-mul32 Harvey-lazy Shoup multiply mod QS (zero 64-bit shifts, zero uaddCarry/usubBorrow duplicates, zero mul32 for q * QS).
// Drops a0*b0 and the low 32 bits of a0*b1, a1*b0 from mulhi64 (quotient error in {0, 1, 2}, saving 2 mul32 + 4 carry ops per butterfly)
// and uses Proth identity q * QS = q + (q << 58) - (q << 28) - (q << 31).
// Proven exact in [0, 4 * QS) for ALL x < 64 * QS (< 2^64) and w < QS (ws = floor(w 2^64 / QS)), eliminating all mid-NTT
// conditional reductions across all 11-stage (N=2048, max < 42 * QS) and 12-stage (N=4096, max < 46 * QS) NTTs!
uint64_t mul_shoup_q_lazy(uint64_t x, uint64_t w, uint64_t ws) {
    uvec2 xv = unpackUint2x32(x);
    uvec2 wv = unpackUint2x32(w);
    uvec2 sv = unpackUint2x32(ws);

    // 4-mul32 approximate mulhi64(x, ws): l01, l10 are dead and DCE'd to pure v_mul_hi_u32!
    uint h01, l01, h10, l10, h11, l11;
    umulExtended(xv.x, sv.y, h01, l01);
    umulExtended(xv.y, sv.x, h10, l10);
    umulExtended(xv.y, sv.y, h11, l11);
    uint64_t q64 = packUint2x32(uvec2(l11, h11)) + uint64_t(h01) + uint64_t(h10);
    uvec2 qv = unpackUint2x32(q64);

    // Low 64 bits of x * w: 4 mul32.
    uint xh00, xwl;
    umulExtended(xv.x, wv.x, xh00, xwl);
    uint xwh = xh00 + xv.x * wv.y + xv.y * wv.x;

    // r = (xw - (ql << 58)) - q + (q << 28) + (q << 31) mod 2^64: 0 mul32, 0 uaddCarry/usubBorrow.
    uint64_t xw_adj = packUint2x32(uvec2(xwl, xwh - (qv.x << 26u)));
    uint64_t q28 = packUint2x32(uvec2(qv.x << 28u, (qv.x >> 4u) | (qv.y << 28u)));
    uint64_t q31 = packUint2x32(uvec2(qv.x << 31u, (qv.x >> 1u) | (qv.y << 31u)));
    return (xw_adj - q64) + (q28 + q31);
}

uint64_t mul_shoup_q(uint64_t x, uint64_t w, uint64_t ws) {
    return fold64(mul_shoup_q_lazy(x, w, ws));
}

// x times the QS-table entry at word index w2 (value, Shoup quotient), lazy [0, 2 * QS) or canonical [0, QS).
uint64_t mul_tw_q_lazy(uint64_t x, uint w2) {
    return mul_shoup_q_lazy(x, tab[w2], tab[w2 + 1u]);
}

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

// Pure-register zero-reduction 3-stage radix-8 DIT butterfly for s = 0 (inputs in [0, QS), outputs in [0, 10 * QS)).
void radix8_s0_q_lazy(inout uint64_t a0, inout uint64_t a1, inout uint64_t a2, inout uint64_t a3,
                      inout uint64_t a4, inout uint64_t a5, inout uint64_t a6, inout uint64_t a7,
                      uint64_t wj, uint64_t wjs, uint64_t w81, uint64_t w81s, uint64_t w83, uint64_t w83s) {
    uint64_t b0 = a0 + a1;      uint64_t b1 = a0 + QS - a1;
    uint64_t b2 = a2 + a3;      uint64_t b3 = a2 + QS - a3;
    uint64_t b4 = a4 + a5;      uint64_t b5 = a4 + QS - a5;
    uint64_t b6 = a6 + a7;      uint64_t b7 = a6 + QS - a7;

    uint64_t c0 = b0 + b2;      uint64_t c2 = b0 + Q2 - b2;
    uint64_t c4 = b4 + b6;      uint64_t c6 = b4 + Q2 - b6;
    uint64_t u3 = mul_shoup_q_lazy(b3, wj, wjs);
    uint64_t u7 = mul_shoup_q_lazy(b7, wj, wjs);
    uint64_t c1 = b1 + u3;      uint64_t c3 = b1 + Q4 - u3;
    uint64_t c5 = b5 + u7;      uint64_t c7 = b5 + Q4 - u7;

    uint64_t v5 = mul_shoup_q_lazy(c5, w81, w81s);
    uint64_t v6 = mul_shoup_q_lazy(c6, wj, wjs);
    uint64_t v7 = mul_shoup_q_lazy(c7, w83, w83s);
    a0 = c0 + c4; a4 = c0 + Q4 - c4;
    a1 = c1 + v5; a5 = c1 + Q4 - v5;
    a2 = c2 + v6; a6 = c2 + Q4 - v6;
    a3 = c3 + v7; a7 = c3 + Q4 - v7;
}

// Fused zero-reduction 2-stage radix-4 DIT butterfly pass over `sh` mod QS (stages s and s+1).
// Adds at most +8 * QS per pass; folds to canonical [0, QS) (and writes unswizzled) when canonical_out is true.
void stage_radix4_q_lazy_swiz(uint s, bool inv, uint t, bool swiz_in, bool canonical_out) {
    uint L = 1u << s;
    uint mask = L - 1u;
    [[unroll]] for (uint q = 0u; q < BF4PT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 4u) {
            uint j = bf & mask;
            uint base = ((bf >> s) << (s + 2u)) + j;
            uint64_t a0 = sh[swiz_in ? swiz(base)          : base];
            uint64_t a1 = sh[swiz_in ? swiz(base + L)      : base + L];
            uint64_t a2 = sh[swiz_in ? swiz(base + 2u * L) : base + 2u * L];
            uint64_t a3 = sh[swiz_in ? swiz(base + 3u * L) : base + 3u * L];

            uint64_t b0, b1, b2, b3;
            if (s == 0u) {
                b0 = a0 + a1;      b1 = a0 + QS - a1;
                b2 = a2 + a3;      b3 = a2 + QS - a3;
            } else {
                uint o0 = twq_w2_off(j * (N >> (s + 1u)), inv);
                uint64_t w0 = tab[o0], w0s = tab[o0 + 1u];
                uint64_t t1 = mul_shoup_q_lazy(a1, w0, w0s);
                uint64_t t3 = mul_shoup_q_lazy(a3, w0, w0s);
                b0 = a0 + t1; b1 = a0 + Q4 - t1;
                b2 = a2 + t3; b3 = a2 + Q4 - t3;
            }

            uint k1_0 = j * (N >> (s + 2u));
            uint k1_1 = k1_0 + (N >> 2u);
            uint64_t u2 = (s == 0u) ? b2 : mul_tw_q_lazy(b2, twq_w2_off(k1_0, inv));
            uint64_t u3 = mul_tw_q_lazy(b3, twq_w2_off(k1_1, inv));
            uint64_t r0 = b0 + u2;
            uint64_t r2 = b0 + Q4 - u2;
            uint64_t r1 = b1 + u3;
            uint64_t r3 = b1 + Q4 - u3;
            if (canonical_out) {
                sh[base]          = fold64(r0);
                sh[base + 2u * L] = fold64(r2);
                sh[base + L]      = fold64(r1);
                sh[base + 3u * L] = fold64(r3);
            } else {
                sh[swiz_in ? swiz(base)          : base]          = r0;
                sh[swiz_in ? swiz(base + 2u * L) : base + 2u * L] = r2;
                sh[swiz_in ? swiz(base + L)      : base + L]      = r1;
                sh[swiz_in ? swiz(base + 3u * L) : base + 3u * L] = r3;
            }
        }
    }
}

void stage_radix4_q_lazy(uint s, bool inv, uint t, bool canonical_out) {
    stage_radix4_q_lazy_swiz(s, inv, t, false, canonical_out);
}

// Fused zero-reduction 3-stage radix-8 DIT butterfly pass over `sh` (unswizzled or 1-shift XOR-swizzled).
// Adds at most +12 * QS per pass (total across all 12 stages < 46 * QS < 64 * QS < 2^64, zero mid-NTT reductions!).
void stage_radix8_q_body(uint s, bool inv, uint t, bool use_swiz, bool canonical_out) {
    uint L = 1u << s;
    uint mask = L - 1u;
    [[unroll]] for (uint q = 0u; q < BF8PT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 8u) {
            uint j = bf & mask;
            uint base = ((bf >> s) << (s + 3u)) + j;
            uint64_t a0 = sh[use_swiz ? swiz(base)          : base];
            uint64_t a1 = sh[use_swiz ? swiz(base + L)      : base + L];
            uint64_t a2 = sh[use_swiz ? swiz(base + 2u * L) : base + 2u * L];
            uint64_t a3 = sh[use_swiz ? swiz(base + 3u * L) : base + 3u * L];
            uint64_t a4 = sh[use_swiz ? swiz(base + 4u * L) : base + 4u * L];
            uint64_t a5 = sh[use_swiz ? swiz(base + 5u * L) : base + 5u * L];
            uint64_t a6 = sh[use_swiz ? swiz(base + 6u * L) : base + 6u * L];
            uint64_t a7 = sh[use_swiz ? swiz(base + 7u * L) : base + 7u * L];

            uint o0 = twq_w2_off(j * (N >> (s + 1u)), inv);
            uint64_t w0 = tab[o0], w0s = tab[o0 + 1u];
            uint64_t t1 = mul_shoup_q_lazy(a1, w0, w0s);
            uint64_t t3 = mul_shoup_q_lazy(a3, w0, w0s);
            uint64_t t5 = mul_shoup_q_lazy(a5, w0, w0s);
            uint64_t t7 = mul_shoup_q_lazy(a7, w0, w0s);
            uint64_t b0 = a0 + t1; uint64_t b1 = a0 + Q4 - t1;
            uint64_t b2 = a2 + t3; uint64_t b3 = a2 + Q4 - t3;
            uint64_t b4 = a4 + t5; uint64_t b5 = a4 + Q4 - t5;
            uint64_t b6 = a6 + t7; uint64_t b7 = a6 + Q4 - t7;

            uint k1_0 = j * (N >> (s + 2u));
            uint o10 = twq_w2_off(k1_0, inv);
            uint64_t w10 = tab[o10], w10s = tab[o10 + 1u];
            uint64_t u2 = mul_shoup_q_lazy(b2, w10, w10s);
            uint64_t u6 = mul_shoup_q_lazy(b6, w10, w10s);
            uint64_t c0 = b0 + u2; uint64_t c2 = b0 + Q4 - u2;
            uint64_t c4 = b4 + u6; uint64_t c6 = b4 + Q4 - u6;

            uint o11 = twq_w2_off(k1_0 + (N >> 2u), inv);
            uint64_t w11 = tab[o11], w11s = tab[o11 + 1u];
            uint64_t u3 = mul_shoup_q_lazy(b3, w11, w11s);
            uint64_t u7 = mul_shoup_q_lazy(b7, w11, w11s);
            uint64_t c1 = b1 + u3; uint64_t c3 = b1 + Q4 - u3;
            uint64_t c5 = b5 + u7; uint64_t c7 = b5 + Q4 - u7;

            uint k2_0 = j * (N >> (s + 3u));
            {
                uint64_t v = mul_tw_q_lazy(c4, twq_w2_off(k2_0, inv));
                uint64_t r0 = c0 + v, r4 = c0 + Q4 - v;
                if (canonical_out) { r0 = fold64(r0); r4 = fold64(r4); }
                sh[use_swiz ? swiz(base)          : base]          = r0;
                sh[use_swiz ? swiz(base + 4u * L) : base + 4u * L] = r4;
            }
            {
                uint64_t v = mul_tw_q_lazy(c5, twq_w2_off(k2_0 + (N >> 3u), inv));
                uint64_t r1 = c1 + v, r5 = c1 + Q4 - v;
                if (canonical_out) { r1 = fold64(r1); r5 = fold64(r5); }
                sh[use_swiz ? swiz(base + L)      : base + L]      = r1;
                sh[use_swiz ? swiz(base + 5u * L) : base + 5u * L] = r5;
            }
            {
                uint64_t v = mul_tw_q_lazy(c6, twq_w2_off(k2_0 + (N >> 2u), inv));
                uint64_t r2 = c2 + v, r6 = c2 + Q4 - v;
                if (canonical_out) { r2 = fold64(r2); r6 = fold64(r6); }
                sh[use_swiz ? swiz(base + 2u * L) : base + 2u * L] = r2;
                sh[use_swiz ? swiz(base + 6u * L) : base + 6u * L] = r6;
            }
            {
                uint64_t v = mul_tw_q_lazy(c7, twq_w2_off(k2_0 + 3u * (N >> 3u), inv));
                uint64_t r3 = c3 + v, r7 = c3 + Q4 - v;
                if (canonical_out) { r3 = fold64(r3); r7 = fold64(r7); }
                sh[use_swiz ? swiz(base + 3u * L) : base + 3u * L] = r3;
                sh[use_swiz ? swiz(base + 7u * L) : base + 7u * L] = r7;
            }
        }
    }
}

void stage_radix8_s0_q_lazy(bool inv, uint t) {
    uint oj = twq_w2_off(N >> 2u, inv);
    uint o81 = twq_w2_off(N >> 3u, inv);
    uint o83 = twq_w2_off(3u * (N >> 3u), inv);
    uint64_t wj = tab[oj], wjs = tab[oj + 1u];
    uint64_t w81 = tab[o81], w81s = tab[o81 + 1u];
    uint64_t w83 = tab[o83], w83s = tab[o83 + 1u];
    [[unroll]] for (uint q = 0u; q < BF8PT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 8u) {
            uint base = bf << 3u;
            uint64_t a0 = sh[base],      a1 = sh[base + 1u], a2 = sh[base + 2u], a3 = sh[base + 3u];
            uint64_t a4 = sh[base + 4u], a5 = sh[base + 5u], a6 = sh[base + 6u], a7 = sh[base + 7u];
            radix8_s0_q_lazy(a0, a1, a2, a3, a4, a5, a6, a7, wj, wjs, w81, w81s, w83, w83s);
            sh[base]      = a0; sh[base + 1u] = a1; sh[base + 2u] = a2; sh[base + 3u] = a3;
            sh[base + 4u] = a4; sh[base + 5u] = a5; sh[base + 6u] = a6; sh[base + 7u] = a7;
        }
    }
}

// Single radix-2 DIT butterfly pass over `sh` mod QS (fallback for general LOGN).
void stage_radix2_q(uint s, bool inv, uint t) {
    uint half_len = 1u << s;
    [[unroll]] for (uint q = 0u; q < BFPT; ++q) {
        uint bf = t + WG * q;
        if (bf < N / 2u) {
            uint j = bf & (half_len - 1u);
            uint x = ((bf >> s) << (s + 1u)) + j;
            uint k = j * (N >> (s + 1u));
            uint64_t u = sh[x];
            uint64_t v = mul_tw_q(sh[x + half_len], twq_w2_off(k, inv));
            sh[x] = addq(u, v);
            sh[x + half_len] = subq(u, v);
        }
    }
}

// Compact code-size cyclic NTT mod QS (used on 1-shot cold paths like mode=1 and k=m-1 to keep L0 I-cache hot).
void cyc_q_compact(bool inv, uint t) {
    memoryBarrierShared();
    barrier();
    [[dont_unroll]] for (uint s = 0u; s < LOGN; ++s) {
        stage_radix2_q(s, inv, t);
        memoryBarrierShared();
        barrier();
    }
}

// Cyclic transform over Z_{QS} of the data placed in `sh` in bit-reversed order (canonical [0, QS) in and out).
// Uses compact looped Harvey-lazy radix-8 / radix-4 Shoup passes (4 stage barriers, fits in L0 I-cache).
void cyc_q(bool inv, uint t) {
    memoryBarrierShared();
    barrier();
#if LOGN == 11
    stage_radix8_s0_q_lazy(inv, t);
    memoryBarrierShared(); barrier();
    [[dont_unroll]] for (uint s = 3u; s <= 6u; s += 3u) {
        stage_radix8_q_body(s, inv, t, false, false);
        memoryBarrierShared(); barrier();
    }
    stage_radix4_q_lazy(9u, inv, t, true);
    memoryBarrierShared(); barrier();
#elif LOGN == 12
    stage_radix8_s0_q_lazy(inv, t);
    memoryBarrierShared(); barrier();
    [[dont_unroll]] for (uint s = 3u; s <= 9u; s += 3u) {
        stage_radix8_q_body(s, inv, t, false, s == 9u);
        memoryBarrierShared(); barrier();
    }
#elif LOGN == 8
    [[dont_unroll]] for (uint s = 0u; s <= 6u; s += 2u) {
        stage_radix4_q_lazy(s, inv, t, s == 6u);
        memoryBarrierShared(); barrier();
    }
#else
    [[dont_unroll]] for (uint s = 0u; s < LOGN; ++s) {
        stage_radix2_q(s, inv, t);
        memoryBarrierShared();
        barrier();
    }
#endif
}

#endif
