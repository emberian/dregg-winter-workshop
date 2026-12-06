// Arithmetic of the stream_*.comp kernels: the 61-bit auxiliary prime P (ZC_Q_RLWE), the 58-bit ciphertext prime
// STREAM_Q = 2^58 - QC, and for ring kernels one workgroup-resident cyclic NTT of length N.
//
// Table buffer (`tab`, u64 words), built by the host (stream-gpu.cpp):
//   [0, 4N)        (w, floor(w 2^64 / P)) for w = psi^idx, idx < 2N         (word 2 idx, 2 idx + 1)
//   [4N, 6N)       the same pair for n^{-1} psi^{-i} mod P, i < N            (inverse-transform post scale)
//   [6N, 6N + N/2) 5^{-k} mod 2N, k < N / 2
//   [6N + N/2]     n^{-1} mod STREAM_Q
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

uint64_t addq(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= QS ? s - QS : s; }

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
    mul128(x1, QC, yh, yl);
    uint64_t y_hi = (yh << 6) | (yl >> 58);
    uint64_t t = y_hi * QC + (yl & M58) + x0; // max 6.41e18 < 2^63 (zero u64 overflow)
    uint64_t t2 = (t >> 58) * QC + (t & M58); // < 2 * QS
    return (t2 >= QS) ? (t2 - QS) : t2;
}

#ifdef N

#define WG 256u
#define EPC ((N) >= WG ? (N) / WG : 1u)
#define BFPT ((N) >= 2u * WG ? (N) / (2u * WG) : 1u)

const uint64_t P = 2104331932528386049ul;
const uint64_t MU = 0x21d528a0abdd9ffful; // -P^{-1} mod 2^64
const uint TW_POST = 4u * N;
const uint TW_HK = 6u * N;
const uint TW_NINVQ = 6u * N + N / 2u;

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

// x times the table entry at word index w2 (value, Shoup quotient), canonical.
uint64_t mul_tw(uint64_t x, uint w2) {
    uint64_t r = x * tab[w2] - mulhi64(x, tab[w2 + 1u]) * P;
    return r >= P ? r - P : r;
}

uint64_t to_aux(int64_t v) { return v >= 0l ? uint64_t(v) : P - uint64_t(-v); }
int64_t cen_aux(uint64_t v) { return v > (P >> 1) ? int64_t(v) - int64_t(P) : int64_t(v); }

// Cyclic transform of the data placed in `sh` in bit-reversed order: out[j] = sum_i a[i] w^(ij) with w = psi^2
// (forward) or w = psi^-2 (inverse, no 1/N scale). Natural order in `sh` on return, after a barrier.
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
                sh[x] = addp(u, v);
                sh[x + half_len] = subp(u, v);
            }
        }
        memoryBarrierShared();
        barrier();
    }
}

#endif
