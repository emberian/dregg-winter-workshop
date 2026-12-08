// SPDX-License-Identifier: Apache-2.0 OR MIT
// FIPS 204 ML-DSA-44 (k = l = 4, eta = 2, tau = 39, gamma1 = 2^17, gamma2 = (q - 1) / 88, omega = 80) over
// dark-pouw's Keccak-f[1600]. Reductions are `% q` by a constant (compiled to multiply-shift); the signer's
// HighBits / LowBits / norm checks are branch-free on secret values, the rejection loop leaks only its
// iteration count, as FIPS 204 allows.
#include "dpw-mldsa44.h"

#include "dark-pouw.h"

#include <cstring>

namespace dpw {
namespace {

constexpr uint32_t Q      = 8380417;
constexpr int      N      = 256;
constexpr int      K      = 4;
constexpr int      L      = 4;
constexpr int      TAU    = 39;
constexpr int32_t  BETA   = 78;
constexpr int      OMEGA  = 80;
constexpr int32_t  GAMMA1 = 1 << 17;
constexpr uint32_t GAMMA2 = (Q - 1) / 88;
constexpr uint32_t ALPHA  = 2 * GAMMA2;
constexpr int      D      = 13;
constexpr size_t   CT_BYTES = 32;
constexpr size_t   Z_BYTES  = 576;
constexpr size_t   T1_BYTES = 320;
constexpr size_t   W1_BYTES = 192;
constexpr size_t   HINT_OFF = CT_BYTES + L * Z_BYTES;
constexpr size_t   RATE128  = 168;
constexpr size_t   RATE256  = 136;
static_assert(HINT_OFF + OMEGA + K == MLDSA44_SIG_BYTES, "ML-DSA-44 signature layout");
static_assert(32 + K * T1_BYTES == MLDSA44_PK_BYTES, "ML-DSA-44 public key layout");

using poly = uint32_t[N];

void wipe(void * p, size_t n) {
    volatile uint8_t * v = (volatile uint8_t *) p;
    while (n--) *v++ = 0;
}

// SHAKE128 (rate 168) / SHAKE256 (rate 136).
struct xof {
    uint64_t st[25] = {};
    size_t   pos    = 0;
    size_t   rate;

    explicit xof(size_t rate) : rate(rate) {}
    ~xof() { wipe(st, sizeof(st)); }

    xof & absorb(const void * data, size_t len) {
        const uint8_t * p = (const uint8_t *) data;
        for (size_t i = 0; i < len; ++i) {
            st[pos / 8] ^= (uint64_t) p[i] << (8 * (pos % 8));
            if (++pos == rate) {
                keccak_f1600(st);
                pos = 0;
            }
        }
        return *this;
    }

    xof & finalize() {
        st[pos / 8] ^= (uint64_t) 0x1F << (8 * (pos % 8));
        st[(rate - 1) / 8] ^= (uint64_t) 0x80 << (8 * ((rate - 1) % 8));
        keccak_f1600(st);
        pos = 0;
        return *this;
    }

    void squeeze(uint8_t * out, size_t len) {
        for (size_t i = 0; i < len; ++i) {
            if (pos == rate) {
                keccak_f1600(st);
                pos = 0;
            }
            out[i] = (uint8_t) (st[pos / 8] >> (8 * (pos % 8)));
            ++pos;
        }
    }
};

inline uint32_t mulq(uint32_t a, uint32_t b) { return (uint32_t) (((uint64_t) a * b) % Q); }
inline uint32_t addq(uint32_t a, uint32_t b) {
    const uint32_t s = a + b;
    return s - (Q & (uint32_t) -(int32_t) (s >= Q));
}
inline uint32_t subq(uint32_t a, uint32_t b) { return addq(a, Q - b); }

// |c| for c mod q read in (-(q-1)/2, (q-1)/2].
inline uint32_t abs_centered(uint32_t c) {
    const uint32_t neg = (uint32_t) -(int32_t) (c > (Q - 1) / 2);
    return (c & ~neg) | ((Q - c) & neg);
}

struct zeta_table {
    uint32_t z[N];
    zeta_table() {
        for (int i = 0; i < N; ++i) {
            uint32_t rev = 0;
            for (int b = 0; b < 8; ++b) rev |= ((i >> b) & 1u) << (7 - b);
            uint32_t acc = 1, base = 1753;
            for (uint32_t e = rev; e; e >>= 1) {
                if (e & 1) acc = mulq(acc, base);
                base = mulq(base, base);
            }
            z[i] = acc;
        }
    }
};

const uint32_t * zetas() {
    static const zeta_table t;
    return t.z;
}

void ntt(poly a) {
    const uint32_t * zt = zetas();
    int m = 0;
    for (int len = 128; len >= 1; len >>= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            const uint32_t z = zt[++m];
            for (int j = start; j < start + len; ++j) {
                const uint32_t t = mulq(z, a[j + len]);
                a[j + len] = subq(a[j], t);
                a[j] = addq(a[j], t);
            }
        }
    }
}

void inv_ntt(poly a) {
    const uint32_t * zt = zetas();
    int m = N;
    for (int len = 1; len < N; len <<= 1) {
        for (int start = 0; start < N; start += 2 * len) {
            const uint32_t z = Q - zt[--m];
            for (int j = start; j < start + len; ++j) {
                const uint32_t t = a[j];
                a[j] = addq(t, a[j + len]);
                a[j + len] = mulq(z, subq(t, a[j + len]));
            }
        }
    }
    for (int i = 0; i < N; ++i) a[i] = mulq(a[i], 8347681); // 256^-1 mod q
}

void pointwise(const poly a, const poly b, poly out) {
    for (int i = 0; i < N; ++i) out[i] = mulq(a[i], b[i]);
}

// RejNTTPoly(rho || j || i) (Algorithm 30).
void rej_ntt(const uint8_t rho[32], uint8_t j, uint8_t i, poly out) {
    xof h(RATE128);
    const uint8_t ji[2] = { j, i };
    h.absorb(rho, 32).absorb(ji, 2).finalize();
    uint8_t buf[RATE128];
    int idx = 0;
    while (idx < N) {
        h.squeeze(buf, sizeof(buf));
        for (size_t p = 0; p + 3 <= sizeof(buf) && idx < N; p += 3) {
            const uint32_t c = ((uint32_t) buf[p] | (uint32_t) buf[p + 1] << 8 | (uint32_t) buf[p + 2] << 16) & 0x7FFFFF;
            if (c < Q) out[idx++] = c;
        }
    }
}

// RejBoundedPoly(rho' || nonce) for eta = 2 (Algorithm 31).
void rej_eta(const uint8_t rho_p[64], uint16_t nonce, poly out) {
    xof h(RATE256);
    const uint8_t nb[2] = { (uint8_t) nonce, (uint8_t) (nonce >> 8) };
    h.absorb(rho_p, 64).absorb(nb, 2).finalize();
    int j = 0;
    while (j < N) {
        uint8_t b;
        h.squeeze(&b, 1);
        const uint32_t z0 = b & 15u, z1 = b >> 4;
        if (z0 < 15) out[j++] = subq(2, z0 % 5);
        if (z1 < 15 && j < N) out[j++] = subq(2, z1 % 5);
    }
}

// 18-bit gamma1 - z packing (BitPack(z, gamma1 - 1, gamma1)) of 4 coefficients per 9 bytes.
void unpack_z(const uint8_t * src, poly out) {
    for (int g = 0; g < 64; ++g) {
        uint64_t lo = 0;
        for (int b = 0; b < 8; ++b) lo |= (uint64_t) src[9 * g + b] << (8 * b);
        const uint64_t hi = src[9 * g + 8];
        const uint32_t v[4] = {
            (uint32_t) (lo & 0x3FFFF),
            (uint32_t) ((lo >> 18) & 0x3FFFF),
            (uint32_t) ((lo >> 36) & 0x3FFFF),
            (uint32_t) (((lo >> 54) | (hi << 10)) & 0x3FFFF),
        };
        for (int t = 0; t < 4; ++t) {
            const int32_t c = GAMMA1 - (int32_t) v[t];
            out[4 * g + t] = (uint32_t) (c + (int32_t) (Q & (uint32_t) (c >> 31)));
        }
    }
}

void pack_z(const poly z, uint8_t * dst) {
    for (int g = 0; g < 64; ++g) {
        uint64_t v[4];
        for (int t = 0; t < 4; ++t) {
            const uint32_t c   = z[4 * g + t];
            const uint32_t neg = (uint32_t) -(int32_t) (c > (Q - 1) / 2);
            const int32_t  s   = (int32_t) c - (int32_t) (Q & neg);
            v[t] = (uint64_t) (uint32_t) (GAMMA1 - s) & 0x3FFFF;
        }
        const uint64_t lo = v[0] | v[1] << 18 | v[2] << 36 | v[3] << 54;
        for (int b = 0; b < 8; ++b) dst[9 * g + b] = (uint8_t) (lo >> (8 * b));
        dst[9 * g + 8] = (uint8_t) (v[3] >> 10);
    }
}

void unpack_t1(const uint8_t * b, poly out) {
    for (int g = 0; g < 64; ++g) {
        const uint32_t b0 = b[5 * g], b1 = b[5 * g + 1], b2 = b[5 * g + 2], b3 = b[5 * g + 3], b4 = b[5 * g + 4];
        out[4 * g]     = (b0 | b1 << 8) & 0x3FF;
        out[4 * g + 1] = (b1 >> 2 | b2 << 6) & 0x3FF;
        out[4 * g + 2] = (b2 >> 4 | b3 << 4) & 0x3FF;
        out[4 * g + 3] = (b3 >> 6 | b4 << 2) & 0x3FF;
    }
}

void pack_t1(const poly t1, uint8_t * out) {
    for (int g = 0; g < 64; ++g) {
        const uint32_t c0 = t1[4 * g], c1 = t1[4 * g + 1], c2 = t1[4 * g + 2], c3 = t1[4 * g + 3];
        out[5 * g]     = (uint8_t) c0;
        out[5 * g + 1] = (uint8_t) (c0 >> 8 | c1 << 2);
        out[5 * g + 2] = (uint8_t) (c1 >> 6 | c2 << 4);
        out[5 * g + 3] = (uint8_t) (c2 >> 4 | c3 << 6);
        out[5 * g + 4] = (uint8_t) (c3 >> 2);
    }
}

void pack_w1(const poly w1, uint8_t * out) {
    for (int g = 0; g < 64; ++g) {
        const uint32_t c0 = w1[4 * g], c1 = w1[4 * g + 1], c2 = w1[4 * g + 2], c3 = w1[4 * g + 3];
        out[3 * g]     = (uint8_t) (c0 | c1 << 6);
        out[3 * g + 1] = (uint8_t) (c1 >> 2 | c2 << 4);
        out[3 * g + 2] = (uint8_t) (c2 >> 4 | c3 << 2);
    }
}

// Decompose (Algorithm 36): r = r1 * 2 gamma2 + r0 with r0 in (-gamma2, gamma2], and r1 = 0, r0 - 1 at the top.
inline void decompose(uint32_t r, uint32_t & r1, int32_t & r0) {
    int32_t lo = (int32_t) (r % ALPHA);
    lo -= (int32_t) (ALPHA & (uint32_t) (((int32_t) GAMMA2 - lo) >> 31));
    const uint32_t diff = (uint32_t) ((int32_t) r - lo);
    const uint32_t top  = (uint32_t) -(int32_t) (diff == Q - 1);
    r1 = (diff / ALPHA) & ~top;
    r0 = lo - (int32_t) (top & 1u);
}

inline uint32_t high_bits(uint32_t r) {
    uint32_t r1;
    int32_t  r0;
    decompose(r, r1, r0);
    return r1;
}

inline uint32_t use_hint(bool hint, uint32_t r) {
    uint32_t r1;
    int32_t  r0;
    decompose(r, r1, r0);
    if (!hint) return r1;
    return r0 > 0 ? (r1 + 1) % 44 : (r1 + 43) % 44;
}

void sample_in_ball(const uint8_t c_tilde[CT_BYTES], poly out) {
    xof h(RATE256);
    h.absorb(c_tilde, CT_BYTES).finalize();
    uint8_t sb[8];
    h.squeeze(sb, 8);
    uint64_t signs = 0;
    for (int b = 0; b < 8; ++b) signs |= (uint64_t) sb[b] << (8 * b);
    std::memset(out, 0, sizeof(poly));
    for (int i = N - TAU; i < N; ++i) {
        uint8_t j;
        do {
            h.squeeze(&j, 1);
        } while (j > i);
        out[i] = out[j];
        out[j] = (signs & 1) ? Q - 1 : 1;
        signs >>= 1;
    }
}

void compute_mu(const uint8_t tr[64], const void * msg, size_t msg_len, const void * ctx, size_t ctx_len,
                uint8_t mu[64]) {
    const uint8_t pre[2] = { 0, (uint8_t) ctx_len };
    xof h(RATE256);
    h.absorb(tr, 64).absorb(pre, 2).absorb(ctx, ctx_len).absorb(msg, msg_len).finalize();
    h.squeeze(mu, 64);
}

} // namespace

mldsa44_key::~mldsa44_key() {
    wipe(k_seed, sizeof(k_seed));
    wipe(s1_hat, sizeof(s1_hat));
    wipe(s2_hat, sizeof(s2_hat));
    wipe(t0_hat, sizeof(t0_hat));
}

void mldsa44_keygen(const uint8_t xi[MLDSA44_SEED_BYTES], mldsa44_key & out) {
    uint8_t expanded[128];
    const uint8_t kl[2] = { (uint8_t) K, (uint8_t) L };
    xof(RATE256).absorb(xi, MLDSA44_SEED_BYTES).absorb(kl, 2).finalize().squeeze(expanded, sizeof(expanded));
    std::memcpy(out.rho, expanded, 32);
    const uint8_t * rho_p = expanded + 32;
    std::memcpy(out.k_seed, expanded + 96, 32);

    for (int i = 0; i < K; ++i)
        for (int j = 0; j < L; ++j) rej_ntt(out.rho, (uint8_t) j, (uint8_t) i, out.a_hat[i][j]);
    for (int r = 0; r < L; ++r) {
        rej_eta(rho_p, (uint16_t) r, out.s1_hat[r]);
        ntt(out.s1_hat[r]);
    }
    for (int r = 0; r < K; ++r) {
        rej_eta(rho_p, (uint16_t) (L + r), out.s2_hat[r]);
        ntt(out.s2_hat[r]);
    }

    std::memcpy(out.pk.data(), out.rho, 32);
    poly t, prod, t1;
    for (int i = 0; i < K; ++i) {
        std::memset(t, 0, sizeof(t));
        for (int j = 0; j < L; ++j) {
            pointwise(out.a_hat[i][j], out.s1_hat[j], prod);
            for (int c = 0; c < N; ++c) t[c] = addq(t[c], prod[c]);
        }
        for (int c = 0; c < N; ++c) t[c] = addq(t[c], out.s2_hat[i][c]);
        inv_ntt(t);
        for (int c = 0; c < N; ++c) { // Power2Round (Algorithm 35)
            const uint32_t low  = t[c] & 0x1FFF;
            const uint32_t over = (uint32_t) -(int32_t) (low > 4096);
            t1[c] = (t[c] - low + (8192 & over)) >> D;
            out.t0_hat[i][c] = (low & ~over) | ((Q - (8192 - low)) & over);
        }
        ntt(out.t0_hat[i]);
        pack_t1(t1, out.pk.data() + 32 + i * T1_BYTES);
    }
    xof(RATE256).absorb(out.pk.data(), out.pk.size()).finalize().squeeze(out.tr, sizeof(out.tr));
    wipe(expanded, sizeof(expanded));
    wipe(t, sizeof(t));
    wipe(prod, sizeof(prod));
}

bool mldsa44_sign(const mldsa44_key & key, const void * msg, size_t msg_len, const void * ctx, size_t ctx_len,
                  mldsa44_sig & out) {
    if (ctx_len > 255) return false;
    uint8_t mu[64];
    compute_mu(key.tr, msg, msg_len, ctx, ctx_len, mu);
    uint8_t rho_pp[64];
    const uint8_t rnd[32] = {};
    xof(RATE256).absorb(key.k_seed, 32).absorb(rnd, 32).absorb(mu, 64).finalize().squeeze(rho_pp, sizeof(rho_pp));

    poly y[L], y_hat[L], w[K], z[L], c_hat, tmp, r_poly, ct0;
    uint8_t mask_bytes[Z_BYTES];
    uint8_t w1_enc[K * W1_BYTES];
    uint8_t c_tilde[CT_BYTES];
    bool hint[K][N];
    bool done = false;
    for (uint32_t kappa = 0; !done && kappa + L <= 0xFFFF; kappa += L) {
        for (int r = 0; r < L; ++r) { // ExpandMask (Algorithm 34)
            const uint16_t nonce = (uint16_t) (kappa + r);
            const uint8_t  nb[2] = { (uint8_t) nonce, (uint8_t) (nonce >> 8) };
            xof(RATE256).absorb(rho_pp, 64).absorb(nb, 2).finalize().squeeze(mask_bytes, Z_BYTES);
            unpack_z(mask_bytes, y[r]);
            std::memcpy(y_hat[r], y[r], sizeof(poly));
            ntt(y_hat[r]);
        }
        for (int i = 0; i < K; ++i) {
            std::memset(w[i], 0, sizeof(poly));
            for (int j = 0; j < L; ++j) {
                pointwise(key.a_hat[i][j], y_hat[j], tmp);
                for (int c = 0; c < N; ++c) w[i][c] = addq(w[i][c], tmp[c]);
            }
            inv_ntt(w[i]);
            poly w1;
            for (int c = 0; c < N; ++c) w1[c] = high_bits(w[i][c]);
            pack_w1(w1, w1_enc + i * W1_BYTES);
        }
        xof(RATE256).absorb(mu, 64).absorb(w1_enc, sizeof(w1_enc)).finalize().squeeze(c_tilde, CT_BYTES);
        sample_in_ball(c_tilde, c_hat);
        ntt(c_hat);

        uint32_t reject = 0;
        for (int r = 0; r < L; ++r) {
            pointwise(c_hat, key.s1_hat[r], tmp);
            inv_ntt(tmp);
            for (int c = 0; c < N; ++c) {
                z[r][c] = addq(y[r][c], tmp[c]);
                reject |= (uint32_t) (abs_centered(z[r][c]) >= (uint32_t) (GAMMA1 - BETA));
            }
        }
        int ones = 0;
        for (int i = 0; i < K; ++i) {
            pointwise(c_hat, key.s2_hat[i], tmp);
            inv_ntt(tmp);
            pointwise(c_hat, key.t0_hat[i], ct0);
            inv_ntt(ct0);
            for (int c = 0; c < N; ++c) {
                r_poly[c] = subq(w[i][c], tmp[c]); // w - c s2
                uint32_t r1;
                int32_t  r0;
                decompose(r_poly[c], r1, r0);
                const uint32_t r0_abs = (uint32_t) ((r0 ^ (r0 >> 31)) - (r0 >> 31));
                reject |= (uint32_t) (r0_abs >= GAMMA2 - (uint32_t) BETA);
                reject |= (uint32_t) (abs_centered(ct0[c]) >= GAMMA2);
                // MakeHint(-c t0, w - c s2 + c t0)
                const uint32_t with_t0 = addq(r_poly[c], ct0[c]);
                hint[i][c] = high_bits(with_t0) != r1;
                ones += hint[i][c];
            }
        }
        if (reject || ones > OMEGA) continue;

        std::memcpy(out.data(), c_tilde, CT_BYTES);
        for (int r = 0; r < L; ++r) pack_z(z[r], out.data() + CT_BYTES + r * Z_BYTES);
        uint8_t * h = out.data() + HINT_OFF;
        std::memset(h, 0, OMEGA + K);
        int cursor = 0;
        for (int i = 0; i < K; ++i) {
            for (int c = 0; c < N; ++c)
                if (hint[i][c]) h[cursor++] = (uint8_t) c;
            h[OMEGA + i] = (uint8_t) cursor;
        }
        done = true;
    }
    wipe(rho_pp, sizeof(rho_pp));
    wipe(y, sizeof(y));
    wipe(y_hat, sizeof(y_hat));
    wipe(w, sizeof(w));
    wipe(z, sizeof(z));
    wipe(tmp, sizeof(tmp));
    wipe(r_poly, sizeof(r_poly));
    wipe(ct0, sizeof(ct0));
    wipe(mask_bytes, sizeof(mask_bytes));
    return done;
}

bool mldsa44_verify(const mldsa44_pk & pk, const void * msg, size_t msg_len, const void * ctx, size_t ctx_len,
                    const mldsa44_sig & sig) {
    if (ctx_len > 255) return false;
    const uint8_t * y = sig.data() + HINT_OFF;
    int index = 0;
    for (int i = 0; i < K; ++i) { // HintBitUnpack (Algorithm 21)
        const int end = y[OMEGA + i];
        if (end < index || end > OMEGA) return false;
        for (int f = index + 1; f < end; ++f)
            if (y[f] <= y[f - 1]) return false;
        index = end;
    }
    for (int f = index; f < OMEGA; ++f)
        if (y[f] != 0) return false;

    poly z_hat[L];
    for (int r = 0; r < L; ++r) {
        unpack_z(sig.data() + CT_BYTES + r * Z_BYTES, z_hat[r]);
        for (int c = 0; c < N; ++c)
            if (abs_centered(z_hat[r][c]) >= (uint32_t) (GAMMA1 - BETA)) return false;
        ntt(z_hat[r]);
    }

    uint8_t tr[64], mu[64];
    xof(RATE256).absorb(pk.data(), pk.size()).finalize().squeeze(tr, sizeof(tr));
    compute_mu(tr, msg, msg_len, ctx, ctx_len, mu);

    poly c_hat, acc, a, t;
    sample_in_ball(sig.data(), c_hat);
    ntt(c_hat);
    xof challenge(RATE256);
    challenge.absorb(mu, 64);
    for (int i = 0; i < K; ++i) {
        std::memset(acc, 0, sizeof(acc));
        for (int j = 0; j < L; ++j) {
            rej_ntt(pk.data(), (uint8_t) j, (uint8_t) i, a);
            for (int c = 0; c < N; ++c) acc[c] = addq(acc[c], mulq(a[c], z_hat[j][c]));
        }
        unpack_t1(pk.data() + 32 + i * T1_BYTES, t);
        for (int c = 0; c < N; ++c) t[c] = (uint32_t) (((uint64_t) t[c] << D) % Q);
        ntt(t);
        for (int c = 0; c < N; ++c) acc[c] = subq(acc[c], mulq(c_hat[c], t[c]));
        inv_ntt(acc);
        const int start = i == 0 ? 0 : y[OMEGA + i - 1];
        const int end   = y[OMEGA + i];
        int       next  = start;
        poly      w1;
        for (int c = 0; c < N; ++c) {
            const bool h = next < end && y[next] == c;
            next += h;
            w1[c] = use_hint(h, acc[c]);
        }
        uint8_t enc[W1_BYTES];
        pack_w1(w1, enc);
        challenge.absorb(enc, sizeof(enc));
    }
    uint8_t c_prime[CT_BYTES];
    challenge.finalize().squeeze(c_prime, CT_BYTES);
    uint8_t diff = 0;
    for (size_t b = 0; b < CT_BYTES; ++b) diff |= c_prime[b] ^ sig[b];
    return diff == 0;
}

std::array<uint8_t, 32> mldsa44_derive_seed(const void * domain, size_t domain_len, const void * seed, size_t seed_len) {
    std::array<uint8_t, 32> xi{};
    xof(RATE256).absorb(domain, domain_len).absorb(seed, seed_len).finalize().squeeze(xi.data(), xi.size());
    return xi;
}

} // namespace dpw
