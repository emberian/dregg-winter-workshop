// StreamReinsPIRe-PTQ1 (see stream-reinspire.h).
#include "stream-reinspire.h"
#include "ggml.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstring>
#include <functional>
#if defined(__AVX2__) || defined(__AVX512F__)
#include <immintrin.h>
#endif
#include <future>
#include <memory>
#include <mutex>
#include <thread>
#if defined(__linux__)
#include <sys/mman.h>
#endif

namespace dpw {

namespace {

using u128 = unsigned __int128;

inline void advise_hugepages(void * ptr, size_t bytes) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (bytes >= (2u << 20)) {
        const uintptr_t addr = (uintptr_t) ptr;
        const uintptr_t aligned = (addr + 4095u) & ~(uintptr_t) 4095u;
        if (aligned < addr + bytes) {
            madvise((void *) aligned, (addr + bytes) - aligned, MADV_HUGEPAGE);
        }
    }
#else
    (void) ptr;
    (void) bytes;
#endif
}

using i128 = __int128;

constexpr uint64_t Q = STREAM_Q;
constexpr uint64_t Q_FOLD = STREAM_Q_FOLD; // 2^58 = Q_FOLD mod q
constexpr uint64_t M58 = (1ull << STREAM_Q_BITS) - 1;
static_assert(Q_FOLD == (1ull << STREAM_Q_BITS) - Q, "STREAM_Q_FOLD mismatch");
static_assert(4 * Q < (1ull << 60), "lazy butterflies keep values below 4q");
// The auxiliary prime and limb width of the device block engine (stream_block_engine), and of the exactness bound
// stream_derive keeps for it.
constexpr uint64_t P = ZC_Q_RLWE;
constexpr int LIMB = STREAM_LIMB_BITS_CONST;

// Exact branchless reduction of any u128 mod Q = 2^58 - Q_FOLD (three fixed folds suffice for full 128-bit range:
// x < 2^128 => y < 2^102 => z < 2^76 => t < 2^58 + 2^18 * Q_FOLD < 2 Q).
inline uint64_t mod_q(u128 x) {
    const u128 y = (x >> STREAM_Q_BITS) * Q_FOLD + ((uint64_t) x & M58);
    const u128 z = (u128) ((uint64_t) (y >> STREAM_Q_BITS)) * Q_FOLD + ((uint64_t) y & M58);
    const uint64_t t = (uint64_t) (z >> STREAM_Q_BITS) * Q_FOLD + ((uint64_t) z & M58);
    return std::min(t, t - Q);
}
inline uint64_t res_q(i128 v) {
    if (v >= 0) return mod_q((u128) v);
    const uint64_t r = mod_q((u128) 0 - (u128) v);
    return r ? Q - r : 0;
}

// Canonical residues are uniform, so every conditional subtraction below is a select (min with the wrapped
// difference), never a branch that is mispredicted half the time.
inline uint64_t red_q(uint64_t x) { return std::min(x, x - Q); }      // x < 2q
inline uint64_t red_2q(uint64_t x) { return std::min(x, x - 2 * Q); } // x < 4q
inline uint64_t add_q(uint64_t a, uint64_t b) { return red_q(a + b); }
inline uint64_t neg_q(uint64_t a) { return red_q(Q - a); }
inline uint64_t mul_q(uint64_t a, uint64_t b) {
    const u128 p = (u128) a * b;
    const uint64_t x1 = (uint64_t) (p >> STREAM_Q_BITS);
    const uint64_t x0 = (uint64_t) p & M58;
    const u128 y = (u128) x1 * Q_FOLD;
    const uint64_t y_hi = (uint64_t) (y >> STREAM_Q_BITS);
    const uint64_t t = y_hi * Q_FOLD + ((uint64_t) y & M58) + x0; // max 6.41e18 < 2^63
    return red_q((t >> STREAM_Q_BITS) * Q_FOLD + (t & M58));     // < 2 q before the select
}
inline int64_t center_q(uint64_t v) { return (int64_t) v - (int64_t) (Q & (0 - (uint64_t) (v > Q / 2))); }
// a small signed value as a residue
inline uint64_t res_small(int64_t v) { return (uint64_t) v + (Q & (uint64_t) (v >> 63)); }
uint64_t pow_q(uint64_t b, uint64_t e) {
    uint64_t r = 1;
    for (; e; e >>= 1, b = mul_q(b, b)) if (e & 1) r = mul_q(r, b);
    return r;
}

// A constant with its Shoup quotient floor(w 2^64 / q).
struct shoup {
    uint64_t w, ws;
};
inline shoup shoup_q(uint64_t w) { return {w, (uint64_t) (((u128) w << 64) / Q)}; }
// a w mod q up to one q: [0, 2q) for any a < 2^64
inline uint64_t mul_shoup_lazy(uint64_t a, shoup s) { return a * s.w - (uint64_t) (((u128) a * s.ws) >> 64) * Q; }
inline uint64_t mul_shoup_q(uint64_t a, shoup s) { return red_q(mul_shoup_lazy(a, s)); }

// Negacyclic NTT over Z_q[X] / (X^n + 1) (2^28 | q - 1 gives the primitive 2n-th roots), natural slot order:
// hat[r] = p(psi^(2r + 1)). Cooley-Tukey forward and Gentleman-Sande inverse with the psi twist merged into the
// twiddles, Shoup products and Harvey lazy butterflies in [0, 4q); one bit-reversal permutation per transform.
// psi is the root the Rust NttQ picks, so the slot domain is the same on both sides.
class ntt_q {
  public:
    static std::shared_ptr<const ntt_q> for_degree(int n) {
        static std::mutex mu;
        static std::vector<std::shared_ptr<const ntt_q>> tables;
        std::lock_guard<std::mutex> lk(mu);
        for (const auto & t : tables) {
            if (t->n == n) return t;
        }
        tables.push_back(std::make_shared<const ntt_q>(n));
        return tables.back();
    }

    explicit ntt_q(int n_) : n(n_) {
        GGML_ASSERT(n >= 4 && n <= STREAM_RING_N_MAX_CONST && (n & (n - 1)) == 0);
        int bits = 0;
        while ((1 << bits) < n) ++bits;
        const uint64_t exp = (Q - 1) / (2 * (uint64_t) n);
        uint64_t psi = 0;
        for (uint64_t g = 2;; ++g) {
            psi = pow_q(g, exp);
            if (pow_q(psi, (uint64_t) n) == Q - 1) break;
        }
        std::vector<uint64_t> raw((size_t) 2 * n, 1);
        for (int i = 1; i < 2 * n; ++i) raw[i] = mul_q(raw[i - 1], psi);
        auto brv = [&](int i) {
            int r = 0;
            for (int b = 0; b < bits; ++b) r |= ((i >> b) & 1) << (bits - 1 - b);
            return r;
        };
        fwd_tw.resize(n);
        inv_tw.resize(n);
        psi_pow.resize((size_t) 2 * n);
        for (int i = 0; i < 2 * n; ++i) psi_pow[i] = shoup_q(raw[i]);
        for (int i = 0; i < n; ++i) {
            const int r = brv(i);
            fwd_tw[i] = shoup_q(raw[r]);
            inv_tw[i] = shoup_q(raw[(2 * n - r) % (2 * n)]);
            if (i < r) swaps.push_back({(uint32_t) i, (uint32_t) r});
        }
        n_inv = shoup_q(pow_q((uint64_t) n, Q - 2));
    }

    int degree() const { return n; }

    // out[r] = sum_i a[i] psi^((2r + 1) i), canonical in and out
    void fwd(uint64_t * a) const {
        const uint64_t two_q = 2 * Q;
        int m = 1, t = n;
        for (; t > 2; m <<= 1) {
            t >>= 1;
            for (int i = 0; i < m; ++i) {
                const shoup w = fwd_tw[m + i];
                uint64_t * lo = a + (size_t) 2 * t * i;
                uint64_t * hi = lo + t;
                for (int j = 0; j < t; ++j) {
                    const uint64_t u = red_2q(lo[j]);
                    const uint64_t v = mul_shoup_lazy(hi[j], w);
                    lo[j] = u + v;
                    hi[j] = u + two_q - v;
                }
            }
        }
        // Final stage (t == 1) fused with canonicalization into [0, q).
        for (int i = 0; i < m; ++i) {
            const shoup w = fwd_tw[m + i];
            const size_t idx = (size_t) 2 * i;
            const uint64_t u = red_2q(a[idx]);
            const uint64_t v = mul_shoup_lazy(a[idx + 1], w);
            a[idx] = red_q(red_2q(u + v));
            a[idx + 1] = red_q(red_2q(u + two_q - v));
        }
        bit_reverse(a);
    }

    // out[j] = n^-1 sum_r a[r] psi^(-(2r + 1) j)
    void inv(uint64_t * a) const {
        const uint64_t two_q = 2 * Q;
        bit_reverse(a);
        int m = n, t = 1;
        for (; m > 2; m >>= 1, t <<= 1) {
            const int h = m >> 1;
            for (int i = 0; i < h; ++i) {
                const shoup w = inv_tw[h + i];
                uint64_t * lo = a + (size_t) 2 * t * i;
                uint64_t * hi = lo + t;
                for (int j = 0; j < t; ++j) {
                    const uint64_t u = lo[j], v = hi[j];
                    lo[j] = red_2q(u + v);
                    hi[j] = mul_shoup_lazy(u + two_q - v, w);
                }
            }
        }
        // Final stage (m == 2, t == n / 2) fused with n^-1 scaling into [0, q).
        const shoup w = inv_tw[1];
        uint64_t * lo = a;
        uint64_t * hi = a + t;
        for (int j = 0; j < t; ++j) {
            const uint64_t u = lo[j], v = hi[j];
            lo[j] = mul_shoup_q(red_2q(u + v), n_inv);
            hi[j] = mul_shoup_q(mul_shoup_lazy(u + two_q - v, w), n_inv);
        }
    }

    // Transpose of fwd: out[i] = sum_s a[s] psi^((2s + 1) i), which is n inv(reverse(a)).
    void fwd_transpose(uint64_t * a) const {
        std::reverse(a, a + n);
        inv_unscaled_lazy(a);
        for (int i = 0; i < n; ++i) a[i] = red_q(a[i]);
    }

    // Parallel Gentleman-Sande inverse NTT starting from ALREADY bit-reversed `a` (eliminates the bit_reverse pass).
    // `team` must be a power of two <= n / 2. Stages with h >= team stay strictly inside each worker's contiguous
    // slice [wid * (n / team), (wid + 1) * (n / team)) with zero barriers between stages.
    template <typename Barrier>
    void inv_from_bitrev_parallel(uint64_t * a, int wid, int team, Barrier & bar) const {
        const uint64_t two_q = 2 * Q;
        int m = n, t = 1;
        // Local stages (h >= team): zero cross-worker dependencies, 100% L1-resident per core.
        for (; (m >> 1) >= team && m > 2; m >>= 1, t <<= 1) {
            const int h = m >> 1;
            const int i_per = h / team;
            const int i0 = wid * i_per, i1 = i0 + i_per;
            for (int i = i0; i < i1; ++i) {
                const shoup w = inv_tw[h + i];
                uint64_t * lo = a + (size_t) 2 * t * i;
                uint64_t * hi = lo + t;
                for (int j = 0; j < t; ++j) {
                    const uint64_t u = lo[j], v = hi[j];
                    lo[j] = red_2q(u + v);
                    hi[j] = mul_shoup_lazy(u + two_q - v, w);
                }
            }
        }
        // Cross-partition stages (m = team .. 4): 1 barrier per stage.
        const int half_n = n >> 1;
        const int bf_per = half_n / team;
        const int bf0 = wid * bf_per, bf1 = bf0 + bf_per;
        for (; m > 2; m >>= 1, t <<= 1) {
            bar.wait();
            const int h = m >> 1;
            const int t_mask = t - 1;
            const int t_shift = __builtin_ctz((unsigned) t);
            for (int bf = bf0; bf < bf1; ++bf) {
                const int i = bf >> t_shift;
                const int j = bf & t_mask;
                const shoup w = inv_tw[h + i];
                uint64_t * lo = a + (size_t) 2 * t * i + j;
                uint64_t * hi = lo + t;
                const uint64_t u = *lo, v = *hi;
                *lo = red_2q(u + v);
                *hi = mul_shoup_lazy(u + two_q - v, w);
            }
        }
        // Final stage (m == 2, t == n / 2) fused with n^-1 scaling.
        bar.wait();
        const shoup w = inv_tw[1];
        uint64_t * lo = a;
        uint64_t * hi = a + t;
        for (int j = bf0; j < bf1; ++j) {
            const uint64_t u = lo[j], v = hi[j];
            lo[j] = mul_shoup_q(red_2q(u + v), n_inv);
            hi[j] = mul_shoup_q(mul_shoup_lazy(u + two_q - v, w), n_inv);
        }
    }

    shoup n_inv{};
    std::vector<shoup> psi_pow; // psi^e mod q for 0 <= e < 2n

  private:
    int n;
    std::vector<shoup> fwd_tw, inv_tw;            // psi^brv(i), psi^-brv(i)
    std::vector<std::pair<uint32_t, uint32_t>> swaps; // (i, brv(i)), i < brv(i)

  public:
    void bit_reverse(uint64_t * a) const {
        for (const auto & s : swaps) std::swap(a[s.first], a[s.second]);
    }

  private:
    // n times the inverse, values in [0, 2q) throughout and on return
    void inv_unscaled_lazy(uint64_t * a) const {
        const uint64_t two_q = 2 * Q;
        bit_reverse(a);
        for (int m = n, t = 1; m > 1; m >>= 1, t <<= 1) {
            const int h = m >> 1;
            for (int i = 0; i < h; ++i) {
                const shoup w = inv_tw[h + i];
                uint64_t * lo = a + (size_t) 2 * t * i;
                uint64_t * hi = lo + t;
                for (int j = 0; j < t; ++j) {
                    const uint64_t u = lo[j], v = hi[j];
                    lo[j] = red_2q(u + v);
                    hi[j] = mul_shoup_lazy(u + two_q - v, w);
                }
            }
        }
    }
};

// out = a * b mod (X^n + 1, q) with b given by its slots
void ring_mul_hat(const ntt_q & t, const uint64_t * a, const uint64_t * b_hat, uint64_t * out) {
    const int n = t.degree();
    std::copy(a, a + n, out);
    t.fwd(out);
    for (int i = 0; i < n; ++i) out[i] = mul_q(out[i], b_hat[i]);
    t.inv(out);
}

template <typename T> std::vector<uint64_t> small_hat(const ntt_q & t, const T * d) {
    std::vector<uint64_t> v((size_t) t.degree());
    for (int i = 0; i < t.degree(); ++i) v[i] = res_small((int64_t) d[i]);
    t.fwd(v.data());
    return v;
}

// ---------------------------------------------------------------- block engine over Z_q
//
// Everything stays in the slot domain of ntt_q (slot r = value at psi^(2r + 1)), where tau_g is the slot
// permutation r -> (g (2r + 1) - 1) / 2 and a product is pointwise. The only sequential work is the public Horner
// chain c1 <- sum_l a_l^ . NTT(D_l(tau_5(c1))) + W_k^, which needs the coefficient domain once per step to cut
// digits: ell forward transforms and one inverse. Its digit spectra D^_{k,l} are kept, and the session part of the
// packing is the unrolled sum
//   c0^[r] = sum_k sum_l D^_{k,l}[s] b^_l[s],  2s + 1 = (2r + 1) 5^k
// (the - chain reads b^_l[n - 1 - s], the slots of tau_{-1}(b_l)), independent per output slot and per row, with
// one inverse transform per row at the end. The probe adjoint is the same sum read the other way.

// Bytes of kept chain state resident across a batch of blocks.
constexpr size_t ENGINE_RESIDENT_BYTES = (size_t) 2 << 30;
// Output columns per task of mask_rows: each weight row is read as one contiguous run of this many entries.
constexpr int MASK_GROUP = 16;

// Threads of one chain meet here every phase of every step: a sense-reversing counter, spinning briefly before
// yielding so that an oversubscribed machine still makes progress.
class spin_barrier {
  public:
    explicit spin_barrier(int n_) : n(n_), left(n_) {}
    void wait() {
        if (n == 1) return;
        const unsigned g = gen.load(std::memory_order_acquire);
        if (left.fetch_sub(1, std::memory_order_acq_rel) == 1) {
            left.store(n, std::memory_order_relaxed);
            gen.store(g + 1, std::memory_order_release);
            return;
        }
        for (int spins = 0; gen.load(std::memory_order_acquire) == g; ++spins) {
            if (spins < 1 << 14) {
#if defined(__x86_64__) || defined(__i386__)
                __builtin_ia32_pause();
#elif defined(__aarch64__)
                __asm__ __volatile__("yield");
#endif
            } else {
                std::this_thread::yield();
            }
        }
    }

  private:
    const int n;
    std::atomic<int> left;
    std::atomic<unsigned> gen{0};
};

// Threads per Horner chain when `chains` run side by side: idle cores join the chains. Hardware threads are counted as
// SMT pairs (two spinning siblings on one core gain nothing), and the team divides ell so every member transforms the
// same number of digit polynomials.
int chain_team(int ell, size_t chains) {
    const int budget = std::max(1, (int) ((size_t) n_threads() / (2 * chains)));
    int team = 1;
    for (int t = 2; t <= std::min(ell, budget); t <<= 1) {
        if (ell % t == 0) team = t;
    }
    return team;
}

// What every layer of one (params, seed) shares: the transform, 5^-k mod 2n, and the Shoup slots of the key's public
// parts, slot-reversed for the - chain.
struct slot_ctx {
    stream_params p;
    int n, m;
    std::shared_ptr<const ntt_q> ntt;
    std::vector<int> hk;             // 5^-k mod 2n, k < m
    std::vector<shoup> ksk_hat[2];   // [ch][l n + s]
    std::vector<uint32_t> tau5_src;  // coefficient j of tau_5(c) is c[src & 0x7fffffff], negated when bit 31 is set

    slot_ctx(const stream_params & p_, const digest & seed) : p(p_), n(p_.n), m(p_.n / 2), ntt(ntt_q::for_degree(p_.n)) {
        int inv5 = 1;
        while (inv5 * 5 % (2 * n) != 1) inv5 += 2;
        hk.resize(m);
        for (int k = 0, h = 1; k < m; ++k, h = (int) ((int64_t) h * inv5 % (2 * n))) hk[k] = h;
        tau5_src.resize(n);
        for (int i = 0; i < n; ++i) {
            const int e = (5 * i) & (2 * n - 1);
            tau5_src[e & (n - 1)] = (uint32_t) i | ((e & n) ? 0x80000000u : 0u);
        }
        ksk_hat[0].resize((size_t) p.ell * n);
        ksk_hat[1].resize((size_t) p.ell * n);
        for (int l = 0; l < p.ell; ++l) {
            std::vector<uint64_t> a = stream_expand_ksk_a(seed, p, l);
            ntt->fwd(a.data());
            for (int s = 0; s < n; ++s) {
                ksk_hat[0][(size_t) l * n + s] = shoup_q(a[s]);
                ksk_hat[1][(size_t) l * n + n - 1 - s] = shoup_q(a[s]);
            }
        }
    }

    // NTT(a_b) of every A block of a layer
    std::vector<shoup> a_hat(const digest & seed, uint64_t layer, int64_t k) const {
        const int kb = (int) ((k + n - 1) / n);
        std::vector<shoup> out((size_t) kb * n);
        parallel_for(kb, [&](int64_t b) {
            std::vector<uint64_t> a = stream_expand_a(seed, p, layer, (int) b);
            ntt->fwd(a.data());
            for (int s = 0; s < n; ++s) out[(size_t) b * n + s] = shoup_q(a[s]);
        });
        return out;
    }

    // NTT(a_{tb}) of every packed multi-row A tile of a layer
    std::vector<shoup> a_hat_packed(const digest & seed, uint64_t layer, int64_t k, size_t packed_rows, size_t block_cols) const {
        const size_t k_tiles = ((size_t) k + block_cols - 1) / block_cols;
        std::vector<shoup> out(k_tiles * (size_t) n);
        parallel_for((int64_t) k_tiles, [&](int64_t tb) {
            std::vector<uint64_t> a = stream_expand_packed_a(seed, p, layer, packed_rows, block_cols, (size_t) tb);
            ntt->fwd(a.data());
            for (int s = 0; s < n; ++s) out[(size_t) tb * n + s] = shoup_q(a[s]);
        });
        return out;
    }

    // Base column mask spectra F_hat[col * n + u] = n^-1 sum_{tb} a_{tb}^[u] * NTT(w~_{tb, col})[u]
    // computed once for all w.n output columns (matches Rust PackedEngine::col_mask_spectra).
    std::vector<uint64_t> packed_col_spectra(const std::vector<shoup> & a, const stream_weight & w, size_t block_cols) const {
        const size_t k_tiles = ((size_t) w.k + block_cols - 1) / block_cols;
        const int groups = (int) ((w.n + MASK_GROUP - 1) / MASK_GROUP);
        std::vector<uint64_t> out((size_t) w.n * (size_t) n, 0);
        parallel_for(groups, [&](int64_t g) {
            const int64_t c0 = g * MASK_GROUP;
            const int cols = (int) std::min<int64_t>(MASK_GROUP, w.n - c0);
            std::unique_ptr<uint64_t[]> wp(new uint64_t[(size_t) cols * n]);
            std::vector<uint64_t> acc((size_t) cols * n, 0);
            for (size_t tb = 0; tb < k_tiles; ++tb) {
                const int64_t k0 = (int64_t) (tb * block_cols);
                const size_t rows_b = std::min<size_t>(block_cols, (size_t) (w.k - k0));
                if (rows_b == 0) continue;
                memset(wp.get(), 0, (size_t) cols * n * sizeof(uint64_t));
                const int64_t at0 = k0 * w.n + c0;
                if (w.w16) {
                    for (int j = 0; j < cols; ++j) wp[(size_t) j * n] = res_small(w.w16[at0 + j]);
                    for (size_t c = 1; c < rows_b; ++c) {
                        const int64_t at = (k0 + (int64_t) c) * w.n + c0;
                        const size_t dst = (size_t) n - c;
                        for (int j = 0; j < cols; ++j) wp[(size_t) j * n + dst] = res_small(-(int64_t) w.w16[at + j]);
                    }
                } else {
                    for (int j = 0; j < cols; ++j) wp[(size_t) j * n] = res_small(w.w8[at0 + j]);
                    for (size_t c = 1; c < rows_b; ++c) {
                        const int64_t at = (k0 + (int64_t) c) * w.n + c0;
                        const size_t dst = (size_t) n - c;
                        for (int j = 0; j < cols; ++j) wp[(size_t) j * n + dst] = res_small(-(int64_t) w.w8[at + j]);
                    }
                }
                const shoup * ab = a.data() + tb * (size_t) n;
                for (int j = 0; j < cols; ++j) {
                    uint64_t * x = wp.get() + (size_t) j * n;
                    uint64_t * o = acc.data() + (size_t) j * n;
                    ntt->fwd(x);
                    for (int s = 0; s < n; ++s) o[s] = red_2q(o[s] + mul_shoup_lazy(x[s], ab[s]));
                }
            }
            for (int j = 0; j < cols; ++j) {
                uint64_t * dst = out.data() + (size_t) (c0 + j) * n;
                const uint64_t * src = acc.data() + (size_t) j * n;
                for (int u = 0; u < n; ++u) dst[u] = mul_shoup_q(src[u], ntt->n_inv);
            }
        });
        return out;
    }

    // Assemble transposed slot-shifted mask spectra v[u * n + i] for packed output block jb
    // (matches Rust PackedEngine::packed_block_spectra).
    void packed_mask_rows(const std::vector<uint64_t> & col_spectra, int64_t n_cols, size_t packed_rows,
                          size_t block_cols, int jb, uint64_t * v) const {
        const size_t total_live = packed_rows * (size_t) n_cols;
        const size_t two_n = (size_t) (2 * n);
        const size_t mask2n = two_n - 1;
        parallel_for(n, [&](int64_t i) {
            const size_t flat = (size_t) jb * (size_t) n + (size_t) i;
            if (flat >= total_live) {
                for (int u = 0; u < n; ++u) v[(size_t) u * n + (size_t) i] = 0;
                return;
            }
            const size_t r = flat / (size_t) n_cols;
            const size_t col = flat % (size_t) n_cols;
            const size_t shift = r * block_cols;
            const uint64_t * src = col_spectra.data() + col * (size_t) n;
            if (shift == 0) {
                for (int u = 0; u < n; ++u) v[(size_t) u * n + (size_t) i] = src[u];
            } else {
                for (int u = 0; u < n; ++u) {
                    const size_t e = (two_n - ((((size_t) (2 * u + 1) * shift) & mask2n))) & mask2n;
                    v[(size_t) u * n + (size_t) i] = mul_shoup_q(src[u], ntt->psi_pow[e]);
                }
            }
        });
    }

    // Session keys in the slot domain: out[t][s ell + l] = NTT(b_l)[s].
    std::vector<std::vector<uint64_t>> key_slots(const std::vector<const uint64_t *> & keys) const {
        std::vector<std::vector<uint64_t>> out(keys.size());
        parallel_for((int64_t) keys.size(), [&](int64_t t) {
            auto & o = out[(size_t) t];
            o.resize((size_t) n * p.ell);
            std::vector<uint64_t> v((size_t) n);
            for (int l = 0; l < p.ell; ++l) {
                std::copy(keys[(size_t) t] + (size_t) l * n, keys[(size_t) t] + (size_t) (l + 1) * n, v.begin());
                ntt->fwd(v.data());
                for (int s = 0; s < n; ++s) o[(size_t) s * p.ell + l] = v[s];
            }
        });
        return out;
    }

    // Slot spectra of the block's mask polynomials f'_i^ = n^-1 sum_b a_b^ . NTT(w~_{b, jb n + i}), written transposed:
    // v[r n + i] (zero past the last column). w~(X) = sum_c W[b n + c] X^-c with X^-c = -X^(n - c).
    void mask_rows(const std::vector<shoup> & a, const stream_weight & w, int jb, uint64_t * v) const {
        const int groups = (n + MASK_GROUP - 1) / MASK_GROUP;
        const int kb = (int) ((w.k + n - 1) / n);
        parallel_for(groups, [&](int64_t g) {
            const int64_t c0 = (int64_t) jb * n + g * MASK_GROUP;
            const int width = std::min<int>(MASK_GROUP, n - (int) g * MASK_GROUP);
            const int cols = (int) std::max<int64_t>(0, std::min<int64_t>(width, w.n - c0));
            if (cols == 0) {
                for (int r = 0; r < n; ++r) std::fill(v + (size_t) r * n + g * MASK_GROUP, v + (size_t) r * n + g * MASK_GROUP + width, 0);
                return;
            }
            std::unique_ptr<uint64_t[]> wp(new uint64_t[(size_t) cols * n]);
            std::vector<uint64_t> acc((size_t) cols * n, 0);
            for (int b = 0; b < kb; ++b) {
                const int rows = (int) std::min<int64_t>(n, w.k - (int64_t) b * n);
                if (rows < n) {
                    const int z0 = rows > 0 ? 1 : 0;
                    const int z1 = std::min(n, n - rows + z0);
                    for (int j = 0; j < cols; ++j) std::fill(wp.get() + (size_t) j * n + z0, wp.get() + (size_t) j * n + z1, 0);
                }
                if (rows > 0) {
                    const int64_t at0 = (int64_t) b * n * w.n + c0;
                    if (w.w16) {
                        for (int j = 0; j < cols; ++j) wp[(size_t) j * n] = res_small(w.w16[at0 + j]);
                        for (int c = 1; c < rows; ++c) {
                            const int64_t at = ((int64_t) b * n + c) * w.n + c0;
                            const size_t x = (size_t) (n - c);
                            for (int j = 0; j < cols; ++j) wp[(size_t) j * n + x] = res_small(-(int64_t) w.w16[at + j]);
                        }
                    } else {
                        for (int j = 0; j < cols; ++j) wp[(size_t) j * n] = res_small(w.w8[at0 + j]);
                        for (int c = 1; c < rows; ++c) {
                            const int64_t at = ((int64_t) b * n + c) * w.n + c0;
                            const size_t x = (size_t) (n - c);
                            for (int j = 0; j < cols; ++j) wp[(size_t) j * n + x] = res_small(-(int64_t) w.w8[at + j]);
                        }
                    }
                }
                const shoup * ab = a.data() + (size_t) b * n;
                for (int j = 0; j < cols; ++j) {
                    uint64_t * x = wp.get() + (size_t) j * n;
                    uint64_t * o = acc.data() + (size_t) j * n;
                    ntt->fwd(x);
                    for (int s = 0; s < n; ++s) o[s] = red_2q(o[s] + mul_shoup_lazy(x[s], ab[s]));
                }
            }
            for (int r = 0; r < n; ++r) {
                uint64_t * row = v + (size_t) r * n + g * MASK_GROUP;
                for (int j = 0; j < cols; ++j) row[j] = mul_shoup_q(acc[(size_t) j * n + r], ntt->n_inv);
                for (int j = cols; j < width; ++j) row[j] = 0;
            }
        });
    }

    // Slot spectra of the chain inputs from the transposed mask spectra (destroyed): W+_k(psi^u) =
    // sum_i f'_i(psi^u) psi^(u i 5^-k), u = 2r + 1, so for each slot r all needed powers are the negacyclic transform
    // of (f'_i^[r])_i; W-_k reads the conjugate power. out_p / out_m are m x n (written completely).
    void chain_inputs_hat(uint64_t * v, uint64_t * out_p, uint64_t * out_m) const {
        parallel_for(n, [&](int64_t r) { ntt->fwd(v + (size_t) r * n); });
        const int mask = 2 * n - 1;
        // tiles of GATHER_ROWS slots: their rows stay cached while every step writes one line of each output
        constexpr int GATHER_ROWS = 8;
        parallel_for((n + GATHER_ROWS - 1) / GATHER_ROWS, [&](int64_t tile) {
            const int r0 = (int) tile * GATHER_ROWS, r1 = std::min(n, r0 + GATHER_ROWS);
            for (int k = 0; k < m; ++k) {
                uint64_t * plus = out_p + (size_t) k * n;
                uint64_t * minus = out_m + (size_t) k * n;
                for (int r = r0; r < r1; ++r) {
                    const int j = (((2 * r + 1) * hk[k]) & mask) >> 1;
                    plus[r] = v[(size_t) r * n + j];
                    minus[n - 1 - r] = v[(size_t) r * n + n - 1 - j];
                }
            }
        });
    }

    // Fused single-pass contiguous `c1` accumulation + 8x8 tiled scatter of `dig[l * n + s]` into
    // `step[s * ell + l]` for `s in [s0, s1)`. Reads `dig` only ONCE per step with zero cross-core false sharing.
    static inline void accum_and_scatter(const uint64_t * dig, const shoup * a, const uint64_t * wk,
                                         uint64_t * c1, uint64_t * step, int n, int ell, int s0, int s1) {
        if (ell == 8) {
            int s = s0;
            for (; s + 8 <= s1; s += 8) {
                uint64_t acc[8];
                uint64_t blk[8][8];
                memcpy(acc, wk + s, 8 * sizeof(uint64_t));
                for (int l = 0; l < 8; ++l) {
                    const uint64_t * dl = dig + (size_t) l * n + s;
                    const shoup * al = a + (size_t) l * n + s;
                    for (int i = 0; i < 8; ++i) {
                        const uint64_t dv = dl[i];
                        acc[i] = red_2q(acc[i] + mul_shoup_lazy(dv, al[i]));
                        blk[i][l] = dv;
                    }
                }
                for (int i = 0; i < 8; ++i) c1[s + i] = red_q(acc[i]);
                for (int i = 0; i < 8; ++i) memcpy(step + (size_t) (s + i) * 8, blk[i], 8 * sizeof(uint64_t));
            }
            for (; s < s1; ++s) {
                uint64_t acc = wk[s];
                for (int l = 0; l < 8; ++l) {
                    const uint64_t dv = dig[(size_t) l * n + s];
                    acc = red_2q(acc + mul_shoup_lazy(dv, a[(size_t) l * n + s]));
                    step[(size_t) s * 8 + l] = dv;
                }
                c1[s] = red_q(acc);
            }
        } else {
            for (int s = s0; s < s1; ++s) {
                uint64_t acc = wk[s];
                for (int l = 0; l < ell; ++l) {
                    const uint64_t dv = dig[(size_t) l * n + s];
                    acc = red_2q(acc + mul_shoup_lazy(dv, a[(size_t) l * n + s]));
                    step[(size_t) s * ell + l] = dv;
                }
                c1[s] = red_q(acc);
            }
        }
    }

    // accum_and_scatter for a chain whose digit spectra are not kept: they are contracted with one session key at once,
    // acc[r] += sum_l dig[l n + s] key[so ell + l] with 2r + 1 = (2s + 1) 5^-k (h = 5^-k mod 2n) and so = s on the +
    // chain, n - 1 - s on the - chain (the pack_rows sum, one step and one chain of it).
    template <int ELL>
    static inline void accum_and_pack_t(const uint64_t * dig, const shoup * a, const uint64_t * wk, uint64_t * c1, const uint64_t * key,
                                        int h, bool minus, u128 * acc, int n, int ell_rt, int s0, int s1) {
        const int ell = ELL ? ELL : ell_rt, mask = 2 * n - 1;
        for (int s = s0; s < s1; ++s) {
            uint64_t c = wk[s];
            u128 x = 0;
            const uint64_t * kv = key + (size_t) (minus ? n - 1 - s : s) * ell;
            for (int l = 0; l < ell; ++l) {
                const uint64_t dv = dig[(size_t) l * n + s];
                c = red_2q(c + mul_shoup_lazy(dv, a[(size_t) l * n + s]));
                x += (u128) dv * kv[l];
            }
            c1[s] = red_q(c);
            acc[(((2 * s + 1) * h) & mask) >> 1] += x;
        }
    }
    static inline void accum_and_pack(const uint64_t * dig, const shoup * a, const uint64_t * wk, uint64_t * c1, const uint64_t * key,
                                      int h, bool minus, u128 * acc, int n, int ell, int s0, int s1) {
        if (ell == 8) {
            accum_and_pack_t<8>(dig, a, wk, c1, key, h, minus, acc, n, ell, s0, s1);
        } else {
            accum_and_pack_t<0>(dig, a, wk, c1, key, h, minus, acc, n, ell, s0, s1);
        }
    }

    // One public Horner chain, k = m - 1 .. 0: c1 <- INTT(sum_l a_l^ . NTT(D_l(tau_5(c1))) + W_k^). Writes the final c1
    // and every step's digit spectra d[(k n + s) ell + l]. Every phase (digit cut, forward NTTs, fused 8x8 tiled c1
    // accum + d scatter + bit-reversal, AND Gentleman-Sande inverse NTT) scales across all `team` workers, and step
    // k = m - 1 skips the zero digit NTTs.
    // With d null the digit spectra are not kept but contracted at once with the one session key `key` (key_slots
    // layout, [s ell + l]): packed[r] (n words, mod q) receives this chain's part of the slot sum of pack_rows, so
    // pack_rows(d+, d-) over that key is ntt->inv(packed+ + packed-), with no m n ell words of d in memory.
    void chain(int ch, const uint64_t * w_hat, uint64_t * c1_out, uint64_t * d, int team, const uint64_t * key = nullptr,
               uint64_t * packed = nullptr) const {
        const int ell = p.ell;
        const shoup * a = ksk_hat[ch].data();
        const int64_t half = 1ll << (p.z_bits - 1), dmask = (1ll << p.z_bits) - 1;
        team = std::max(1, std::min(team, ell));
        while (team > 1 && ((team & (team - 1)) != 0 || (n >> 1) < team)) team >>= 1;
        std::unique_ptr<uint64_t[]> c1(new uint64_t[(size_t) n]);
        std::unique_ptr<uint64_t[]> dig(new uint64_t[(size_t) ell * n]);
        // Fused packing: ell products below 2^116 per step and slot, so 2^11 / ell steps keep a u128 exact on top of a
        // reduced (< 2^58) value.
        const bool fused = d == nullptr;
        GGML_ASSERT(!fused || (key && packed));
        std::unique_ptr<u128[]> acc(fused ? new u128[(size_t) n]() : nullptr);
        const int fold_every = std::max(1, 2048 / ell);
        const bool minus = ch == 1;

        if (team == 1) {
            memcpy(c1.get(), w_hat + (size_t) (m - 1) * n, (size_t) n * sizeof(uint64_t));
            ntt->inv(c1.get());
            if (!fused) memset(d + (size_t) (m - 1) * n * ell, 0, (size_t) n * ell * sizeof(uint64_t));
            for (int k = m - 2; k >= 0; --k) {
                for (int i = 0; i < n; ++i) {
                    const uint32_t src = tau5_src[i];
                    const uint64_t x = c1[src & 0x7fffffffu];
                    int64_t v = center_q((src >> 31) ? neg_q(x) : x);
                    for (int l = 0; l + 1 < ell; ++l) {
                        const int64_t digit = ((v + half) & dmask) - half;
                        dig[(size_t) l * n + i] = res_small(digit);
                        v = (v - digit) >> p.z_bits;
                    }
                    dig[(size_t) (ell - 1) * n + i] = res_small(v);
                }
                for (int l = 0; l < ell; ++l) ntt->fwd(dig.get() + (size_t) l * n);
                if (fused) {
                    accum_and_pack(dig.get(), a, w_hat + (size_t) k * n, c1.get(), key, hk[k], minus, acc.get(), n, ell, 0, n);
                    if ((m - 1 - k) % fold_every == 0) {
                        for (int r = 0; r < n; ++r) acc[r] = mod_q(acc[r]);
                    }
                } else {
                    accum_and_scatter(dig.get(), a, w_hat + (size_t) k * n, c1.get(), d + (size_t) k * n * ell, n, ell, 0, n);
                }
                ntt->inv(c1.get());
            }
            memcpy(c1_out, c1.get(), (size_t) n * sizeof(uint64_t));
            if (fused) {
                for (int r = 0; r < n; ++r) packed[r] = mod_q(acc[r]);
            }
            return;
        }

        spin_barrier bar(team);
        auto work = [&](int wid) {
            const int i0 = (int) ((int64_t) n * wid / team), i1 = (int) ((int64_t) n * (wid + 1) / team);
            // Initial step k = m - 1: worker 0 runs INTT(w_hat[m-1]) while all workers zero d[m-1].
            if (wid == 0) {
                memcpy(c1.get(), w_hat + (size_t) (m - 1) * n, (size_t) n * sizeof(uint64_t));
                ntt->inv(c1.get());
            }
            if (!fused) memset(d + ((size_t) (m - 1) * n + i0) * ell, 0, (size_t) (i1 - i0) * ell * sizeof(uint64_t));
            bar.wait();

            for (int k = m - 2; k >= 0; --k) {
                // Phase 1: parallel digit-cut across [i0, i1).
                if (ell == 8) {
                    for (int i = i0; i < i1; ++i) {
                        const uint32_t src = tau5_src[i];
                        const uint64_t x = c1[src & 0x7fffffffu];
                        int64_t v = center_q((src >> 31) ? neg_q(x) : x);
                        for (int l = 0; l < 7; ++l) {
                            const int64_t digit = ((v + half) & dmask) - half;
                            dig[(size_t) l * n + i] = res_small(digit);
                            v = (v - digit) >> p.z_bits;
                        }
                        dig[(size_t) 7 * n + i] = res_small(v);
                    }
                } else {
                    for (int i = i0; i < i1; ++i) {
                        const uint32_t src = tau5_src[i];
                        const uint64_t x = c1[src & 0x7fffffffu];
                        int64_t v = center_q((src >> 31) ? neg_q(x) : x);
                        for (int l = 0; l + 1 < ell; ++l) {
                            const int64_t digit = ((v + half) & dmask) - half;
                            dig[(size_t) l * n + i] = res_small(digit);
                            v = (v - digit) >> p.z_bits;
                        }
                        dig[(size_t) (ell - 1) * n + i] = res_small(v);
                    }
                }
                bar.wait();
                // Phase 2: parallel forward NTTs.
                for (int l = wid; l < ell; l += team) ntt->fwd(dig.get() + (size_t) l * n);
                bar.wait();
                // Phase 3: parallel fused 8x8 tiled c1 accum (contiguous, zero false sharing!) + d scatter, or the key
                // contraction (the slots s of one worker land on distinct r within a step).
                if (fused) {
                    accum_and_pack(dig.get(), a, w_hat + (size_t) k * n, c1.get(), key, hk[k], minus, acc.get(), n, ell, i0, i1);
                } else {
                    accum_and_scatter(dig.get(), a, w_hat + (size_t) k * n, c1.get(), d + (size_t) k * n * ell, n, ell, i0, i1);
                }
                bar.wait();
                if (fused && (m - 1 - k) % fold_every == 0) {
                    for (int r = i0; r < i1; ++r) acc[r] = mod_q(acc[r]);
                }
                // Phase 4: bit-reverse on worker 0 (L1-local, zero false sharing) then parallel inverse NTT.
                if (wid == 0) ntt->bit_reverse(c1.get());
                bar.wait();
                ntt->inv_from_bitrev_parallel(c1.get(), wid, team, bar);
                bar.wait();
            }
        };
        std::vector<std::thread> helpers;
        helpers.reserve((size_t) (team - 1));
        for (int w = 1; w < team; ++w) helpers.emplace_back(work, w);
        work(0);
        for (auto & t : helpers) t.join();
        memcpy(c1_out, c1.get(), (size_t) n * sizeof(uint64_t));
        if (fused) {
            for (int r = 0; r < n; ++r) packed[r] = mod_q(acc[r]);
        }
    }

    // c0+ + c0- of one block for rows [t0, t1), as coefficients (rows x n). The digit spectra are streamed in storage
    // order (step k, slot s) and each product lands in output slot r with 2r + 1 = (2s + 1) 5^-k; every task owns a run
    // of steps and its own exact accumulators.
    void pack_rows(const uint64_t * dp, const uint64_t * dm, const std::vector<std::vector<uint64_t>> & ks, size_t t0, size_t t1,
                   uint64_t * out) const {
        const int ell = p.ell, mask = 2 * n - 1;
        const size_t rows = t1 - t0;
        // 2 ell products below 2^116 per step and accumulator: at most 2^11 of them per run keeps a u128 exact
        const int run = std::max(1, std::min(32, 2048 / (2 * ell)));
        const int runs = (m + run - 1) / run;
        std::vector<uint64_t> parts((size_t) runs * rows * n);
        parallel_for(runs, [&](int64_t c) {
            std::vector<u128> acc(rows * n, 0);
            const int k_end = std::min(m, ((int) c + 1) * run);
            if (ell == 8) {
                for (int k = (int) c * run; k < k_end; ++k) {
                    const uint64_t * dpk = dp + (size_t) k * n * 8;
                    const uint64_t * dmk = dm + (size_t) k * n * 8;
                    const int h = hk[k];
                    for (int s = 0; s < n; ++s) {
                        const int r = (((2 * s + 1) * h) & mask) >> 1;
                        const uint64_t * dps = dpk + (size_t) s * 8;
                        const uint64_t * dms = dmk + (size_t) s * 8;
                        const size_t ns = (size_t) (n - 1 - s) * 8;
                        const size_t ps = (size_t) s * 8;
                        for (size_t t = 0; t < rows; ++t) {
                            const uint64_t * kp = ks[t0 + t].data() + ps;
                            const uint64_t * km = ks[t0 + t].data() + ns;
                            u128 x = 0;
                            for (int l = 0; l < 8; ++l) x += (u128) dps[l] * kp[l] + (u128) dms[l] * km[l];
                            acc[t * n + r] += x;
                        }
                    }
                }
            } else {
                for (int k = (int) c * run; k < k_end; ++k) {
                    const uint64_t * dpk = dp + (size_t) k * n * ell;
                    const uint64_t * dmk = dm + (size_t) k * n * ell;
                    const int h = hk[k];
                    for (int s = 0; s < n; ++s) {
                        const int r = (((2 * s + 1) * h) & mask) >> 1;
                        const uint64_t * dps = dpk + (size_t) s * ell;
                        const uint64_t * dms = dmk + (size_t) s * ell;
                        for (size_t t = 0; t < rows; ++t) {
                            const uint64_t * kp = ks[t0 + t].data() + (size_t) s * ell;
                            const uint64_t * km = ks[t0 + t].data() + (size_t) (n - 1 - s) * ell;
                            u128 x = 0;
                            for (int l = 0; l < ell; ++l) x += (u128) dps[l] * kp[l] + (u128) dms[l] * km[l];
                            acc[t * n + r] += x;
                        }
                    }
                }
            }
            uint64_t * o = parts.data() + (size_t) c * rows * n;
            for (size_t i = 0; i < rows * n; ++i) o[i] = mod_q(acc[i]);
        });
        parallel_for((int64_t) rows, [&](int64_t t) {
            uint64_t * v = out + (size_t) t * n;
            const uint64_t * p0 = parts.data() + (size_t) t * n;
            memcpy(v, p0, (size_t) n * sizeof(uint64_t));
            for (int c = 1; c < runs; ++c) {
                const uint64_t * part = parts.data() + ((size_t) c * rows + (size_t) t) * n;
                for (int x = 0; x < n; ++x) v[x] = add_q(v[x], part[x]);
            }
            ntt->inv(v);
        });
    }

    // rho' = n^-1 reverse(NTT(rho)), the transpose of the inverse transform applied to a probe block
    std::vector<uint64_t> probe_slots(const uint64_t * rho) const {
        std::vector<uint64_t> v(rho, rho + n);
        ntt->fwd(v.data());
        std::reverse(v.begin(), v.end());
        for (auto & x : v) x = mul_shoup_q(x, ntt->n_inv);
        return v;
    }

    // Adds the slot-domain adjoint of one block's packing on each probe to c_hat[(t ell + l) n + s]:
    //   c^_l[s] += sum_k rho'[r_k(s)] D+^_{k,l}[s] + sum_k rho'[r_k(n-1-s)] D-^_{k,l}[n-1-s],  2 r_k(s) + 1 = (2s+1) 5^-k.
    // Accumulates in slot-major [t][s][l] layout so all ell updates touch one cache line, then transposes once.
    void adjoint_hat(const uint64_t * d[2], const std::vector<std::vector<uint64_t>> & rho_p, uint64_t * c_hat) const {
        const int ell = p.ell, mask = 2 * n - 1;
        const size_t probes = rho_p.size();
        // two products below 2^116 per step and accumulator, at most 2^11 per run
        const int run = 32, runs = (m + run - 1) / run;
        std::unique_ptr<uint64_t[]> parts_u(new uint64_t[(size_t) runs * probes * ell * n]);
        advise_hugepages(parts_u.get(), (size_t) runs * probes * ell * n * sizeof(uint64_t));
        uint64_t * parts_ptr = parts_u.get();
        parallel_for(runs, [&](int64_t c) {
            std::vector<u128> acc(probes * (size_t) n * ell, 0);
            const int k_end = std::min(m, ((int) c + 1) * run);
            if (ell == 8) {
                for (int k = (int) c * run; k < k_end; ++k) {
                    const int h = hk[k];
                    for (int ch = 0; ch < 2; ++ch) {
                        const uint64_t * dk = d[ch] + (size_t) k * n * 8;
                        for (int s = 0; s < n; ++s) {
                            const int r = (((2 * s + 1) * h) & mask) >> 1;
                            const int so = ch == 0 ? s : n - 1 - s;
                            const uint64_t * dv = dk + (size_t) s * 8;
                            for (size_t t = 0; t < probes; ++t) {
                                const u128 x = rho_p[t][r];
                                u128 * a = acc.data() + (t * (size_t) n + (size_t) so) * 8;
                                for (int l = 0; l < 8; ++l) a[l] += x * dv[l];
                            }
                        }
                    }
                }
            } else {
                for (int k = (int) c * run; k < k_end; ++k) {
                    const int h = hk[k];
                    for (int ch = 0; ch < 2; ++ch) {
                        const uint64_t * dk = d[ch] + (size_t) k * n * ell;
                        for (int s = 0; s < n; ++s) {
                            const int r = (((2 * s + 1) * h) & mask) >> 1;
                            const int so = ch == 0 ? s : n - 1 - s;
                            const uint64_t * dv = dk + (size_t) s * ell;
                            for (size_t t = 0; t < probes; ++t) {
                                const u128 x = rho_p[t][r];
                                u128 * a = acc.data() + (t * (size_t) n + (size_t) so) * ell;
                                for (int l = 0; l < ell; ++l) a[l] += x * dv[l];
                            }
                        }
                    }
                }
            }
            uint64_t * o = parts_ptr + (size_t) c * probes * ell * n;
            for (size_t t = 0; t < probes; ++t) {
                for (int s = 0; s < n; ++s) {
                    const u128 * a = acc.data() + (t * (size_t) n + (size_t) s) * ell;
                    for (int l = 0; l < ell; ++l) o[(t * (size_t) ell + (size_t) l) * n + s] = mod_q(a[l]);
                }
            }
        });
        const size_t len = probes * ell * n;
        for (int c = 0; c < runs; ++c) {
            const uint64_t * part = parts_ptr + (size_t) c * len;
            for (size_t i = 0; i < len; ++i) c_hat[i] = add_q(c_hat[i], part[i]);
        }
    }
};

// The A-block spectra a device block engine reads: the aux-prime NTT of the two centered limbs of each block,
// Montgomery form, [(2 b + limb) n + slot].
std::vector<uint64_t> engine_a_specs(const stream_params & p, const digest & seed, uint64_t layer, int64_t k) {
    const int n = p.n, kb = (int) ((k + n - 1) / n);
    const auto ntt = zc_ntt::for_degree(n);
    std::vector<uint64_t> out((size_t) kb * 2 * n);
    parallel_for(kb, [&](int64_t b) {
        const std::vector<uint64_t> a = stream_expand_a(seed, p, layer, (int) b);
        uint64_t * lo = out.data() + (size_t) b * 2 * n;
        uint64_t * hi = lo + n;
        const int64_t half = 1ll << (LIMB - 1);
        auto to_p = [](int64_t v) { return v >= 0 ? (uint64_t) v : P - (uint64_t) -v; };
        for (int i = 0; i < n; ++i) {
            const int64_t c = center_q(a[i]);
            const int64_t l = ((c + half) & ((1ll << LIMB) - 1)) - half;
            lo[i] = to_p(l);
            hi[i] = to_p((c - l) >> LIMB);
        }
        ntt->forward(lo);
        ntt->forward(hi);
        for (int i = 0; i < 2 * n; ++i) lo[i] = zc_to_mont(lo[i]);
    });
    return out;
}

// Packed multi-row A-tile spectra for stream_block_engine::chain_inputs_packed: [(2 tb + limb) n + slot].
std::vector<uint64_t> engine_packed_a_specs(const stream_params & p, const digest & seed, uint64_t layer, int64_t k,
                                            size_t packed_rows, size_t block_cols) {
    const int n = p.n;
    const size_t k_tiles = ((size_t) k + block_cols - 1) / block_cols;
    const auto ntt = zc_ntt::for_degree(n);
    std::vector<uint64_t> out(k_tiles * 2 * (size_t) n);
    parallel_for((int64_t) k_tiles, [&](int64_t tb) {
        const std::vector<uint64_t> a = stream_expand_packed_a(seed, p, layer, packed_rows, block_cols, (size_t) tb);
        uint64_t * lo = out.data() + (size_t) tb * 2 * n;
        uint64_t * hi = lo + n;
        const int64_t half = 1ll << (LIMB - 1);
        auto to_p = [](int64_t v) { return v >= 0 ? (uint64_t) v : P - (uint64_t) -v; };
        for (int i = 0; i < n; ++i) {
            const int64_t c = center_q(a[i]);
            const int64_t l = ((c + half) & ((1ll << LIMB) - 1)) - half;
            lo[i] = to_p(l);
            hi[i] = to_p((c - l) >> LIMB);
        }
        ntt->forward(lo);
        ntt->forward(hi);
        for (int i = 0; i < 2 * n; ++i) lo[i] = zc_to_mont(lo[i]);
    });
    return out;
}

struct block_unit {
    size_t job;
    int jb;
};

// Final c1 of the + and - chain (the public A1, A2 of the block, coefficients) and the digit spectra of both chains, d[ch][(k n + s) ell + l]: in caller storage, or in `own`, left uninitialised because the chain writes every
// word (a zero fill would be a serial pass over (ell / 2) n^2 words ahead of the chain).
struct block_chains {
    std::vector<uint64_t> a[2];
    std::unique_ptr<uint64_t[]> own[2];
    uint64_t * d[2] = {nullptr, nullptr};
};

// Where a chain writes its digit spectra (m n ell words), or null for storage owned by the block_chains.
using digit_sink = std::function<uint64_t *(const block_unit &, int ch)>;

// Runs fn(unit, chains) for every unit in order. Units go in batches whose 2 * batch public chains run side by side,
// batch bounded by the thread count and by ENGINE_RESIDENT_BYTES of chain state. With an engine that supports the
// ring degree the chain inputs of the next batch come from the device (coefficients, moved to the slot domain here)
// while the chains of the current one run.
void for_units(const slot_ctx & c, const digest & seed, const std::vector<uint64_t> & layers, const std::vector<stream_weight> & ws,
               const std::vector<block_unit> & units, const digit_sink & sink, stream_block_engine * engine,
               stream_pack_stats * stats, const std::function<void(const block_unit &, block_chains &)> & fn) {
    if (stats) stats->blocks += units.size();
    if (units.empty()) return;
    const int n = c.n, m = c.m;
    const size_t per_block = (size_t) (c.p.ell + 2) * n * n * 8;
    const size_t batch = std::max<size_t>(1, std::min<size_t>(ENGINE_RESIDENT_BYTES / per_block, ((size_t) n_threads() + 1) / 2));
    using inputs = std::array<std::vector<uint64_t>, 2>;
    std::function<std::vector<inputs>(size_t)> produce;
    std::vector<std::vector<uint64_t>> engine_specs;
    std::vector<std::shared_ptr<void>> local(ws.size());
    std::vector<stream_weight> dw = ws;
    const bool device = engine && engine->supports(n);
    std::vector<std::vector<shoup>> a_hat;
    if (device) {
        // device copies live in the caller's slot, else for this pass alone
        for (size_t j = 0; j < dw.size(); ++j) {
            if (!dw[j].dev) dw[j].dev = &local[j];
            engine_specs.push_back(engine_a_specs(c.p, seed, layers[j], ws[j].k));
        }
        produce = [&](size_t u0) {
            const size_t cnt = std::min(batch, units.size() - u0);
            std::vector<inputs> in(cnt);
            const double t0 = now_ms();
            for (size_t i = 0; i < cnt; ++i) {
                const block_unit & u = units[u0 + i];
                std::string err;
                std::vector<uint64_t> out[2];
                if (!engine->chain_inputs(n, engine_specs[u.job], dw[u.job], u.jb, out, err)) GGML_ABORT("dark-pouw: stream block engine: %s", err.c_str());
                in[i][0] = std::move(out[0]);
                in[i][1] = std::move(out[1]);
            }
            if (stats) {
                stats->engine_ms += now_ms() - t0;
                stats->engine_blocks += cnt;
            }
            return in;
        };
    } else {
        for (size_t j = 0; j < ws.size(); ++j) a_hat.push_back(c.a_hat(seed, layers[j], ws[j].k));
    }
    std::future<std::vector<inputs>> next;
    if (device) next = std::async(std::launch::async, produce, (size_t) 0);
    std::unique_ptr<uint64_t[]> scratch_v;
    if (!device) {
        const size_t v_words = (size_t) n * n;
        scratch_v.reset(new uint64_t[v_words]);
        advise_hugepages(scratch_v.get(), v_words * sizeof(uint64_t));
    }
    for (size_t u0 = 0; u0 < units.size(); u0 += batch) {
        const size_t cnt = std::min(batch, units.size() - u0);
        std::vector<inputs> in_dev;
        std::vector<std::array<std::unique_ptr<uint64_t[]>, 2>> in_cpu;
        if (device) {
            in_dev = next.get();
            if (u0 + batch < units.size()) next = std::async(std::launch::async, produce, u0 + batch);
            parallel_for((int64_t) (cnt * 2 * m), [&](int64_t i) {
                const size_t b = (size_t) i / (2 * m), ch = ((size_t) i / m) % 2, k = (size_t) i % m;
                c.ntt->fwd(in_dev[b][ch].data() + k * n);
            });
        } else {
            in_cpu.resize(cnt);
            const size_t half_words = (size_t) m * n;
            for (size_t i = 0; i < cnt; ++i) {
                const block_unit & u = units[u0 + i];
                c.mask_rows(a_hat[u.job], ws[u.job], u.jb, scratch_v.get());
                in_cpu[i][0].reset(new uint64_t[half_words]);
                in_cpu[i][1].reset(new uint64_t[half_words]);
                advise_hugepages(in_cpu[i][0].get(), half_words * sizeof(uint64_t));
                advise_hugepages(in_cpu[i][1].get(), half_words * sizeof(uint64_t));
                c.chain_inputs_hat(scratch_v.get(), in_cpu[i][0].get(), in_cpu[i][1].get());
            }
        }
        std::vector<block_chains> bc(cnt);
        const int team = n >= 1024 ? chain_team(c.p.ell, 2 * cnt) : 1;
        const size_t d_words = (size_t) m * n * c.p.ell;
        parallel_for((int64_t) (cnt * 2), [&](int64_t task) {
            const size_t i = (size_t) task / 2;
            const int ch = (int) (task % 2);
            block_chains & b = bc[i];
            b.a[ch].resize((size_t) n);
            b.d[ch] = sink ? sink(units[u0 + i], ch) : nullptr;
            if (!b.d[ch]) {
                b.own[ch].reset(new uint64_t[d_words]);
                advise_hugepages(b.own[ch].get(), d_words * sizeof(uint64_t));
                b.d[ch] = b.own[ch].get();
            }
            const uint64_t * w_hat = device ? in_dev[i][ch].data() : in_cpu[i][ch].get();
            c.chain(ch, w_hat, b.a[ch].data(), b.d[ch], team);
        });
        in_dev.clear();
        in_cpu.clear();
        for (size_t i = 0; i < cnt; ++i) fn(units[u0 + i], bc[i]);
    }
}

double bernstein_log2(double var, double l2sq, double bound, double tau) {
    const double v = var * l2sq;
    return 1.0 - tau * tau / (2.0 * (v + bound * tau / 3.0)) / 0.6931471805599453;
}
double tau_for(double var, double l2sq, double bound, double budget_log2) {
    double lo = 0.0, hi = 1.0;
    while (bernstein_log2(var, l2sq, bound, hi) > budget_log2) hi *= 2.0;
    for (int i = 0; i < 200; ++i) {
        const double mid = 0.5 * (lo + hi);
        if (bernstein_log2(var, l2sq, bound, mid) > budget_log2) lo = mid; else hi = mid;
    }
    return hi;
}

int cbd(field_stream & st, int eta = STREAM_ETA) {
    int acc = 0;
    int rem = eta;
    while (rem >= 64) {
        const uint64_t a = st.next_u64();
        const uint64_t b = st.next_u64();
        acc += __builtin_popcountll(a) - __builtin_popcountll(b);
        rem -= 64;
    }
    if (rem > 0) {
        const uint64_t m = (1ull << rem) - 1;
        const uint64_t x = st.next_u64();
        if (rem <= 32) {
            acc += __builtin_popcountll(x & m) - __builtin_popcountll((x >> rem) & m);
        } else {
            const uint64_t y = st.next_u64();
            acc += __builtin_popcountll(x & m) - __builtin_popcountll(y & m);
        }
    }
    return acc;
}

field_stream client_stream(const digest & entropy, const char * label, uint64_t row, uint64_t extra) {
    ts h(ds::NOISE);
    h.absorb(STREAM_TAG_CLIENT, sizeof(STREAM_TAG_CLIENT) - 1)
     .absorb(entropy.data(), entropy.size())
     .absorb(label, strlen(label))
     .absorb_u64(row)
     .absorb_u64(extra);
    return h.reader();
}

} // namespace

bool stream_params::valid() const {
    // ell <= 63 is what the chain accumulators assume: at most 63 products below 2^116 between folds stay inside
    // the 122-bit domain of the 128-bit reduction, on the GPU and on the CPU alike.
    return n >= 4 && n <= STREAM_RING_N_MAX_CONST && (n & (n - 1)) == 0 && z_bits >= 6 && z_bits <= 16 && ell >= 1 &&
           ell <= STREAM_ELL_MAX && z_bits * ell >= STREAM_Q_BITS + 1;
}

void stream_params::absorb(ts & h) const {
    h.absorb_u64((uint64_t) n).absorb_u64((uint64_t) STREAM_Q_BITS).absorb_u64((uint64_t) z_bits).absorb_u64((uint64_t) ell);
    const uint8_t pr = production ? 1 : 0;
    h.absorb(&pr, 1);
}

std::vector<uint64_t> stream_expand_a(const digest & seed, const stream_params & p, uint64_t layer, int b) {
    ts h(ds::KEYGEN);
    h.absorb(seed.data(), seed.size()).absorb(STREAM_TAG_A_BLOCK, sizeof(STREAM_TAG_A_BLOCK) - 1);
    p.absorb(h);
    h.absorb_u64(layer).absorb_u64((uint64_t) b);
    field_stream st = h.reader();
    std::vector<uint64_t> a((size_t) p.n);
    for (auto & v : a) v = st.next_below(Q);
    return a;
}

size_t stream_default_packed_block_cols(int ring_n, int64_t k, size_t packed_rows) {
    if (ring_n <= 0 || k <= 0 || packed_rows == 0 || packed_rows > (size_t) ring_n) return 0;
    return std::min<size_t>((size_t) ring_n / packed_rows, (size_t) k);
}

std::vector<uint64_t> stream_expand_packed_a(const digest & seed, const stream_params & p, uint64_t layer,
                                             size_t packed_rows, size_t block_cols, size_t tb) {
    ts h(ds::KEYGEN);
    h.absorb(seed.data(), seed.size()).absorb(STREAM_TAG_PACKED_A_BLOCK, sizeof(STREAM_TAG_PACKED_A_BLOCK) - 1);
    p.absorb(h);
    h.absorb_u64(layer).absorb_u64((uint64_t) packed_rows).absorb_u64((uint64_t) block_cols).absorb_u64((uint64_t) tb);
    field_stream st = h.reader();
    std::vector<uint64_t> a((size_t) p.n);
    for (auto & v : a) v = st.next_below(Q);
    return a;
}

std::vector<uint64_t> stream_expand_ksk_a(const digest & seed, const stream_params & p, int l) {
    ts h(ds::KEYGEN);
    h.absorb(seed.data(), seed.size()).absorb(STREAM_TAG_KSK_A, sizeof(STREAM_TAG_KSK_A) - 1);
    p.absorb(h);
    h.absorb_u64((uint64_t) l);
    field_stream st = h.reader();
    std::vector<uint64_t> a((size_t) p.n);
    for (auto & v : a) v = st.next_below(Q);
    return a;
}

digest stream_mask_public_digest(const stream_params & p, const digest & seed, uint64_t layer, const digest & w_digest,
                                 const std::vector<uint64_t> & a1, const std::vector<uint64_t> & a2) {
    ts h(ds::FREIVALDS);
    h.absorb(STREAM_TAG_MASK, sizeof(STREAM_TAG_MASK) - 1)
     .absorb(seed.data(), seed.size())
     .absorb_u64(layer)
     .absorb(w_digest.data(), w_digest.size());
    p.absorb(h);
    const size_t n = (size_t) p.n;
    const size_t blocks = a1.size() / n;
    GGML_ASSERT(a1.size() == blocks * n && a2.size() == blocks * n);
    for (size_t jb = 0; jb < blocks; ++jb) {
        for (size_t i = 0; i < n; ++i) h.absorb_u64(a1[jb * n + i]);
        for (size_t i = 0; i < n; ++i) h.absorb_u64(a2[jb * n + i]);
    }
    return h.digest_out();
}

digest stream_packed_mask_public_digest(const stream_params & p, const digest & seed, uint64_t layer,
                                        size_t packed_rows, size_t block_cols, const digest & w_digest,
                                        const std::vector<uint64_t> & a1, const std::vector<uint64_t> & a2) {
    ts h(ds::FREIVALDS);
    h.absorb(STREAM_TAG_PACKED_MASK, sizeof(STREAM_TAG_PACKED_MASK) - 1)
     .absorb(seed.data(), seed.size())
     .absorb_u64(layer)
     .absorb_u64((uint64_t) packed_rows)
     .absorb_u64((uint64_t) block_cols)
     .absorb(w_digest.data(), w_digest.size());
    p.absorb(h);
    const size_t n = (size_t) p.n;
    const size_t blocks = a1.size() / n;
    GGML_ASSERT(a1.size() == blocks * n && a2.size() == blocks * n);
    for (size_t jb = 0; jb < blocks; ++jb) {
        for (size_t i = 0; i < n; ++i) h.absorb_u64(a1[jb * n + i]);
        for (size_t i = 0; i < n; ++i) h.absorb_u64(a2[jb * n + i]);
    }
    return h.digest_out();
}

digest stream_y_merkle_root(const digest & context, const std::vector<uint64_t> & y) {
    const size_t n_leaves = (y.size() + STREAM_Y_CHUNK_CONST - 1) / STREAM_Y_CHUNK_CONST;
    std::vector<digest> leaves(n_leaves);
    parallel_for((int64_t) n_leaves, [&](int64_t idx) {
        const size_t lo = (size_t) idx * STREAM_Y_CHUNK_CONST;
        const size_t len = std::min(STREAM_Y_CHUNK_CONST, y.size() - lo);
        ts h(ds::LEAF);
        h.absorb(STREAM_TAG_Y_LEAF, sizeof(STREAM_TAG_Y_LEAF) - 1)
         .absorb(context.data(), context.size())
         .absorb_u64((uint64_t) idx)
         .absorb_u64((uint64_t) len);
        for (size_t j = 0; j < len; ++j) h.absorb_u64(y[lo + j]);
        leaves[(size_t) idx] = h.digest_out();
    });
    merkle tree;
    tree.build(std::move(leaves));
    return tree.root();
}

std::vector<uint8_t> stream_pack_bits(const uint64_t * vals, size_t count, int bits) {
    const size_t nbytes = (count * (size_t) bits + 7) / 8;
    std::vector<uint8_t> out(nbytes, 0);
    const uint64_t mask = bits == 64 ? ~0ull : ((1ull << bits) - 1);
    u128 acc = 0;
    int have = 0;
    size_t pos = 0;
    for (size_t i = 0; i < count; ++i) {
        acc |= (u128) (vals[i] & mask) << have;
        have += bits;
        while (have >= 8) {
            out[pos++] = (uint8_t) acc;
            acc >>= 8;
            have -= 8;
        }
    }
    if (have > 0) out[pos] = (uint8_t) acc;
    return out;
}

bool stream_unpack_bits(const uint8_t * bytes, size_t len, int bits, size_t count, std::vector<uint64_t> & out) {
    const size_t total_bits = count * (size_t) bits;
    const size_t expect = (total_bits + 7) / 8;
    if (len != expect) return false;
    if (total_bits % 8 != 0 && len > 0 && (bytes[len - 1] >> (total_bits % 8)) != 0) return false;
    out.resize(count);
    const uint64_t mask = bits == 64 ? ~0ull : ((1ull << bits) - 1);
    u128 acc = 0;
    int have = 0;
    size_t pos = 0;
    for (size_t i = 0; i < count; ++i) {
        while (have < bits) {
            acc |= (u128) bytes[pos++] << have;
            have += 8;
        }
        out[i] = (uint64_t) acc & mask;
        acc >>= bits;
        have -= bits;
    }
    return true;
}

std::vector<uint8_t> stream_ksk_to_bytes(const stream_params & p, const uint64_t * ksk) {
    return stream_pack_bits(ksk, (size_t) p.ell * (size_t) p.n, STREAM_Q_BITS);
}

bool stream_ksk_from_bytes(const stream_params & p, const uint8_t * bytes, size_t len, std::vector<uint64_t> & out) {
    if (!p.valid()) return false;
    if (!stream_unpack_bits(bytes, len, STREAM_Q_BITS, (size_t) p.ell * (size_t) p.n, out)) return false;
    for (uint64_t v : out) if (v >= Q) return false;
    return true;
}

std::vector<uint8_t> stream_query_to_bytes(uint64_t layer, size_t rows, int64_t k, const uint64_t * b) {
    const std::vector<uint8_t> packed = stream_pack_bits(b, rows * (size_t) k, STREAM_Q_BITS);
    std::vector<uint8_t> out(16 + packed.size());
    const uint32_t r32 = (uint32_t) rows, k32 = (uint32_t) k;
    memcpy(out.data() + 0, &layer, 8);
    memcpy(out.data() + 8, &r32, 4);
    memcpy(out.data() + 12, &k32, 4);
    if (!packed.empty()) memcpy(out.data() + 16, packed.data(), packed.size());
    return out;
}

bool stream_query_from_bytes(const uint8_t * bytes, size_t len, uint64_t & layer, size_t & rows, int64_t & k, std::vector<uint64_t> & b) {
    if (len < 16) return false;
    uint32_t r32 = 0, k32 = 0;
    memcpy(&layer, bytes + 0, 8);
    memcpy(&r32, bytes + 8, 4);
    memcpy(&k32, bytes + 12, 4);
    rows = r32;
    k = k32;
    if (rows == 0 || k <= 0) return false;
    if (!stream_unpack_bits(bytes + 16, len - 16, STREAM_Q_BITS, rows * (size_t) k, b)) return false;
    for (uint64_t v : b) if (v >= Q) return false;
    return true;
}

std::vector<uint8_t> stream_response_to_bytes(size_t rows, size_t n_cols, const uint64_t * b_star_live, const digest & y_root) {
    const std::vector<uint8_t> packed = stream_pack_bits(b_star_live, rows * n_cols, STREAM_Q_BITS);
    std::vector<uint8_t> out(8 + packed.size() + 32);
    const uint32_t r32 = (uint32_t) rows, c32 = (uint32_t) n_cols;
    memcpy(out.data() + 0, &r32, 4);
    memcpy(out.data() + 4, &c32, 4);
    if (!packed.empty()) memcpy(out.data() + 8, packed.data(), packed.size());
    memcpy(out.data() + 8 + packed.size(), y_root.data(), 32);
    return out;
}

bool stream_response_from_bytes(const uint8_t * bytes, size_t len, size_t & rows, size_t & n_cols, std::vector<uint64_t> & b_star_live,
                                digest & y_root) {
    if (len < 40) return false;
    uint32_t r32 = 0, c32 = 0;
    memcpy(&r32, bytes + 0, 4);
    memcpy(&c32, bytes + 4, 4);
    rows = r32;
    n_cols = c32;
    if (!stream_unpack_bits(bytes + 8, len - 40, STREAM_Q_BITS, rows * n_cols, b_star_live)) return false;
    for (uint64_t v : b_star_live) if (v >= Q) return false;
    memcpy(y_root.data(), bytes + len - 32, 32);
    return true;
}

std::vector<uint8_t> stream_packed_query_to_bytes(uint64_t layer, size_t packed_rows, int64_t k,
                                                  size_t block_cols, int ring_n, const uint64_t * b_mod_q) {
    const std::vector<uint8_t> packed = stream_pack_bits(b_mod_q, packed_rows * (size_t) k, STREAM_Q_BITS);
    std::vector<uint8_t> out(24 + packed.size());
    const uint32_t r32 = (uint32_t) packed_rows;
    const uint32_t k32 = (uint32_t) k;
    const uint32_t bc32 = (uint32_t) block_cols;
    const uint32_t rn32 = (uint32_t) ring_n;
    memcpy(out.data() + 0, &layer, 8);
    memcpy(out.data() + 8, &r32, 4);
    memcpy(out.data() + 12, &k32, 4);
    memcpy(out.data() + 16, &bc32, 4);
    memcpy(out.data() + 20, &rn32, 4);
    if (!packed.empty()) memcpy(out.data() + 24, packed.data(), packed.size());
    return out;
}

bool stream_packed_query_from_bytes(const uint8_t * bytes, size_t len, uint64_t & layer, size_t & packed_rows,
                                    int64_t & k, size_t & block_cols, int & ring_n, std::vector<uint64_t> & b_mod_q) {
    if (len < 24) return false;
    uint32_t r32 = 0, k32 = 0, bc32 = 0, rn32 = 0;
    memcpy(&layer, bytes + 0, 8);
    memcpy(&r32, bytes + 8, 4);
    memcpy(&k32, bytes + 12, 4);
    memcpy(&bc32, bytes + 16, 4);
    memcpy(&rn32, bytes + 20, 4);
    if (r32 == 0 || k32 == 0 || bc32 == 0 || rn32 < 4 || rn32 > (uint32_t) STREAM_RING_N_MAX_CONST || (rn32 & (rn32 - 1)) != 0) {
        return false;
    }
    if ((uint64_t) r32 * (uint64_t) bc32 > (uint64_t) rn32) return false;
    const uint64_t count = (uint64_t) r32 * (uint64_t) k32;
    if (count == 0 || count > (1ull << 28)) return false;
    if (!stream_unpack_bits(bytes + 24, len - 24, STREAM_Q_BITS, (size_t) count, b_mod_q)) return false;
    for (uint64_t v : b_mod_q) {
        if (v >= Q) return false;
    }
    packed_rows = r32;
    k = (int64_t) k32;
    block_cols = bc32;
    ring_n = (int) rn32;
    return true;
}

std::vector<uint8_t> stream_packed_response_to_bytes(size_t packed_rows, size_t n_cols,
                                                     const uint64_t * b_star_live, const digest & y_root) {
    return stream_response_to_bytes(packed_rows, n_cols, b_star_live, y_root);
}

bool stream_packed_response_from_bytes(const uint8_t * bytes, size_t len, size_t & packed_rows, size_t & n_cols,
                                       std::vector<uint64_t> & b_star_live, digest & y_root) {
    if (len < 40) return false;
    uint32_t r32 = 0, c32 = 0;
    memcpy(&r32, bytes + 0, 4);
    memcpy(&c32, bytes + 4, 4);
    if (r32 == 0 || c32 == 0 || (uint64_t) r32 * (uint64_t) c32 > (1ull << 28)) return false;
    return stream_response_from_bytes(bytes, len, packed_rows, n_cols, b_star_live, y_root);
}

digest stream_layer::layer_digest() const {
    ts h(ds::FREIVALDS);
    h.absorb(STREAM_TAG_LAYER, sizeof(STREAM_TAG_LAYER) - 1).absorb(seed.data(), seed.size()).absorb_u64(layer);
    params.absorb(h);
    h.absorb_u64((uint64_t) k).absorb_u64((uint64_t) n_cols).absorb_u32(delta_bits).absorb_u64((uint64_t) msg_abs_max);
    h.absorb_u64(col_l1_max).absorb_u64(col_l2sq_max).absorb_u64((uint64_t) max_rows);
    h.absorb(w_digest.data(), w_digest.size()).absorb(mask_digest.data(), mask_digest.size()).absorb_u64(noise_bound);
    return h.digest_out();
}

digest stream_layer::query_context(size_t rows) const {
    const digest ld = layer_digest();
    ts h(ds::FREIVALDS);
    h.absorb(STREAM_TAG_QUERY, sizeof(STREAM_TAG_QUERY) - 1).absorb(ld.data(), ld.size()).absorb_u64((uint64_t) rows);
    return h.digest_out();
}

digest stream_weight::w_digest() const {
    // Tree digest matching Rust `proof_freivalds::weight_digest_i8` (tag 'W', width 1 for int8, 2 for int16).
    const size_t total = (size_t) k * (size_t) n;
    const size_t width = w16 ? 2 : 1;
    const size_t n_leaves = (total + STREAM_OPERAND_LEAF_ENTRIES_CONST - 1) / STREAM_OPERAND_LEAF_ENTRIES_CONST;
    std::vector<digest> leaves(n_leaves);
    const uint8_t tag = (uint8_t) 'W';
    const uint8_t * raw = w16 ? (const uint8_t *) w16 : (const uint8_t *) w8;
    parallel_for((int64_t) ((n_leaves + 3) / 4), [&](int64_t batch) {
        const size_t first = (size_t) batch * 4;
        const size_t len = STREAM_OPERAND_LEAF_ENTRIES_CONST;
        ts h[4] = {ts(ds::FREIVALDS), ts(ds::FREIVALDS), ts(ds::FREIVALDS), ts(ds::FREIVALDS)};
        const size_t count = std::min<size_t>(4, n_leaves - first);
        for (size_t j = 0; j < count; ++j) {
            h[j].absorb(STREAM_TAG_OPERAND_LEAF, sizeof(STREAM_TAG_OPERAND_LEAF) - 1).absorb(&tag, 1).absorb_u64(first + j);
        }
        if (total - first * len >= 4 * len) {
            digest_four(h, raw + first * len * width, len * width, leaves.data() + first);
        } else {
            for (size_t j = 0; j < count; ++j) {
                const size_t lo = (first + j) * len;
                leaves[first + j] = h[j].absorb(raw + lo * width, std::min(len, total - lo) * width).digest_out();
            }
        }
    });
    ts h(ds::FREIVALDS);
    const uint8_t tw[2] = {tag, (uint8_t) width};
    h.absorb(STREAM_TAG_OPERAND, sizeof(STREAM_TAG_OPERAND) - 1).absorb(tw, 2).absorb_u64((uint64_t) k).absorb_u64((uint64_t) n);
    for (const auto & d : leaves) h.absorb(d.data(), d.size());
    return h.digest_out();
}

namespace {

// Delta and the message window from the column bounds of W: sum |w| and sum w^2 of the worst column, and max |w|.
bool derive_bounds(const stream_params & p, const digest & seed, uint64_t layer, int64_t k, int64_t n_cols, uint64_t l1m, uint64_t l2m,
                   int wmax, size_t max_rows, uint32_t min_delta_bits, stream_layer & out) {
    // mask polynomial: ceil(K / n) * n accumulated limb x weight products must stay exact
    const double kb = (double) ((k + p.n - 1) / p.n);
    if (kb * p.n * std::ldexp(1.0, LIMB - 1) * std::max(wmax, 1) >= (double) (P / 2)) return false;
    const double log_e = std::log2((double) max_rows * (double) n_cols);
    const double eta = p.cbd_eta(), z = std::ldexp(1.0, p.z_bits);
    const double tau_pack = tau_for(eta / 2.0 * z * z / 12.0, (double) p.n * p.ell * p.n, eta * z / 2.0, STREAM_FAIL_LOG2_MAX - 2.0 - log_e);
    const double tau_scan = tau_for(eta / 2.0, (double) l2m, eta * wmax, -66.0 - log_e);
    const double total = tau_pack + tau_scan + 2.0;
    for (uint32_t bits = std::max<uint32_t>(4, min_delta_bits); bits <= 54; ++bits) {
        const double delta = std::ldexp(1.0, (int) bits);
        if (total >= delta / 2.0) continue;
        const double msg = std::floor(((double) (Q / 2) - delta / 2.0 - total) / delta) - 1.0;
        if (msg < 1.0) return false;
        out = stream_layer{};
        out.params = p;
        out.seed = seed;
        out.layer = layer;
        out.k = k;
        out.n_cols = n_cols;
        out.delta_bits = bits;
        out.msg_abs_max = (int64_t) msg;
        out.col_l1_max = l1m;
        out.col_l2sq_max = l2m;
        out.max_rows = max_rows;
        out.noise_bound = (uint64_t) std::ceil(total);
        return true;
    }
    return false;
}

} // namespace

bool stream_derive(const stream_params & p, const digest & seed, uint64_t layer, const stream_weight & w, size_t max_rows,
                   uint32_t min_delta_bits, stream_layer & out) {
    if (!p.valid() || max_rows == 0 || w.k <= 0 || w.n <= 0 || (!w.w8 && !w.w16)) return false;
    std::vector<uint64_t> l1((size_t) w.n, 0), l2((size_t) w.n, 0);
    int wmax = 0;
    if (w.w16) {
        for (int64_t r = 0; r < w.k; ++r) {
            const int16_t * row = w.w16 + r * w.n;
            for (int64_t c = 0; c < w.n; ++c) {
                const int a = std::abs((int) row[c]);
                l1[c] += (uint64_t) a;
                l2[c] += (uint64_t) a * (uint64_t) a;
                wmax = std::max(wmax, a);
            }
        }
    } else {
        for (int64_t r = 0; r < w.k; ++r) {
            const int8_t * row = w.w8 + r * w.n;
            for (int64_t c = 0; c < w.n; ++c) {
                const int a = std::abs((int) row[c]);
                l1[c] += (uint64_t) a;
                l2[c] += (uint64_t) a * (uint64_t) a;
                wmax = std::max(wmax, a);
            }
        }
    }
    if (wmax > (w.w16 ? 32768 : 127)) return false;
    if (!derive_bounds(p, seed, layer, w.k, w.n, *std::max_element(l1.begin(), l1.end()), *std::max_element(l2.begin(), l2.end()), wmax,
                       max_rows, min_delta_bits, out)) {
        return false;
    }
    out.w_digest = w.w_digest();
    return true;
}

bool stream_derive_one_hot(const stream_params & p, const digest & seed, uint64_t layer, int64_t k, int64_t n, int wmax, stream_layer & out) {
    if (!p.valid() || k <= 0 || n <= 0 || wmax < 1 || wmax > 32768) return false;
    if (!derive_bounds(p, seed, layer, k, n, (uint64_t) k * wmax, (uint64_t) k * wmax * wmax, wmax, 1, 4, out)) return false;
    if (out.msg_abs_max < wmax) return false;
    out.one_hot_max = wmax;
    return true;
}

bool stream_window_ok(const stream_layer & lp, const int8_t * x, size_t rows) {
    const i128 window = lp.msg_abs_max;
    if (lp.one_hot_max > 0) {
        for (size_t t = 0; t < rows; ++t) {
            int64_t ones = 0;
            for (int64_t c = 0; c < lp.k; ++c) {
                const int v = x[t * lp.k + c];
                if (v != 0 && v != 1) return false;
                ones += v;
            }
            if (ones != 1) return false;
        }
        return true;
    }
    for (size_t t = 0; t < rows; ++t) {
        i128 sup = 0, l2sq = 0;
        for (int64_t c = 0; c < lp.k; ++c) {
            const int v = std::abs((int) x[t * lp.k + c]);
            sup = std::max<i128>(sup, v);
            l2sq += v * v;
        }
        if (sup * (i128) lp.col_l1_max > window && l2sq * (i128) lp.col_l2sq_max > window * window) return false;
    }
    return true;
}

void stream_pack(const stream_params & p, const digest & seed, const std::vector<const uint64_t *> & keys, std::vector<stream_pack_job> & jobs,
                 stream_block_engine * engine, stream_pack_stats * stats) {
    const double wall0 = now_ms();
    const int n = p.n;
    const size_t rows = keys.size();
    std::vector<stream_weight> ws;
    std::vector<uint64_t> layers;
    std::vector<block_unit> units;
    for (size_t j = 0; j < jobs.size(); ++j) {
        ws.push_back(jobs[j].w);
        layers.push_back(jobs[j].layer);
        const int blocks = p.blocks(jobs[j].w.n);
        jobs[j].out.assign(rows * (size_t) blocks * n, 0);
        for (int jb = 0; jb < blocks; ++jb) units.push_back({j, jb});
    }
    if (rows == 0) return;
    const slot_ctx c(p, seed);
    const auto ks = c.key_slots(keys);
    // rows go in groups whose u128 accumulators stay near 4 MiB per task
    const size_t group = std::max<size_t>(1, ((size_t) 1 << 22) / (16 * (size_t) n));
    std::vector<uint64_t> part;
    for_units(c, seed, layers, ws, units, nullptr, engine, stats, [&](const block_unit & u, block_chains & bc) {
        const size_t blocks = (size_t) p.blocks(jobs[u.job].w.n);
        for (size_t t0 = 0; t0 < rows; t0 += group) {
            const size_t t1 = std::min(rows, t0 + group);
            part.resize((t1 - t0) * n);
            c.pack_rows(bc.d[0], bc.d[1], ks, t0, t1, part.data());
            for (size_t t = t0; t < t1; ++t) {
                std::copy(part.begin() + (t - t0) * n, part.begin() + (t - t0 + 1) * n, jobs[u.job].out.begin() + (t * blocks + u.jb) * n);
            }
        }
    });
    if (stats) stats->wall_ms += now_ms() - wall0;
}

size_t stream_prepared::state_bytes() const {
    size_t b = 8 * (a1.size() + a2.size());
    for (const auto & s : steps) b += 8 * s.size();
    return b;
}

void stream_prepare(const stream_params & p, const digest & seed, uint64_t layer, const stream_weight & w, stream_prepared & out,
                    stream_block_engine * engine, stream_pack_stats * stats) {
    const double wall0 = now_ms();
    const slot_ctx c(p, seed);
    const int blocks = p.blocks(w.n);
    std::vector<block_unit> units;
    for (int jb = 0; jb < blocks; ++jb) units.push_back({0, jb});
    out = stream_prepared{};
    out.params = p;
    out.seed = seed;
    out.n_cols = w.n;
    out.steps.resize((size_t) blocks * 2);
    out.a1.assign((size_t) blocks * p.n, 0);
    out.a2 = out.a1;
    // the digit spectra go straight into out.steps
    const digit_sink keep = [&](const block_unit & u, int ch) {
        auto & d = out.steps[(size_t) u.jb * 2 + ch];
        d.resize((size_t) c.m * c.n * p.ell);
        return d.data();
    };
    for_units(c, seed, {layer}, {w}, units, keep, engine, stats, [&](const block_unit & u, block_chains & bc) {
        for (int ch = 0; ch < 2; ++ch) std::copy(bc.a[ch].begin(), bc.a[ch].end(), (ch == 0 ? out.a1 : out.a2).begin() + (size_t) u.jb * p.n);
    });
    if (stats) stats->wall_ms += now_ms() - wall0;
}

void stream_pack_prepared(const stream_prepared & prep, const std::vector<const uint64_t *> & keys, std::vector<uint64_t> & out) {
    const stream_params & p = prep.params;
    const int n = p.n;
    const size_t rows = keys.size(), blocks = prep.steps.size() / 2;
    out.assign(rows * blocks * n, 0);
    if (rows == 0) return;
    const slot_ctx c(p, prep.seed);
    const auto ks = c.key_slots(keys);
    const size_t group = std::max<size_t>(1, ((size_t) 1 << 22) / (16 * (size_t) n));
    std::vector<uint64_t> part;
    for (size_t jb = 0; jb < blocks; ++jb) {
        for (size_t t0 = 0; t0 < rows; t0 += group) {
            const size_t t1 = std::min(rows, t0 + group);
            part.resize((t1 - t0) * n);
            c.pack_rows(prep.steps[2 * jb].data(), prep.steps[2 * jb + 1].data(), ks, t0, t1, part.data());
            for (size_t t = t0; t < t1; ++t) std::copy(part.begin() + (t - t0) * n, part.begin() + (t - t0 + 1) * n, out.begin() + (t * blocks + jb) * n);
        }
    }
}

void stream_r1_spectra(const stream_params & p, const digest & seed, uint64_t layer, int64_t k,
                       std::vector<uint64_t> & a_hat, std::vector<uint64_t> & ksk_a_hat) {
    const slot_ctx c(p, seed);
    const auto a = c.a_hat_packed(seed, layer, k, 1, p.n);
    a_hat.resize(a.size());
    for (size_t i = 0; i < a.size(); ++i) a_hat[i] = a[i].w;
    ksk_a_hat.resize((size_t) p.n * p.ell);
    for (int l = 0; l < p.ell; ++l)
        for (int s = 0; s < p.n; ++s) ksk_a_hat[l * p.n + s] = c.ksk_hat[0][l * p.n + s].w;
}

void stream_pack_packed(const stream_params & p, const digest & seed, const uint64_t * ksk,
                        std::vector<stream_packed_job> & jobs,
                        stream_block_engine * engine, stream_pack_stats * stats) {
    const double wall0 = now_ms();
    if (jobs.empty() || !ksk || !p.valid()) return;
    const int n = p.n, m = n / 2;

    std::vector<size_t> bcs(jobs.size(), 0);
    std::vector<size_t> out_blks(jobs.size(), 0);
    std::vector<block_unit> units;
    bool all_device_ok = (engine != nullptr && engine->supports(n));
    bool all_gpu_horner_ok = (engine != nullptr && p.ell <= 63 && engine->supports_pack_blocks_gpu(n) &&
                              getenv("DPW_STREAM_CPU_CHAIN") == nullptr);

    for (size_t j = 0; j < jobs.size(); ++j) {
        stream_packed_job & job = jobs[j];
        const size_t bc = job.block_cols == 0 ? stream_default_packed_block_cols(n, job.w.k, job.packed_rows) : job.block_cols;
        GGML_ASSERT(job.packed_rows >= 1 && bc >= 1 && job.packed_rows * bc <= (size_t) n && job.w.k > 0 && job.w.n > 0);
        const uint64_t entries = (uint64_t) job.packed_rows * (uint64_t) job.w.n;
        const size_t ob = (size_t) ((entries + (uint64_t) n - 1) / (uint64_t) n);
        bcs[j] = bc;
        out_blks[j] = ob;
        job.block_cols = bc;
        job.out.assign(ob * (size_t) n, 0);
        if (job.want_masks) {
            job.a1.assign(ob * (size_t) n, 0);
            job.a2.assign(ob * (size_t) n, 0);
        } else {
            job.a1.clear();
            job.a2.clear();
        }
        for (size_t jb = 0; jb < ob; ++jb) units.push_back({j, (int) jb});

        if (entries > 0xFFFFFFFFull || (uint64_t) ob * (uint64_t) n > 0xFFFFFFFFull) {
            all_device_ok = false;
            all_gpu_horner_ok = false;
        } else if (all_device_ok) {
            const size_t k_tiles = ((size_t) job.w.k + bc - 1) / bc;
            const double wmax_est = job.w.w16 ? 32768.0 : 127.0;
            const double aux_bound = (double) k_tiles * (double) bc * std::ldexp(1.0, LIMB - 1) * wmax_est;
            if (aux_bound >= (double) (P / 2)) {
                all_device_ok = false;
            }
        }
    }
    if (stats) stats->blocks += units.size();
    if (units.empty()) return;

    const slot_ctx c(p, seed);
    const std::vector<const uint64_t *> keys = {ksk};
    const auto ks = c.key_slots(keys);

    // Native STREAM_Q slot-domain + full-GPU Horner chain fast path (no auxiliary prime P, zero CPU NTTs, 16 KB/block readback).
    if (all_gpu_horner_ok) {
        std::vector<uint64_t> ksk_a_hat((size_t) p.ell * (size_t) n);
        std::vector<uint64_t> key_slots((size_t) p.ell * (size_t) n);
        for (int l = 0; l < p.ell; ++l) {
            for (int s = 0; s < n; ++s) {
                ksk_a_hat[(size_t) l * (size_t) n + (size_t) s] = c.ksk_hat[0][(size_t) l * (size_t) n + (size_t) s].w;
                key_slots[(size_t) l * (size_t) n + (size_t) s] = ks[0][(size_t) s * (size_t) p.ell + (size_t) l];
            }
        }
        if (jobs.size() > 1 && units.size() <= 16 && n == 2048 &&
            std::all_of(jobs.begin(), jobs.end(), [](const auto & j) { return j.packed_rows == 1 && !j.want_masks; })) {
            std::vector<std::vector<uint64_t>> specs(jobs.size());
            for (size_t j = 0; j < jobs.size(); ++j) {
                const auto & job = jobs[j];
                const auto ah = c.a_hat_packed(seed, job.layer, job.w.k, job.packed_rows, bcs[j]);
                specs[j].reserve(ah.size());
                for (const auto & v : ah) specs[j].push_back(v.w);
            }
            const double start = now_ms();
            if (engine->pack_window(p, specs, ksk_a_hat.data(), key_slots.data(), jobs)) {
                if (stats) {
                    stats->engine_blocks += units.size();
                    stats->device_horner_blocks += units.size();
                    stats->engine_ms += now_ms() - start;
                    stats->wall_ms += now_ms() - wall0;
                }
                return;
            }
        }
        const size_t gpu_batch = n >= 4096 ? 4 : (n >= 2048 ? 16 : 32);
        std::vector<std::shared_ptr<void>> local_dev(jobs.size());
        for (size_t j = 0; j < jobs.size(); ++j) {
            stream_packed_job & job = jobs[j];
            stream_weight dw = job.w;
            if (!dw.dev) dw.dev = &local_dev[j];
            const auto ah = c.a_hat_packed(seed, job.layer, job.w.k, job.packed_rows, bcs[j]);
            std::vector<uint64_t> a_hat_q(ah.size());
            for (size_t i = 0; i < ah.size(); ++i) a_hat_q[i] = ah[i].w;
            const size_t ob = out_blks[j];
            for (size_t jb0 = 0; jb0 < ob; jb0 += gpu_batch) {
                const size_t cnt = std::min(gpu_batch, ob - jb0);
                std::vector<int> jbs(cnt);
                for (size_t i = 0; i < cnt; ++i) jbs[i] = (int) (jb0 + i);
                std::vector<uint64_t> out_blks_v, a1_v, a2_v;
                std::string err;
                const double t0 = now_ms();
                if (!engine->pack_blocks_gpu(n, p.z_bits, p.ell, a_hat_q, dw, (int) job.packed_rows, (int) bcs[j],
                                             ksk_a_hat.data(), key_slots.data(), jbs, job.want_masks,
                                             out_blks_v, job.want_masks ? &a1_v : nullptr, job.want_masks ? &a2_v : nullptr, err)) {
                    GGML_ABORT("dark-pouw: stream GPU Horner pack: %s", err.c_str());
                }
                if (stats) {
                    stats->engine_ms += now_ms() - t0;
                    stats->engine_blocks += cnt;
                    stats->device_horner_blocks += cnt;
                }
                std::copy(out_blks_v.begin(), out_blks_v.end(), job.out.begin() + (ptrdiff_t) (jb0 * (size_t) n));
                if (job.want_masks) {
                    std::copy(a1_v.begin(), a1_v.end(), job.a1.begin() + (ptrdiff_t) (jb0 * (size_t) n));
                    std::copy(a2_v.begin(), a2_v.end(), job.a2.begin() + (ptrdiff_t) (jb0 * (size_t) n));
                }
            }
        }
        if (stats) stats->wall_ms += now_ms() - wall0;
        return;
    }

    // Resident per block: its chain inputs (n^2 words) and the next batch's from the device; no digit spectra are kept.
    const size_t per_block = (size_t) 2 * n * n * 8;
    const size_t batch = std::max<size_t>(1, std::min<size_t>(ENGINE_RESIDENT_BYTES / per_block, ((size_t) n_threads() + 1) / 2));
    using inputs = std::array<std::vector<uint64_t>, 2>;
    std::function<std::vector<inputs>(size_t)> produce;
    std::vector<std::vector<uint64_t>> engine_specs;
    std::vector<std::shared_ptr<void>> local_dev(jobs.size());
    std::vector<stream_weight> dw(jobs.size());
    std::vector<std::vector<uint64_t>> cpu_col_specs;

    if (all_device_ok) {
        for (size_t j = 0; j < jobs.size(); ++j) {
            dw[j] = jobs[j].w;
            if (!dw[j].dev) dw[j].dev = &local_dev[j];
            engine_specs.push_back(engine_packed_a_specs(p, seed, jobs[j].layer, jobs[j].w.k, jobs[j].packed_rows, bcs[j]));
        }
        produce = [&](size_t u0) {
            const size_t cnt = std::min(batch, units.size() - u0);
            std::vector<inputs> in(cnt);
            const double t0 = now_ms();
            for (size_t i = 0; i < cnt; ++i) {
                const block_unit & u = units[u0 + i];
                std::string err;
                std::vector<uint64_t> out_ch[2];
                if (!engine->chain_inputs_packed(n, engine_specs[u.job], dw[u.job], (int) jobs[u.job].packed_rows,
                                                 (int) bcs[u.job], u.jb, out_ch, err)) {
                    GGML_ABORT("dark-pouw: stream packed block engine: %s", err.c_str());
                }
                in[i][0] = std::move(out_ch[0]);
                in[i][1] = std::move(out_ch[1]);
            }
            if (stats) {
                stats->engine_ms += now_ms() - t0;
                stats->engine_blocks += cnt;
            }
            return in;
        };
    } else {
        cpu_col_specs.resize(jobs.size());
        for (size_t j = 0; j < jobs.size(); ++j) {
            const auto ah = c.a_hat_packed(seed, jobs[j].layer, jobs[j].w.k, jobs[j].packed_rows, bcs[j]);
            cpu_col_specs[j] = c.packed_col_spectra(ah, jobs[j].w, bcs[j]);
        }
    }

    std::future<std::vector<inputs>> next;
    if (all_device_ok) next = std::async(std::launch::async, produce, (size_t) 0);
    std::unique_ptr<uint64_t[]> scratch_v;
    if (!all_device_ok) {
        const size_t v_words = (size_t) n * n;
        scratch_v.reset(new uint64_t[v_words]);
        advise_hugepages(scratch_v.get(), v_words * sizeof(uint64_t));
    }

    for (size_t u0 = 0; u0 < units.size(); u0 += batch) {
        const size_t cnt = std::min(batch, units.size() - u0);
        std::vector<inputs> in_dev;
        std::vector<std::array<std::unique_ptr<uint64_t[]>, 2>> in_cpu;
        double c0 = 0;
        if (all_device_ok) {
            in_dev = next.get();
            if (u0 + batch < units.size()) next = std::async(std::launch::async, produce, u0 + batch);
            c0 = now_ms();
            parallel_for((int64_t) (cnt * 2 * m), [&](int64_t i) {
                const size_t b = (size_t) i / (2 * m), ch = ((size_t) i / m) % 2, k = (size_t) i % m;
                c.ntt->fwd(in_dev[b][ch].data() + k * n);
            });
        } else {
            in_cpu.resize(cnt);
            const size_t half_words = (size_t) m * n;
            for (size_t i = 0; i < cnt; ++i) {
                const block_unit & u = units[u0 + i];
                c.packed_mask_rows(cpu_col_specs[u.job], jobs[u.job].w.n, jobs[u.job].packed_rows, bcs[u.job], u.jb, scratch_v.get());
                in_cpu[i][0].reset(new uint64_t[half_words]);
                in_cpu[i][1].reset(new uint64_t[half_words]);
                advise_hugepages(in_cpu[i][0].get(), half_words * sizeof(uint64_t));
                advise_hugepages(in_cpu[i][1].get(), half_words * sizeof(uint64_t));
                c.chain_inputs_hat(scratch_v.get(), in_cpu[i][0].get(), in_cpu[i][1].get());
            }
        }
        if (!all_device_ok) c0 = now_ms();
        // Both public chains of every block side by side, each contracting its digit spectra with the key as it goes.
        std::vector<std::array<std::vector<uint64_t>, 2>> c1s(cnt), parts(cnt);
        const int team = n >= 1024 ? chain_team(p.ell, 2 * cnt) : 1;
        parallel_for((int64_t) (cnt * 2), [&](int64_t task) {
            const size_t i = (size_t) task / 2;
            const int ch = (int) (task % 2);
            c1s[i][ch].resize((size_t) n);
            parts[i][ch].resize((size_t) n);
            const uint64_t * w_hat = all_device_ok ? in_dev[i][ch].data() : in_cpu[i][ch].get();
            c.chain(ch, w_hat, c1s[i][ch].data(), nullptr, team, ks[0].data(), parts[i][ch].data());
        });
        in_dev.clear();
        in_cpu.clear();
        parallel_for((int64_t) cnt, [&](int64_t i) {
            const block_unit & u = units[u0 + (size_t) i];
            stream_packed_job & job = jobs[u.job];
            uint64_t * v = job.out.data() + (size_t) u.jb * n;
            for (int r = 0; r < n; ++r) v[r] = add_q(parts[i][0][r], parts[i][1][r]);
            c.ntt->inv(v);
            if (job.want_masks) {
                std::copy(c1s[i][0].begin(), c1s[i][0].end(), job.a1.begin() + (size_t) u.jb * n);
                std::copy(c1s[i][1].begin(), c1s[i][1].end(), job.a2.begin() + (size_t) u.jb * n);
            }
        });
        if (stats) stats->chain_ms += now_ms() - c0;
    }
    if (stats) stats->wall_ms += now_ms() - wall0;
}

void stream_scan_cpu(const stream_weight & w, const int64_t * b, size_t rows, std::vector<uint64_t> & out) {
    out.assign(rows * (size_t) w.n, 0);
    if (rows == 0 || w.k <= 0 || w.n <= 0 || (!w.w8 && !w.w16)) return;
    constexpr int64_t COL_TILE = 64;
    const int64_t n_tiles = (w.n + COL_TILE - 1) / COL_TILE;
    parallel_for((int64_t) rows * n_tiles, [&](int64_t task) {
        const size_t r = (size_t) (task / n_tiles);
        const int64_t c0 = (task % n_tiles) * COL_TILE;
        const int64_t c1 = std::min(w.n, c0 + COL_TILE);
        const int64_t cols = c1 - c0;
        const int64_t * brow = b + r * (size_t) w.k;
#if defined(__AVX512F__)
        // Exact signed dot products: b = hi * 2^31 + lo. Both limbs fit
        // signed i32 and k <= 2^20 puts each i8 MAC sum below 2^59.
        if (!w.w16 && cols == COL_TILE && w.k <= (1 << 20) &&
            std::all_of(brow, brow + w.k, [](int64_t x) { return x >= -(1ll << 62) && x < (1ll << 62); })) {
            __m512i lo[8] = {}, hi[8] = {};
            for (int64_t kk = 0; kk < w.k; ++kk) {
                const __m512i a = _mm512_set1_epi32((int) (brow[kk] & 0x7fffffff));
                const __m512i b_hi = _mm512_set1_epi32((int) (brow[kk] >> 31));
                const int8_t * row = w.w8 + kk * w.n + c0;
                for (int t = 0; t < 4; ++t) {
                    const __m512i v = _mm512_cvtepi8_epi32(_mm_loadu_si128((const __m128i *) (row + 16 * t)));
                    for (int parity = 0; parity < 2; ++parity) {
                        const __m512i wt = parity ? _mm512_srli_epi64(v, 32) : v;
                        const int i = 2 * t + parity;
                        lo[i] = _mm512_add_epi64(lo[i], _mm512_mul_epi32(wt, a));
                        hi[i] = _mm512_add_epi64(hi[i], _mm512_mul_epi32(wt, b_hi));
                    }
                }
            }
            for (int i = 0; i < 8; ++i) {
                int64_t l[8], h[8];
                _mm512_storeu_si512(l, lo[i]);
                _mm512_storeu_si512(h, hi[i]);
                for (int x = 0; x < 8; ++x)
                    out[r * w.n + c0 + (i / 2) * 16 + 2 * x + i % 2] = res_q((i128) h[x] * (1ll << 31) + l[x]);
            }
            return;
        }
#endif
        i128 acc[COL_TILE];
        for (int64_t j = 0; j < cols; ++j) acc[j] = 0;
        if (w.w16) {
            for (int64_t kk = 0; kk < w.k; ++kk) {
                const i128 bv = (i128) brow[kk];
                const int16_t * wrow = w.w16 + (size_t) kk * (size_t) w.n + c0;
                for (int64_t j = 0; j < cols; ++j) acc[j] += bv * (i128) wrow[j];
            }
        } else {
            for (int64_t kk = 0; kk < w.k; ++kk) {
                const i128 bv = (i128) brow[kk];
                const int8_t * wrow = w.w8 + (size_t) kk * (size_t) w.n + c0;
                for (int64_t j = 0; j < cols; ++j) acc[j] += bv * (i128) wrow[j];
            }
        }
        uint64_t * dst = out.data() + r * (size_t) w.n + c0;
        for (int64_t j = 0; j < cols; ++j) dst[j] = res_q(acc[j]);
    });
}

#if defined(__AVX2__)
// Unpack one additional index bit per stage. The 16 final vectors
// contain adjacent columns, so no scattered byte stores are needed.
static inline void transpose_trits(const __m128i * src, int8_t * dst, size_t stride) {
    __m128i a[16], b[16], c[16];
    for (int i = 0; i < 8; ++i) {
        a[i]     = _mm_unpacklo_epi8(src[i*2], src[i*2+1]);
        a[i + 8] = _mm_unpackhi_epi8(src[i*2], src[i*2+1]);
    }
    for (int i = 0; i < 8; ++i) {
        b[i]     = _mm_unpacklo_epi16(a[i*2], a[i*2+1]);
        b[i + 8] = _mm_unpackhi_epi16(a[i*2], a[i*2+1]);
    }
    for (int i = 0; i < 8; ++i) {
        c[i]     = _mm_unpacklo_epi32(b[i*2], b[i*2+1]);
        c[i + 8] = _mm_unpackhi_epi32(b[i*2], b[i*2+1]);
    }
    for (int i = 0; i < 8; ++i) {
        const int r = ((i & 1) << 3) | ((i & 2) << 1) | ((i & 4) >> 1);
        _mm_storeu_si128((__m128i *) (dst + stride * r), _mm_unpacklo_epi64(c[i*2], c[i*2+1]));
        _mm_storeu_si128((__m128i *) (dst + stride * (r+1)), _mm_unpackhi_epi64(c[i*2], c[i*2+1]));
    }
}
#endif

bool ptq1_quantize_columns(const uint8_t * blocks, int64_t k, int64_t n, uint8_t scale_mode, uint8_t scale_bits,
                           ptq1_quantized_weight & out, std::string & err) {
    if (!blocks || k < R || (k % R) != 0 || n <= 0) {
        err = "invalid PTQ1_0 matrix pointer or dimensions";
        return false;
    }
    uint32_t q_max = 0;
    uint8_t resolved_bits = scale_bits;
    if (scale_mode == PTQ1_SCALE_COL_MAX_NORM7) {
        if (resolved_bits == 0) resolved_bits = 7;
        if (resolved_bits != 7) {
            err = "ColMaxNorm7 requires scale_bits == 7";
            return false;
        }
        q_max = 127u;
    } else if (scale_mode == PTQ1_SCALE_COL_MAX_NORM8) {
        if (resolved_bits == 0) resolved_bits = 8;
        if (resolved_bits != 8) {
            err = "ColMaxNorm8 requires scale_bits == 8";
            return false;
        }
        q_max = 255u;
    } else if (scale_mode == PTQ1_SCALE_COL_SHARED_EXP) {
        if (resolved_bits == 0) resolved_bits = PTQ1_SHARED_EXP_MAX_BITS;
        if (resolved_bits < PTQ1_SHARED_EXP_MIN_BITS || resolved_bits > PTQ1_SHARED_EXP_MAX_BITS) {
            err = "ColSharedExp requires scale_bits in 11..=14";
            return false;
        }
        q_max = (1u << resolved_bits) - 1u;
    } else {
        err = "unknown PTQ1_0 per-column scale mode";
        return false;
    }

    const int64_t kb = k / R;
    out = ptq1_quantized_weight{};
    out.k = k;
    out.n = n;
    out.scale_mode = scale_mode;
    out.scale_bits = resolved_bits;
    out.col_scale.assign((size_t) n, 0.0f);
    if (scale_mode == PTQ1_SCALE_COL_MAX_NORM7) {
        out.w8.assign((size_t) k * (size_t) n, 0);
        out.trits2.assign((size_t) (k / 16) * (size_t) n, 0);
        out.trit_scales.assign((size_t) kb * (size_t) n, 0);
    } else {
        out.w16.assign((size_t) k * (size_t) n, 0);
    }

    std::atomic<bool> bad_scale{false};
    // Expand one 128 x 64 panel at a time. Adjacent columns share
    // output cache lines instead of revisiting k widely separated rows.
    constexpr int TILE = 64;
    parallel_for((n + TILE - 1) / TILE, [&](int64_t tile) {
        const int64_t start = tile * TILE;
        const int width = (int) std::min<int64_t>(TILE, n - start);
        float maxima[TILE] = {};
        for (int x = 0; x < width; ++x) {
            const int64_t col = start + x;
            float s_max = 0.0f;
            for (int64_t bl = 0; bl < kb; ++bl) {
                const float d = ptq1_0_scale(blocks + (size_t) (col * kb + bl) * PTQ1_BLOCK_BYTES);
                if (!std::isfinite(d) || d < 0.0f) {
                    bad_scale.store(true, std::memory_order_relaxed);
                    return;
                }
                if (d > s_max) s_max = d;
            }
            if (s_max == 0.0f) {
                continue;
            }
            float step = 0.0f;
            if (scale_mode == PTQ1_SCALE_COL_SHARED_EXP) {
                const int e_max = (int) std::floor(std::log2(s_max));
                step = std::ldexp(1.0f, e_max - ((int) resolved_bits - 1));
            } else {
                step = s_max / (float) q_max;
            }
            out.col_scale[(size_t) col] = step;
            maxima[x] = s_max;
        }
        int8_t trits[R];
        for (int64_t bl = 0; bl < kb; ++bl) {
#if defined(__AVX2__)
            __m128i panel[R / 16][TILE] = {};
#endif
            for (int x = 0; x < width; ++x) {
                const int64_t col = start + x;
                const float step = out.col_scale[(size_t) col];
                const float s_max = maxima[x];
                const uint8_t * blk = blocks + (size_t) (col * kb + bl) * PTQ1_BLOCK_BYTES;
                const float d = ptq1_0_scale(blk);
                uint32_t m = 0;
                if (d > 0.0f && step > 0.0f) {
                    const double raw = (scale_mode == PTQ1_SCALE_COL_SHARED_EXP)
                        ? ((double) d / (double) step)
                        : (((double) d * (double) q_max) / (double) s_max);
                    const double rounded = std::round(raw);
                    m = (uint32_t) std::clamp(rounded, 0.0, (double) q_max);
                }
                if (m == 0) continue;
                ptq1_0_decode_trits(blk, trits);
                const int64_t k0 = bl * R;
                if (scale_mode == PTQ1_SCALE_COL_MAX_NORM7) {
                    out.trit_scales[(size_t) bl * (size_t) n + (size_t) col] = (uint8_t) m;
                    for (int sub = 0; sub < R / 16; ++sub) {
#if defined(__AVX2__)
                        const __m128i v = _mm_loadu_si128((const __m128i *) (trits + 16 * sub));
                        panel[sub][x] = _mm_sign_epi8(_mm_set1_epi8((char) m), v);
#endif
#if defined(__BMI2__) && defined(__AVX2__)
                        // Low two bits of each signed trit: -1 -> 11, 0 -> 00, 1 -> 01.
                        const uint32_t sign = (uint32_t) _mm_movemask_epi8(v);
                        const uint32_t nz = (uint32_t) ~_mm_movemask_epi8(_mm_cmpeq_epi8(v, _mm_setzero_si128()));
                        const uint32_t word = _pdep_u32(nz, 0x55555555u) | _pdep_u32(sign, 0xaaaaaaaau);
#else
                        uint32_t word = 0;
                        for (int j = 0; j < 16; ++j)
                            word |= ((uint32_t) trits[sub * 16 + j] & 3u) << (2 * j);
#endif
                        out.trits2[(size_t) (bl * (R / 16) + sub) * (size_t) n + (size_t) col] = word;
                    }
#if defined(__AVX2__)
                    if (x < (width & ~15)) continue;
#endif
                    for (int e = 0; e < R; ++e) {
                        out.w8[(size_t) (k0 + e) * (size_t) n + (size_t) col] = (int8_t) ((int) trits[e] * (int) m);
                    }
                } else {
                    for (int e = 0; e < R; ++e) {
                        out.w16[(size_t) (k0 + e) * (size_t) n + (size_t) col] = (int16_t) ((int) trits[e] * (int) m);
                    }
                }
            }
#if defined(__AVX2__)
            if (scale_mode == PTQ1_SCALE_COL_MAX_NORM7) {
                for (int sub = 0; sub < R / 16; ++sub)
                    for (int x = 0; x + 16 <= width; x += 16)
                        transpose_trits(panel[sub] + x, out.w8.data() + (bl * R + sub * 16) * n + start + x, n);
            }
#endif
        }
    });
    if (bad_scale.load(std::memory_order_relaxed)) {
        err = "PTQ1_0 block contains non-finite or negative scale";
        return false;
    }
    return true;
}

bool q4_0_quantize_columns(const uint8_t * blocks, int64_t k, int64_t n, uint8_t scale_mode, uint8_t scale_bits,
                           ptq1_quantized_weight & out, std::string & err) {
    if (!blocks || k < Q4_0_BLOCK_ELEMS_CONST || (k % Q4_0_BLOCK_ELEMS_CONST) != 0 || n <= 0) {
        err = "invalid Q4_0 matrix pointer or dimensions";
        return false;
    }
    uint32_t q_max = 0;
    uint8_t resolved_bits = scale_bits;
    if (scale_mode == PTQ1_SCALE_COL_MAX_NORM7) {
        if (resolved_bits == 0) resolved_bits = 7;
        if (resolved_bits != 7) {
            err = "ColMaxNorm7 requires scale_bits == 7";
            return false;
        }
        q_max = 127u;
    } else if (scale_mode == PTQ1_SCALE_COL_MAX_NORM8) {
        if (resolved_bits == 0) resolved_bits = 8;
        if (resolved_bits != 8) {
            err = "ColMaxNorm8 requires scale_bits == 8";
            return false;
        }
        q_max = 255u;
    } else if (scale_mode == PTQ1_SCALE_COL_SHARED_EXP) {
        if (resolved_bits == 0) resolved_bits = PTQ1_SHARED_EXP_MAX_BITS;
        if (resolved_bits < PTQ1_SHARED_EXP_MIN_BITS || resolved_bits > PTQ1_SHARED_EXP_MAX_BITS) {
            err = "ColSharedExp requires scale_bits in 11..=14";
            return false;
        }
        q_max = (1u << resolved_bits) - 1u;
    } else {
        err = "unknown Q4_0 per-column scale mode";
        return false;
    }

    const int64_t kb = k / Q4_0_BLOCK_ELEMS_CONST;
    out = ptq1_quantized_weight{};
    out.k = k;
    out.n = n;
    out.scale_mode = scale_mode;
    out.scale_bits = resolved_bits;
    out.col_scale.assign((size_t) n, 0.0f);
    // 4-bit weights have no 2-bit ternary encoding: trits2 stays empty, so the device keeps dense int8.
    if (scale_mode == PTQ1_SCALE_COL_MAX_NORM7) {
        out.w8.assign((size_t) k * (size_t) n, 0);
    } else {
        out.w16.assign((size_t) k * (size_t) n, 0);
    }

    std::atomic<bool> bad_scale{false};
    parallel_for(n, [&](int64_t col) {
        float w_max = 0.0f;
        for (int64_t bl = 0; bl < kb; ++bl) {
            const uint8_t * blk = blocks + (size_t) (col * kb + bl) * Q4_0_BLOCK_BYTES_CONST;
            ggml_fp16_t dh;
            memcpy(&dh, blk, 2);
            const float d = ggml_fp16_to_fp32(dh);
            if (!std::isfinite(d)) {
                bad_scale.store(true, std::memory_order_relaxed);
                return;
            }
            const uint8_t * qs = blk + 2;
            for (int j = 0; j < 16; ++j) {
                const int q0 = (int) (qs[j] & 0x0Fu) - 8;
                const int q1 = (int) (qs[j] >> 4) - 8;
                const float a0 = std::fabs((float) q0 * d);
                const float a1 = std::fabs((float) q1 * d);
                if (a0 > w_max) w_max = a0;
                if (a1 > w_max) w_max = a1;
            }
        }
        if (w_max == 0.0f) {
            out.col_scale[(size_t) col] = 0.0f;
            return;
        }
        float step = 0.0f;
        if (scale_mode == PTQ1_SCALE_COL_SHARED_EXP) {
            const int e_max = (int) std::floor(std::log2(w_max));
            step = std::ldexp(1.0f, e_max - ((int) resolved_bits - 1));
        } else {
            step = w_max / (float) q_max;
        }
        out.col_scale[(size_t) col] = step;
        for (int64_t bl = 0; bl < kb; ++bl) {
            const uint8_t * blk = blocks + (size_t) (col * kb + bl) * Q4_0_BLOCK_BYTES_CONST;
            ggml_fp16_t dh;
            memcpy(&dh, blk, 2);
            const float d = ggml_fp16_to_fp32(dh);
            if (d == 0.0f) continue;
            const uint8_t * qs = blk + 2;
            const int64_t k0 = bl * Q4_0_BLOCK_ELEMS_CONST;
            for (int e = 0; e < 32; ++e) {
                const int qv = (e < 16) ? ((int) (qs[e] & 0x0Fu) - 8) : ((int) (qs[e - 16] >> 4) - 8);
                if (qv == 0) continue;
                const double w_val = (double) qv * (double) d;
                const double raw = (scale_mode == PTQ1_SCALE_COL_SHARED_EXP)
                    ? (w_val / (double) step)
                    : ((w_val * (double) q_max) / (double) w_max);
                const int wi = (int) std::clamp(std::round(raw), -(double) q_max, (double) q_max);
                if (scale_mode == PTQ1_SCALE_COL_MAX_NORM7) {
                    out.w8[(size_t) (k0 + e) * (size_t) n + (size_t) col] = (int8_t) wi;
                } else {
                    out.w16[(size_t) (k0 + e) * (size_t) n + (size_t) col] = (int16_t) wi;
                }
            }
        }
    });
    if (bad_scale.load(std::memory_order_relaxed)) {
        err = "Q4_0 block contains non-finite scale";
        return false;
    }
    return true;
}

// ---------------------------------------------------------------- Post-Quantum Tab / PayWord ("DTIK0001")

namespace {

inline void bytes32_to_u64x4_le(const uint8_t src[32], uint64_t dst[4]) {
    memcpy(dst, src, 32);
}

inline void u64x4_to_bytes32_le(const uint64_t src[4], uint8_t dst[32]) {
    memcpy(dst, src, 32);
}

inline bool ct_eq_u64x4(const uint64_t a[4], const uint64_t b[4]) {
    const uint64_t diff = (a[0] ^ b[0]) | (a[1] ^ b[1]) | (a[2] ^ b[2]) | (a[3] ^ b[3]);
    return diff == 0;
}

inline void payword_iterate_words(const uint64_t tab_w[4], const uint64_t chain_w[4], uint64_t cur[4], uint32_t steps) {
    uint64_t tag_w = 0;
    memcpy(&tag_w, TAB_PAYWORD_TAG_CONST, 8);
    for (uint32_t s = 0; s < steps; ++s) {
        uint64_t st[25] = {
            tag_w,
            tab_w[0], tab_w[1], tab_w[2], tab_w[3],
            chain_w[0], chain_w[1], chain_w[2], chain_w[3],
            cur[0], cur[1], cur[2], cur[3],
            (uint64_t) TAB_KECCAK256_PAD_CONST, 0ull, 0ull, 1ull << 63,
            0ull, 0ull, 0ull, 0ull, 0ull, 0ull, 0ull, 0ull,
        };
        keccak_f1600(st);
        cur[0] = st[0];
        cur[1] = st[1];
        cur[2] = st[2];
        cur[3] = st[3];
    }
}

} // namespace

bool tab_tick_frame::from_wire_bytes(const uint8_t * data, size_t len, tab_tick_frame & out) {
    if (!data || len != TAB_TICK_WIRE_BYTES_CONST) return false;
    if (memcmp(data, TAB_TICK_WIRE_MAGIC_CONST, 8) != 0) return false;
    memcpy(out.tab_id.data(), data + 8, 32);
    memcpy(out.allowance_id.data(), data + 40, 32);
    memcpy(&out.tick, data + 72, 4);
    memcpy(out.preimage.data(), data + 76, 32);
    return true;
}

std::array<uint8_t, TAB_TICK_WIRE_BYTES_CONST> tab_tick_frame::to_wire_bytes() const {
    std::array<uint8_t, TAB_TICK_WIRE_BYTES_CONST> out{};
    memcpy(out.data() + 0, TAB_TICK_WIRE_MAGIC_CONST, 8);
    memcpy(out.data() + 8, tab_id.data(), 32);
    memcpy(out.data() + 40, allowance_id.data(), 32);
    memcpy(out.data() + 72, &tick, 4);
    memcpy(out.data() + 76, preimage.data(), 32);
    return out;
}

digest tab_payword_iterate(const digest & tab_id, const digest & chain_id, const digest & start, uint32_t steps) {
    if (steps == 0) return start;
    uint64_t tab_w[4], chain_w[4], cur[4];
    bytes32_to_u64x4_le(tab_id.data(), tab_w);
    bytes32_to_u64x4_le(chain_id.data(), chain_w);
    bytes32_to_u64x4_le(start.data(), cur);
    payword_iterate_words(tab_w, chain_w, cur, steps);
    digest out{};
    u64x4_to_bytes32_le(cur, out.data());
    return out;
}

bool tab_tick_verifier::init(const digest & tab_id, const digest & allowance_id, const digest & chain_id,
                             const digest & pay_root, uint32_t max_ticks, uint64_t unit_price,
                             uint32_t max_step_ticks) {
    if (max_ticks == 0 || max_ticks > TAB_MAX_ALLOWANCE_TICKS_CONST || unit_price == 0) return false;
    if (max_step_ticks == 0 || max_step_ticks > TAB_DEFAULT_MAX_STEP_TICKS_CONST) return false;
    if ((uint64_t) max_ticks > UINT64_MAX / unit_price) return false;
    tab_id_ = tab_id;
    allowance_id_ = allowance_id;
    chain_id_ = chain_id;
    pay_root_ = pay_root;
    highest_preimage_ = pay_root;
    bytes32_to_u64x4_le(tab_id_.data(), tab_w_);
    bytes32_to_u64x4_le(allowance_id_.data(), allowance_w_);
    bytes32_to_u64x4_le(chain_id_.data(), chain_w_);
    bytes32_to_u64x4_le(pay_root_.data(), highest_preimage_w_);
    max_ticks_ = max_ticks;
    unit_price_ = unit_price;
    max_step_ticks_ = max_step_ticks;
    highest_tick_ = 0;
    closed_ = false;
    initialized_ = true;
    return true;
}

bool tab_tick_verifier::verify_tick(const tab_tick_frame & frame, uint32_t & out_delta, std::string & err) {
    if (!initialized_) {
        err = "TabTickVerifier not initialized";
        return false;
    }
    if (closed_) {
        err = "TabTickVerifier already closed";
        return false;
    }
    uint64_t tick_tab_w[4], tick_aid_w[4];
    bytes32_to_u64x4_le(frame.tab_id.data(), tick_tab_w);
    if (!ct_eq_u64x4(tick_tab_w, tab_w_)) {
        err = "TabTickFrame tab_id mismatch";
        return false;
    }
    bytes32_to_u64x4_le(frame.allowance_id.data(), tick_aid_w);
    if (!ct_eq_u64x4(tick_aid_w, allowance_w_)) {
        err = "TabTickFrame allowance_id mismatch";
        return false;
    }
    if (frame.tick == 0 || frame.tick > max_ticks_) {
        err = "TabTickFrame tick zero or exceeds max_ticks";
        return false;
    }
    if (frame.tick <= highest_tick_) {
        err = "TabTickFrame stale or replayed tick";
        return false;
    }
    const uint32_t delta = frame.tick - highest_tick_;
    // Enforce DoS work cap strictly before running any Keccak permutations.
    if (delta > max_step_ticks_) {
        err = "TabTickFrame tick step exceeds max_step_ticks";
        return false;
    }
    uint64_t pre_w[4], cur_w[4];
    bytes32_to_u64x4_le(frame.preimage.data(), pre_w);
    memcpy(cur_w, pre_w, sizeof(cur_w));
    payword_iterate_words(tab_w_, chain_w_, cur_w, delta);
    if (!ct_eq_u64x4(cur_w, highest_preimage_w_)) {
        err = "TabTickFrame invalid PayWord preimage";
        return false;
    }
    highest_tick_ = frame.tick;
    highest_preimage_ = frame.preimage;
    memcpy(highest_preimage_w_, pre_w, sizeof(pre_w));
    out_delta = delta;
    return true;
}

bool tab_tick_verifier::verify_wire_tick(const uint8_t * data, size_t len, uint32_t & out_delta, std::string & err) {
    tab_tick_frame frame;
    if (!tab_tick_frame::from_wire_bytes(data, len, frame)) {
        err = "malformed 108 B DTIK0001 TabTickFrame";
        return false;
    }
    return verify_tick(frame, out_delta, err);
}

void stream_sketch_build(const digest & key, std::vector<stream_sketch_job> & jobs, stream_block_engine * engine) {
    if (jobs.empty()) return;
    const stream_params p = jobs[0].out->lp.params;
    const digest seed = jobs[0].out->lp.seed;
    const slot_ctx c(p, seed);
    const int n = p.n, tau = STREAM_SKETCH_TAU;

    std::vector<stream_weight> ws;
    std::vector<uint64_t> layers;
    std::vector<block_unit> units;
    for (size_t j = 0; j < jobs.size(); ++j) {
        stream_sketch & sk = *jobs[j].out;
        const stream_weight & w = jobs[j].w;
        GGML_ASSERT(sk.lp.params == p && sk.lp.seed == seed && sk.lp.k == w.k && sk.lp.n_cols == w.n);
        const int blocks = sk.lp.blocks();
        sk.rho.resize((size_t) tau * blocks * n);
        sk.c.assign((size_t) tau * p.ell * n, 0);
        sk.a1.assign((size_t) blocks * n, 0);
        sk.a2.assign((size_t) blocks * n, 0);
        sk.v.assign((size_t) tau * w.k, 0);
        sk.retired = false;
        parallel_for((int64_t) tau * blocks, [&](int64_t i) {
            const uint64_t t_idx = (uint64_t) (i / blocks);
            const uint64_t jb = (uint64_t) (i % blocks);
            ts h(ds::FREIVALDS);
            h.absorb(key.data(), key.size())
             .absorb(STREAM_TAG_PROBE, sizeof(STREAM_TAG_PROBE) - 1)
             .absorb_u64(sk.lp.layer)
             .absorb_u64(t_idx)
             .absorb_u64(jb);
            field_stream st = h.reader();
            for (int x = 0; x < n; ++x) {
                const uint64_t v = st.next_below(Q);
                sk.rho[(size_t) i * n + x] = ((int64_t) jb * n + x < sk.lp.n_cols) ? v : 0ull;
            }
        });
        // v = W rho
        parallel_for((int64_t) tau * w.k, [&](int64_t i) {
            const int t = (int) (i / w.k);
            const int64_t kk = i % w.k;
            const uint64_t * rho = sk.rho.data() + (size_t) t * blocks * n;
            i128 acc = 0;
            if (w.w16) {
                const int16_t * row = w.w16 + kk * w.n;
                for (int64_t col = 0; col < w.n; ++col) acc += (i128) (int64_t) rho[col] * row[col];
            } else {
                const int8_t * row = w.w8 + kk * w.n;
                for (int64_t col = 0; col < w.n; ++col) acc += (i128) (int64_t) rho[col] * row[col];
            }
            sk.v[(size_t) t * w.k + kk] = res_q(acc);
        });
        ws.push_back(w);
        layers.push_back(sk.lp.layer);
        for (int jb = 0; jb < blocks; ++jb) units.push_back({j, jb});
    }
    // c = H'^T rho: the slot-domain adjoint accumulated over the blocks of each weight, then one NTT^T per key polynomial
    std::vector<std::vector<uint64_t>> c_hat(jobs.size(), std::vector<uint64_t>((size_t) tau * p.ell * n, 0));
    for_units(c, seed, layers, ws, units, nullptr, engine, nullptr, [&](const block_unit & u, block_chains & bc) {
        stream_sketch & sk = *jobs[u.job].out;
        const int blocks = sk.lp.blocks();
        std::vector<std::vector<uint64_t>> rho_p(tau);
        for (int t = 0; t < tau; ++t) rho_p[t] = c.probe_slots(sk.rho.data() + ((size_t) t * blocks + u.jb) * n);
        const uint64_t * d[2] = {bc.d[0], bc.d[1]};
        c.adjoint_hat(d, rho_p, c_hat[u.job].data());
        std::copy(bc.a[0].begin(), bc.a[0].end(), sk.a1.begin() + (size_t) u.jb * n);
        std::copy(bc.a[1].begin(), bc.a[1].end(), sk.a2.begin() + (size_t) u.jb * n);
    });
    for (size_t j = 0; j < jobs.size(); ++j) {
        stream_sketch & sk = *jobs[j].out;
        parallel_for((int64_t) tau * p.ell, [&](int64_t i) {
            uint64_t * v = c_hat[j].data() + (size_t) i * n;
            c.ntt->fwd_transpose(v);
            std::copy(v, v + n, sk.c.begin() + (size_t) i * n);
        });
        sk.lp.mask_digest = stream_mask_public_digest(p, seed, sk.lp.layer, sk.lp.w_digest, sk.a1, sk.a2);
    }
}

bool stream_session::agree(const stream_layer & lp, const std::vector<std::vector<uint64_t>> & answers, size_t rows, stream_sketch & masks,
                           stream_settled & out) const {
    // each answer is b* (rows x blocks x n), then A1 and A2 (blocks x n each)
    const size_t width = (size_t) lp.blocks() * p.n;
    if (!(lp.params == p) || lp.seed != seed || rows == 0 || rows > rows_ || answers.size() < 2) return false;
    for (const auto & a : answers) {
        if (a.size() != (rows + 2) * width || a != answers[0]) return false;
        for (uint64_t v : a) {
            if (v >= Q) return false;
        }
    }
    masks = stream_sketch{};
    masks.lp = lp;
    masks.a1.assign(answers[0].begin() + rows * width, answers[0].begin() + (rows + 1) * width);
    masks.a2.assign(answers[0].begin() + (rows + 1) * width, answers[0].end());
    out.sk = &masks;
    out.rows = rows;
    out.b_star.assign(answers[0].begin(), answers[0].begin() + rows * width);
    return true;
}

stream_session::stream_session(const stream_params & p_, const digest & seed_, size_t rows, const digest & entropy_)
    : p(p_), seed(seed_), entropy(entropy_), rows_(rows) {
    GGML_ASSERT(p.valid() && rows >= 1);
    const auto ntt = ntt_q::for_degree(p.n);
    const int n = p.n;
    s.resize(rows * (size_t) n);
    ksk.resize(rows);
    std::vector<std::vector<uint64_t>> ksk_a;
    for (int l = 0; l < p.ell; ++l) ksk_a.push_back(stream_expand_ksk_a(seed, p, l));
    parallel_for((int64_t) rows, [&](int64_t t) {
        int8_t * st = s.data() + (size_t) t * n;
        field_stream sr = client_stream(entropy, STREAM_TAG_CLIENT_SECRET, (uint64_t) t, 0);
        for (int i = 0; i < n; ++i) st[i] = (int8_t) cbd(sr, STREAM_SECRET_ETA);
        const std::vector<uint64_t> s_hat = small_hat(*ntt, st);
        std::vector<uint64_t> t5((size_t) n, 0), prod((size_t) n);
        for (int i = 0; i < n; ++i) {
            const int idx = (int) ((int64_t) i * 5 % (2 * n));
            if (idx < n) t5[idx] = res_small(st[i]); else t5[idx - n] = res_small(-st[i]);
        }
        field_stream er = client_stream(entropy, STREAM_TAG_CLIENT_KSK_NOISE, (uint64_t) t, 0);
        auto & key = ksk[(size_t) t];
        key.resize((size_t) p.ell * n);
        uint64_t g = 1;
        const uint64_t step = 1ull << p.z_bits;
        const int eta = p.cbd_eta();
        for (int l = 0; l < p.ell; ++l) {
            ring_mul_hat(*ntt, ksk_a[l].data(), s_hat.data(), prod.data());
            for (int i = 0; i < n; ++i) key[(size_t) l * n + i] = add_q(add_q(neg_q(prod[i]), res_small(cbd(er, eta))), mul_q(g, t5[i]));
            g = mul_q(g, step);
        }
    });
}

stream_session::~stream_session() {
    volatile int8_t * v = s.data();
    for (size_t i = 0; i < s.size(); ++i) v[i] = 0;
    volatile uint8_t * e = entropy.data();
    for (size_t i = 0; i < entropy.size(); ++i) e[i] = 0;
}

bool stream_session::can_use(uint64_t layer, int64_t k) const {
    return !used.count(layer) && samples + (uint64_t) k <= STREAM_SAMPLE_CAP;
}

bool stream_session::encrypt(const stream_layer & lp, const int8_t * x, size_t rows, std::vector<uint64_t> & b) {
    if (!(lp.params == p) || lp.seed != seed || rows == 0 || rows > rows_ || rows > lp.max_rows) return false;
    if (!stream_window_ok(lp, x, rows) || !can_use(lp.layer, lp.k)) return false;
    used[lp.layer] = true;
    samples += (uint64_t) lp.k;
    const auto ntt = ntt_q::for_degree(p.n);
    const int n = p.n;
    const int kb = (int) ((lp.k + n - 1) / n);
    std::vector<std::vector<uint64_t>> a(kb);
    parallel_for(kb, [&](int64_t blk) { a[(size_t) blk] = stream_expand_a(seed, p, lp.layer, (int) blk); });
    b.assign(rows * (size_t) lp.k, 0);
    parallel_for((int64_t) rows, [&](int64_t t) {
        const std::vector<uint64_t> s_hat = small_hat(*ntt, s.data() + (size_t) t * n);
        std::vector<uint64_t> mask((size_t) n);
        field_stream er = client_stream(entropy, STREAM_TAG_CLIENT_QUERY_NOISE, (uint64_t) t, lp.layer);
        const int eta = p.cbd_eta();
        for (int blk = 0; blk < kb; ++blk) {
            ring_mul_hat(*ntt, a[(size_t) blk].data(), s_hat.data(), mask.data());
            for (int c = 0; c < n && (int64_t) blk * n + c < lp.k; ++c) {
                const int64_t kk = (int64_t) blk * n + c;
                const i128 v = (i128) cbd(er, eta) + (i128) lp.delta() * x[(size_t) t * lp.k + kk] - (i128) mask[c];
                b[(size_t) t * lp.k + kk] = res_q(v);
            }
        }
    });
    return true;
}

bool stream_session::verify(stream_sketch & sk, const std::vector<uint64_t> & b, size_t rows, std::vector<uint64_t> b_star,
                            stream_settled & out) const {
    const stream_layer & lp = sk.lp;
    const int n = p.n, blocks = lp.blocks();
    if (sk.retired || !(lp.params == p) || lp.seed != seed || rows == 0 || rows > rows_ || b.size() != rows * (size_t) lp.k ||
        b_star.size() != rows * (size_t) blocks * n) {
        sk.retired = true;
        return false;
    }
    for (uint64_t v : b_star) {
        if (v >= Q) {
            sk.retired = true;
            return false;
        }
    }
    std::atomic<bool> ok{true};
    auto dot_mod_q = [](const uint64_t * x, const uint64_t * y, size_t len) -> uint64_t {
        // Each product < 2^116; 2048 products stay < 2^127 < 2^128.
        constexpr size_t CHUNK = 2048;
        uint64_t acc_q = 0;
        for (size_t i = 0; i < len; i += CHUNK) {
            const size_t end = std::min(len, i + CHUNK);
            u128 s = 0;
            for (size_t j = i; j < end; ++j) s += (u128) x[j] * y[j];
            acc_q = add_q(acc_q, mod_q(s));
        }
        return acc_q;
    };
    parallel_for((int64_t) rows * STREAM_SKETCH_TAU, [&](int64_t task) {
        const size_t t = (size_t) task / STREAM_SKETCH_TAU;
        const int pr = (int) (task % STREAM_SKETCH_TAU);
        const uint64_t * rho = sk.rho.data() + (size_t) pr * blocks * n;
        const uint64_t lhs = dot_mod_q(rho, b_star.data() + t * (size_t) blocks * n, (size_t) blocks * n);
        const uint64_t * v = sk.v.data() + (size_t) pr * lp.k;
        uint64_t rhs = dot_mod_q(v, b.data() + t * (size_t) lp.k, (size_t) lp.k);
        const uint64_t * c = sk.c.data() + (size_t) pr * p.ell * n;
        rhs = add_q(rhs, dot_mod_q(c, ksk[t].data(), (size_t) p.ell * n));
        if (lhs != rhs) ok = false;
    });
    if (!ok) {
        sk.retired = true;
        return false;
    }
    out.sk = &sk;
    out.rows = rows;
    out.b_star = std::move(b_star);
    return true;
}

void stream_session::decrypt(const stream_settled & st, std::vector<int64_t> & out) {
    GGML_ASSERT(st.sk && st.rows >= 1 && st.rows <= rows_);
    const stream_layer & lp = st.sk->lp;
    reads += st.rows;
    const auto ntt = ntt_q::for_degree(p.n);
    const int n = p.n, blocks = lp.blocks();
    const int64_t delta = (int64_t) lp.delta();
    // slots of A1 and A2 of every block, [(2 jb + i) n + slot]
    std::vector<uint64_t> a_hat((size_t) blocks * 2 * n);
    parallel_for((int64_t) blocks * 2, [&](int64_t i) {
        const auto & a = i % 2 == 0 ? st.sk->a1 : st.sk->a2;
        uint64_t * o = a_hat.data() + (size_t) i * n;
        std::copy(a.begin() + (i / 2) * n, a.begin() + (i / 2 + 1) * n, o);
        ntt->fwd(o);
    });
    out.assign(st.rows * (size_t) lp.n_cols, 0);
    std::vector<std::array<std::vector<uint64_t>, 2>> s_hat(st.rows);
    parallel_for((int64_t) st.rows, [&](int64_t t) {
        // s and tau_{-1}(s)
        std::vector<int> sv((size_t) n), conj((size_t) n);
        for (int i = 0; i < n; ++i) sv[i] = s[(size_t) t * n + i];
        conj[0] = sv[0];
        for (int i = 1; i < n; ++i) conj[n - i] = -sv[i];
        s_hat[(size_t) t][0] = small_hat(*ntt, sv.data());
        s_hat[(size_t) t][1] = small_hat(*ntt, conj.data());
    });
    parallel_for((int64_t) st.rows * blocks, [&](int64_t idx) {
        const size_t t = (size_t) idx / blocks;
        const int jb = (int) (idx % blocks);
        const uint64_t * a1 = a_hat.data() + (size_t) jb * 2 * n;
        const uint64_t * a2 = a1 + n;
        std::vector<uint64_t> phase((size_t) n);
        for (int i = 0; i < n; ++i) phase[i] = add_q(mul_q(a1[i], s_hat[t][0][i]), mul_q(a2[i], s_hat[t][1][i]));
        ntt->inv(phase.data());
        for (int c = 0; c < n && (int64_t) jb * n + c < lp.n_cols; ++c) {
            const int64_t v = center_q(add_q(phase[c], st.b_star[(size_t) idx * n + c])) + delta / 2;
            out[t * lp.n_cols + (size_t) jb * n + c] = v >= 0 ? v / delta : -((-v + delta - 1) / delta);
        }
    });
}

} // namespace dpw
