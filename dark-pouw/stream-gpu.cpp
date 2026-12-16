// GPU engine of the StreamReinsPIRe server (see stream-gpu.h).
#include "stream-gpu.h"
#include "ggml.h"

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <tuple>

namespace dpw {

namespace {

using u128 = unsigned __int128;

struct buf_del {
    void operator()(stream_buf * b) const { stream_buf_free(b); }
};
using buf_ptr = std::unique_ptr<stream_buf, buf_del>;

bool ensure(stream_dev * d, buf_ptr & b, size_t & have, size_t bytes, std::string & err) {
    if (b && have >= bytes) return true;
    b.reset(stream_buf_new(d, bytes, err));
    have = b ? bytes : 0;
    return b != nullptr;
}

// SK_COL operations (push mode bits 30..31, stream_aux_col.comp).
constexpr uint32_t OP_DIRECT = 0, OP_COLSPEC = 1, OP_FROM_F = 2;
// Workgroups per OP_COLSPEC dispatch (the minimum maxComputeWorkGroupCount[0] of Vulkan).
constexpr uint32_t MAX_GROUPS = 65535;
// Fallback single-matrix column-polynomial cap when persistent F_hat cache is disabled.
constexpr size_t COLSPEC_MAX_BYTES = (size_t) 256 << 20;
// Single-entry cap inside the persistent F_hat cache.
constexpr size_t COLSPEC_CACHE_MAX_ENTRY_BYTES = (size_t) 512 << 20;

uint64_t mulm(uint64_t a, uint64_t b, uint64_t m) { return (uint64_t) ((u128) a * b % m); }
uint64_t powm(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    for (; e; e >>= 1, b = mulm(b, b, m)) if (e & 1) r = mulm(r, b, m);
    return r;
}

digest hash_aspecs(const std::vector<uint64_t> & a_specs) {
    ts h(ds::FREIVALDS);
    h.absorb_u64((uint64_t) a_specs.size());
    if (!a_specs.empty()) h.absorb(a_specs.data(), a_specs.size() * sizeof(uint64_t));
    return h.digest_out();
}

} // namespace

struct stream_gpu::packed {
    buf_ptr w;
    uint64_t id = 0;
    int64_t k = 0, n = 0;
    bool wide = false;
    bool ternary2 = false;
};

struct stream_gpu::f_cache_state {
    struct key {
        uint64_t weight_id = 0;
        int ring_n = 0;
        uint32_t block_cols = 0;
        uint8_t domain = 0; // 0: aux-prime coefficient F, 1: native STREAM_Q slot-domain F_hat
        digest aspec_hash{};
        bool operator<(const key & o) const {
            return std::tie(weight_id, ring_n, block_cols, domain, aspec_hash) <
                   std::tie(o.weight_id, o.ring_n, o.block_cols, o.domain, o.aspec_hash);
        }
    };
    struct entry {
        std::weak_ptr<packed> owner;
        buf_ptr buf;
        size_t bytes = 0;
        uint64_t last_used = 0;
        bool valid = false;
    };

    std::map<key, entry> entries;
    size_t total_bytes = 0;
    size_t budget_bytes = (size_t) 8192 << 20; // default 8192 MiB (DPW_FHAT_CACHE_MB)
    uint64_t clock = 0;

    // Store `ent` under `k`. An entry already there leaves the byte count with it.
    void put(const key & k, entry && ent) {
        const auto it = entries.find(k);
        if (it != entries.end()) {
            total_bytes -= it->second.bytes;
            entries.erase(it);
        }
        total_bytes += ent.bytes;
        entries.emplace(k, std::move(ent));
    }

    void sweep_expired() {
        for (auto it = entries.begin(); it != entries.end();) {
            if (it->second.owner.expired() || !it->second.valid) {
                total_bytes -= it->second.bytes;
                it = entries.erase(it);
            } else {
                ++it;
            }
        }
    }

    void trim_for(size_t reserve_bytes) {
        sweep_expired();
        if (total_bytes + reserve_bytes <= budget_bytes) return;
        std::vector<std::pair<uint64_t, std::map<key, entry>::iterator>> lru;
        lru.reserve(entries.size());
        for (auto it = entries.begin(); it != entries.end(); ++it) {
            lru.emplace_back(it->second.last_used, it);
        }
        std::sort(lru.begin(), lru.end(), [](const auto & a, const auto & b) { return a.first < b.first; });
        for (const auto & kv : lru) {
            if (total_bytes + reserve_bytes <= budget_bytes) break;
            total_bytes -= kv.second->second.bytes;
            entries.erase(kv.second);
        }
    }
};

struct stream_gpu::tables {
    int n = 0, bits = 0;
    buf_ptr tab, aspec, aspec_q, s, s2, o;
    size_t aspec_bytes = 0, aspec_q_bytes = 0, s_bytes = 0, s2_bytes = 0, o_bytes = 0;
    std::vector<uint64_t> aspec_src, aspec_q_src; // cached host copies of last uploaded aux a_specs and native STREAM_Q a_hat
    digest aspec_hash{}, aspec_q_hash{};
    uint64_t aspec_gen = 0, aspec_q_gen = 0;
    // Scratch single-matrix F_hat buffer (used as dummy binding for OP_DIRECT, or when persistent F_hat cache is off).
    buf_ptr f;
    size_t f_bytes = 0;
    struct f_key {
        std::weak_ptr<packed> w;
        uint64_t gen = 0;
        uint32_t mode = 0;
        bool operator==(const f_key & o) const { return !w.owner_before(o.w) && !o.w.owner_before(w) && gen == o.gen && mode == o.mode; }
    };
    f_key f_for;
    bool f_valid = false;
    // Full-GPU Horner chain scratch & cached session ksk buffer.
    buf_ptr ksk_buf, chain_tmp, chain_out, chain_masks;
    size_t ksk_bytes = 0, chain_tmp_bytes = 0, chain_out_bytes = 0, chain_masks_bytes = 0;
    std::vector<uint64_t> ksk_src;
    // Reusable scratch for scan() stored in rings[0].
    buf_ptr scan_bin, scan_y;
    size_t scan_bin_bytes = 0, scan_y_bytes = 0;
};

std::unique_ptr<stream_gpu> stream_gpu::open(gpu_ctx * ctx, std::string & err, bool verify_twice) {
    stream_dev * d = stream_dev_open(ctx, err);
    if (!d) return nullptr;
    std::unique_ptr<stream_gpu> g(new stream_gpu());
    g->dev = d;
    g->fcache = std::make_unique<f_cache_state>();
    if (const char * v = getenv("DPW_FHAT_CACHE_MB")) {
        const long long mb = atoll(v);
        g->fcache->budget_bytes = mb > 0 ? ((size_t) mb << 20) : 0;
    }
    g->runs = std::max(1, stream_dev_block_runs(d));
    if (verify_twice) g->runs = std::max(g->runs, 2);
    if (const char * v = getenv("DPW_STREAM_VERIFY_TWICE"); v && atoi(v) > 0) g->runs = std::max(g->runs, 2);
    if (const char * v = getenv("DPW_STREAM_FAULT_RUNS")) g->fault_runs = atoi(v);
    return g;
}

stream_gpu::~stream_gpu() {
    if (fcache) fcache->entries.clear();
    fcache.reset();
    rings.clear();
    stream_dev_close(dev);
}

bool stream_gpu::supports_pack_blocks_gpu(int ring_n) const {
    return stream_dev_has_chain_pack(dev, ring_n);
}

bool stream_gpu::has_wmma_i8() const {
    return stream_dev_has_wmma_i8(dev);
}

stream_gpu::tables * stream_gpu::ring_tables(int n, std::string & err) {
    auto & slot = rings[n];
    if (slot) return slot.get();
    auto t = std::make_unique<tables>();
    t->n = n;
    while ((1 << t->bits) < n) ++t->bits;
    constexpr uint64_t P = ZC_Q_RLWE;
    const auto ntt = zc_ntt::for_degree(n);
    const uint64_t psi = ntt->root();
    std::vector<uint64_t> pows(2 * (size_t) n), tab;
    tab.reserve(15 * (size_t) n + (size_t) n / 2 + 1);
    pows[0] = 1;
    for (int i = 1; i < 2 * n; ++i) pows[i] = mulm(pows[i - 1], psi, P);
    auto pair_p = [&](uint64_t w) {
        tab.push_back(w);
        tab.push_back((uint64_t) (((u128) w << 64) / P));
    };
    for (int i = 0; i < 2 * n; ++i) pair_p(pows[i]);
    const uint64_t n_inv = powm((uint64_t) n, P - 2, P);
    for (int i = 0; i < n; ++i) pair_p(mulm(n_inv, pows[(2 * n - i) % (2 * n)], P));
    int inv5 = 1;
    while (inv5 * 5 % (2 * n) != 1) inv5 += 2;
    for (int k = 0, h = 1; k < n / 2; ++k, h = (int) ((int64_t) h * inv5 % (2 * n))) tab.push_back((uint64_t) h);
    const uint64_t n_inv_q = powm((uint64_t) n, STREAM_Q - 2, STREAM_Q);
    tab.push_back(n_inv_q);

    // Append STREAM_Q negacyclic NTT twiddle table (matches ntt_q in stream-reinspire.cpp).
    const uint64_t exp_q = (STREAM_Q - 1) / (2 * (uint64_t) n);
    uint64_t psi_q = 0;
    for (uint64_t g = 2;; ++g) {
        psi_q = powm(g, exp_q, STREAM_Q);
        if (powm(psi_q, (uint64_t) n, STREAM_Q) == STREAM_Q - 1) break;
    }
    std::vector<uint64_t> pows_q(2 * (size_t) n);
    pows_q[0] = 1;
    for (int i = 1; i < 2 * n; ++i) pows_q[i] = mulm(pows_q[i - 1], psi_q, STREAM_Q);
    auto pair_q = [&](uint64_t w) {
        tab.push_back(w);
        tab.push_back((uint64_t) (((u128) w << 64) / STREAM_Q));
    };
    for (int i = 0; i < 2 * n; ++i) pair_q(pows_q[i]);
    for (int i = 0; i < n; ++i) pair_q(mulm(n_inv_q, pows_q[(2 * n - i) % (2 * n)], STREAM_Q));
    // Compact L0-resident STREAM_Q tables: TWQ_W2 = (w, ws) for psi_Q^(2k) (k < N, 32 KB at N=2048), TWQ_PSI = psi_Q^i (i < N).
    for (int k = 0; k < n; ++k) pair_q(pows_q[2 * k]);
    for (int i = 0; i < n; ++i) tab.push_back(pows_q[i]);

    t->tab.reset(stream_buf_new(dev, 8 * tab.size(), err));
    if (!t->tab || !stream_buf_write(t->tab.get(), tab.data(), 8 * tab.size(), err)) return nullptr;
    slot = std::move(t);
    return slot.get();
}

bool stream_gpu::upload_aspecs(tables * t, const std::vector<uint64_t> & a_specs, std::string & err) {
    if (t->aspec && t->aspec_src == a_specs) return true;
    const int n = t->n;
    std::vector<uint64_t> nat(a_specs.size());
    for (int i = 0; i < n; ++i) {
        int r = 0;
        for (int b = 0; b < t->bits; ++b) r |= ((i >> b) & 1) << (t->bits - 1 - b);
        for (size_t base = 0; base < a_specs.size(); base += (size_t) n) nat[base + i] = a_specs[base + r];
    }
    ++t->aspec_gen;
    if (!ensure(dev, t->aspec, t->aspec_bytes, 8 * nat.size(), err) ||
        !stream_buf_write(t->aspec.get(), nat.data(), 8 * nat.size(), err)) {
        t->aspec_src.clear();
        return false;
    }
    t->aspec_src = a_specs;
    t->aspec_hash = hash_aspecs(a_specs);
    return true;
}

std::shared_ptr<stream_gpu::packed> stream_gpu::device_weight(const stream_weight & w, std::string & err) {
    if (w.dev && *w.dev) return std::static_pointer_cast<packed>(*w.dev);
    auto p = std::make_shared<packed>();
    p->id = ++next_weight_id;
    p->k = w.k;
    p->n = w.n;
    p->wide = w.w16 != nullptr;
    if (!p->wide && w.trits2 != nullptr && w.trit_scales != nullptr && (w.k % R) == 0 && stream_dev_has_ternary2(dev)) {
        p->ternary2 = true;
        const size_t k16 = (size_t) (w.k / 16);
        const size_t kb = (size_t) (w.k / R);
        const size_t sc_rows = (kb + 3) / 4;
        const size_t trit_words = k16 * (size_t) w.n;
        std::vector<uint32_t> words((k16 + sc_rows) * (size_t) w.n, 0);
        memcpy(words.data(), w.trits2, trit_words * sizeof(uint32_t));
        parallel_for((int64_t) sc_rows, [&](int64_t sr) {
            uint32_t * dst = words.data() + trit_words + (size_t) sr * (size_t) w.n;
            for (int j = 0; j < 4 && sr * 4 + j < (int64_t) kb; ++j) {
                const uint8_t * srow = w.trit_scales + (size_t) (sr * 4 + j) * (size_t) w.n;
                const unsigned sh = (unsigned) (j * 8);
                for (int64_t c = 0; c < w.n; ++c) dst[c] |= (uint32_t) srow[c] << sh;
            }
        });
        p->w.reset(stream_buf_new(dev, 4 * words.size(), err));
        if (!p->w || !stream_buf_write(p->w.get(), words.data(), 4 * words.size(), err)) return nullptr;
        if (w.dev) *w.dev = p;
        return p;
    }
    const int per = p->wide ? 2 : 4, bits = 32 / per;
    size_t kp = (size_t) ((w.k + per - 1) / per);
    // Keep an even number of uint32 rows for int16 weights so stream_scan can read pairs (4 K-steps) cleanly.
    if (p->wide && (kp & 1u)) ++kp;
    std::vector<uint32_t> words(kp * (size_t) w.n, 0);
    parallel_for((int64_t) kp, [&](int64_t r) {
        for (int j = 0; j < per && r * per + j < w.k; ++j) {
            const int64_t kk = r * per + j;
            for (int64_t c = 0; c < w.n; ++c) words[(size_t) r * w.n + c] |= ((uint32_t) w.at(kk, c) & ((1u << bits) - 1)) << (bits * j);
        }
    });
    p->w.reset(stream_buf_new(dev, 4 * words.size(), err));
    if (!p->w || !stream_buf_write(p->w.get(), words.data(), 4 * words.size(), err)) return nullptr;
    if (w.dev) *w.dev = p;
    return p;
}

bool stream_gpu::chain_inputs(int n, const std::vector<uint64_t> & a_specs, const stream_weight & w, int jb, std::vector<uint64_t> out[2],
                              std::string & err) {
    return chain_inputs_packed(n, a_specs, w, 1, n, jb, out, err);
}

bool stream_gpu::chain_inputs_packed(int n, const std::vector<uint64_t> & a_specs, const stream_weight & w,
                                     int packed_rows, int block_cols, int jb, std::vector<uint64_t> out[2],
                                     std::string & err) {
    if (!supports(n)) {
        err = "no stream kernel for this ring degree";
        return false;
    }
    if (packed_rows < 1 || block_cols < 1 || packed_rows * block_cols > n || w.k <= 0 || w.n <= 0 || jb < 0) {
        err = "invalid packed stream geometry for GPU chain_inputs";
        return false;
    }
    if ((uint64_t) packed_rows * (uint64_t) w.n > 0xFFFFFFFFull || (uint64_t) (jb + 1) * (uint64_t) n > 0xFFFFFFFFull) {
        err = "packed stream dimensions exceed 32-bit shader flat index";
        return false;
    }
    const size_t k_tiles = ((size_t) w.k + (size_t) block_cols - 1) / (size_t) block_cols;
    if (a_specs.size() != k_tiles * 2 * (size_t) n) {
        err = "packed a_specs length mismatch";
        return false;
    }
    if (preempt_point) preempt_point();
    tables * t = ring_tables(n, err);
    if (!t || !upload_aspecs(t, a_specs, err)) return false;
    const size_t words = (size_t) n * n;
    const bool do_tr = stream_dev_has_transpose(dev);
    if (!ensure(dev, t->s, t->s_bytes, 2 * 8 * words, err) ||
        (do_tr && !ensure(dev, t->s2, t->s2_bytes, 2 * 8 * words, err)) ||
        !ensure(dev, t->o, t->o_bytes, 8 * words, err)) return false;
    stream_buf * s_col = do_tr ? t->s2.get() : t->s.get();
    const auto pw = device_weight(w, err);
    if (!pw) return false;
    const uint32_t geometry = (packed_rows == 1 && block_cols == n)
        ? 0u
        : (((uint32_t) block_cols << 2) | ((uint32_t) packed_rows << 16));
    const uint32_t mode = geometry | (pw->wide ? 2u : 0u) | (pw->ternary2 ? 1u : 0u);
    const size_t f_bytes = 8 * (size_t) w.n * (size_t) n;
    const bool f_fits_idx = (uint64_t) w.n * (uint64_t) n <= 0xFFFFFFFFull;
    const bool persistent_f = runs == 1 && f_fits_idx && fcache && fcache->budget_bytes >= f_bytes &&
                              f_bytes <= COLSPEC_CACHE_MAX_ENTRY_BYTES && (packed_rows > 1 || w.dev != nullptr);
    const bool scratch_f = !persistent_f && runs == 1 && packed_rows > 1 && f_fits_idx && f_bytes <= COLSPEC_MAX_BYTES;
    const bool use_f = persistent_f || scratch_f;

    stream_buf * f_buf = nullptr;
    f_cache_state::key ckey{};
    bool inserted_cache = false;
    std::vector<stream_step> steps;

    if (persistent_f) {
        fcache->sweep_expired();
        ckey = f_cache_state::key{pw->id, n, (uint32_t) block_cols, 0u, t->aspec_hash};
        auto it = fcache->entries.find(ckey);
        if (it != fcache->entries.end() && it->second.valid && !it->second.owner.expired()) {
            it->second.last_used = ++fcache->clock;
            f_buf = it->second.buf.get();
            ++f_cache_hits;
        } else {
            fcache->trim_for(f_bytes);
            buf_ptr nb(stream_buf_new(dev, f_bytes, err));
            if (!nb) return false;
            f_buf = nb.get();
            f_cache_state::entry ent;
            ent.owner = pw;
            ent.buf = std::move(nb);
            ent.bytes = f_bytes;
            ent.last_used = ++fcache->clock;
            ent.valid = false;
            fcache->put(ckey, std::move(ent));
            inserted_cache = true;
            ++f_cache_misses;
            for (uint32_t c0 = 0; c0 < (uint32_t) w.n; c0 += MAX_GROUPS) {
                stream_step st;
                st.k = SK_COL;
                st.bufs = {t->tab.get(), s_col, pw->w.get(), t->aspec.get(), f_buf};
                const uint32_t push[4] = {c0, (uint32_t) w.n, (uint32_t) w.k, mode | (OP_COLSPEC << 30)};
                std::copy(push, push + 4, st.push);
                st.gx = std::min<uint32_t>(MAX_GROUPS, (uint32_t) w.n - c0);
                steps.push_back(std::move(st));
            }
        }
    } else if (scratch_f) {
        const tables::f_key key{pw, t->aspec_gen, mode};
        if (!t->f_valid || !(t->f_for == key)) {
            t->f_valid = false;
            if (!ensure(dev, t->f, t->f_bytes, f_bytes, err)) return false;
            for (uint32_t c0 = 0; c0 < (uint32_t) w.n; c0 += MAX_GROUPS) {
                stream_step st;
                st.k = SK_COL;
                st.bufs = {t->tab.get(), s_col, pw->w.get(), t->aspec.get(), t->f.get()};
                const uint32_t push[4] = {c0, (uint32_t) w.n, (uint32_t) w.k, mode | (OP_COLSPEC << 30)};
                std::copy(push, push + 4, st.push);
                st.gx = std::min<uint32_t>(MAX_GROUPS, (uint32_t) w.n - c0);
                steps.push_back(std::move(st));
            }
            t->f_for = key;
            t->f_valid = true;
        }
        f_buf = t->f.get();
    } else {
        if (!t->f && !ensure(dev, t->f, t->f_bytes, 8, err)) return false;
        f_buf = t->f.get();
    }
    {
        stream_step col, tr0, tr1, dft, outk;
        col.k = SK_COL;
        col.bufs = {t->tab.get(), s_col, pw->w.get(), t->aspec.get(), f_buf};
        const uint32_t push[4] = {(uint32_t) jb, (uint32_t) w.n, (uint32_t) w.k, mode | ((use_f ? OP_FROM_F : OP_DIRECT) << 30)};
        std::copy(push, push + 4, col.push);
        col.gx = (uint32_t) n;
        if (do_tr) {
            tr0.k = SK_TRANSPOSE;
            tr0.bufs = {t->s2.get(), t->s.get(), t->o.get()};
            tr0.push[0] = (uint32_t) n;
            tr0.push[1] = (uint32_t) (n / 32);
            tr0.push[2] = 0u;
            tr0.gx = (uint32_t) (n / 32);
            tr0.gy = 2u * (uint32_t) (n / 32);
            tr1 = tr0;
            tr1.push[2] = 1u;
        }
        dft.k = SK_DFT;
        dft.bufs = {t->tab.get(), t->s.get()};
        dft.gx = 2 * (uint32_t) n;
        outk.k = SK_OUT;
        outk.bufs = {t->tab.get(), s_col, t->o.get()};
        outk.gx = (uint32_t) n;
        steps.push_back(std::move(col));
        if (do_tr) steps.push_back(std::move(tr0));
        steps.push_back(std::move(dft));
        if (do_tr) steps.push_back(std::move(tr1));
        steps.push_back(std::move(outk));
    }
    const size_t half = words / 2;
    std::vector<uint64_t> previous[2];
    int attempt;
    for (attempt = 1;; ++attempt) {
        out[0].resize(half);
        out[1].resize(half);
        if (!stream_run(dev, n, steps, {{t->o.get(), 0, out[0].data(), 8 * half}, {t->o.get(), 8 * half, out[1].data(), 8 * half}}, &kernel_ms, err)) {
            t->f_valid = false;
            if (inserted_cache) {
                auto it = fcache->entries.find(ckey);
                if (it != fcache->entries.end()) {
                    fcache->total_bytes -= it->second.bytes;
                    fcache->entries.erase(it);
                }
            }
            return false;
        }
        if (attempt <= fault_runs) {
            const size_t at = (size_t) attempt * 4099 % words;
            out[at / half][at % half] ^= 1;
        }
        if (attempt >= runs && (runs == 1 || (out[0] == previous[0] && out[1] == previous[1]))) break;
        if (attempt == 8) {
            err = "the device returned different results for 8 runs of one block";
            return false;
        }
        previous[0].swap(out[0]);
        previous[1].swap(out[1]);
    }
    if (inserted_cache) {
        auto it = fcache->entries.find(ckey);
        if (it != fcache->entries.end()) it->second.valid = true;
    }
    if (attempt > runs) ++recomputed;
    return true;
}

bool stream_gpu::pack_blocks_gpu(int n, int z_bits, int ell,
                                 const std::vector<uint64_t> & a_specs, const stream_weight & w,
                                 int packed_rows, int block_cols,
                                 const uint64_t * ksk_a_hat, const uint64_t * key_slots,
                                 const std::vector<int> & jbs, bool want_masks,
                                 std::vector<uint64_t> & out_blocks,
                                 std::vector<uint64_t> * a1_blocks, std::vector<uint64_t> * a2_blocks,
                                 std::string & err) {
    return pack_range(0, jbs.size(), n, z_bits, ell, a_specs, w, packed_rows, block_cols,
                      ksk_a_hat, key_slots, jbs, want_masks, out_blocks, a1_blocks, a2_blocks, err);
}

// A lone projection on a small model exposes only 2-12 independent Horner
// chains. Place several DFT results side by side before launching the chains.
// Never cross a KSK, window, or verification boundary.
bool stream_gpu::pack_window(const stream_params & p, const std::vector<std::vector<uint64_t>> & specs,
                             const uint64_t * a, const uint64_t * keys, std::vector<stream_packed_job> & jobs) {
    if (p.n != 2048 || runs != 1 || fault_runs || specs.size() != jobs.size() || jobs.size() < 2) return false;
    size_t total = 0;
    for (const auto & j : jobs) {
        if (j.want_masks || j.packed_rows != 1 || j.out.empty() || j.out.size() % p.n) return false;
        total += j.out.size() / p.n;
    }
    if (total > 16) return false;
    size_t offset = 0;
    std::vector<uint64_t> all;
    std::string err;
    for (size_t i = 0; i < jobs.size(); ++i) {
        auto & j = jobs[i];
        std::vector<int> ids(j.out.size() / p.n);
        for (size_t b = 0; b < ids.size(); ++b) ids[b] = (int) b;
        if (!pack_range(offset, total, p.n, p.z_bits, p.ell, specs[i], j.w, 1, (int) j.block_cols,
                        a, keys, ids, false, all, nullptr, nullptr, err)) return false;
        offset += ids.size();
    }
    if (all.size() != total * p.n) return false;
    offset = 0;
    for (auto & j : jobs) {
        std::copy_n(all.data() + offset, j.out.size(), j.out.data());
        offset += j.out.size();
    }
    return true;
}

bool stream_gpu::local_adjoint(const digest & seed, uint64_t layer, const stream_weight & w,
                                 const std::vector<uint64_t> & probes, std::vector<uint64_t> & answers,
                                 std::vector<uint64_t> & m1, std::vector<uint64_t> & m2, std::string & err) {
    const auto p = stream_params::everyday80();
    if (w.n <= 0 || w.n > 16 * p.n || w.k <= 0 || !w.w8 || w.w16 || p.n != 2048 || p.ell != 8 ||
        preempt_point || !supports_pack_blocks_gpu(p.n)) {
        err = "unsupported local adjoint geometry";
        return false;
    }
    const size_t count = ((size_t) w.n + p.n - 1) / p.n;
    if (probes.size() != 2 * count * p.n) {
        err = "unexpected probe length";
        return false;
    }
    std::vector<uint64_t> specs, a, zero(p.n * p.ell, 0);
    stream_r1_spectra(p, seed, layer, w.k, specs, a);
    std::vector<int> ids(count);
    for (size_t i = 0; i < count; ++i) ids[i] = (int) i;
    return pack_range(0, count, p.n, p.z_bits, p.ell, specs, w, 1, p.n, a.data(), zero.data(),
                      ids, true, answers, &m1, &m2, err, &probes);
}

bool stream_gpu::pack_range(size_t offset, size_t total, int n, int z_bits, int ell,
                                 const std::vector<uint64_t> & a_specs, const stream_weight & w,
                                 int packed_rows, int block_cols,
                                 const uint64_t * ksk_a_hat, const uint64_t * key_slots,
                                 const std::vector<int> & jbs, bool want_masks,
                                 std::vector<uint64_t> & out_blocks,
                                 std::vector<uint64_t> * a1_blocks, std::vector<uint64_t> * a2_blocks,
                                 std::string & err, const std::vector<uint64_t> * probes) {
    if (!supports_pack_blocks_gpu(n)) {
        err = "full-GPU Horner chain not supported for this ring degree";
        return false;
    }
    if (jbs.empty() || ell < 1 || ell > 63 || z_bits < 6 || z_bits > 16 || !ksk_a_hat || !key_slots ||
        packed_rows < 1 || block_cols < 1 || packed_rows * block_cols > n || w.k <= 0 || w.n <= 0) {
        err = "invalid arguments for pack_blocks_gpu";
        return false;
    }
    if (want_masks && (!a1_blocks || !a2_blocks)) {
        err = "want_masks requested without a1/a2 output vectors";
        return false;
    }
    const size_t k_tiles = ((size_t) w.k + (size_t) block_cols - 1) / (size_t) block_cols;
    if (a_specs.size() != k_tiles * (size_t) n) {
        err = "native STREAM_Q a_hat length mismatch";
        return false;
    }
    if ((uint64_t) packed_rows * (uint64_t) w.n > 0xFFFFFFFFull ||
        (uint64_t) jbs.size() * (uint64_t) n * (uint64_t) n > 0xFFFFFFFFull) {
        err = "pack_blocks_gpu dimensions exceed 32-bit shader flat index";
        return false;
    }
    for (int jb : jbs) {
        if (jb < 0 || (uint64_t) (jb + 1) * (uint64_t) n > 0xFFFFFFFFull) {
            err = "pack_blocks_gpu block index out of range";
            return false;
        }
    }
    if (preempt_point) {
        const size_t slice = preempt_slice_blocks;
        if (total == jbs.size() && slice > 0 && jbs.size() > slice) {
            const size_t per = (size_t) n;
            out_blocks.resize(jbs.size() * per);
            if (want_masks) {
                a1_blocks->resize(jbs.size() * per);
                a2_blocks->resize(jbs.size() * per);
            }
            std::vector<uint64_t> part, part_a1, part_a2;
            for (size_t b0 = 0; b0 < jbs.size(); b0 += slice) {
                const size_t cnt = std::min(slice, jbs.size() - b0);
                const std::vector<int> sub(jbs.begin() + (ptrdiff_t) b0, jbs.begin() + (ptrdiff_t) (b0 + cnt));
                if (!pack_blocks_gpu(n, z_bits, ell, a_specs, w, packed_rows, block_cols, ksk_a_hat, key_slots, sub, want_masks,
                                     part, want_masks ? &part_a1 : nullptr, want_masks ? &part_a2 : nullptr, err)) {
                    return false;
                }
                std::copy(part.begin(), part.end(), out_blocks.begin() + (ptrdiff_t) (b0 * per));
                if (want_masks) {
                    std::copy(part_a1.begin(), part_a1.end(), a1_blocks->begin() + (ptrdiff_t) (b0 * per));
                    std::copy(part_a2.begin(), part_a2.end(), a2_blocks->begin() + (ptrdiff_t) (b0 * per));
                }
            }
            return true;
        }
        preempt_point();
    }
    tables * t = ring_tables(n, err);
    if (!t) return false;
    if (!t->aspec_q || t->aspec_q_src != a_specs) {
        ++t->aspec_q_gen;
        if (!ensure(dev, t->aspec_q, t->aspec_q_bytes, 8 * a_specs.size(), err) ||
            !stream_buf_write(t->aspec_q.get(), a_specs.data(), 8 * a_specs.size(), err)) {
            t->aspec_q_src.clear();
            return false;
        }
        t->aspec_q_src = a_specs;
        t->aspec_q_hash = hash_aspecs(a_specs);
    }

    const size_t ksk_pairs = (size_t) ell * (size_t) n;
    const size_t ksk_words = 2 * ksk_pairs;
    bool ksk_same = t->ksk_buf && t->ksk_src.size() == ksk_words;
    for (size_t i = 0; ksk_same && i < ksk_pairs; ++i) {
        if (t->ksk_src[2 * i] != ksk_a_hat[i] || t->ksk_src[2 * i + 1] != key_slots[i]) {
            ksk_same = false;
        }
    }
    if (!ksk_same) {
        t->ksk_src.resize(ksk_words);
        for (size_t i = 0; i < ksk_pairs; ++i) {
            t->ksk_src[2 * i]     = ksk_a_hat[i];
            t->ksk_src[2 * i + 1] = key_slots[i];
        }
        if (!ensure(dev, t->ksk_buf, t->ksk_bytes, 8 * ksk_words, err) ||
            !stream_buf_write(t->ksk_buf.get(), t->ksk_src.data(), 8 * ksk_words, err)) {
            t->ksk_src.clear();
            return false;
        }
    }

    const size_t nb = jbs.size();
    const size_t words = (size_t) n * n;
    const size_t out_words = total * (size_t) n;
    const size_t tmp_words = 2 * out_words * (probes ? 2 * ell : 1);
    if (!ensure(dev, t->o, t->o_bytes, total * 8 * words, err) ||
        !ensure(dev, t->chain_tmp, t->chain_tmp_bytes, 8 * tmp_words, err) ||
        !ensure(dev, t->chain_out, t->chain_out_bytes, (probes ? 16 : 8) * out_words, err) ||
        !ensure(dev, t->chain_masks, t->chain_masks_bytes, want_masks ? (2 * total * 8 * (size_t) n) : 8, err)) {
        return false;
    }


    const auto pw = device_weight(w, err);
    if (!pw) return false;
    const uint32_t geometry = (packed_rows == 1 && block_cols == n)
        ? 0u
        : (((uint32_t) block_cols << 2) | ((uint32_t) packed_rows << 16));
    const uint32_t mode = geometry | (pw->wide ? 2u : 0u) | (pw->ternary2 ? 1u : 0u);
    const size_t f_bytes = 8 * (size_t) w.n * (size_t) n;
    const bool f_fits_idx = (uint64_t) w.n * (uint64_t) n <= 0xFFFFFFFFull;
    const bool persistent_f = runs == 1 && f_fits_idx && fcache && fcache->budget_bytes >= f_bytes &&
                              f_bytes <= COLSPEC_CACHE_MAX_ENTRY_BYTES && (packed_rows > 1 || w.dev != nullptr);
    const bool scratch_f = !persistent_f && runs == 1 && packed_rows > 1 && f_fits_idx && f_bytes <= COLSPEC_MAX_BYTES;
    const bool use_f = persistent_f || scratch_f;

    stream_buf * f_buf = nullptr;
    f_cache_state::key ckey{};
    bool inserted_cache = false;
    std::vector<stream_step> steps;
    const uint32_t tiles = (uint32_t) (n / 32);

    auto emit_colspec_t = [&](stream_buf * dst_f) -> bool {
        if (!ensure(dev, t->s2, t->s2_bytes, 8 * words, err)) return false;
        for (uint32_t c0 = 0; c0 < (uint32_t) w.n; c0 += (uint32_t) n) {
            const uint32_t chunk = std::min<uint32_t>((uint32_t) n, (uint32_t) w.n - c0);
            stream_step col, trf;
            col.k = SK_SLOT_COL;
            col.bufs = {t->tab.get(), t->s2.get(), pw->w.get(), t->aspec_q.get()};
            const uint32_t push[4] = {c0, (uint32_t) w.n, (uint32_t) w.k, mode | (OP_COLSPEC << 30)};
            std::copy(push, push + 4, col.push);
            col.gx = chunk;

            trf.k = SK_TRANSPOSE;
            trf.bufs = {t->s2.get(), t->s2.get(), dst_f};
            trf.push[0] = (uint32_t) n | (chunk << 16);
            trf.push[1] = (uint32_t) w.n;
            trf.push[2] = 2u;
            trf.push[3] = c0;
            trf.gx = tiles;
            trf.gy = (chunk + 31u) / 32u;

            steps.push_back(std::move(col));
            steps.push_back(std::move(trf));
        }
        return true;
    };

    if (persistent_f) {
        fcache->sweep_expired();
        ckey = f_cache_state::key{pw->id, n, (uint32_t) block_cols, 1u, t->aspec_q_hash};
        auto it = fcache->entries.find(ckey);
        if (it != fcache->entries.end() && it->second.valid && !it->second.owner.expired()) {
            it->second.last_used = ++fcache->clock;
            f_buf = it->second.buf.get();
            ++f_cache_hits;
        } else {
            fcache->trim_for(f_bytes);
            buf_ptr nb_buf(stream_buf_new(dev, f_bytes, err));
            if (!nb_buf) return false;
            f_buf = nb_buf.get();
            f_cache_state::entry ent;
            ent.owner = pw;
            ent.buf = std::move(nb_buf);
            ent.bytes = f_bytes;
            ent.last_used = ++fcache->clock;
            ent.valid = false;
            fcache->put(ckey, std::move(ent));
            inserted_cache = true;
            ++f_cache_misses;
            if (!emit_colspec_t(f_buf)) return false;
        }
    } else if (scratch_f) {
        const tables::f_key key{pw, t->aspec_q_gen, mode | 0x40000000u};
        if (!t->f_valid || !(t->f_for == key)) {
            t->f_valid = false;
            if (!ensure(dev, t->f, t->f_bytes, f_bytes, err) || !emit_colspec_t(t->f.get())) return false;
            t->f_for = key;
            t->f_valid = true;
        }
        f_buf = t->f.get();
    } else {
        if (!ensure(dev, t->f, t->f_bytes, 8, err)) return false;
        f_buf = t->f.get();
    }

    // Native STREAM_Q slot-domain pre-Horner:
    //   - On F_hat cache hit/miss (use_f): ONE batched SK_SLOT_DFT reads slot-major F_T unit-stride (folding slot
    //     rotation into the pre-twist) and writes K-tiled O directly (ZERO SK_SLOT_COL OP_FROM_F, ZERO SK_TRANSPOSE!).
    //   - Fallback (!use_f, e.g. verify-twice): SK_SLOT_COL (OP_DIRECT) -> 1-limb tr0 (s2->s) -> SK_SLOT_DFT -> K-tiled O.
    if (use_f) {
        bool contiguous = true;
        for (size_t bi = 1; bi < nb; ++bi) {
            if (jbs[bi] != jbs[0] + (int) bi) {
                contiguous = false;
                break;
            }
        }
        if (contiguous && nb <= MAX_GROUPS) {
            const bool tiled_grid = nb > 1 && nb * 16u <= MAX_GROUPS;
            stream_step dft;
            dft.k = SK_SLOT_DFT;
            dft.bufs = {t->tab.get(), f_buf, f_buf, t->o.get()};
            dft.push[0] = (uint32_t) jbs[0];
            dft.push[1] = (uint32_t) w.n;
            dft.push[2] = geometry | 1u | (tiled_grid ? 2u : 0u);
            dft.push[3] = ((uint32_t) offset << 16) | (uint32_t) nb;
            dft.gx = tiled_grid ? ((uint32_t) nb * 16u) : (uint32_t) n;
            dft.gy = tiled_grid ? ((uint32_t) n / 16u) : (uint32_t) nb;
            steps.push_back(std::move(dft));
        } else {
            for (size_t bi = 0; bi < nb; ++bi) {
                stream_step dft;
                dft.k = SK_SLOT_DFT;
                dft.bufs = {t->tab.get(), f_buf, f_buf, t->o.get()};
                dft.push[0] = (uint32_t) jbs[bi];
                dft.push[1] = (uint32_t) w.n;
                dft.push[2] = geometry | 1u;
                dft.push[3] = ((uint32_t) (bi + offset) << 16) | 1u;
                dft.gx = (uint32_t) n;
                dft.gy = 1u;
                steps.push_back(std::move(dft));
            }
        }
    } else {
        if (!ensure(dev, t->s, t->s_bytes, 8 * words, err) ||
            !ensure(dev, t->s2, t->s2_bytes, 8 * words, err)) {
            return false;
        }
        stream_step tr0;
        tr0.k = SK_TRANSPOSE;
        tr0.bufs = {t->s2.get(), t->s.get(), t->o.get()};
        tr0.push[0] = (uint32_t) n;
        tr0.push[1] = tiles;
        tr0.push[2] = 0u;
        tr0.push[3] = 0u;
        tr0.gx = tiles;
        tr0.gy = tiles;
        for (size_t bi = 0; bi < nb; ++bi) {
            stream_step col, dft;
            col.k = SK_SLOT_COL;
            col.bufs = {t->tab.get(), t->s2.get(), pw->w.get(), t->aspec_q.get()};
            const uint32_t cpush[4] = {(uint32_t) jbs[bi], (uint32_t) w.n, (uint32_t) w.k, mode | (OP_DIRECT << 30)};
            std::copy(cpush, cpush + 4, col.push);
            col.gx = (uint32_t) n;
            dft.k = SK_SLOT_DFT;
            dft.bufs = {t->tab.get(), t->s.get(), f_buf, t->o.get()};
            dft.push[0] = (uint32_t) jbs[bi];
            dft.push[1] = (uint32_t) w.n;
            dft.push[2] = geometry;
            dft.push[3] = ((uint32_t) (bi + offset) << 16) | 1u;
            dft.gx = (uint32_t) n;
            dft.gy = 1u;
            steps.push_back(std::move(col));
            steps.push_back(tr0);
            steps.push_back(std::move(dft));
        }
    }

    if (offset + nb < total) {
        // Synchronous dispatch keeps earlier O ranges alive while weights change.
        if (!stream_run(dev, n, steps, {}, &kernel_ms, err)) {
            t->f_valid = false;
            return false;
        }
        if (inserted_cache) {
            auto it = fcache->entries.find(ckey);
            if (it != fcache->entries.end()) it->second.valid = true;
        }
        return true;
    }

    // Full-GPU Horner chains across all 2 * total chains in parallel, then combine + INTT into 16 KB/block output.
    {
        stream_step ch_step, fin_step;
        ch_step.k = probes ? SK_R1_ADJOINT : SK_CHAIN_PACK;
        ch_step.bufs = {t->tab.get(), t->o.get(), t->ksk_buf.get(), t->chain_tmp.get(), t->chain_out.get(), t->chain_masks.get()};
        ch_step.push[0] = want_masks ? 2u : 0u;
        ch_step.push[1] = (uint32_t) total;
        ch_step.push[2] = (uint32_t) z_bits;
        ch_step.push[3] = (uint32_t) ell;
        ch_step.gx = 2u * (uint32_t) total;

        fin_step.k = SK_CHAIN_PACK;
        fin_step.bufs = ch_step.bufs;
        fin_step.push[0] = 1u;
        fin_step.push[1] = (uint32_t) total;
        fin_step.push[2] = (uint32_t) z_bits;
        fin_step.push[3] = (uint32_t) ell;
        fin_step.gx = (uint32_t) total;

        steps.push_back(std::move(ch_step));
        if (!probes) steps.push_back(std::move(fin_step));
    }

    const size_t result_words = probes ? tmp_words : out_words;
    std::vector<uint64_t> prev_out, prev_a1, prev_a2;
    int attempt;
    for (attempt = 1;; ++attempt) {
        // A successful adjoint dispatch clears the device buffers after readback.
        if (probes && !stream_buf_write(t->chain_out.get(), probes->data(), 8 * probes->size(), err)) return false;
        out_blocks.resize(result_words);
        std::vector<stream_read> reads;
        reads.push_back({probes ? t->chain_tmp.get() : t->chain_out.get(), 0, out_blocks.data(), 8 * result_words});
        if (want_masks) {
            a1_blocks->resize(out_words);
            a2_blocks->resize(out_words);
            reads.push_back({t->chain_masks.get(), 0, a1_blocks->data(), 8 * out_words});
            reads.push_back({t->chain_masks.get(), 8 * out_words, a2_blocks->data(), 8 * out_words});
        }
        if (!stream_run(dev, n, steps, reads, &kernel_ms, err)) {
            t->f_valid = false;
            if (inserted_cache) {
                auto it = fcache->entries.find(ckey);
                if (it != fcache->entries.end()) {
                    fcache->total_bytes -= it->second.bytes;
                    fcache->entries.erase(it);
                }
            }
            return false;
        }
        if (attempt <= fault_runs) {
            out_blocks[(size_t) attempt * 4099 % out_words] ^= 1;
        }
        const bool match = runs == 1 || (out_blocks == prev_out && (!want_masks || (*a1_blocks == prev_a1 && *a2_blocks == prev_a2)));
        if (attempt >= runs && match) break;
        if (attempt == 8) {
            err = "the device returned different results for 8 runs of a packed GPU batch";
            return false;
        }
        prev_out.swap(out_blocks);
        if (want_masks) {
            prev_a1.swap(*a1_blocks);
            prev_a2.swap(*a2_blocks);
        }
    }
    if (inserted_cache) {
        auto it = fcache->entries.find(ckey);
        if (it != fcache->entries.end()) it->second.valid = true;
    }
    if (attempt > runs) ++recomputed;
    return true;
}

bool stream_gpu::scan(const stream_weight & w, const int64_t * b, size_t rows, std::vector<uint64_t> & out, std::string & err) {
    constexpr int MAX_PLANES = 8;
    const bool wide = w.w16 != nullptr;
    const bool has_data = w.w8 || w.w16 || (w.trits2 && w.trit_scales && (w.k % R) == 0);
    if (!has_data || w.k <= 0 || w.n <= 0 || rows == 0 ||
        (!wide && (uint64_t) w.k * 128 * 127 >= (1ull << 31)) ||
        (wide && (uint64_t) w.k > (1ull << 30))) {
        err = "stream scan: unsupported weight";
        return false;
    }
    const size_t total = rows * (size_t) w.k, k4 = (size_t) ((w.k + 3) / 4);
    int64_t min_v = 0, max_v = 0;
    for (size_t i = 0; i < total; ++i) {
        const int64_t v = b[i];
        const uint64_t mag = v < 0 ? (uint64_t) (-(v + 1)) + 1 : (uint64_t) v;
        if (mag > STREAM_Q / 2) {
            err = "stream scan: entry outside [-q/2, q/2]";
            return false;
        }
        if (v < min_v) min_v = v;
        if (v > max_v) max_v = v;
    }
    // step(x) = (x - (((x + 128) & 255) - 128)) >> 8 is monotone in x, so min_v and max_v determine exact plane count.
    int planes = 0;
    int64_t lo = min_v, hi = max_v;
    while (lo != 0 || hi != 0) {
        if (planes == MAX_PLANES) {
            err = "stream scan: |b| needs more than eight digit planes";
            return false;
        }
        const int64_t d_lo = ((lo + 128) & 255) - 128;
        const int64_t d_hi = ((hi + 128) & 255) - 128;
        lo = (lo - d_lo) >> 8;
        hi = (hi - d_hi) >> 8;
        ++planes;
    }
    if (planes == 0) planes = 1;
    const size_t plane_stride = rows * k4;
    std::vector<uint32_t> bp((size_t) planes * plane_stride, 0);
    for (size_t r = 0; r < rows; ++r) {
        const int64_t * row_in = b + r * (size_t) w.k;
        const size_t row_out = r * k4;
        for (size_t kk4 = 0; kk4 < k4; ++kk4) {
            const int64_t base = (int64_t) kk4 * 4;
            int64_t x0 = row_in[base];
            int64_t x1 = base + 1 < w.k ? row_in[base + 1] : 0;
            int64_t x2 = base + 2 < w.k ? row_in[base + 2] : 0;
            int64_t x3 = base + 3 < w.k ? row_in[base + 3] : 0;
            for (int u = 0; u < planes; ++u) {
                const int64_t d0 = ((x0 + 128) & 255) - 128;
                const int64_t d1 = ((x1 + 128) & 255) - 128;
                const int64_t d2 = ((x2 + 128) & 255) - 128;
                const int64_t d3 = ((x3 + 128) & 255) - 128;
                x0 = (x0 - d0) >> 8;
                x1 = (x1 - d1) >> 8;
                x2 = (x2 - d2) >> 8;
                x3 = (x3 - d3) >> 8;
                bp[(size_t) u * plane_stride + row_out + kk4] =
                    ((uint32_t) d0 & 255u) | (((uint32_t) d1 & 255u) << 8) |
                    (((uint32_t) d2 & 255u) << 16) | (((uint32_t) d3 & 255u) << 24);
            }
            GGML_ASSERT(x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0);
        }
    }
    const auto pw = device_weight(w, err);
    if (!pw) return false;
    auto & cache = rings[0];
    if (!cache) cache = std::make_unique<tables>();
    const size_t bin_bytes = 4 * bp.size();
    const size_t y_bytes = 8 * rows * (size_t) w.n;
    if (!ensure(dev, cache->scan_bin, cache->scan_bin_bytes, bin_bytes, err) ||
        !ensure(dev, cache->scan_y, cache->scan_y_bytes, y_bytes, err) ||
        !stream_buf_write(cache->scan_bin.get(), bp.data(), bin_bytes, err)) {
        return false;
    }
    const uint32_t weight_flags = (pw->wide ? 0x80u : 0u) | (pw->ternary2 ? 0x40u : 0u);
    const bool use_wmma = !pw->wide && stream_dev_has_wmma_i8(dev);
    std::vector<stream_step> steps;
    if (use_wmma) {
        const bool small_m = rows <= 2;
        const size_t rows_per_wg = small_m ? 2 : 8;
        const size_t rows_per_dispatch = small_m ? 2 : 64;
        const stream_kernel sk = small_m ? SK_SCAN_WMMA16 : SK_SCAN_WMMA64;
        for (size_t r0 = 0; r0 < rows; r0 += rows_per_dispatch) {
            const size_t cnt = std::min(rows_per_dispatch, rows - r0);
            stream_step st;
            st.k = sk;
            st.bufs = {pw->w.get(), cache->scan_bin.get(), cache->scan_y.get()};
            const uint32_t push[4] = {(uint32_t) rows, (uint32_t) k4, (uint32_t) w.n, (uint32_t) planes | weight_flags | (uint32_t) (r0 << 8)};
            std::copy(push, push + 4, st.push);
            st.gx = (uint32_t) ((w.n + 63) / 64);
            st.gy = (uint32_t) ((cnt + rows_per_wg - 1) / rows_per_wg);
            steps.push_back(std::move(st));
        }
    } else {
        constexpr size_t ROWS_PER_DISPATCH = 32;
        for (size_t r0 = 0; r0 < rows; r0 += ROWS_PER_DISPATCH) {
            const size_t cnt = std::min(ROWS_PER_DISPATCH, rows - r0);
            stream_step st;
            st.k = SK_SCAN;
            st.bufs = {pw->w.get(), cache->scan_bin.get(), cache->scan_y.get()};
            const uint32_t push[4] = {(uint32_t) rows, (uint32_t) k4, (uint32_t) w.n, (uint32_t) planes | weight_flags | (uint32_t) (r0 << 8)};
            std::copy(push, push + 4, st.push);
            st.gx = (uint32_t) ((w.n + 63) / 64);
            st.gy = (uint32_t) ((cnt + 3) / 4);
            steps.push_back(std::move(st));
        }
    }
    out.resize(rows * (size_t) w.n);
    return stream_run(dev, 0, steps, {{cache->scan_y.get(), 0, out.data(), y_bytes}}, &kernel_ms, err);
}

} // namespace dpw
