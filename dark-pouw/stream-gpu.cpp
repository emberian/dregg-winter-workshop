// GPU engine of the StreamReinsPIRe server (see stream-gpu.h).
#include "stream-gpu.h"
#include "ggml.h"

#include <algorithm>
#include <cstdlib>
#include <cstring>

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
// Device bytes the column polynomials of one packed matrix may take; a larger matrix computes each block directly.
constexpr size_t COLSPEC_MAX_BYTES = (size_t) 256 << 20;

uint64_t mulm(uint64_t a, uint64_t b, uint64_t m) { return (uint64_t) ((u128) a * b % m); }
uint64_t powm(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    for (; e; e >>= 1, b = mulm(b, b, m)) if (e & 1) r = mulm(r, b, m);
    return r;
}

} // namespace

struct stream_gpu::tables {
    int n = 0, bits = 0;
    buf_ptr tab, aspec, s, o;
    size_t aspec_bytes = 0;
    std::vector<uint64_t> aspec_src; // cached host copy of last uploaded a_specs
    uint64_t aspec_gen = 0;          // bumped on every a_specs upload
    // Row slot 0 mask polynomials of every column of one packed matrix (OP_COLSPEC), for the blocks of that matrix
    // under the same a_specs: f[col n + i] mod q.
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
    // Reusable scratch for scan() stored in rings[0].
    buf_ptr scan_bin, scan_y;
    size_t scan_bin_bytes = 0, scan_y_bytes = 0;
};

struct stream_gpu::packed {
    buf_ptr w;
    int64_t k = 0, n = 0;
    bool wide = false;
};

std::unique_ptr<stream_gpu> stream_gpu::open(gpu_ctx * ctx, std::string & err, bool verify_twice) {
    stream_dev * d = stream_dev_open(ctx, err);
    if (!d) return nullptr;
    std::unique_ptr<stream_gpu> g(new stream_gpu());
    g->dev = d;
    g->runs = std::max(1, stream_dev_block_runs(d));
    if (verify_twice) g->runs = std::max(g->runs, 2);
    if (const char * v = getenv("DPW_STREAM_VERIFY_TWICE"); v && atoi(v) > 0) g->runs = std::max(g->runs, 2);
    if (const char * v = getenv("DPW_STREAM_FAULT_RUNS")) g->fault_runs = atoi(v);
    return g;
}

stream_gpu::~stream_gpu() {
    rings.clear();
    stream_dev_close(dev);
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
    pows[0] = 1;
    for (int i = 1; i < 2 * n; ++i) pows[i] = mulm(pows[i - 1], psi, P);
    auto pair = [&](uint64_t w) {
        tab.push_back(w);
        tab.push_back((uint64_t) (((u128) w << 64) / P));
    };
    for (int i = 0; i < 2 * n; ++i) pair(pows[i]);
    const uint64_t n_inv = powm((uint64_t) n, P - 2, P);
    for (int i = 0; i < n; ++i) pair(mulm(n_inv, pows[(2 * n - i) % (2 * n)], P));
    int inv5 = 1;
    while (inv5 * 5 % (2 * n) != 1) inv5 += 2;
    for (int k = 0, h = 1; k < n / 2; ++k, h = (int) ((int64_t) h * inv5 % (2 * n))) tab.push_back((uint64_t) h);
    tab.push_back(powm((uint64_t) n, STREAM_Q - 2, STREAM_Q));
    t->tab.reset(stream_buf_new(dev, 8 * tab.size(), err));
    if (!t->tab || !stream_buf_write(t->tab.get(), tab.data(), 8 * tab.size(), err)) return nullptr;
    slot = std::move(t);
    return slot.get();
}

std::shared_ptr<stream_gpu::packed> stream_gpu::device_weight(const stream_weight & w, std::string & err) {
    if (w.dev && *w.dev) return std::static_pointer_cast<packed>(*w.dev);
    auto p = std::make_shared<packed>();
    p->k = w.k;
    p->n = w.n;
    p->wide = w.w16 != nullptr;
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
    tables * t = ring_tables(n, err);
    if (!t) return false;
    // Skip redundant bit-reversal and upload across blocks of the same layer when a_specs is unchanged.
    const size_t words = (size_t) n * n;
    if (!t->aspec || t->aspec_src != a_specs) {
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
    }
    // S holds the aux spectra of both limbs, [limb][slot][column].
    if (!t->s) t->s.reset(stream_buf_new(dev, 2 * 8 * words, err));
    if (!t->o) t->o.reset(stream_buf_new(dev, 8 * words, err));
    if (!t->s || !t->o) return false;
    const auto pw = device_weight(w, err);
    if (!pw) return false;
    const uint32_t geometry = (packed_rows == 1 && block_cols == n)
        ? 0u
        : (((uint32_t) block_cols << 2) | ((uint32_t) packed_rows << 16));
    const uint32_t mode = geometry | (pw->wide ? 2u : 0u);
    // Every row slot of a column is a rotation of its row slot 0 polynomial, so with packed rows the column polynomials
    // are made once per matrix (and a_specs) and each block rotates them out. A device that needs two agreeing runs per
    // block computes everything a block depends on inside each run (OP_DIRECT), so that the agreement covers it.
    const size_t f_bytes = 8 * (size_t) w.n * (size_t) n;
    const bool use_f = packed_rows > 1 && runs == 1 && f_bytes <= COLSPEC_MAX_BYTES && (uint64_t) w.n * (uint64_t) n <= 0xFFFFFFFFull;
    std::vector<stream_step> steps;
    if (use_f) {
        const tables::f_key key{pw, t->aspec_gen, mode};
        if (!t->f_valid || !(t->f_for == key)) {
            t->f_valid = false;
            if (!ensure(dev, t->f, t->f_bytes, f_bytes, err)) return false;
            for (uint32_t c0 = 0; c0 < (uint32_t) w.n; c0 += MAX_GROUPS) {
                stream_step st;
                st.k = SK_COL;
                st.bufs = {t->tab.get(), t->s.get(), pw->w.get(), t->aspec.get(), t->f.get()};
                const uint32_t push[4] = {c0, (uint32_t) w.n, (uint32_t) w.k, mode | (OP_COLSPEC << 30)};
                std::copy(push, push + 4, st.push);
                st.gx = std::min<uint32_t>(MAX_GROUPS, (uint32_t) w.n - c0);
                steps.push_back(std::move(st));
            }
            t->f_for = key;
            t->f_valid = true; // made by the submission below, before any block reads it
        }
    } else if (!t->f && !ensure(dev, t->f, t->f_bytes, 8, err)) {
        return false; // bound but unread by OP_DIRECT
    }
    {
        stream_step col, dft, outk;
        col.k = SK_COL;
        col.bufs = {t->tab.get(), t->s.get(), pw->w.get(), t->aspec.get(), t->f.get()};
        const uint32_t push[4] = {(uint32_t) jb, (uint32_t) w.n, (uint32_t) w.k, mode | ((use_f ? OP_FROM_F : OP_DIRECT) << 30)};
        std::copy(push, push + 4, col.push);
        col.gx = (uint32_t) n;
        dft.k = SK_DFT;
        dft.bufs = {t->tab.get(), t->s.get()};
        dft.gx = 2 * (uint32_t) n;
        outk.k = SK_OUT;
        outk.bufs = {t->tab.get(), t->s.get(), t->o.get()};
        outk.gx = (uint32_t) n;
        steps.push_back(std::move(col));
        steps.push_back(std::move(dft));
        steps.push_back(std::move(outk));
    }
    // the device repeats the block until two runs agree (runs); a run that differs from the one before is never returned
    // W+ is the first half of O, W- the second.
    const size_t half = words / 2;
    std::vector<uint64_t> previous[2];
    int attempt;
    for (attempt = 1;; ++attempt) {
        out[0].resize(half);
        out[1].resize(half);
        if (!stream_run(dev, n, steps, {{t->o.get(), 0, out[0].data(), 8 * half}, {t->o.get(), 8 * half, out[1].data(), 8 * half}}, &kernel_ms, err)) {
            t->f_valid = false;
            return false;
        }
        if (attempt <= fault_runs) { // each wrong run in another word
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
    if (attempt > runs) ++recomputed;
    return true;
}

bool stream_gpu::scan(const stream_weight & w, const int64_t * b, size_t rows, std::vector<uint64_t> & out, std::string & err) {
    constexpr int MAX_PLANES = 8;
    constexpr size_t ROWS_PER_DISPATCH = 32;
    const bool wide = w.w16 != nullptr;
    if ((!w.w8 && !w.w16) || w.k <= 0 || w.n <= 0 || rows == 0 ||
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
    const uint32_t wide_flag = pw->wide ? 0x80u : 0u;
    std::vector<stream_step> steps;
    for (size_t r0 = 0; r0 < rows; r0 += ROWS_PER_DISPATCH) {
        const size_t cnt = std::min(ROWS_PER_DISPATCH, rows - r0);
        stream_step st;
        st.k = SK_SCAN;
        st.bufs = {pw->w.get(), cache->scan_bin.get(), cache->scan_y.get()};
        const uint32_t push[4] = {(uint32_t) rows, (uint32_t) k4, (uint32_t) w.n, (uint32_t) planes | wide_flag | (uint32_t) (r0 << 8)};
        std::copy(push, push + 4, st.push);
        st.gx = (uint32_t) ((w.n + 63) / 64);
        st.gy = (uint32_t) ((cnt + 3) / 4);
        steps.push_back(std::move(st));
    }
    out.resize(rows * (size_t) w.n);
    return stream_run(dev, 0, steps, {{cache->scan_y.get(), 0, out.data(), y_bytes}}, &kernel_ms, err);
}

} // namespace dpw
