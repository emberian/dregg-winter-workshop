// StreamReinsPIRe-PTQ1 and split-miner tests: exact recovery against the integer product, rejection of tampered answers
// and queries before any secret-key read, one use of a (row, layer) pair, the GPU limb scan against the CPU product,
// and the wire packing.
//   llama-dark-pouw-test-stream [--profiles]   (--profiles also runs one block at the production ring degrees)
//   llama-dark-pouw-test-stream --soak <blocks> [alone]
//       (the GPU block engine over many blocks, beside the scans of the query path or alone on the GPU)

#include "dpw-split.h"
#ifdef DPW_HAVE_GPU
#include "stream-gpu.h"
#endif

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <random>
#include <thread>

using namespace dpw;

static int failures = 0;
#define CHECK(c)                                                      \
    do {                                                              \
        if (!(c)) {                                                   \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); \
            ++failures;                                               \
        }                                                             \
    } while (0)

static digest dig_of(uint8_t v) {
    digest d{};
    d.fill(v);
    return d;
}

static zc_weight random_weight(int64_t k, int64_t n, int amp, std::mt19937_64 & rng) {
    zc_weight w;
    w.k = k;
    w.n = n;
    w.w.resize((size_t) (k * n));
    for (auto & v : w.w) v = (int8_t) ((int) (rng() % (2 * amp + 1)) - amp);
    return w;
}

static std::vector<uint64_t> answer(const zc_weight & w, const std::vector<uint64_t> & b, size_t rows, const stream_params & p,
                                    const std::vector<uint64_t> & pack) {
    std::vector<int64_t> bc(b.size());
    for (size_t i = 0; i < b.size(); ++i) bc[i] = b[i] > STREAM_Q / 2 ? (int64_t) b[i] - (int64_t) STREAM_Q : (int64_t) b[i];
    std::vector<__int128> y;
    exact_scan_cpu(bc.data(), rows, w, y);
    const size_t width = (size_t) p.blocks(w.n) * p.n;
    std::vector<uint64_t> out = pack;
    for (size_t t = 0; t < rows; ++t) {
        for (int64_t c = 0; c < w.n; ++c) {
            __int128 r = y[t * w.n + c] % (__int128) STREAM_Q;
            if (r < 0) r += STREAM_Q;
            out[t * width + c] = (out[t * width + c] + (uint64_t) r) % STREAM_Q;
        }
    }
    return out;
}

static void protocol(const stream_params & p, int64_t k, int64_t n0, int64_t n1, size_t rows, bool tamper) {
    std::mt19937_64 rng(1234 + p.n + k);
    const digest seed = dig_of(7);
    const zc_weight w[2] = {random_weight(k, n0, 90, rng), random_weight(k, n1, 90, rng)};
    stream_sketch sk[2];
    // sibling weights over one query share the layer id and Delta
    uint32_t bits = 4;
    for (int i = 0; i < 2; ++i) {
        CHECK(stream_derive(p, seed, 11, w[i], rows, 4, sk[i].lp));
        bits = std::max(bits, sk[i].lp.delta_bits);
    }
    std::vector<stream_sketch_job> sj;
    for (int i = 0; i < 2; ++i) {
        CHECK(stream_derive(p, seed, 11, w[i], rows, bits, sk[i].lp));
        sj.push_back({&w[i], &sk[i]});
    }
    double t0 = now_ms();
    stream_sketch_build(dig_of(9), sj);
    const double sketch_ms = now_ms() - t0;

    stream_session sess(p, seed, rows, dig_of(5));
    std::vector<const uint64_t *> keys;
    for (size_t t = 0; t < rows; ++t) keys.push_back(sess.upload(t).data());
    std::vector<stream_pack_job> jobs = {{11, &w[0], {}}, {11, &w[1], {}}};
    t0 = now_ms();
    stream_pack(p, seed, keys, jobs);
    const double pack_ms = now_ms() - t0;

    const int amp = (int) std::min<int64_t>(127, sk[0].lp.msg_abs_max / (int64_t) std::max(sk[0].lp.col_l1_max, sk[1].lp.col_l1_max));
    CHECK(amp >= 1);
    std::vector<int8_t> x(rows * (size_t) k);
    for (auto & v : x) v = (int8_t) ((int) (rng() % (2 * amp + 1)) - amp);
    std::vector<uint64_t> b;
    CHECK(sess.encrypt(sk[0].lp, x.data(), rows, b));
    std::vector<uint64_t> again;
    CHECK(!sess.encrypt(sk[0].lp, x.data(), rows, again)); // a (row, layer) pair is used once

    for (int i = 0; i < 2; ++i) {
        const std::vector<uint64_t> bs = answer(w[i], b, rows, p, jobs[i].out);
        stream_settled st;
        const uint64_t before = sess.sk_reads();
        CHECK(sess.verify(sk[i], b, rows, bs, st));
        CHECK(sess.sk_reads() == before); // verification reads no secret
        std::vector<int64_t> got;
        sess.decrypt(st, got);
        std::vector<int64_t> xi(x.begin(), x.end());
        std::vector<__int128> want;
        exact_scan_cpu(xi.data(), rows, w[i], want);
        bool exact = got.size() == want.size();
        for (size_t j = 0; exact && j < got.size(); ++j) exact = got[j] == (int64_t) want[j];
        CHECK(exact);
    }
    if (tamper) {
        const size_t width = (size_t) p.blocks(n0) * p.n;
        const uint64_t before = sess.sk_reads();
        // one flipped bit in any live b* entry (first/last live column of first/last row), a tampered query, a swapped weight
        for (size_t at : {(size_t) 0, (size_t) n0 - 1, (rows - 1) * width, (rows - 1) * width + (size_t) n0 - 1}) {
            stream_sketch copy = sk[0];
            std::vector<uint64_t> bs = answer(w[0], b, rows, p, jobs[0].out);
            bs[at] ^= 1;
            stream_settled st;
            CHECK(!sess.verify(copy, b, rows, bs, st));
            CHECK(copy.retired);
            bs[at] ^= 1;
            CHECK(!sess.verify(copy, b, rows, bs, st)); // one rejection retires the sketch
        }
        stream_sketch copy = sk[0];
        std::vector<uint64_t> b2 = b;
        b2[3] = (b2[3] + 1) % STREAM_Q;
        stream_settled st;
        CHECK(!sess.verify(copy, b, rows, answer(w[0], b2, rows, p, jobs[0].out), st));
        copy = sk[0];
        zc_weight other = w[0];
        other.w[5] = (int8_t) (other.w[5] + 1);
        CHECK(!sess.verify(copy, b, rows, answer(other, b, rows, p, jobs[0].out), st));
        CHECK(sess.sk_reads() == before);
    }
    printf("[run] stream n=%d K=%lld N=%lld,%lld rows=%zu delta_bits=%u sup<=%d: sketch %.0f ms, pack %.0f ms, sketch state %zu B, "
           "ksk %zu B/row, b* %zu B/row\n", p.n, (long long) k, (long long) n0, (long long) n1, rows, bits, amp, sketch_ms, pack_ms,
           sk[0].state_bytes(), p.upload_bytes_per_row(), p.response_row_bytes(n0));
}

// PayWord known answers: H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x) with the legacy 0x01 pad and 24
// rounds. The same three digests are pinned by the Rust `dregg-tab` crate and reproduced by `sol_keccak256`.
static void tab_payword_known_answers() {
    static const char * const want[3] = {
        "f1fa36341892a076343dc72bc718bfc0ff295439be1ae69ae1e6a7d98fbd7c15",
        "829270354d8d822ff30ee240d487307f67197ec9f2d144daf73f39b6ed37ae9d",
        "b8a3c53a127a0aaa0a6cceeac4797ee09cb84ebea29c242a2cbab7b365fb5230",
    };
    const digest tab_id = dig_of(0x11), chain_id = dig_of(0x22), seed = dig_of(0x33);
    for (uint32_t steps = 1; steps <= 3; ++steps) {
        const digest got = tab_payword_iterate(tab_id, chain_id, seed, steps);
        char hex[65];
        for (int i = 0; i < 32; ++i) snprintf(hex + 2 * i, 3, "%02x", got[i]);
        CHECK(!strcmp(hex, want[steps - 1]));
    }

    // A verifier pinned to pay_root = H^3(seed) accepts tick 1 = H^2(seed), then tick 3 = seed, and nothing stale.
    tab_tick_verifier v;
    CHECK(v.init(tab_id, dig_of(0x44), chain_id, tab_payword_iterate(tab_id, chain_id, seed, 3), 3, 7));
    tab_tick_frame f;
    f.tab_id = tab_id;
    f.allowance_id = dig_of(0x44);
    f.tick = 1;
    f.preimage = tab_payword_iterate(tab_id, chain_id, seed, 2);
    uint32_t delta = 0;
    std::string err;
    const auto wire = f.to_wire_bytes();
    CHECK(v.verify_wire_tick(wire.data(), wire.size(), delta, err) && delta == 1);
    CHECK(!v.verify_tick(f, delta, err));
    f.tick = 3;
    f.preimage = seed;
    CHECK(v.verify_tick(f, delta, err) && delta == 2 && v.accrued_payout() == 21);
}

static void scan_parity() {
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (!g) {
        printf("[skip] GPU scan parity: %s\n", err.c_str());
        return;
    }
    std::mt19937_64 rng(99);
    const int64_t k = 1024, n = 384;
    std::vector<uint8_t> blocks((size_t) n * (k / R) * PTQ1_BLOCK_BYTES);
    for (auto & v : blocks) v = (uint8_t) rng();
    for (int L : {1}) {
        tern_weight full;
        tern_weight_from_ptq1(blocks.data(), k, n, L, full);
        std::vector<zc_weight> parts;
        split_weight(tern_weight_kn(full), k, n, 4, 1, parts);
        for (int c = 0; c < 4; ++c) {
            chunk_scan scan(g, full, parts[c], c, 1);
            CHECK(scan.on_gpu());
            const size_t rows = 37;
            std::vector<int64_t> b(rows * (size_t) parts[c].k);
            for (auto & v : b) v = (int64_t) (rng() % STREAM_Q) - (int64_t) (STREAM_Q / 2);
            std::vector<__int128> gpu, cpu;
            CHECK(scan.run(b.data(), rows, gpu, err));
            exact_scan_cpu(b.data(), rows, parts[c], cpu);
            CHECK(gpu == cpu);
        }
    }
    printf("[run] GPU limb scan == CPU product on %s\n", gpu_desc(g).c_str());
    gpu_free(g);
#else
    printf("[skip] GPU scan parity: no GPU backend\n");
#endif
}

// The GPU engine against the CPU: pack output (b* part) and public masks element for element, and the scan mod q.
static void engine_parity(const stream_params & p, int64_t k, int64_t n0, int64_t n1, size_t rows) {
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (!g) {
        printf("[skip] stream engine parity: %s\n", err.c_str());
        return;
    }
    auto engine = stream_gpu::open(g, err);
    CHECK(engine != nullptr);
    if (!engine) {
        fprintf(stderr, "%s\n", err.c_str());
        gpu_free(g);
        return;
    }
    std::mt19937_64 rng(777 + p.n);
    const digest seed = dig_of(21);
    const zc_weight w = random_weight(k, n0, 127, rng);
    std::vector<int16_t> board((size_t) (k * n1));
    for (auto & v : board) v = (int16_t) ((int) (rng() % 65536) - 32768);
    board[0] = -32768;
    board[1] = 32767;
    std::vector<std::vector<uint64_t>> keys(rows);
    std::vector<const uint64_t *> kp;
    for (auto & key : keys) {
        key.resize((size_t) p.ell * p.n);
        for (auto & v : key) v = rng() % STREAM_Q;
        key[0] = STREAM_Q - 1;
        kp.push_back(key.data());
    }
    auto jobs = [&]() {
        return std::vector<stream_pack_job>{{5, stream_weight(&w), {}}, {6, stream_weight(k, n1, board.data()), {}}};
    };
    auto cpu = jobs(), gpu = jobs();
    stream_pack_stats cs, gs;
    stream_pack(p, seed, kp, cpu, nullptr, &cs);
    stream_pack(p, seed, kp, gpu, engine.get(), &gs);
    CHECK(gs.engine_blocks == gs.blocks && gs.blocks > 0);
    bool equal = true;
    for (size_t j = 0; j < cpu.size(); ++j) equal &= cpu[j].out == gpu[j].out;
    // again with the kernels built
    auto warm = jobs();
    gs = {};
    stream_pack(p, seed, kp, warm, engine.get(), &gs);
    for (size_t j = 0; j < cpu.size(); ++j) equal &= cpu[j].out == warm[j].out;
    CHECK(equal);
    stream_layer lp;
    CHECK(stream_derive(p, seed, 6, stream_weight(k, n1, board.data()), 1, 4, lp));
    stream_prepared pc, pg;
    stream_prepare(p, seed, 6, stream_weight(k, n1, board.data()), pc, nullptr);
    stream_prepare(p, seed, 6, stream_weight(k, n1, board.data()), pg, engine.get());
    CHECK(pc.a1 == pg.a1 && pc.a2 == pg.a2 && pc.steps == pg.steps);
    std::vector<uint64_t> from_prep;
    stream_pack_prepared(pg, kp, from_prep);
    CHECK(from_prep == cpu[1].out);
    // scan
    const size_t srows = 37;
    std::vector<int64_t> b(srows * (size_t) k);
    for (auto & v : b) v = (int64_t) (rng() % STREAM_Q) - (int64_t) (STREAM_Q / 2);
    b[0] = (int64_t) (STREAM_Q / 2);
    b[1] = -(int64_t) (STREAM_Q / 2);
    std::vector<__int128> ref;
    const double t0 = now_ms();
    exact_scan_cpu(b.data(), srows, w, ref);
    const double scan_cpu = now_ms() - t0;
    std::vector<uint64_t> y;
    const double t1 = now_ms();
    CHECK(engine->scan(stream_weight(&w), b.data(), srows, y, err));
    const double scan_gpu = now_ms() - t1;
    bool sequal = y.size() == ref.size();
    for (size_t i = 0; sequal && i < y.size(); ++i) {
        __int128 r = ref[i] % (__int128) STREAM_Q;
        if (r < 0) r += STREAM_Q;
        sequal = y[i] == (uint64_t) r;
    }
    CHECK(sequal);
    printf("[run] GPU engine == CPU (equal == %s) n=%d K=%lld N=%lld,%lld(int16) rows=%zu: pack %zu blocks CPU %.0f ms, GPU %.0f ms "
           "(engine %.0f ms, kernels warm); scan %zu rows CPU %.0f ms, GPU %.0f ms\n", equal && sequal ? "true" : "false", p.n, (long long) k,
           (long long) n0, (long long) n1, rows, cs.blocks, cs.wall_ms, gs.wall_ms, gs.engine_ms, srows, scan_cpu, scan_gpu);
    engine.reset();
    gpu_free(g);
#else
    (void) p;
    (void) k;
    (void) n0;
    (void) n1;
    (void) rows;
    printf("[skip] stream engine parity: no GPU backend\n");
#endif
}

static uint64_t fnv_words(uint64_t h, const std::vector<uint64_t> & v) {
    for (uint64_t x : v) {
        for (int i = 0; i < 8; ++i) h = (h ^ ((x >> (8 * i)) & 0xff)) * 0x100000001b3ull;
    }
    return h;
}

// Single-key packed (S4) packing over row counts 1 .. 8, column counts that do not divide the ring degree, int8 and
// int16 weights, with and without masks, all jobs in one pass (so the device switches matrix between blocks). The CPU
// answer is pinned to a known digest; the GPU engine must reproduce it word for word, twice (cold and warm). With
// ell = 20 the packing accumulators are reduced mid-chain (every 2^11 / ell steps); at n = 1024 with the first two
// jobs (two blocks) every chain runs on a team of threads.
static void packed_parity(const stream_params & p, uint64_t want, size_t n_jobs = 6) {
    std::mt19937_64 rng(4242);
    const digest seed = dig_of(57);
    std::vector<uint64_t> ksk((size_t) p.ell * p.n);
    for (auto & v : ksk) v = rng() % STREAM_Q;
    ksk[0] = STREAM_Q - 1;
    struct cfg { int64_t k, n; size_t rows; bool wide, masks; };
    const cfg cfgs[] = {
        {700, 600, 1, false, false}, {300, 100, 2, false, true}, {300, 200, 3, true, false},
        {500, 300, 8, false, true},  {256, 256, 8, true, true},  {130, 40, 5, false, false},
    };
    std::vector<zc_weight> w8s;
    std::vector<std::vector<int16_t>> w16s;
    for (const cfg & c : cfgs) {
        w8s.push_back(random_weight(c.k, c.n, 127, rng));
        std::vector<int16_t> b((size_t) (c.k * c.n));
        for (auto & v : b) v = (int16_t) ((int) (rng() % 65536) - 32768);
        w16s.push_back(std::move(b));
    }
    auto jobs = [&]() {
        std::vector<stream_packed_job> js;
        for (size_t i = 0; i < std::min(n_jobs, std::size(cfgs)); ++i) {
            stream_packed_job j;
            j.layer = 40 + i;
            j.packed_rows = cfgs[i].rows;
            j.w = cfgs[i].wide ? stream_weight(cfgs[i].k, cfgs[i].n, w16s[i].data()) : stream_weight(&w8s[i]);
            j.want_masks = cfgs[i].masks;
            js.push_back(std::move(j));
        }
        return js;
    };
    auto digest_of = [](const std::vector<stream_packed_job> & js) {
        uint64_t h = 0xcbf29ce484222325ull;
        for (const auto & j : js) h = fnv_words(fnv_words(fnv_words(h, j.out), j.a1), j.a2);
        return h;
    };
    auto cpu = jobs();
    stream_pack_stats cs;
    stream_pack_packed(p, seed, ksk.data(), cpu, nullptr, &cs);
    const uint64_t got = digest_of(cpu);
    CHECK(got == want);
    printf("[run] packed pack n=%d ell=%d CPU digest %016llx (%zu blocks, %.0f ms)\n", p.n, p.ell, (unsigned long long) got, cs.blocks,
           cs.wall_ms);
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (!g) {
        printf("[skip] packed engine parity: %s\n", err.c_str());
        return;
    }
    auto engine = stream_gpu::open(g, err);
    CHECK(engine != nullptr);
    if (engine && engine->supports(p.n)) {
        for (int pass = 0; pass < 2; ++pass) {
            auto gpu = jobs();
            stream_pack_stats gs;
            stream_pack_packed(p, seed, ksk.data(), gpu, engine.get(), &gs);
            CHECK(gs.engine_blocks == gs.blocks && gs.blocks == cs.blocks);
            bool equal = true;
            for (size_t j = 0; j < cpu.size(); ++j) equal &= cpu[j].out == gpu[j].out && cpu[j].a1 == gpu[j].a1 && cpu[j].a2 == gpu[j].a2;
            CHECK(equal);
            printf("[run] packed GPU engine == CPU (%s, %s): %zu blocks, %.0f ms (engine %.0f ms)\n", equal ? "true" : "false",
                   pass ? "warm" : "cold", gs.blocks, gs.wall_ms, gs.engine_ms);
        }
    }
    engine.reset();
    gpu_free(g);
#else
    printf("[skip] packed engine parity: no GPU backend\n");
#endif
}

// One packed matrix at the everyday80 ring degree (K = N = 2048 columns, 8 rows per block): wall and engine ms per block.
// Pass 0 is cold (computes OP_COLSPEC and caches F_hat on the persistent device weight); pass 1 simulates the next session
// with a fresh ksk under the same CRS seed so F_hat cache hits skip 100% of OP_COLSPEC.
static void packed_bench(int64_t k, int64_t ncols, size_t rows) {
    const stream_params p = stream_params::everyday80();
    std::mt19937_64 rng(99);
    std::vector<uint64_t> ksk0((size_t) p.ell * p.n), ksk1((size_t) p.ell * p.n);
    for (auto & v : ksk0) v = rng() % STREAM_Q;
    for (auto & v : ksk1) v = rng() % STREAM_Q;
    const zc_weight w = random_weight(k, ncols, 127, rng);
    std::unique_ptr<stream_block_engine> engine;
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (g) engine = stream_gpu::open(g, err);
#endif
    std::shared_ptr<void> w_dev;
    for (int pass = 0; pass < 2; ++pass) {
        std::vector<stream_packed_job> js(1);
        js[0].layer = 3;
        js[0].packed_rows = rows;
        js[0].w = stream_weight(&w);
        js[0].w.dev = &w_dev;
        stream_pack_stats st;
        stream_pack_packed(p, dig_of(5), (pass == 0 ? ksk0 : ksk1).data(), js, engine.get(), &st);
        double kernel = 0;
        size_t hits = 0, misses = 0;
#ifdef DPW_HAVE_GPU
        if (engine) {
            auto & sg = static_cast<stream_gpu &>(*engine);
            kernel = sg.kernel_ms;
            sg.kernel_ms = 0;
            hits = sg.f_cache_hits;
            misses = sg.f_cache_misses;
        }
#endif
        const double nb = (double) std::max<size_t>(1, st.blocks);
        printf("[bench] packed n=%d K=%lld N=%lld rows=%zu %s: %zu blocks, wall %.1f ms/block, engine %.1f (kernels %.1f), CPU chains "
               "%.1f ms/block (F_hat hits=%zu misses=%zu, %s)\n", p.n, (long long) k, (long long) ncols, rows, engine ? "GPU" : "CPU", st.blocks, st.wall_ms / nb,
               st.engine_ms / nb, kernel / nb, st.chain_ms / nb, hits, misses, pass ? "warm" : "cold");
    }
    w_dev.reset();
#ifdef DPW_HAVE_GPU
    engine.reset();
    if (g) gpu_free(g);
#endif
}

// Microbenchmark of stream_gpu::scan across dense int8 and 2-bit packed ternary PTQ1_0 (ColMaxNorm7) weights.
static void scan_bench(int64_t k, int64_t ncols, size_t rows, int iters = 10) {
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (!g) {
        printf("[skip] scan bench: %s\n", err.c_str());
        return;
    }
    auto engine = stream_gpu::open(g, err);
    if (!engine) {
        printf("[skip] scan bench: %s\n", err.c_str());
        gpu_free(g);
        return;
    }
    std::mt19937_64 rng(20261207);
    const int64_t k_aligned = ((k + R - 1) / R) * R;
    std::vector<uint8_t> ptq((size_t) ncols * (size_t) (k_aligned / R) * PTQ1_BLOCK_BYTES);
    for (auto & v : ptq) v = (uint8_t) rng();
    // Ensure valid positive finite f16 scales in every PTQ1_0 block.
    for (int64_t c = 0; c < ncols; ++c) {
        for (int64_t bl = 0; bl < k_aligned / R; ++bl) {
            uint8_t * blk = ptq.data() + (size_t) (c * (k_aligned / R) + bl) * PTQ1_BLOCK_BYTES;
            const uint16_t d16 = (uint16_t) (0x2C00u + (rng() % 0x1000u)); // positive normal f16
            blk[26] = (uint8_t) (d16 & 0xFFu);
            blk[27] = (uint8_t) (d16 >> 8);
        }
    }
    ptq1_quantized_weight qw;
    CHECK(ptq1_quantize_columns(ptq.data(), k_aligned, ncols, PTQ1_SCALE_COL_MAX_NORM7, 7, qw, err));

    std::vector<int64_t> b(rows * (size_t) k_aligned);
    for (auto & v : b) v = (int64_t) (rng() % STREAM_Q) - (int64_t) (STREAM_Q / 2);

    std::vector<uint64_t> y_cpu, y_i8, y_t2;
    const double c0 = now_ms();
    stream_scan_cpu(qw.view(), b.data(), rows, y_cpu);
    const double cpu_ms = now_ms() - c0;

    std::shared_ptr<void> dev_i8, dev_t2;
    stream_weight sw_i8 = qw.view(&dev_i8);
    sw_i8.trits2 = nullptr;
    sw_i8.trit_scales = nullptr;
    stream_weight sw_t2 = qw.view(&dev_t2);

    // Warmup + exactness check
    CHECK(engine->scan(sw_i8, b.data(), rows, y_i8, err));
    CHECK(engine->scan(sw_t2, b.data(), rows, y_t2, err));
    CHECK(y_i8 == y_cpu);
    CHECK(y_t2 == y_cpu);

    engine->kernel_ms = 0;
    const double t0 = now_ms();
    for (int it = 0; it < iters; ++it) CHECK(engine->scan(sw_i8, b.data(), rows, y_i8, err));
    const double i8_wall = (now_ms() - t0) / iters;
    const double i8_kern = engine->kernel_ms / iters;

    engine->kernel_ms = 0;
    const double t1 = now_ms();
    for (int it = 0; it < iters; ++it) CHECK(engine->scan(sw_t2, b.data(), rows, y_t2, err));
    const double t2_wall = (now_ms() - t1) / iters;
    const double t2_kern = engine->kernel_ms / iters;

    printf("[bench] scan K=%lld N=%lld rows=%zu (%s): CPU %.2f ms | int8 wall %.2f ms (kern %.2f ms) | 2-bit ternary wall %.2f ms (kern %.2f ms) [exact=%s]\n",
           (long long) k_aligned, (long long) ncols, rows, engine->has_wmma_i8() ? "WMMA" : "dot4",
           cpu_ms, i8_wall, i8_kern, t2_wall, t2_kern, (y_i8 == y_cpu && y_t2 == y_cpu) ? "true" : "false");

    dev_i8.reset();
    dev_t2.reset();
    engine.reset();
    gpu_free(g);
#else
    (void) k; (void) ncols; (void) rows; (void) iters;
    printf("[skip] scan bench: no GPU backend\n");
#endif
}

// Verify WMMA int8, 2-bit packed ternary PTQ1_0 (including zero-scale blocks & non-divisible ncols/rows/planes),
// int16 fallback, and persistent cross-session CRS F_hat cache across alternating matrices.
static void wmma_ternary2_and_fhat_cache() {
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (!g) {
        printf("[skip] WMMA/2-bit/F_hat cache parity: %s\n", err.c_str());
        return;
    }
    auto engine = stream_gpu::open(g, err);
    CHECK(engine != nullptr);
    if (!engine) {
        gpu_free(g);
        return;
    }
    std::mt19937_64 rng(20261208);

    // 1. 2-bit packed ternary PTQ1_0 scan + packed pack parity (non-divisible ncols=387, zero-scale blocks, rows 1,2,3,8,9,37).
    {
        const int64_t k = 512, ncols = 387;
        std::vector<uint8_t> ptq((size_t) ncols * (size_t) (k / R) * PTQ1_BLOCK_BYTES);
        for (auto & v : ptq) v = (uint8_t) rng();
        for (int64_t c = 0; c < ncols; ++c) {
            for (int64_t bl = 0; bl < k / R; ++bl) {
                uint8_t * blk = ptq.data() + (size_t) (c * (k / R) + bl) * PTQ1_BLOCK_BYTES;
                const uint16_t d16 = ((c + bl) % 7 == 0) ? 0u : (uint16_t) (0x2800u + (rng() % 0x1400u));
                blk[26] = (uint8_t) (d16 & 0xFFu);
                blk[27] = (uint8_t) (d16 >> 8);
            }
        }
        ptq1_quantized_weight qw;
        CHECK(ptq1_quantize_columns(ptq.data(), k, ncols, PTQ1_SCALE_COL_MAX_NORM7, 7, qw, err));
        CHECK(!qw.trits2.empty() && !qw.trit_scales.empty());

        std::shared_ptr<void> dev_t2, dev_i8;
        stream_weight sw_t2 = qw.view(&dev_t2);
        stream_weight sw_i8 = qw.view(&dev_i8);
        sw_i8.trits2 = nullptr;
        sw_i8.trit_scales = nullptr;

        for (size_t rows : {(size_t) 1, (size_t) 2, (size_t) 3, (size_t) 8, (size_t) 9, (size_t) 37}) {
            std::vector<int64_t> b(rows * (size_t) k);
            // Exercise both 1-plane (small b) and 8-plane (full [-q/2, q/2]) paths.
            for (int small_b = 0; small_b < 2; ++small_b) {
                for (auto & v : b) {
                    v = small_b ? ((int64_t) (rng() % 255) - 127)
                                : ((int64_t) (rng() % STREAM_Q) - (int64_t) (STREAM_Q / 2));
                }
                if (!small_b) {
                    b[0] = (int64_t) (STREAM_Q / 2);
                    b[1] = -(int64_t) (STREAM_Q / 2);
                }
                std::vector<uint64_t> y_cpu, y_i8, y_t2;
                stream_scan_cpu(sw_i8, b.data(), rows, y_cpu);
                CHECK(engine->scan(sw_i8, b.data(), rows, y_i8, err));
                CHECK(engine->scan(sw_t2, b.data(), rows, y_t2, err));
                CHECK(y_i8 == y_cpu);
                CHECK(y_t2 == y_cpu);
            }
        }

        // Also test non-divisible K and N dense int8 + int16 scan (K=130, N=65; K=700, N=300).
        for (auto kn : std::vector<std::pair<int64_t, int64_t>>{{130, 65}, {700, 300}}) {
            const zc_weight rw = random_weight(kn.first, kn.second, 127, rng);
            std::vector<int16_t> w16((size_t) (kn.first * kn.second));
            for (auto & v : w16) v = (int16_t) ((int) (rng() % 65536) - 32768);
            for (size_t rows : {(size_t) 1, (size_t) 2, (size_t) 7, (size_t) 17}) {
                std::vector<int64_t> b(rows * (size_t) kn.first);
                for (auto & v : b) v = (int64_t) (rng() % STREAM_Q) - (int64_t) (STREAM_Q / 2);
                std::vector<uint64_t> c8, g8, c16, g16;
                stream_scan_cpu(stream_weight(&rw), b.data(), rows, c8);
                CHECK(engine->scan(stream_weight(&rw), b.data(), rows, g8, err));
                CHECK(g8 == c8);
                stream_weight sw16(kn.first, kn.second, w16.data());
                stream_scan_cpu(sw16, b.data(), rows, c16);
                CHECK(engine->scan(sw16, b.data(), rows, g16, err));
                CHECK(g16 == c16);
            }
        }

        // 2. Persistent cross-session CRS F_hat cache across alternating matrices (A -> B -> A -> B, fresh ksks, 2-bit ternary!).
        const stream_params p = stream_params::insecure_test(256);
        const digest seed = dig_of(88);
        std::vector<uint64_t> ksk_a((size_t) p.ell * p.n), ksk_b((size_t) p.ell * p.n);
        for (auto & v : ksk_a) v = rng() % STREAM_Q;
        for (auto & v : ksk_b) v = rng() % STREAM_Q;

        const zc_weight wb = random_weight(384, 211, 127, rng);
        std::shared_ptr<void> dev_a, dev_b;
        const size_t hits_before = engine->f_cache_hits;
        const size_t misses_before = engine->f_cache_misses;

        auto run_and_check = [&](uint64_t layer, stream_weight sw, const uint64_t * ksk_ptr, bool want_masks) {
            std::vector<stream_packed_job> jc(1), jg(1);
            jc[0].layer = jg[0].layer = layer;
            jc[0].packed_rows = jg[0].packed_rows = 8;
            jc[0].w = sw;
            jc[0].w.dev = nullptr;
            jg[0].w = sw;
            jc[0].want_masks = jg[0].want_masks = want_masks;
            stream_pack_packed(p, seed, ksk_ptr, jc, nullptr, nullptr);
            stream_pack_packed(p, seed, ksk_ptr, jg, engine.get(), nullptr);
            CHECK(jc[0].out == jg[0].out && jc[0].a1 == jg[0].a1 && jc[0].a2 == jg[0].a2);
        };

        stream_weight wa_t2 = qw.view(&dev_a);
        stream_weight wb_i8(&wb);
        wb_i8.dev = &dev_b;

        // Session 1: Matrix A (2-bit ternary) then Matrix B (int8) -> 2 misses
        run_and_check(10, wa_t2, ksk_a.data(), true);
        run_and_check(11, wb_i8, ksk_a.data(), false);
        const size_t misses_after_s1 = engine->f_cache_misses;
        CHECK(misses_after_s1 == misses_before + 2);

        // Session 2 (fresh ksk_b, SAME CRS seed): Matrix A then Matrix B -> ZERO new misses, 2+ cache hits!
        run_and_check(10, wa_t2, ksk_b.data(), false);
        run_and_check(11, wb_i8, ksk_b.data(), true);
        CHECK(engine->f_cache_misses == misses_after_s1);
        CHECK(engine->f_cache_hits >= hits_before + 2);

        // 3. Full-GPU pack_blocks_gpu verify_twice + fault injection check.
        {
            setenv("DPW_STREAM_FAULT_RUNS", "1", 1);
            auto vt = stream_gpu::open(g, err, /*verify_twice=*/true);
            unsetenv("DPW_STREAM_FAULT_RUNS");
            CHECK(vt != nullptr);
            if (vt && vt->block_runs() > 1) {
                std::vector<stream_packed_job> jc(1), jg(1);
                jc[0].layer = jg[0].layer = 12;
                jc[0].packed_rows = jg[0].packed_rows = 4;
                jc[0].w = jg[0].w = stream_weight(&wb);
                jc[0].want_masks = jg[0].want_masks = true;
                stream_pack_packed(p, seed, ksk_a.data(), jc, nullptr, nullptr);
                stream_pack_packed(p, seed, ksk_a.data(), jg, vt.get(), nullptr);
                CHECK(jc[0].out == jg[0].out && jc[0].a1 == jg[0].a1 && jc[0].a2 == jg[0].a2);
                CHECK(vt->recomputed >= 1);
            }
        }

        // 4. Production ring degrees N = 2048 (Everyday80) and N = 4096 (Standard128) full-GPU Horner exact parity.
        for (const stream_params & pp : {stream_params::everyday80(), stream_params::standard128()}) {
            std::vector<uint64_t> pksk((size_t) pp.ell * pp.n);
            for (auto & v : pksk) v = rng() % STREAM_Q;
            const zc_weight pw = random_weight(512, 300, 127, rng);
            std::vector<stream_packed_job> jc(1), jg(1);
            jc[0].layer = jg[0].layer = 20 + (uint64_t) pp.n;
            jc[0].packed_rows = jg[0].packed_rows = 8;
            jc[0].w = jg[0].w = stream_weight(&pw);
            jc[0].want_masks = jg[0].want_masks = true;
            stream_pack_packed(pp, seed, pksk.data(), jc, nullptr, nullptr);
            stream_pack_packed(pp, seed, pksk.data(), jg, engine.get(), nullptr);
            CHECK(jc[0].out == jg[0].out && jc[0].a1 == jg[0].a1 && jc[0].a2 == jg[0].a2);
        }

        dev_a.reset();
        dev_b.reset();
        dev_t2.reset();
        dev_i8.reset();
    }

    printf("[run] WMMA (%s) + 2-bit ternary PTQ1_0 scan/pack + persistent F_hat cache (hits=%zu misses=%zu) PASS\n",
           engine->has_wmma_i8() ? "active" : "dot4-fallback", engine->f_cache_hits, engine->f_cache_misses);
    engine.reset();
    gpu_free(g);
#else
    printf("[skip] WMMA/2-bit/F_hat cache parity: no GPU backend\n");
#endif
}

// Three sessions wait in one miner when the group arrives, so one pass packs all of them. Every session must settle and
// decrypt its own exact product. The gain 2 member is scanned by the stream kernel when there is a GPU.
static void batched_sessions() {
    const stream_params p = stream_params::insecure_test(256);
    const int64_t k = 512, n = 384;
    std::mt19937_64 rng(4242);
    std::vector<uint8_t> blocks((size_t) n * (k / R) * PTQ1_BLOCK_BYTES);
    for (auto & v : blocks) v = (uint8_t) rng();
    tern_weight full;
    tern_weight_from_ptq1(blocks.data(), k, n, 1, full);
    gpu_ctx * g = nullptr;
#ifdef DPW_HAVE_GPU
    std::string gerr;
    g = gpu_init(gerr);
#endif
    {
        miner_options opt;
        opt.verbose = true;
        opt.stream_gpu = true;
        opt.y_ring_size = 8;
        auto link = make_local_link(std::make_unique<miner_service>(g, "test", [&](const std::string &, int64_t, int64_t) { return blocks.data(); }, opt));
        wire_out ho;
        ho.u32(WIRE_VERSION);
        const bytes hr = link->call(MSG_HELLO, ho.b);
        wire_in hin(hr);
        CHECK(hin.str() == "test");
        const ed448_pub hello_pk = hin.pk();
        const digest hello_manifest = hin.dig();
        const digest hello_mldsa44_pk_hash = hin.dig();
        bytes hello_mldsa44_pk(MLDSA44_PK_BYTES);
        CHECK(hin.raw(hello_mldsa44_pk.data(), hello_mldsa44_pk.size()));
        CHECK(hin.ok && hin.left == 0);
        CHECK(hello_mldsa44_pk_hash != digest{});
        CHECK(sha256_bytes(hello_mldsa44_pk.data(), hello_mldsa44_pk.size()) == hello_mldsa44_pk_hash);
        (void) hello_manifest;
        group_desc d;
        d.scheme = split_scheme::stream;
        d.id = 1;
        d.L = 1;
        d.seed = dig_of(33);
        d.n = (uint32_t) p.n;
        d.z_bits = (uint32_t) p.z_bits;
        d.ell = (uint32_t) p.ell;
        d.layers = {9};
        std::vector<zc_weight> w;
        for (uint32_t gain : {1u, 2u}) {
            std::vector<zc_weight> parts;
            split_weight(tern_weight_kn(full), k, n, 1, (int) gain, parts);
            w.push_back(parts[0]);
            d.members.push_back({"w" + std::to_string(gain), k, n, gain, {parts[0].w_digest()}});
        }
        std::vector<stream_sketch> sk(w.size());
        uint32_t bits = 4;
        for (size_t i = 0; i < w.size(); ++i) {
            CHECK(stream_derive(p, d.seed, 9, w[i], 2, 4, sk[i].lp));
            bits = std::max(bits, sk[i].lp.delta_bits);
        }
        std::vector<stream_sketch_job> sj;
        for (size_t i = 0; i < w.size(); ++i) {
            CHECK(stream_derive(p, d.seed, 9, w[i], 2, bits, sk[i].lp));
            sj.push_back({w[i], &sk[i]});
        }
        stream_sketch_build(dig_of(34), sj);
        std::vector<std::unique_ptr<stream_session>> sess;
        for (uint64_t sid = 1; sid <= 3; ++sid) {
            sess.push_back(std::make_unique<stream_session>(p, d.seed, 2, dig_of((uint8_t) (40 + sid))));
            wire_out o;
            o.u64(sid);
            o.u32((uint32_t) p.n);
            o.u32((uint32_t) p.z_bits);
            o.u32((uint32_t) p.ell);
            o.u8(0);
            o.dig(d.seed);
            o.u32(2);
            for (size_t t = 0; t < 2; ++t) o.packed(sess.back()->upload(t).data(), sess.back()->upload(t).size(), STREAM_Q_BITS);
            link->post(MSG_SESSION, o.b);
        }
        wire_out reg;
        d.write(reg);
        link->call(MSG_REGISTER, reg.b);
        const int amp = (int) std::min<int64_t>(127, sk[0].lp.msg_abs_max / (int64_t) std::max(sk[0].lp.col_l1_max, sk[1].lp.col_l1_max));
        CHECK(amp >= 1);
        std::vector<worker_receipt> receipts;
        for (uint64_t sid = 1; sid <= 3; ++sid) {
            stream_session & s = *sess[sid - 1];
            std::vector<int8_t> x(2 * (size_t) k);
            for (auto & v : x) v = (int8_t) ((int) (rng() % (2 * amp + 1)) - amp);
            std::vector<uint64_t> b;
            CHECK(s.encrypt(sk[0].lp, x.data(), 2, b));
            wire_out q;
            q.u64(sid);
            q.u64(d.id);
            q.u32(2);
            q.packed(b.data(), b.size(), STREAM_Q_BITS);
            const bytes r = link->call(MSG_STREAM_QUERY, q.b);
            wire_in in(r);
            in.f64();
            in.f64();
            in.f64();
            const size_t b_star_off = (size_t) (in.p - r.data());
            for (size_t i = 0; i < w.size(); ++i) {
                std::vector<uint64_t> bs(2 * (size_t) p.blocks(n) * p.n);
                CHECK(in.packed(bs.data(), bs.size(), STREAM_Q_BITS));
                stream_settled st;
                const bool ok = s.verify(sk[i], b, 2, bs, st);
                CHECK(ok);
                if (!ok) continue;
                std::vector<int64_t> got;
                s.decrypt(st, got);
                std::vector<int64_t> xi(x.begin(), x.end());
                std::vector<__int128> want;
                exact_scan_cpu(xi.data(), 2, w[i], want);
                bool exact = got.size() == want.size();
                for (size_t j = 0; exact && j < got.size(); ++j) exact = got[j] == (int64_t) want[j];
                CHECK(exact);
            }
            const size_t b_star_len = (size_t) (in.p - r.data()) - b_star_off;
            uint8_t rbuf[WORKER_RECEIPT_WIRE_BYTES];
            CHECK(in.raw(rbuf, sizeof(rbuf)) && in.left == 0);
            worker_receipt rc;
            CHECK(worker_receipt::from_bytes(rbuf, sizeof(rbuf), rc));
            CHECK(rc.worker_pubkey == hello_pk);
            CHECK(rc.seq == sid);
            CHECK(rc.layer_idx == 9);
            CHECK(rc.manifest_root == compute_group_manifest_root(d));
            CHECK(rc.query_sha256 == sha256_bytes(q.b.data(), q.b.size()));
            CHECK(rc.b_star_sha256 == sha256_bytes(r.data() + b_star_off, b_star_len));
            CHECK(rc.verify_strict());
            worker_receipt bad_rc = rc;
            bad_rc.seq ^= 1;
            CHECK(!bad_rc.verify_strict());
            receipts.push_back(rc);
        }
        // Challenge-open retained Y columns across all 3 sequences and verify Merkle proofs against signed y_col_merkle_root.
        for (size_t si = 0; si < receipts.size(); ++si) {
            for (uint32_t col : {0u, (uint32_t) (n - 1), (uint32_t) n, (uint32_t) (2 * n - 1)}) {
                wire_out req;
                req.u64(receipts[si].seq);
                req.u32(col);
                const bytes resp = link->call(MSG_OPEN_Y_COL, req.b);
                wire_in oi(resp);
                y_col_opening op;
                op.seq = oi.u64();
                op.col = oi.u32();
                op.rows = oi.u32();
                op.total_cols = oi.u32();
                op.values.resize(op.rows);
                for (uint64_t & v : op.values) v = oi.u64();
                const uint32_t depth = oi.u32();
                op.siblings.resize(depth);
                for (digest & dg : op.siblings) dg = oi.dig();
                CHECK(oi.ok && oi.left == 0);
                CHECK(op.seq == receipts[si].seq && op.col == col && op.rows == 2 && op.total_cols == (uint32_t) (2 * n));
                CHECK(y_col_tree::verify_opening(receipts[si].y_col_merkle_root, op));
                y_col_opening bad = op;
                bad.values[0] = (bad.values[0] + 1) % STREAM_Q;
                CHECK(!y_col_tree::verify_opening(receipts[si].y_col_merkle_root, bad));
            }
        }
        {
            const bytes info = link->call(MSG_RECEIPT_INFO, {});
            wire_in ii(info);
            CHECK(ii.pk() == hello_pk);
            CHECK(ii.u8() == 0);
            (void) ii.dig();
            CHECK(ii.u64() == 3);
            CHECK(ii.u32() == 8);
            CHECK(ii.u32() == 3);
            CHECK(ii.ok && ii.left == 0);
        }
        printf("[run] three sessions against one miner (gain 1 and 2) settle, sign WorkerReceipts, open Y columns, and decrypt exactly\n");
    }
#ifdef DPW_HAVE_GPU
    if (g) gpu_free(g);
#endif
}

static void wire_roundtrip() {
    std::mt19937_64 rng(3);
    for (int bits : {32, 40, 54, 58, 61}) {
        std::vector<uint64_t> v(1001), r(1001);
        for (auto & x : v) x = rng() & ((1ull << bits) - 1);
        wire_out o;
        o.packed(v.data(), v.size(), bits);
        CHECK(o.b.size() == packed_bytes(v.size(), bits));
        wire_in in(o.b);
        CHECK(in.packed(r.data(), r.size(), bits) && in.left == 0 && r == v);
        wire_in shorter(o.b);
        std::vector<uint64_t> more(1200);
        CHECK(!shorter.packed(more.data(), more.size(), bits));
    }
    CHECK(sign_extend((uint64_t) -5, 40) == -5);
    // Verify 58-bit Delta-aligned Proth prime & default ell=8/z_bits=8 parameters.
    CHECK(STREAM_Q == (1ull << 58) - 9ull * (1ull << 28) + 1ull);
    CHECK(STREAM_Q_BITS == 58 && STREAM_Q_FOLD == 2415919103ull);
    for (int d = 1; d <= STREAM_PROTH_MAX_DELTA_BITS_CONST; ++d) CHECK(STREAM_Q % (1ull << d) == 1ull);
    CHECK(stream_params::everyday80().n == 2048 && stream_params::everyday80().ell == 8 && stream_params::everyday80().z_bits == 8);
    CHECK(stream_params::standard128().n == 4096 && stream_params::standard128().ell == 8 && stream_params::standard128().z_bits == 8);
    // The gadget length a peer declares is bounded: 63 is the last one the chain accumulators cover.
    CHECK((stream_params{256, 6, STREAM_ELL_MAX, false}).valid());
    CHECK(!(stream_params{256, 6, STREAM_ELL_MAX + 1, false}).valid());
    CHECK(!(stream_params{512, 8, 4096, false}).valid());
    // A wire string with an embedded NUL is refused; the same bytes without it parse.
    {
        wire_out named;
        named.str("blk.0.attn_q.weight");
        wire_in good(named.b);
        CHECK(good.str() == "blk.0.attn_q.weight" && good.ok && good.left == 0);
        wire_out aliased;
        aliased.str(std::string("A\0+A", 4));
        wire_in bad(aliased.b);
        CHECK(bad.str().empty() && !bad.ok);
    }
}

static std::vector<uint8_t> unhex(const char * h) {
    std::vector<uint8_t> out(strlen(h) / 2);
    CHECK(parse_hex(h, out.data(), out.size()));
    return out;
}

template <size_t N> static std::array<uint8_t, N> unhex_arr(const char * h) {
    std::array<uint8_t, N> out{};
    CHECK(strlen(h) == 2 * N && parse_hex(h, out.data(), N));
    return out;
}

// RFC 8032 section 7.4 Ed448 test vectors with the empty context.
struct ed448_vector {
    const char * name;
    const char * secret;
    const char * pubkey;
    const char * message;
    const char * signature;
};
static const ed448_vector ED448_RFC8032[] = {
    {"Blank", "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b", "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180", "", "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600"},
    {"1 octet", "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e", "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480", "03", "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f4352541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cbcee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0ff3348ab21aa4adafd1d234441cf807c03a00"},
    {"11 octets", "cd23d24f714274e744343237b93290f511f6425f98e64459ff203e8985083ffdf60500553abc0e05cd02184bdb89c4ccd67e187951267eb328", "dcea9e78f35a1bf3499a831b10b86c90aac01cd84b67a0109b55a36e9328b1e365fce161d71ce7131a543ea4cb5f7e9f1d8b00696447001400", "0c3e544074ec63b0265e0c", "1f0a8888ce25e8d458a21130879b840a9089d999aaba039eaf3e3afa090a09d389dba82c4ff2ae8ac5cdfb7c55e94d5d961a29fe0109941e00b8dbdeea6d3b051068df7254c0cdc129cbe62db2dc957dbb47b51fd3f213fb8698f064774250a5028961c9bf8ffd973fe5d5c206492b140e00"},
    {"12 octets", "258cdd4ada32ed9c9ff54e63756ae582fb8fab2ac721f2c8e676a72768513d939f63dddb55609133f29adf86ec9929dccb52c1c5fd2ff7e21b", "3ba16da0c6f2cc1f30187740756f5e798d6bc5fc015d7c63cc9510ee3fd44adc24d8e968b6e46e6f94d19b945361726bd75e149ef09817f580", "64a65f3cdedcdd66811e2915", "7eeeab7c4e50fb799b418ee5e3197ff6bf15d43a14c34389b59dd1a7b1b85b4ae90438aca634bea45e3a2695f1270f07fdcdf7c62b8efeaf00b45c2c96ba457eb1a8bf075a3db28e5c24f6b923ed4ad747c3c9e03c7079efb87cb110d3a99861e72003cbae6d6b8b827e4e6c143064ff3c00"},
    {"13 octets", "7ef4e84544236752fbb56b8f31a23a10e42814f5f55ca037cdcc11c64c9a3b2949c1bb60700314611732a6c2fea98eebc0266a11a93970100e", "b3da079b0aa493a5772029f0467baebee5a8112d9d3a22532361da294f7bb3815c5dc59e176b4d9f381ca0938e13c6c07b174be65dfa578e80", "64a65f3cdedcdd66811e2915e7", "6a12066f55331b6c22acd5d5bfc5d71228fbda80ae8dec26bdd306743c5027cb4890810c162c027468675ecf645a83176c0d7323a2ccde2d80efe5a1268e8aca1d6fbc194d3f77c44986eb4ab4177919ad8bec33eb47bbb5fc6e28196fd1caf56b4e7e0ba5519234d047155ac727a1053100"},
    {"64 octets", "d65df341ad13e008567688baedda8e9dcdc17dc024974ea5b4227b6530e339bff21f99e68ca6968f3cca6dfe0fb9f4fab4fa135d5542ea3f01", "df9705f58edbab802c7f8363cfe5560ab1c6132c20a9f1dd163483a26f8ac53a39d6808bf4a1dfbd261b099bb03b3fb50906cb28bd8a081f00", "bd0f6a3747cd561bdddf4640a332461a4a30a12a434cd0bf40d766d9c6d458e5512204a30c17d1f50b5079631f64eb3112182da3005835461113718d1a5ef944", "554bc2480860b49eab8532d2a533b7d578ef473eeb58c98bb2d0e1ce488a98b18dfde9b9b90775e67f47d4a1c3482058efc9f40d2ca033a0801b63d45b3b722ef552bad3b4ccb667da350192b61c508cf7b6b5adadc2c8d9a446ef003fb05cba5f30e88e36ec2703b349ca229c2670833900"},
    {"256 octets", "2ec5fe3c17045abdb136a5e6a913e32ab75ae68b53d2fc149b77e504132d37569b7e766ba74a19bd6162343a21c8590aa9cebca9014c636df5", "79756f014dcfe2079f5dd9e718be4171e2ef2486a08f25186f6bff43a9936b9bfe12402b08ae65798a3d81e22e9ec80e7690862ef3d4ed3a00", "15777532b0bdd0d1389f636c5f6b9ba734c90af572877e2d272dd078aa1e567cfa80e12928bb542330e8409f3174504107ecd5efac61ae7504dabe2a602ede89e5cca6257a7c77e27a702b3ae39fc769fc54f2395ae6a1178cab4738e543072fc1c177fe71e92e25bf03e4ecb72f47b64d0465aaea4c7fad372536c8ba516a6039c3c2a39f0e4d832be432dfa9a706a6e5c7e19f397964ca4258002f7c0541b590316dbc5622b6b2a6fe7a4abffd96105eca76ea7b98816af0748c10df048ce012d901015a51f189f3888145c03650aa23ce894c3bd889e030d565071c59f409a9981b51878fd6fc110624dcbcde0bf7a69ccce38fabdf86f3bef6044819de11", "c650ddbb0601c19ca11439e1640dd931f43c518ea5bea70d3dcde5f4191fe53f00cf966546b72bcc7d58be2b9badef28743954e3a44a23f880e8d4f1cfce2d7a61452d26da05896f0a50da66a239a8a188b6d825b3305ad77b73fbac0836ecc60987fd08527c1a8e80d5823e65cafe2a3d00"},
    {"1023 octets", "872d093780f5d3730df7c212664b37b8a0f24f56810daa8382cd4fa3f77634ec44dc54f1c2ed9bea86fafb7632d8be199ea165f5ad55dd9ce8", "a81b2e8a70a5ac94ffdbcc9badfc3feb0801f258578bb114ad44ece1ec0e799da08effb81c5d685c0c56f64eecaef8cdf11cc38737838cf400", "6ddf802e1aae4986935f7f981ba3f0351d6273c0a0c22c9c0e8339168e675412a3debfaf435ed651558007db4384b650fcc07e3b586a27a4f7a00ac8a6fec2cd86ae4bf1570c41e6a40c931db27b2faa15a8cedd52cff7362c4e6e23daec0fbc3a79b6806e316efcc7b68119bf46bc76a26067a53f296dafdbdc11c77f7777e972660cf4b6a9b369a6665f02e0cc9b6edfad136b4fabe723d2813db3136cfde9b6d044322fee2947952e031b73ab5c603349b307bdc27bc6cb8b8bbd7bd323219b8033a581b59eadebb09b3c4f3d2277d4f0343624acc817804728b25ab797172b4c5c21a22f9c7839d64300232eb66e53f31c723fa37fe387c7d3e50bdf9813a30e5bb12cf4cd930c40cfb4e1fc622592a49588794494d56d24ea4b40c89fc0596cc9ebb961c8cb10adde976a5d602b1c3f85b9b9a001ed3c6a4d3b1437f52096cd1956d042a597d561a596ecd3d1735a8d570ea0ec27225a2c4aaff26306d1526c1af3ca6d9cf5a2c98f47e1c46db9a33234cfd4d81f2c98538a09ebe76998d0d8fd25997c7d255c6d66ece6fa56f11144950f027795e653008f4bd7ca2dee85d8e90f3dc315130ce2a00375a318c7c3d97be2c8ce5b6db41a6254ff264fa6155baee3b0773c0f497c573f19bb4f4240281f0b1f4f7be857a4e59d416c06b4c50fa09e1810ddc6b1467baeac5a3668d11b6ecaa901440016f389f80acc4db977025e7f5924388c7e340a732e554440e76570f8dd71b7d640b3450d1fd5f0410a18f9a3494f707c717b79b4bf75c98400b096b21653b5d217cf3565c9597456f70703497a078763829bc01bb1cbc8fa04eadc9a6e3f6699587a9e75c94e5bab0036e0b2e711392cff0047d0d6b05bd2a588bc109718954259f1d86678a579a3120f19cfb2963f177aeb70f2d4844826262e51b80271272068ef5b3856fa8535aa2a88b2d41f2a0e2fda7624c2850272ac4a2f561f8f2f7a318bfd5caf9696149e4ac824ad3460538fdc25421beec2cc6818162d06bbed0c40a387192349db67a118bada6cd5ab0140ee273204f628aad1c135f770279a651e24d8c14d75a6059d76b96a6fd857def5e0b354b27ab937a5815d16b5fae407ff18222c6d1ed263be68c95f32d908bd895cd76207ae726487567f9a67dad79abec316f683b17f2d02bf07e0ac8b5bc6162cf94697b3c27cd1fea49b27f23ba2901871962506520c392da8b6ad0d99f7013fbc06c2c17a569500c8a7696481c1cd33e9b14e40b82e79a5f5db82571ba97bae3ad3e0479515bb0e2b0f3bfcd1fd33034efc6245eddd7ee2086ddae2600d8ca73e214e8c2b0bdb2b047c6a464a562ed77b73d2d841c4b34973551257713b753632efba348169abc90a68f42611a40126d7cb21b58695568186f7e569d2ff0f9e745d0487dd2eb997cafc5abf9dd102e62ff66cba87", "e301345a41a39a4d72fff8df69c98075a0cc082b802fc9b2b6bc503f926b65bddf7f4c8f1cb49f6396afc8a70abe6d8aef0db478d4c6b2970076c6a0484fe76d76b3a97625d79f1ce240e7c576750d295528286f719b413de9ada3e8eb78ed573603ce30d8bb761785dc30dbc320869e1a00"},
};

// Adds L to the 57-byte little-endian scalar S of a signature (S + L < 2^447, so byte 113 stays zero).
static void add_l_to_s(ed448_sig & sig) {
    static const uint8_t L_LE[57] = {
        0xf3, 0x44, 0x58, 0xab, 0x92, 0xc2, 0x78, 0x23, 0x55, 0x8f, 0xc5, 0x8d, 0x72, 0xc2, 0x6c, 0x21, 0x90, 0x36, 0xd6,
        0xae, 0x49, 0xdb, 0x4e, 0xc4, 0xe9, 0x23, 0xca, 0x7c, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x3f, 0x00,
    };
    unsigned carry = 0;
    for (size_t i = 0; i < 57; ++i) {
        const unsigned v = sig[57 + i] + L_LE[i] + carry;
        sig[57 + i] = (uint8_t) v;
        carry = v >> 8;
    }
}

// SHAKE256 known answers, the RFC 8032 Ed448 vectors (keygen, deterministic signature, strict verification), strict
// rejections, and the WorkerReceipt wire codec.
// Y retention is isolated per session: a client's own window survives another client's flood, a session at its quota
// evicts only its own oldest entry, and a push over the byte budget evicts closed sessions first and never another
// open session's entries.
static y_col_tree small_y_tree(uint64_t tag) {
    std::vector<uint64_t> y(4);
    for (size_t i = 0; i < y.size(); ++i) y[i] = (tag * 31 + i) % STREAM_Q;
    return y_col_tree::build(1, 4, std::move(y));
}

static bool opens_as(const y_ring_buffer & ring, uint64_t seq) {
    y_col_opening op;
    if (!ring.open(seq, 2, op)) return false;
    return op.seq == seq && op.values.size() == 1 && op.values[0] == (seq * 31 + 2) % STREAM_Q &&
           y_col_tree::verify_opening(small_y_tree(seq).root(), op);
}

static void y_ring_session_isolation() {
    {
        y_ring_buffer ring; // production defaults: 4096 per session
        CHECK(ring.session_quota() >= 4096);
        const uint64_t a = ring.open_session(), b = ring.open_session();
        CHECK(a != b && a != 0 && b != 0);
        uint64_t seq = 0;
        auto push_next = [&](uint64_t session) {
            ++seq;
            return ring.push(session, seq, small_y_tree(seq));
        };
        for (int i = 0; i < 512; ++i) CHECK(push_next(a));
        for (int i = 0; i < 200; ++i) CHECK(push_next(b));
        size_t a_open = 0;
        for (uint64_t s = 1; s <= 512; ++s) a_open += opens_as(ring, s) ? 1 : 0;
        CHECK(a_open == 512);
        CHECK(ring.session_size(a) == 512 && ring.session_size(b) == 200 && ring.size() == 712);
        CHECK(!ring.push(b, 5, small_y_tree(5))); // a sequence number already retained is refused
        CHECK(!push_next(999)); // so is a session the ring never assigned
        // A whole multi-token window (2048 queries) stays challengeable.
        const uint64_t c = ring.open_session(), c0 = seq + 1;
        for (int i = 0; i < 2048; ++i) CHECK(push_next(c));
        CHECK(opens_as(ring, c0) && opens_as(ring, seq));
    }
    {
        y_ring_buffer ring(8);
        const uint64_t a = ring.open_session(), b = ring.open_session();
        for (uint64_t s = 1; s <= 8; ++s) CHECK(ring.push(a, s, small_y_tree(s)));
        for (uint64_t s = 100; s < 164; ++s) CHECK(ring.push(b, s, small_y_tree(s)));
        for (uint64_t s = 1; s <= 8; ++s) CHECK(opens_as(ring, s));
        CHECK(!opens_as(ring, 100) && opens_as(ring, 156) && ring.session_size(b) == 8);
    }
    {
        const size_t per = small_y_tree(1).footprint_bytes();
        y_ring_buffer ring(64, 10 * per);
        const uint64_t a = ring.open_session(), b = ring.open_session();
        for (uint64_t s = 1; s <= 6; ++s) CHECK(ring.push(a, s, small_y_tree(s)));
        // b fills the rest of the budget, then makes room only from its own entries.
        for (uint64_t s = 100; s < 120; ++s) CHECK(ring.push(b, s, small_y_tree(s)));
        for (uint64_t s = 1; s <= 6; ++s) CHECK(opens_as(ring, s));
        CHECK(ring.session_size(b) == 4 && ring.retained_bytes() <= 10 * per);
        // A third open session finds no room it may take: refused, nothing evicted.
        const uint64_t c = ring.open_session();
        CHECK(!ring.push(c, 200, small_y_tree(200)));
        CHECK(ring.session_size(a) == 6 && ring.session_size(b) == 4);
        // Once a closes, its entries stay openable until pressure, and go first (oldest first).
        ring.close_session(a);
        CHECK(opens_as(ring, 1));
        CHECK(!ring.push(a, 201, small_y_tree(201))); // a closed session takes no new entries
        CHECK(ring.push(c, 202, small_y_tree(202)));
        CHECK(!opens_as(ring, 1) && opens_as(ring, 2) && ring.session_size(b) == 4);
    }
}

// parallel_for from a second thread finishes while another thread's long parallel_for is still running.
static void parallel_for_concurrent_callers() {
    std::atomic<bool> long_done{false}, release{false};
    std::atomic<int64_t> long_sum{0};
    std::thread long_job([&] {
        parallel_for(64, [&](int64_t i) {
            if (i == 0) {
                while (!release.load()) std::this_thread::sleep_for(std::chrono::milliseconds(1));
            }
            long_sum += i;
        });
        long_done = true;
    });
    std::this_thread::sleep_for(std::chrono::milliseconds(50));
    std::vector<int64_t> out(10000, 0);
    const auto t0 = std::chrono::steady_clock::now();
    parallel_for((int64_t) out.size(), [&](int64_t i) {
        int64_t inner = 0;
        parallel_for(4, [&](int64_t j) { inner += j; }); // nested calls run inline
        out[(size_t) i] = i * 2 + inner;
    });
    const double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    CHECK(!long_done.load()); // the first call is still blocked, yet the second one returned
    bool ok = true;
    for (size_t i = 0; i < out.size(); ++i) ok = ok && out[i] == (int64_t) i * 2 + 6;
    CHECK(ok);
    printf("parallel_for: concurrent caller finished in %.2f ms beside a blocked one\n", ms);
    release = true;
    long_job.join();
    CHECK(long_done.load() && long_sum.load() == 64 * 63 / 2);
}

// TabOpenAttestation: a pinned attestor's Ed448 signature over the escrow, the PayWord terms and this worker's key.
// The signature from these fixed seeds is a cross-language known answer (dpw_packed_gpu.rs checks the same bytes).
static void tab_open_attestation_checks() {
    ed448_seed as{}, ws{};
    for (size_t i = 0; i < as.size(); ++i) {
        as[i] = (uint8_t) (0xa0 + i);
        ws[i] = (uint8_t) (0x10 + i);
    }
    const worker_identity attestor = worker_identity::from_seed(as), worker = worker_identity::from_seed(ws);
    tab_terms t;
    t.tab_id = dig_of(1);
    t.allowance_id = dig_of(2);
    t.chain_id = dig_of(3);
    t.pay_root = dig_of(4);
    t.max_ticks = 1000;
    t.unit_price = 7;
    tab_open_attestation a;
    a.escrow_id = dig_of(5);
    a.funded_cap = 7000;
    a.expiry_slot = 123456;
    a.not_after_unix_s = 2000000000;
    a.attestor = attestor.pubkey;
    const auto msg = a.signing_bytes(worker.pubkey, t);
    a.signature = attestor.sign(msg.data(), msg.size());
    CHECK(hex_encode(sha256_bytes(msg.data(), msg.size()).data(), 32) ==
          "11b353feb09f3adb9d40d8342ed19d8ac22b84737022f495161186f958f79d04");
    CHECK(hex_encode(a.signature.data(), a.signature.size()) ==
          "1a02becdf173db9fb1841c532cf5e5959744201e860ae78e5a8ddc651ce55689d18316a050483d99d7b3ad513dfc0a260c5542ff6db86765800db71a"
          "717f764e3e94e3e062dc2ee1e936019e6e28041d0d230d207ef1f18b8ba85bae91144aee0d1a718306e0ca0ce033c95ad58019cb3f00");
    const std::vector<ed448_pub> pinned{attestor.pubkey};
    const uint64_t now = 1900000000;
    CHECK(a.check(worker.pubkey, t, pinned, now).empty());
    tab_open_attestation rt;
    const auto wire = a.to_bytes();
    CHECK(tab_open_attestation::from_bytes(wire.data(), wire.size(), rt) && rt.to_bytes() == wire);
    CHECK(rt.check(worker.pubkey, t, pinned, now).empty());
    CHECK(!a.check(attestor.pubkey, t, pinned, now).empty()); // bound to the worker it was issued for
    CHECK(!a.check(worker.pubkey, t, {}, now).empty());       // attestor not pinned
    CHECK(!a.check(worker.pubkey, t, pinned, a.not_after_unix_s).empty()); // expired
    tab_terms self_minted = t;
    self_minted.pay_root = dig_of(9);
    CHECK(!a.check(worker.pubkey, self_minted, pinned, now).empty());
    tab_terms bigger = t;
    bigger.max_ticks = 1001; // 7007 > funded_cap
    CHECK(!a.check(worker.pubkey, bigger, pinned, now).empty());
    tab_open_attestation unfunded = a;
    unfunded.funded_cap = 0;
    const auto umsg = unfunded.signing_bytes(worker.pubkey, t);
    unfunded.signature = attestor.sign(umsg.data(), umsg.size());
    CHECK(!unfunded.check(worker.pubkey, t, pinned, now).empty()); // signed, but backed by nothing
    tab_open_attestation forged = a;
    forged.signature[3] ^= 1;
    CHECK(!forged.check(worker.pubkey, t, pinned, now).empty());
}

static void receipt_and_ed448() {
    uint8_t xof[32];
    shake256("", 0, xof, sizeof(xof));
    CHECK(hex_encode(xof, sizeof(xof)) == "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f");
    uint8_t xof_long[300];
    shake256("abc", 3, xof_long, sizeof(xof_long)); // squeezes across the 136-byte rate twice
    CHECK(hex_encode(xof_long, 32) == "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739");
    CHECK(hex_encode(xof_long + 268, 32) == "2ddf384af3334560ea1d363966caa7d8ddcbec7da52b42215c11d5f8ee57f341");

    size_t n_vectors = 0;
    for (const ed448_vector & v : ED448_RFC8032) {
        const ed448_seed seed = unhex_arr<57>(v.secret);
        const ed448_pub want_pk = unhex_arr<57>(v.pubkey);
        const ed448_sig want_sig = unhex_arr<114>(v.signature);
        const std::vector<uint8_t> msg = unhex(v.message);
        const worker_identity id = worker_identity::from_seed(seed);
        if (id.pubkey != want_pk) fprintf(stderr, "Ed448 vector %s: public key mismatch\n", v.name);
        CHECK(id.pubkey == want_pk);
        const ed448_sig sig = id.sign(msg.data(), msg.size());
        if (sig != want_sig) fprintf(stderr, "Ed448 vector %s: signature mismatch\n", v.name);
        CHECK(sig == want_sig);
        CHECK(ed448_verify_strict(want_pk, msg.data(), msg.size(), want_sig));
        // A flipped bit anywhere in R, S, the key or the message is refused.
        for (size_t pos : {(size_t) 0, (size_t) 30, (size_t) 56, (size_t) 57, (size_t) 100, (size_t) 113}) {
            ed448_sig bad = want_sig;
            bad[pos] ^= 1;
            CHECK(!ed448_verify_strict(want_pk, msg.data(), msg.size(), bad));
        }
        ed448_pub bad_pk = want_pk;
        bad_pk[7] ^= 0x10;
        CHECK(!ed448_verify_strict(bad_pk, msg.data(), msg.size(), want_sig));
        std::vector<uint8_t> bad_msg = msg;
        bad_msg.push_back(0);
        CHECK(!ed448_verify_strict(want_pk, bad_msg.data(), bad_msg.size(), want_sig));
        // Non-canonical S + L is refused although it is congruent to S.
        ed448_sig s_plus_l = want_sig;
        add_l_to_s(s_plus_l);
        CHECK(s_plus_l[113] == 0 && s_plus_l != want_sig);
        CHECK(!ed448_verify_strict(want_pk, msg.data(), msg.size(), s_plus_l));
        ++n_vectors;
    }
    CHECK(n_vectors == 8);

    const ed448_seed seed = unhex_arr<57>(ED448_RFC8032[0].secret);
    const worker_identity id = worker_identity::from_seed(seed);
    const ed448_sig sig = id.sign("", 0);
    CHECK(ed448_verify_strict(id.pubkey, "", 0, sig));
    // Small-order (4-torsion) points as A or as R: (0, 1), (0, -1), (1, 0), (-1, 0).
    const char * small_order[] = {
        "010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
        "fefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff00",
        "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080",
        "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
    };
    for (const char * enc : small_order) {
        const ed448_pub t = unhex_arr<57>(enc);
        CHECK(!ed448_verify_strict(t, "", 0, sig));
        ed448_sig r_small = sig;
        memcpy(r_small.data(), t.data(), 57);
        CHECK(!ed448_verify_strict(id.pubkey, "", 0, r_small));
    }
    // Non-canonical encodings: y = p (the point (0, 0) is off the curve) and y = p + 1 (the identity (0, 1)), stray low
    // bits in byte 56 of A or R, and x = 0 with the sign bit set.
    {
        const ed448_pub y_eq_p = unhex_arr<57>(
            "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff00");
        CHECK(!ed448_verify_strict(y_eq_p, "", 0, sig));
        const ed448_pub y_eq_p_plus_1 = unhex_arr<57>(
            "00000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00");
        CHECK(!ed448_verify_strict(y_eq_p_plus_1, "", 0, sig));
        ed448_pub stray = id.pubkey;
        stray[56] |= 0x01;
        CHECK(!ed448_verify_strict(stray, "", 0, sig));
        ed448_pub x0_sign = unhex_arr<57>(small_order[0]);
        x0_sign[56] = 0x80; // (0, 1) with the sign bit set
        CHECK(!ed448_verify_strict(x0_sign, "", 0, sig));
        ed448_sig r_stray = sig;
        r_stray[56] |= 0x40;
        CHECK(!ed448_verify_strict(id.pubkey, "", 0, r_stray));
    }

    worker_receipt rc;
    rc.manifest_root = dig_of(0x11);
    rc.layer_idx = 42;
    rc.query_sha256 = dig_of(0x22);
    rc.b_star_sha256 = dig_of(0x33);
    rc.y_col_merkle_root = dig_of(0x44);
    rc.seq = 7;
    rc.sign_with(id);
    CHECK(rc.verify_strict());
    const auto wire = rc.to_bytes();
    CHECK(wire.size() == 315);
    worker_receipt back;
    CHECK(worker_receipt::from_bytes(wire.data(), wire.size(), back) && back.verify_strict());
    CHECK(back.worker_pubkey == id.pubkey && back.signature == rc.signature);
    for (size_t pos : {(size_t) 0, (size_t) 40, (size_t) 144, (size_t) 200, (size_t) 201, (size_t) 314}) {
        auto bad_wire = wire;
        bad_wire[pos] ^= 1;
        worker_receipt bad;
        CHECK(worker_receipt::from_bytes(bad_wire.data(), bad_wire.size(), bad) && !bad.verify_strict());
    }
    CHECK(!worker_receipt::from_bytes(wire.data(), wire.size() - 1, back));
    printf("[run] SHAKE256 + RFC 8032 Ed448 vectors (%zu) + strict rejections + WorkerReceipt (315 B) PASS\n", n_vectors);
}

static bool read_file_bytes(const char * path, bytes & out);

// Strict-verification parity corpus written by the Rust interop driver: records of
// (verdict u8, pk 57, sig 114, msg_len u32, msg), where verdict is dregg_id's strict Ed448 result. Every C++ verdict
// must equal it.
static int ed448_corpus(const char * path) {
    bytes raw;
    if (!read_file_bytes(path, raw)) {
        fprintf(stderr, "ed448-corpus: cannot read %s\n", path);
        return 1;
    }
    wire_in in(raw);
    size_t total = 0, accepted = 0, mismatches = 0;
    while (in.ok && in.left > 0) {
        const uint8_t want = in.u8();
        const ed448_pub pk = in.pk();
        ed448_sig sig{};
        in.raw(sig.data(), sig.size());
        const uint32_t len = in.u32();
        std::vector<uint8_t> msg(len);
        in.raw(msg.data(), len);
        if (!in.ok) break;
        const bool got = ed448_verify_strict(pk, msg.data(), msg.size(), sig);
        if ((uint8_t) got != want) {
            fprintf(stderr, "ed448-corpus: record %zu: C++ %s, Rust %s\n", total, got ? "accepts" : "rejects", want ? "accepts" : "rejects");
            ++mismatches;
        }
        accepted += got;
        ++total;
    }
    if (!in.ok || total == 0) {
        fprintf(stderr, "ed448-corpus: malformed corpus\n");
        return 1;
    }
    printf("ed448-corpus: %zu records, %zu accepted, %zu verdict mismatches\n", total, accepted, mismatches);
    return mismatches == 0 ? 0 : 1;
}

// Signs `msg_hex` with the 57-byte seed `seed_hex` and prints `pubkey_hex signature_hex`.
static int ed448_sign_cli(const char * seed_hex, const char * msg_hex) {
    ed448_seed seed{};
    std::vector<uint8_t> msg(strlen(msg_hex) / 2);
    if (!parse_hex(seed_hex, seed.data(), seed.size()) || strlen(msg_hex) % 2 || !parse_hex(msg_hex, msg.data(), msg.size())) {
        fprintf(stderr, "ed448-sign: bad hex\n");
        return 1;
    }
    const worker_identity id = worker_identity::from_seed(seed);
    const ed448_sig sig = id.sign(msg.data(), msg.size());
    printf("%s %s\n", hex_encode(id.pubkey.data(), id.pubkey.size()).c_str(), hex_encode(sig.data(), sig.size()).c_str());
    return 0;
}

// A device that repeats blocks computes a block again when two runs differ. With the first k runs of every block made
// wrong (DPW_STREAM_FAULT_RUNS), none comes back wrong.
static void engine_repeats() {
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (!g) {
        printf("[skip] repeated blocks: %s\n", err.c_str());
        return;
    }
    const stream_params p = stream_params::insecure_test(256);
    std::mt19937_64 rng(31415);
    const zc_weight w = random_weight(700, 600, 127, rng);
    // one (limb 0, limb 1) pair of mask spectra per ring-sized tile of the K rows
    std::vector<uint64_t> a((size_t) ((w.k + p.n - 1) / p.n) * 2 * (size_t) p.n);
    for (auto & v : a) v = rng() % ZC_Q_RLWE;
    std::vector<uint64_t> clean[2];
    std::unique_ptr<stream_block_engine> engine = stream_gpu::open(g, err, /*verify_twice=*/true);
    CHECK(engine && engine->chain_inputs(p.n, a, stream_weight(&w), 0, clean, err));
    if (engine && static_cast<stream_gpu &>(*engine).block_runs() > 1) {
        for (int k = 1; k <= 2; ++k) {
            engine.reset();
            setenv("DPW_STREAM_FAULT_RUNS", std::to_string(k).c_str(), 1);
            engine = stream_gpu::open(g, err, /*verify_twice=*/true);
            unsetenv("DPW_STREAM_FAULT_RUNS");
            CHECK(engine != nullptr);
            if (!engine) break;
            std::vector<uint64_t> out[2];
            CHECK(engine->chain_inputs(p.n, a, stream_weight(&w), 0, out, err));
            CHECK(out[0] == clean[0] && out[1] == clean[1]);
            CHECK(static_cast<stream_gpu &>(*engine).recomputed == 1);
        }
        printf("[run] verify-gpu-twice mode: a wrong run is computed again until two agree\n");
    } else {
        printf("[skip] repeated blocks: verify-gpu-twice unavailable\n");
    }
    engine.reset();
    gpu_free(g);
#else
    printf("[skip] repeated blocks: no GPU backend\n");
#endif
}

// The GPU block engine over many blocks, with the scans of the query path beside it unless `alone`, as the worker runs them:
// the packer thread's block kernels, the PTQ1_0 int8 GEMM of the miner context and the mod-q scan of a second engine. Every
// block must equal its first result. On one RADV iGPU (Radeon 890M) the device returned a wrong block about once in 10000;
// such a device computes a block until two runs agree, and `recomputed` counts them (DARK_POUW_ARCHITECTURE.md).
static bool soak(long blocks, bool beside) {
#ifdef DPW_HAVE_GPU
    std::string err;
    gpu_ctx * g = gpu_init(err);
    if (!g) {
        printf("[skip] soak: %s\n", err.c_str());
        return true;
    }
    std::unique_ptr<stream_block_engine> pack = stream_gpu::open(g, err);
    if (!pack) {
        fprintf(stderr, "%s\n", err.c_str());
        gpu_free(g);
        return false;
    }
    std::unique_ptr<stream_block_engine> scan_engine = stream_gpu::open(g, err);
    if (!scan_engine) {
        fprintf(stderr, "%s\n", err.c_str());
        pack.reset();
        gpu_free(g);
        return false;
    }
    stream_gpu & sg = static_cast<stream_gpu &>(*scan_engine);
    const stream_gpu & pk = static_cast<stream_gpu &>(*pack);
    std::mt19937_64 rng(20261203);
    const stream_params p = stream_params::everyday80();
    const int n = p.n, nb = p.blocks(10240);
    // one public K-chunk: K = 5120, 10240 outputs = five blocks
    const int64_t k = 5120, cols = 10240;
    const zc_weight w = random_weight(k, cols, 127, rng);
    std::vector<uint64_t> a_specs((size_t) ((k + n - 1) / n) * 2 * n);
    for (auto & v : a_specs) v = rng() % ZC_Q_RLWE;
    std::shared_ptr<void> dev;
    std::vector<uint64_t> ref[5][2];
    auto block = [&](int jb, std::vector<uint64_t> out[2]) {
        stream_weight sw(&w);
        sw.dev = &dev;
        return pack->chain_inputs(n, a_specs, sw, jb, out, err);
    };
    for (int pass = 0; pass < 2; ++pass) {
        for (int jb = 0; jb < nb; ++jb) {
            std::vector<uint64_t> out[2];
            CHECK(block(jb, out));
            for (int ch = 0; ch < 2; ++ch) {
                CHECK(out[ch].size() == (size_t) (n / 2) * n && *std::min_element(out[ch].begin(), out[ch].end()) < STREAM_Q);
                if (pass == 0) ref[jb][ch] = out[ch];
                else CHECK(out[ch] == ref[jb][ch]); // two passes agree before the soak counts
            }
        }
    }
    CHECK(dev != nullptr);
    // the query path beside it: the int8 GEMM of the miner context on a PTQ1_0 chunk, and the mod-q scan on the second engine
    std::vector<uint8_t> ptq((size_t) cols * (k / R) * PTQ1_BLOCK_BYTES);
    for (auto & v : ptq) v = (uint8_t) rng();
    tern_weight tw;
    tern_weight_from_ptq1(ptq.data(), k, cols, 1, tw);
    std::vector<zc_weight> parts;
    split_weight(tern_weight_kn(tw), k, cols, 8, 1, parts);
    std::unique_ptr<chunk_scan> scan(new chunk_scan(g, tw, parts[0], 0, 1));
    CHECK(scan->on_gpu());
    const size_t rows = 5;
    std::vector<int64_t> b(rows * (size_t) parts[0].k), b8(rows * (size_t) k);
    for (auto & v : b) v = (int64_t) (rng() % STREAM_Q) - (int64_t) (STREAM_Q / 2);
    for (auto & v : b8) v = (int64_t) (rng() % STREAM_Q) - (int64_t) (STREAM_Q / 2);
    std::vector<__int128> yref, y;
    exact_scan_cpu(b.data(), rows, parts[0], yref);
    std::shared_ptr<void> dev8;
    stream_weight w8(&w);
    w8.dev = &dev8;
    std::vector<uint64_t> qref, q;
    CHECK(sg.scan(w8, b8.data(), rows, qref, err));
    std::atomic<bool> stop{false};
    long scans = 0, wrong_scans = 0;
    std::thread query;
    if (beside) query = std::thread([&] {
        std::string e;
        for (;;) {
            if (stop.load()) return;
            if (!scan->run(b.data(), rows, y, e) || !sg.scan(w8, b8.data(), rows, q, e)) {
                fprintf(stderr, "soak: scan beside the engine failed: %s\n", e.c_str());
                return;
            }
            ++scans;
            wrong_scans += (y != yref) + (q != qref);
        }
    });
    long bad = 0;
    const double t0 = now_ms();
    for (long it = 0; it < blocks; ++it) {
        const int jb = (int) (it % nb);
        std::vector<uint64_t> out[2];
        CHECK(block(jb, out));
        if (out[0] != ref[jb][0] || out[1] != ref[jb][1]) {
            ++bad;
            fprintf(stderr, "soak: block %ld (block %d of the weight) differs from its first result\n", it, jb);
        }
        if ((it + 1) % 1000 == 0) {
            printf("[soak] %ld blocks, %ld wrong, %ld computed again (runs differed), %.1f ms/block; beside them %ld scans, %ld wrong\n", it + 1, bad,
                   pk.recomputed, (now_ms() - t0) / (it + 1), scans, wrong_scans);
            fflush(stdout);
        }
    }
    stop = true;
    if (query.joinable()) query.join();
    printf("[soak] %s: %ld blocks on %s (%s), %ld wrong, %ld computed again (runs differed); %ld scans beside them, %ld wrong\n",
           bad || wrong_scans ? "FAIL" : "ok", blocks, gpu_desc(g).c_str(), beside ? "beside the scans" : "alone", bad, pk.recomputed, scans, wrong_scans);
    fflush(stdout);
    dev.reset();
    dev8.reset(); // the device copies go before the engines that own their devices
    scan.reset();
    scan_engine.reset();
    pack.reset();
    gpu_free(g);
    return bad == 0 && wrong_scans == 0;
#else
    (void) blocks;
    (void) beside;
    printf("[skip] soak: no GPU backend\n");
    return true;
#endif
}

static bool read_file_bytes(const char * path, bytes & out) {
    FILE * f = fopen(path, "rb");
    if (!f) return false;
    fseek(f, 0, SEEK_END);
    const long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz < 0) {
        fclose(f);
        return false;
    }
    out.resize((size_t) sz);
    const bool ok = sz == 0 || fread(out.data(), 1, (size_t) sz, f) == (size_t) sz;
    fclose(f);
    return ok;
}

static bool write_file_bytes(const char * path, const bytes & data) {
    FILE * f = fopen(path, "wb");
    if (!f) return false;
    const bool ok = data.empty() || fwrite(data.data(), 1, data.size(), f) == data.size();
    fclose(f);
    return ok;
}

// Rust -> C++ -> Rust interop server: reads SRIQ, packs b* (CPU or Vulkan/Metal GPU), signs WorkerReceipt, writes SRIR.
static int interop_respond(const char * req_path, const char * resp_path, bool use_gpu) {
    bytes raw;
    if (!read_file_bytes(req_path, raw)) {
        fprintf(stderr, "interop-respond: cannot read %s\n", req_path);
        return 1;
    }
    wire_in in(raw);
    char magic[4] = {};
    if (!in.raw(magic, 4) || memcmp(magic, "SRIQ", 4) != 0) {
        fprintf(stderr, "interop-respond: bad magic\n");
        return 1;
    }
    stream_params p;
    p.n = (int) in.u32();
    p.z_bits = (int) in.u32();
    p.ell = (int) in.u32();
    p.production = in.u8() != 0;
    uint8_t pad[3];
    in.raw(pad, 3);
    const digest seed = in.dig();
    const uint64_t layer = in.u64();
    const uint32_t k = in.u32(), n_cols = in.u32(), rows = in.u32(), max_rows = in.u32();
    const ed448_seed worker_seed = in.pk();
    const digest manifest_root = in.dig();
    const uint64_t seq = in.u64();
    const uint32_t open_col = in.u32();
    zc_weight w;
    w.k = k;
    w.n = n_cols;
    w.w.resize((size_t) k * (size_t) n_cols);
    in.raw(w.w.data(), w.w.size());
    const uint32_t ksk_len = in.u32();
    bytes ksk_bytes(ksk_len);
    in.raw(ksk_bytes.data(), ksk_len);
    const uint32_t q_len = in.u32();
    bytes q_bytes(q_len);
    in.raw(q_bytes.data(), q_len);
    if (!in.ok || in.left != 0 || !p.valid()) {
        fprintf(stderr, "interop-respond: malformed SRIQ payload\n");
        return 1;
    }

    const size_t ksk_row_bytes = p.upload_bytes_per_row();
    if (ksk_bytes.size() != (size_t) rows * ksk_row_bytes) {
        fprintf(stderr, "interop-respond: bad ksk byte length\n");
        return 1;
    }
    std::vector<std::vector<uint64_t>> ksks(rows);
    std::vector<const uint64_t *> ksk_ptrs(rows);
    for (uint32_t t = 0; t < rows; ++t) {
        if (!stream_ksk_from_bytes(p, ksk_bytes.data() + (size_t) t * ksk_row_bytes, ksk_row_bytes, ksks[t])) {
            fprintf(stderr, "interop-respond: bad ksk row %u\n", t);
            return 1;
        }
        ksk_ptrs[t] = ksks[t].data();
    }

    uint64_t q_layer = 0;
    size_t q_rows = 0;
    int64_t q_k = 0;
    std::vector<uint64_t> b_mod_q;
    if (!stream_query_from_bytes(q_bytes.data(), q_bytes.size(), q_layer, q_rows, q_k, b_mod_q) ||
        q_layer != layer || q_rows != rows || q_k != (int64_t) k) {
        fprintf(stderr, "interop-respond: bad StreamQuery wire bytes\n");
        return 1;
    }
    std::vector<int64_t> b_centered(b_mod_q.size());
    for (size_t i = 0; i < b_mod_q.size(); ++i) {
        b_centered[i] = b_mod_q[i] > STREAM_Q / 2 ? (int64_t) b_mod_q[i] - (int64_t) STREAM_Q : (int64_t) b_mod_q[i];
    }

    gpu_ctx * g = nullptr;
    std::unique_ptr<stream_block_engine> engine;
    std::string err;
#ifdef DPW_HAVE_GPU
    if (use_gpu) {
        g = gpu_init(err);
        if (!g) {
            fprintf(stderr, "interop-respond: GPU init failed: %s\n", err.c_str());
            return 1;
        }
        engine = stream_gpu::open(g, err);
        if (!engine) {
            fprintf(stderr, "interop-respond: stream_gpu::open failed: %s\n", err.c_str());
            gpu_free(g);
            return 1;
        }
    }
#else
    if (use_gpu) {
        fprintf(stderr, "interop-respond: built without GPU support\n");
        return 1;
    }
#endif

    stream_layer lp;
    if (!stream_derive(p, seed, layer, stream_weight(&w), max_rows, 4, lp)) {
        fprintf(stderr, "interop-respond: stream_derive failed\n");
        return 1;
    }
    stream_prepared prep;
    stream_prepare(p, seed, layer, stream_weight(&w), prep, engine.get());
    lp.mask_digest = stream_mask_public_digest(p, seed, layer, lp.w_digest, prep.a1, prep.a2);
    const digest layer_digest = lp.layer_digest();
    const digest query_context = lp.query_context(rows);

    std::vector<uint64_t> packed_m;
    stream_pack_prepared(prep, ksk_ptrs, packed_m);

    std::vector<uint64_t> y_mod_q((size_t) rows * (size_t) n_cols);
#ifdef DPW_HAVE_GPU
    if (use_gpu && engine) {
        if (!static_cast<stream_gpu &>(*engine).scan(stream_weight(&w), b_centered.data(), rows, y_mod_q, err)) {
            fprintf(stderr, "interop-respond: GPU scan failed: %s\n", err.c_str());
            engine.reset();
            gpu_free(g);
            return 1;
        }
    } else
#endif
    {
        std::vector<__int128> y_exact;
        exact_scan_cpu(b_centered.data(), rows, w, y_exact);
        for (size_t i = 0; i < y_exact.size(); ++i) {
            __int128 r = y_exact[i] % (__int128) STREAM_Q;
            if (r < 0) r += STREAM_Q;
            y_mod_q[i] = (uint64_t) r;
        }
    }

    const size_t width = (size_t) lp.blocks() * (size_t) p.n;
    std::vector<uint64_t> b_star_live((size_t) rows * (size_t) n_cols);
    for (uint32_t t = 0; t < rows; ++t) {
        for (uint32_t c = 0; c < n_cols; ++c) {
            b_star_live[(size_t) t * n_cols + c] = (packed_m[(size_t) t * width + c] + y_mod_q[(size_t) t * n_cols + c]) % STREAM_Q;
        }
    }
    const digest y_root = stream_y_merkle_root(query_context, y_mod_q);
    const bytes resp_bytes = stream_response_to_bytes(rows, n_cols, b_star_live.data(), y_root);

    y_col_tree ytree = y_col_tree::build(rows, n_cols, y_mod_q);
    y_col_opening op;
    if (!ytree.open_col(seq, open_col, op)) {
        fprintf(stderr, "interop-respond: open_col(%u) failed\n", open_col);
        return 1;
    }

    const worker_identity wid = worker_identity::from_seed(worker_seed);
    worker_receipt rc;
    rc.manifest_root = manifest_root;
    rc.layer_idx = layer;
    rc.query_sha256 = sha256_bytes(q_bytes.data(), q_bytes.size());
    rc.b_star_sha256 = sha256_bytes(resp_bytes.data(), resp_bytes.size());
    rc.y_col_merkle_root = ytree.root();
    rc.seq = seq;
    rc.sign_with(wid);
    const auto rc_bytes = rc.to_bytes();

    wire_out out;
    out.raw("SRIR", 4);
    out.dig(lp.w_digest);
    out.dig(lp.mask_digest);
    out.dig(layer_digest);
    out.dig(query_context);
    out.u32(lp.delta_bits);
    out.u64(lp.noise_bound);
    out.u32((uint32_t) resp_bytes.size());
    out.raw(resp_bytes.data(), resp_bytes.size());
    out.raw(rc_bytes.data(), rc_bytes.size());
    out.u64(op.seq);
    out.u32(op.col);
    out.u32(op.rows);
    out.u32(op.total_cols);
    for (uint64_t v : op.values) out.u64(v);
    out.u32((uint32_t) op.siblings.size());
    for (const digest & dg : op.siblings) out.dig(dg);

    engine.reset();
#ifdef DPW_HAVE_GPU
    if (g) gpu_free(g);
#endif
    if (!write_file_bytes(resp_path, out.b)) {
        fprintf(stderr, "interop-respond: cannot write %s\n", resp_path);
        return 1;
    }
    return 0;
}

// Reverse interop check: verifies C++ client produces byte-identical KSK & Query to Rust, verifies Rust's b* & decrypts exact x*W,
// and strictly verifies a Rust-signed WorkerReceipt.
static int interop_client_check(const char * vec_path) {
    bytes raw;
    if (!read_file_bytes(vec_path, raw)) {
        fprintf(stderr, "interop-client-check: cannot read %s\n", vec_path);
        return 1;
    }
    wire_in in(raw);
    char magic[4] = {};
    if (!in.raw(magic, 4) || memcmp(magic, "SRIC", 4) != 0) {
        fprintf(stderr, "interop-client-check: bad magic\n");
        return 1;
    }
    stream_params p;
    p.n = (int) in.u32();
    p.z_bits = (int) in.u32();
    p.ell = (int) in.u32();
    p.production = in.u8() != 0;
    uint8_t pad[3];
    in.raw(pad, 3);
    const digest seed = in.dig();
    const digest noise_seed = in.dig();
    const digest sketch_key = in.dig();
    const uint64_t layer = in.u64();
    const uint32_t k = in.u32(), n_cols = in.u32(), rows = in.u32();
    zc_weight w;
    w.k = k;
    w.n = n_cols;
    w.w.resize((size_t) k * (size_t) n_cols);
    in.raw(w.w.data(), w.w.size());
    std::vector<int8_t> x((size_t) rows * (size_t) k);
    in.raw(x.data(), x.size());
    const uint32_t rk_len = in.u32();
    bytes rust_ksk(rk_len);
    in.raw(rust_ksk.data(), rk_len);
    const uint32_t rq_len = in.u32();
    bytes rust_query(rq_len);
    in.raw(rust_query.data(), rq_len);
    const uint32_t rr_len = in.u32();
    bytes rust_resp(rr_len);
    in.raw(rust_resp.data(), rr_len);
    uint8_t rust_rc_bytes[WORKER_RECEIPT_WIRE_BYTES];
    in.raw(rust_rc_bytes, sizeof(rust_rc_bytes));
    if (!in.ok || in.left != 0 || !p.valid()) {
        fprintf(stderr, "interop-client-check: malformed SRIC payload\n");
        return 1;
    }

    stream_session sess(p, seed, rows, noise_seed);
    bytes cpp_ksk;
    for (uint32_t t = 0; t < rows; ++t) {
        const bytes row_b = stream_ksk_to_bytes(p, sess.upload(t).data());
        cpp_ksk.insert(cpp_ksk.end(), row_b.begin(), row_b.end());
    }
    if (cpp_ksk != rust_ksk) {
        fprintf(stderr, "interop-client-check: C++ KskUpload bytes != Rust KskUpload bytes (%zu vs %zu)\n", cpp_ksk.size(), rust_ksk.size());
        return 1;
    }

    stream_sketch sk;
    if (!stream_derive(p, seed, layer, stream_weight(&w), rows, 4, sk.lp)) {
        fprintf(stderr, "interop-client-check: stream_derive failed\n");
        return 1;
    }
    std::vector<stream_sketch_job> sj = {{stream_weight(&w), &sk}};
    stream_sketch_build(sketch_key, sj);

    std::vector<uint64_t> b_mod_q;
    if (!sess.encrypt(sk.lp, x.data(), rows, b_mod_q)) {
        fprintf(stderr, "interop-client-check: C++ encrypt failed\n");
        return 1;
    }
    const bytes cpp_query = stream_query_to_bytes(layer, rows, k, b_mod_q.data());
    if (cpp_query != rust_query) {
        fprintf(stderr, "interop-client-check: C++ StreamQuery bytes != Rust StreamQuery bytes\n");
        return 1;
    }

    size_t rr_rows = 0, rr_cols = 0;
    std::vector<uint64_t> b_star_live;
    digest y_root{};
    if (!stream_response_from_bytes(rust_resp.data(), rust_resp.size(), rr_rows, rr_cols, b_star_live, y_root) ||
        rr_rows != rows || rr_cols != n_cols) {
        fprintf(stderr, "interop-client-check: cannot decode Rust StreamResponse\n");
        return 1;
    }
    const size_t width = (size_t) sk.lp.blocks() * (size_t) p.n;
    std::vector<uint64_t> b_star_padded((size_t) rows * width, 0);
    for (uint32_t t = 0; t < rows; ++t) {
        memcpy(b_star_padded.data() + (size_t) t * width, b_star_live.data() + (size_t) t * n_cols, (size_t) n_cols * sizeof(uint64_t));
    }

    stream_settled st;
    if (sess.sk_reads() != 0 || !sess.verify(sk, b_mod_q, rows, std::move(b_star_padded), st) || sess.sk_reads() != 0) {
        fprintf(stderr, "interop-client-check: C++ stream_sketch rejected Rust StreamResponse\n");
        return 1;
    }
    std::vector<int64_t> got;
    sess.decrypt(st, got);
    std::vector<int64_t> xi(x.begin(), x.end());
    std::vector<__int128> want;
    exact_scan_cpu(xi.data(), rows, w, want);
    if (got.size() != want.size()) {
        fprintf(stderr, "interop-client-check: decrypted size mismatch\n");
        return 1;
    }
    for (size_t i = 0; i < got.size(); ++i) {
        if (got[i] != (int64_t) want[i]) {
            fprintf(stderr, "interop-client-check: decrypted mismatch at %zu (%lld != %lld)\n",
                    i, (long long) got[i], (long long) want[i]);
            return 1;
        }
    }

    worker_receipt rc;
    if (!worker_receipt::from_bytes(rust_rc_bytes, sizeof(rust_rc_bytes), rc) || !rc.verify_strict()) {
        fprintf(stderr, "interop-client-check: C++ ed448_verify_strict rejected Rust-signed WorkerReceipt\n");
        return 1;
    }
    return 0;
}

// Known-answer check for q4_0_quantize_columns (matching Rust gguf_import::quantize_q4_0_columns bit-for-bit,
// including signed f16 block scales d < 0 and all-zero columns).
static void q4_0_quantize_known_answers() {
    const int64_t k = 64, n = 3;
    struct blk_spec { uint16_t d_bits; uint8_t fill; };
    const blk_spec specs[6] = {
        {0x3800u, 0xF0u}, // col 0 blk 0: +0.5, lo=-8, hi=+7
        {0xB400u, 0x93u}, // col 0 blk 1: -0.25, lo=-5, hi=+1
        {0xB400u, 0x0Fu}, // col 1 blk 0: -0.25, lo=+7, hi=-8
        {0xB400u, 0x88u}, // col 1 blk 1: -0.25, all 0
        {0x0000u, 0xFFu}, // col 2 blk 0: 0
        {0x0000u, 0x00u}, // col 2 blk 1: 0
    };
    std::vector<uint8_t> raw;
    raw.reserve(6 * Q4_0_BLOCK_BYTES_CONST);
    for (const auto & s : specs) {
        raw.push_back((uint8_t) (s.d_bits & 0xFFu));
        raw.push_back((uint8_t) (s.d_bits >> 8));
        for (int j = 0; j < 16; ++j) raw.push_back(s.fill);
    }
    ptq1_quantized_weight q7;
    std::string err;
    CHECK(q4_0_quantize_columns(raw.data(), k, n, PTQ1_SCALE_COL_MAX_NORM7, 7, q7, err));
    // 4-bit weights are not ternary: no 2-bit encoding, or the device would scan zeros in its place
    CHECK(q7.trits2.empty() && q7.trit_scales.empty() && q7.view().trits2 == nullptr);
    CHECK(q7.w8.size() == (size_t) (k * n) && q7.col_scale.size() == (size_t) n);
    CHECK(q7.col_scale[2] == 0.0f);
    CHECK(q7.w8[0 * n + 0] == -127);
    CHECK(q7.w8[16 * n + 0] == 111);
    CHECK(q7.w8[32 * n + 0] == 40);
    CHECK(q7.w8[0 * n + 1] == -111);
    CHECK(q7.w8[16 * n + 1] == 127);
    for (int8_t v : q7.w8) CHECK(v != -128);
    ptq1_quantized_weight q14;
    CHECK(q4_0_quantize_columns(raw.data(), k, n, PTQ1_SCALE_COL_SHARED_EXP, 14, q14, err));
    CHECK(q14.w16.size() == (size_t) (k * n));
}

static void registration_parity() {
    std::mt19937_64 rng(721);
    std::string err;
    // Exercise two complete tiles plus a tail. One-column calls always
    // take the scalar scatter, even in an AVX2 build.
    constexpr int k = 256, n = 137;
    constexpr size_t stride = k / R * PTQ1_BLOCK_BYTES;
    std::vector<uint8_t> src(stride * n);
    for (auto & b : src) b = (uint8_t) rng();
    for (int j = 0; j < 2*n; ++j) {
        uint16_t scale = j/2 == 65 ? 0 : (uint16_t) (0x2000u + rng() % 0x1800u);
        memcpy(&src[j * PTQ1_BLOCK_BYTES + 26], &scale, 2);
    }
    ptq1_quantized_weight all, one;
    for (auto mode : {PTQ1_SCALE_COL_MAX_NORM8, PTQ1_SCALE_COL_SHARED_EXP, PTQ1_SCALE_COL_MAX_NORM7}) {
        CHECK(ptq1_quantize_columns(src.data(), k, n, mode, 0, all, err));
        for (int col = 0; col < n; ++col) {
            CHECK(ptq1_quantize_columns(src.data() + col * stride, k, 1, mode, 0, one, err));
            CHECK(all.col_scale[col] == one.col_scale[0]);
            for (int i = 0; i < k; ++i) {
                CHECK(all.view().at(i,col) == one.view().at(i,0));
                if (!all.trits2.empty()) {
                    auto t = all.view();
                    t.w8 = nullptr;
                    CHECK(t.at(i,col) == one.w8[i]);
                }
            }
        }
    }
    CHECK(all.col_scale[65] == 0.0f);
    src[13 * stride + 27] = 0x7f;
    CHECK(!ptq1_quantize_columns(src.data(), k, n, PTQ1_SCALE_COL_MAX_NORM7, 7, all, err));

    for (size_t len : {1, 135, 136, 271, 272, 4095, 65536, 131072}) {
        std::vector<uint8_t> data(4 * len);
        for (auto & b : data) b = (uint8_t) rng();
        ts states[4] = {ts(1), ts(2), ts(3), ts(4)};
        digest want[4], got[4];
        for (unsigned j = 0; j < 4; ++j) {
            states[j].absorb_u64(j);
            ts ref = states[j];
            want[j] = ref.absorb(data.data() + j * len, len).digest_out();
        }
        digest_four(states, data.data(), len, got);
        for (int j = 0; j < 4; ++j) CHECK(want[j] == got[j]);
    }

    auto w = random_weight(k, n, 127, rng);
    std::vector<int64_t> b(k);
    for (int i = 0; i < k; ++i) b[i] = i%2 ? -(1ll << 62) : ((1ll << 62) - 1);
    std::vector<uint64_t> y;
    stream_scan_cpu(stream_weight(&w), b.data(), 1, y);
    for (int j = 0; j < n; ++j) {
        __int128 acc = 0;
        for (int i = 0; i < k; ++i) acc += (__int128) b[i] * w.w[i * n + j];
        CHECK(y[j] == (uint64_t) ((acc % STREAM_Q + STREAM_Q) % STREAM_Q));
    }
}

int main(int argc, char ** argv) {
    if (argc >= 4 && !strcmp(argv[1], "--interop-respond")) {
        const bool use_gpu = (argc >= 5 && !strcmp(argv[4], "--gpu"));
        return interop_respond(argv[2], argv[3], use_gpu);
    }
    if (argc >= 3 && !strcmp(argv[1], "--interop-client-check")) {
        return interop_client_check(argv[2]);
    }
    if (argc >= 3 && !strcmp(argv[1], "--ed448-corpus")) {
        return ed448_corpus(argv[2]);
    }
    if (argc >= 4 && !strcmp(argv[1], "--ed448-sign")) {
        return ed448_sign_cli(argv[2], argv[3]);
    }
    if (argc > 1 && !strcmp(argv[1], "--packed-bench")) {
        packed_bench(argc > 2 ? atoll(argv[2]) : 2048, argc > 3 ? atoll(argv[3]) : 2048, argc > 4 ? (size_t) atoll(argv[4]) : 8);
        return 0;
    }
    if (argc > 1 && !strcmp(argv[1], "--scan-bench")) {
        scan_bench(argc > 2 ? atoll(argv[2]) : 2048, argc > 3 ? atoll(argv[3]) : 6144, argc > 4 ? (size_t) atoll(argv[4]) : 8);
        return failures ? 1 : 0;
    }
    if (argc > 2 && !strcmp(argv[1], "--soak")) {
        if (!soak(atol(argv[2]), !(argc > 3 && !strcmp(argv[3], "alone")))) {
            printf("llama-dark-pouw-test-stream soak FAIL\n");
            return 1;
        }
        printf("llama-dark-pouw-test-stream soak PASS\n");
        return 0;
    }
    registration_parity();
    wire_roundtrip();
    y_ring_session_isolation();
    parallel_for_concurrent_callers();
    tab_open_attestation_checks();
    receipt_and_ed448();
    tab_payword_known_answers();
    q4_0_quantize_known_answers();
    protocol(stream_params::insecure_test(64), 256, 150, 64, 3, true);
    protocol(stream_params::insecure_test(32), 128, 32, 100, 1, true);
    protocol(stream_params::insecure_test(64), 128, 70, 64, 40, false); // rows split across threads
    scan_parity();
    batched_sessions();
    engine_repeats();
    wmma_ternary2_and_fhat_cache();
    packed_parity(stream_params::insecure_test(256), 0xf23346124866f1cdull);
    packed_parity(stream_params{256, 6, 20, false}, 0x40f61e766c4901f1ull);
    packed_parity(stream_params::insecure_test(1024), 0x2cd0f0140028efc6ull, 2);
    engine_parity(stream_params::insecure_test(256), 700, 600, 300, 3);
    if (argc > 1 && !strcmp(argv[1], "--profiles")) {
        protocol(stream_params::everyday80(), 5120, 2048, 1024, 1, true);
        protocol(stream_params::standard128(), 5120, 4096, 1024, 1, false);
        engine_parity(stream_params::everyday80(), 5120, 10240, 2048, 1);
        engine_parity(stream_params::standard128(), 5120, 10240, 4096, 1);
        engine_parity(stream_params::everyday80(), 5120, 10240, 2048, 8);
    }
    if (failures) {
        printf("%d failure(s)\n", failures);
        return 1;
    }
    printf("llama-dark-pouw-test-stream PASS\n");
    return 0;
}
