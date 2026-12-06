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
        const digest hello_pk = hin.dig();
        const digest hello_manifest = hin.dig();
        CHECK(hin.ok && hin.left == 0);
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
            CHECK(ii.dig() == hello_pk);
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
}

// RFC 8032 Ed25519 Test Vector 1 + strict small-order / non-canonical rejection + WorkerReceipt round-trip.
static void receipt_and_ed25519() {
    digest seed{}, want_pk{};
    CHECK(parse_hex32("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60", seed));
    CHECK(parse_hex32("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", want_pk));
    const worker_identity id = worker_identity::from_seed(seed);
    CHECK(id.pubkey == want_pk);
    const ed25519_sig sig = id.sign("", 0);
    const std::string sig_hex = hex_encode(sig.data(), sig.size());
    CHECK(sig_hex ==
          "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
          "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b");
    CHECK(ed25519_verify_strict(id.pubkey, "", 0, sig));
    // Reject tampered signature, wrong message, small-order identity pubkey, and non-canonical S >= L.
    ed25519_sig bad_sig = sig;
    bad_sig[0] ^= 1;
    CHECK(!ed25519_verify_strict(id.pubkey, "", 0, bad_sig));
    CHECK(!ed25519_verify_strict(id.pubkey, "x", 1, sig));
    digest identity_pk{};
    identity_pk[0] = 1; // (0, 1) small-order identity point
    CHECK(!ed25519_verify_strict(identity_pk, "", 0, sig));
    ed25519_sig noncanon_s = sig;
    noncanon_s[63] |= 0x80; // S >= L
    CHECK(!ed25519_verify_strict(id.pubkey, "", 0, noncanon_s));
    printf("[run] RFC 8032 Ed25519 strict sign/verify + WorkerReceipt primitives PASS\n");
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
    std::vector<uint64_t> a(2 * (size_t) p.n);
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
    const digest worker_seed = in.dig();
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
        fprintf(stderr, "interop-client-check: C++ ed25519_verify_strict rejected Rust-signed WorkerReceipt\n");
        return 1;
    }
    return 0;
}

int main(int argc, char ** argv) {
    if (argc >= 4 && !strcmp(argv[1], "--interop-respond")) {
        const bool use_gpu = (argc >= 5 && !strcmp(argv[4], "--gpu"));
        return interop_respond(argv[2], argv[3], use_gpu);
    }
    if (argc >= 3 && !strcmp(argv[1], "--interop-client-check")) {
        return interop_client_check(argv[2]);
    }
    if (argc > 2 && !strcmp(argv[1], "--soak")) {
        if (!soak(atol(argv[2]), !(argc > 3 && !strcmp(argv[3], "alone")))) {
            printf("llama-dark-pouw-test-stream soak FAIL\n");
            return 1;
        }
        printf("llama-dark-pouw-test-stream soak PASS\n");
        return 0;
    }
    wire_roundtrip();
    receipt_and_ed25519();
    protocol(stream_params::insecure_test(64), 256, 150, 64, 3, true);
    protocol(stream_params::insecure_test(32), 128, 32, 100, 1, true);
    protocol(stream_params::insecure_test(64), 128, 70, 64, 40, false); // rows split across threads
    scan_parity();
    batched_sessions();
    engine_repeats();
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
