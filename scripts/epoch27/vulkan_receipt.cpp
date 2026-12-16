// Native Vulkan probe for the Prism PTQ1_0 fork. Uses the llama-ext.h API.
// B=build/bin and L=llama.cpp source tree. Linux little endian.
// g++ -std=c++17 -O3 -I"$L/include" -I"$L/src" -I"$L/ggml/include" -L"$B" -Wl,-rpath,"$B" vulkan_receipt.cpp -o receipt -lllama -lggml -lggml-base -lcrypto -pthread
// ./receipt MODEL.gguf 5 3   or   ./receipt MODEL.gguf 16 3
// A digest binds a local trace. It supplies no proof of honest computation.
#include "ggml-backend.h"
#include "llama-ext.h"
#include "llama.h"
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <memory>
#include <mutex>
#include <openssl/evp.h>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;
using Digest = std::array<unsigned char, 32>;
constexpr int D = 5120, V = 248320, N = 64;
static double ms(Clock::time_point t) {
    return std::chrono::duration<double, std::milli>(Clock::now() - t).count();
}
static void check(bool ok, const char *s) {
    if (!ok)
        throw std::runtime_error(s);
}
static std::string hex(const Digest &d) {
    const char *digits = "0123456789abcdef";
    std::string s;
    for (auto b : d) {
        s += digits[b >> 4];
        s += digits[b & 15];
    }
    return s;
}
struct Sha {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    Sha() { check(ctx && EVP_DigestInit_ex(ctx, EVP_sha256(), nullptr) == 1, "SHA init"); }
    Sha(const Sha &) = delete;
    ~Sha() { EVP_MD_CTX_free(ctx); }
    void put(const void *p, size_t n) { check(EVP_DigestUpdate(ctx, p, n) == 1, "SHA update"); }
    void word(int32_t w) { put(&w, 4); }
    Digest finish() {
        Digest out;
        check(EVP_DigestFinal_ex(ctx, out.data(), nullptr) == 1, "SHA final");
        return out;
    }
};
static Digest model_id(const char *path) {
    Sha h;
    std::ifstream in(path, std::ios::binary);
    std::vector<char> b(1 << 20);
    while (in.read(b.data(), b.size()) || in.gcount()) {
        h.put(b.data(), in.gcount());
    }
    check(in.eof(), "model read");
    auto d = h.finish();
    check(hex(d) == "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431", "model SHA");
    return d;
}
struct Frame {
    int token{}, rows{}, step{};
    std::vector<float> words;
};
struct Writer {
    Sha logits, trace;
    bool capture, threaded;
    Frame slots[2];
    std::thread worker;
    std::mutex mutex;
    std::condition_variable signal;
    int pushed = 0, consumed = 0;
    bool stop = false;
    double hash_ms = 0;
    Writer(bool cap, bool async, const Digest &id, int draws, const std::array<llama_token, 5> &prompt)
        : capture(cap), threaded(async) {
        for (auto *h : {&logits, &trace}) {
            const char domain[] = "epoch27-native-vk-greedy-v1";
            h->put(domain, sizeof(domain));
            h->put(id.data(), id.size());
            h->word(draws);
            for (int t : prompt)
                h->word(t);
        }
        for (auto &s : slots)
            s.words.resize(V + (capture ? (5 * N + 1) * D : 0));
        if (threaded)
            worker = std::thread([this] {
                std::unique_lock<std::mutex> lock(mutex);
                for (;;) {
                    signal.wait(lock, [this] { return stop || pushed != consumed; });
                    if (pushed == consumed)
                        break;
                    auto &s = slots[consumed % 2];
                    lock.unlock();
                    process(s);
                    lock.lock();
                    ++consumed;
                    signal.notify_all();
                }
            });
    }
    void process(const Frame &f) {
        auto t = Clock::now();
        logits.word(f.step);
        logits.word(f.token);
        logits.put(f.words.data(), V * sizeof(float));
        if (capture) {
            trace.word(f.step);
            trace.word(f.rows);
            trace.put(f.words.data() + V, (N * f.rows + 1) * D * sizeof(float));
        }
        hash_ms += ms(t);
    }
    void record(llama_context *ctx, int step, int token, const float *l) {
        if (threaded) {
            std::unique_lock<std::mutex> lock(mutex);
            signal.wait(lock, [this] { return pushed - consumed < 2; });
        }
        Frame &f = slots[pushed % 2];
        f.step = step;
        f.rows = step ? 1 : 5;
        f.token = token;
        auto dst = std::copy_n(l, V, f.words.data());
        if (capture) {
            for (int i = 0; i < N; ++i) {
                auto p = llama_get_embeddings_layer_inp(ctx, i);
                check(p, "missing layer");
                dst = std::copy_n(p, D * f.rows, dst);
            }
            auto p = llama_get_embeddings_capture_ith(ctx, -1);
            check(p, "missing readout");
            std::copy_n(p, D, dst);
        }
        if (threaded) {
            std::lock_guard<std::mutex> lock(mutex);
            ++pushed;
            signal.notify_all();
        } else {
            process(f);
            ++pushed;
        }
    }
    void drain() {
        if (worker.joinable()) {
            {
                std::lock_guard<std::mutex> lock(mutex);
                stop = true;
                signal.notify_all();
            }
            worker.join();
        }
    }
    ~Writer() { drain(); }
    std::pair<Digest, Digest> finish() {
        drain();
        Digest d = logits.finish();
        if (!capture)
            return {d, d};
        trace.put(d.data(), d.size());
        return {d, trace.finish()};
    }
};
int main(int argc, char **argv) {
    check(argc == 4, "receipt MODEL DRAWS REPEATS");
    const int n = std::atoi(argv[2]), repeats = std::atoi(argv[3]);
    check((n == 5 || n == 16) && repeats > 0 && repeats <= 20, "expected 5 or 16 draws");
    auto t = Clock::now();
    auto id = model_id(argv[1]);
    double pin_ms = ms(t);
    llama_backend_init();
    ggml_backend_load_all();
    check(llama_supports_gpu_offload(), "GPU offload unavailable");
    auto mp = llama_model_default_params();
    mp.n_gpu_layers = 999;
    mp.split_mode = LLAMA_SPLIT_MODE_NONE;
    mp.main_gpu = 0;
    t = Clock::now();
    auto *m = llama_model_load_from_file(argv[1], mp);
    check(m && llama_model_n_layer(m) == N && llama_model_n_embd(m) == D &&
              llama_vocab_n_tokens(llama_model_get_vocab(m)) == V,
          "model shape");
    auto cp = llama_context_default_params();
    cp.n_ctx = cp.n_batch = cp.n_ubatch = 256;
    cp.n_threads = cp.n_threads_batch = 8;
    cp.flash_attn_type = LLAMA_FLASH_ATTN_TYPE_AUTO;
    auto *base = llama_init_from_model(m, cp);
    auto *full = llama_init_from_model(m, cp);
    check(base && full, "context");
    for (int i = 0; i < N; ++i)
        llama_set_embeddings_layer_inp(full, i, true);
    int last = N - 1;
    llama_set_capture_layers(full, &last, 1);
    std::printf("pin_ms=%.3f load_two_contexts_ms=%.3f\n", pin_ms, ms(t));
    std::array<llama_token, 5> prompt{760, 6511, 314, 9338, 369};
    std::array<llama_token, 16> expected{11751, 13,  248046, 198, 248045, 248068, 198, 760,
                                         1156,  682, 10661,  264, 2029,   25,     328, 760};
    Digest logit_ref{}, trace_ref{};
    const char *names[] = {"base", "logits", "logits_async", "layers", "layers_async"};
    for (int rep = 0; rep <= repeats; ++rep) {
        for (int armidx = 0; armidx < 5; ++armidx) {
            int arm = rep % 2 ? 4 - armidx : armidx;
            const bool capture = arm >= 3;
            auto *ctx = capture ? full : base;
            llama_memory_clear(llama_get_memory(ctx), true);
            llama_synchronize(ctx);
            std::array<llama_token, 16> out{};
            bool warmup = rep == 0;
            std::vector<float> raw(warmup && arm == 0 ? n * V : 0);
            double first = 0, submit = 0, worker = 0;
            t = Clock::now();
            std::unique_ptr<Writer> writer;
            if (arm)
                writer.reset(new Writer(capture, arm == 2 || arm == 4, id, n, prompt));
            for (int i = 0; i < n; ++i) {
                auto batch = i ? llama_batch_get_one(&out[i - 1], 1) : llama_batch_get_one(prompt.data(), 5);
                check(!llama_decode(ctx, batch), "decode");
                llama_synchronize(ctx);
                const float *l = llama_get_logits_ith(ctx, -1);
                check(l, "logits");
                int best = 0;
                for (int j = 0; j < V; ++j) {
                    check(std::isfinite(l[j]), "nonfinite logit");
                    if (l[j] > l[best])
                        best = j;
                }
                out[i] = best;
                if (writer)
                    writer->record(ctx, i, best, l);
                if (!raw.empty())
                    std::copy_n(l, V, raw.data() + i * V);
                if (i == 0)
                    first = ms(t);
            }
            submit = ms(t);
            std::pair<Digest, Digest> digest{};
            if (writer) {
                digest = writer->finish();
                worker = writer->hash_ms;
            }
            const double total = ms(t);
            check(std::equal(out.begin(), out.begin() + n, expected.begin()), "token mismatch");
            if (!raw.empty()) {
                Writer ref(false, false, id, n, prompt);
                for (int i = 0; i < n; ++i)
                    ref.record(ctx, i, out[i], raw.data() + i * V);
                logit_ref = ref.finish().first;
            }
            if (warmup && arm == 3)
                trace_ref = digest.second;
            std::printf("trial=%d arm=%s draws=%d first_ms=%.4f decode_ms=%.4f total_ms=%.4f hash_ms=%.4f "
                        "drain_ms=%.4f logits=%s receipt=%s\n",
                        rep, names[arm], n, first, (submit - first) / (n - 1), total, worker, total - submit,
                        arm ? hex(digest.first).c_str() : "-", arm ? hex(digest.second).c_str() : "-");
            std::fflush(stdout);
            if (arm)
                check(digest.first == logit_ref, "logit digest mismatch");
            if (capture)
                check(digest.second == trace_ref, "layer digest mismatch");
        }
    }
    llama_free(full);
    llama_free(base);
    llama_model_free(m);
    llama_backend_free();
}
