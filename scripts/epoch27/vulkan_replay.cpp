// Exact greedy verification and separate batch-shape diagnostics on native Vulkan.
// Verify the pinned GGUF before running. Linux C++17, same fork as clear_vulkan.cpp.
// g++ -std=c++17 -O3 -I"$L/include" -I"$L/ggml/include" -L"$B" -Wl,-rpath,"$B" vulkan_replay.cpp -o replay -lllama -lggml -lggml-base
// Standalone claims always regenerate and compare every ID using the original
// prompt prefill then one row per draw. REPLAY_CHUNK must be unset or 1.
// ./replay MODEL.gguf {5|16|64} REPEATS TOKEN_0 ... TOKEN_N-1
// ./replay MODEL.gguf --claim PROMPT_LEN PROMPT_IDS... ANSWER_IDS...
// Diagnostic only, with no supplied answer:
// ./replay MODEL.gguf {5|16|64} REPEATS
// ./replay MODEL.gguf --stress
// The benchmark compares one batch by default. REPLAY_CHUNK=8 preserves
// the prompt prefill then uses up to eight rows per call. Stress uses
// 12 public prompts, 24 greedy draws each and eight-row chunks. Batch shape
// can change the winning token. No diagnostic result verifies a claim.
#include "ggml-backend.h"
#include "llama.h"
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <vector>

using Clock = std::chrono::steady_clock;
using Tokens = std::vector<llama_token>;
constexpr int V = 248320;
const Tokens prompt{760, 6511, 314, 9338, 369};
const Tokens expected{11751, 13,  248046, 198, 248045, 248068, 198, 760,
                      1156,  682, 10661,  264, 2029,   25,     328, 760};
void require(bool ok, const char *what) {
    if (!ok)
        throw std::runtime_error(what);
}
double ms(Clock::time_point t) { return std::chrono::duration<double, std::milli>(Clock::now() - t).count(); }
int number(const char *s, int low, int high) {
    int n = 0;
    const auto *end = s + std::strlen(s);
    auto [ptr, ec] = std::from_chars(s, end, n);
    require(ec == std::errc{} && ptr == end && n >= low && n <= high, "integer out of bounds");
    return n;
}
int greedy(const float *l) {
    require(l != nullptr, "missing logit row");
    int best = 0;
    for (int i = 0; i < V; ++i) {
        require(std::isfinite(l[i]), "nonfinite logits");
        if (l[i] > l[best])
            best = i;
    }
    return best;
}
void clear(llama_context *ctx) {
    llama_memory_clear(llama_get_memory(ctx), true);
    llama_synchronize(ctx);
}
struct Trial {
    double first{}, total{};
    int mismatch = -1;
};
Trial decode(llama_context *ctx, Tokens &result, std::vector<float> *capture, const Tokens &prefix = prompt) {
    clear(ctx);
    Tokens input(prefix);
    Trial trial;
    auto t = Clock::now();
    for (int i = 0; i < int(result.size()); ++i) {
        auto batch =
            i ? llama_batch_get_one(&result[i - 1], 1) : llama_batch_get_one(input.data(), input.size());
        require(llama_decode(ctx, batch) == 0, "sequential decode failed");
        llama_synchronize(ctx);
        const auto *l = llama_get_logits_ith(ctx, -1);
        result[i] = greedy(l);
        if (i == 0)
            trial.first = ms(t);
        if (capture)
            std::copy_n(l, V, capture->data() + i * V);
    }
    trial.total = ms(t);
    return trial;
}
int configured_chunk() {
    const char *option = std::getenv("REPLAY_CHUNK");
    return option ? number(option, 1, 16) : 0;
}
Trial diagnostic_replay(llama_context *ctx, const Tokens &claim, std::vector<float> *capture = nullptr,
                        const Tokens &prefix = prompt, int chunk = -1) {
    clear(ctx);
    Trial trial;
    auto t = Clock::now();
    // The last predicted token is never an input. Read the distribution
    // from the final prompt position and then every claimed prefix.
    Tokens input(prefix);
    input.insert(input.end(), claim.begin(), claim.end() - 1);
    std::vector<int8_t> wanted(input.size(), 1);
    std::fill_n(wanted.begin(), prefix.size() - 1, 0);
    if (chunk < 0)
        chunk = configured_chunk();
    for (int start = 0; start < int(input.size());) {
        const int limit = chunk ? (start == 0 ? int(prefix.size()) : chunk) : int(input.size());
        const int rows = std::min(limit, int(input.size()) - start);
        auto batch = llama_batch_get_one(input.data() + start, rows);
        batch.logits = wanted.data() + start;
        require(llama_decode(ctx, batch) == 0, "batched decode failed");
        llama_synchronize(ctx);
        for (int j = 0; j < rows; ++j) {
            if (!wanted[start + j])
                continue;
            int i = start + j - int(prefix.size()) + 1;
            const auto *l = llama_get_logits_ith(ctx, j);
            int id = greedy(l);
            if (id != claim[i] && trial.mismatch < 0)
                trial.mismatch = i;
            if (capture)
                std::copy_n(l, V, capture->data() + i * V);
        }
        start += rows;
    }
    trial.total = ms(t);
    return trial;
}
double gap(const float *x) {
    int best = greedy(x);
    float second = -INFINITY;
    for (int j = 0; j < V; ++j)
        if (j != best)
            second = std::max(second, x[j]);
    return x[best] - second;
}
void compare(const Tokens &claim, const std::vector<float> &a, const std::vector<float> &b) {
    for (int i = 0; i < int(claim.size()); ++i) {
        const auto *x = a.data() + i * V, *y = b.data() + i * V;
        double worst = 0., err = 0., square = 0.;
        int changed = 0;
        for (int j = 0; j < V; ++j) {
            double d = std::abs(double(x[j]) - y[j]);
            worst = std::max(worst, d);
            err += d;
            square += d * d;
            changed += std::memcmp(x + j, y + j, sizeof(float)) != 0;
        }
        std::printf("row=%d serial=%d batch=%d bit_changes=%d mae=%.10g rmse=%.10g max_abs=%.10g "
                    "serial_gap=%.10g batch_gap=%.10g\n",
                    i, greedy(x), greedy(y), changed, err / V, std::sqrt(square / V), worst, gap(x), gap(y));
    }
}
// A disagreement is a result in this diagnostic. Repeat the offending
// execution twice and verify that one-row replay reproduces serial logits.
void ids(const Tokens &tokens) {
    std::printf("[");
    for (size_t i = 0; i < tokens.size(); ++i)
        std::printf("%s%d", i ? "," : "", tokens[i]);
    std::printf("]");
}
void stress(llama_model *model, llama_context *serial, llama_context *audit) {
    const char *questions[] = {"Write a sentence about a small boat.", "The three colors I would choose are",
                               "Describe the smell of fresh coffee.",  "A child opens a book and sees",
                               "Explain why the sky is blue.",         "Name two cities near the sea.",
                               "In a quiet room, the clock",           "Write a short poem about snow.",
                               "What happens when ice melts?",         "One way to arrange the flowers is",
                               "List four things found in a garden.",  "The next morning, he decided to"};
    constexpr int draws = 24;
    std::vector<float> a(draws * V), b(draws * V), check(draws * V);
    int index = 0;
    for (const auto *text : questions) {
        Tokens input(64);
        int n = llama_tokenize(llama_model_get_vocab(model), text, std::strlen(text), input.data(),
                               input.size(), false, false);
        require(n >= 5 && n <= 30, "unexpected prompt token count");
        input.resize(n);
        Tokens claim(draws), batch(draws);
        decode(serial, claim, &a, input);
        auto trial = diagnostic_replay(audit, claim, &b, input, 8);
        int first = trial.mismatch, mismatch = 0;
        double max_abs = 0.;
        for (int i = 0; i < draws; ++i) {
            batch[i] = greedy(b.data() + i * V);
            mismatch += batch[i] != claim[i];
            for (int j = 0; j < V; ++j)
                max_abs = std::max(max_abs, std::abs(double(a[i * V + j]) - b[i * V + j]));
        }
        require(!std::memcmp(a.data(), b.data(), V * sizeof(float)), "identical prefill changed");
        if (first >= 0) {
            Tokens repeat(draws);
            decode(serial, repeat, &check, input);
            require(repeat == claim && !std::memcmp(a.data(), check.data(), check.size() * sizeof(float)),
                    "unstable serial");
            auto replay2 = diagnostic_replay(audit, claim, &check, input, 8);
            require(replay2.mismatch == first &&
                        !std::memcmp(b.data(), check.data(), check.size() * sizeof(float)),
                    "unstable replay");
            auto replay1 = diagnostic_replay(audit, claim, &check, input, 1);
            require(replay1.mismatch == -1 &&
                        !std::memcmp(a.data(), check.data(), check.size() * sizeof(float)),
                    "one-row replay drift");
        }
        // Fixture text is literal ASCII without quotes or escapes.
        std::printf("{\"mode\":\"diagnostic_only\",\"index\":%d,\"text\":\"%s\",\"prompt\":", index++, text);
        ids(input);
        std::printf(",\"serial\":");
        ids(claim);
        std::printf(",\"teacher_forced_given_serial_prefix\":");
        ids(batch);
        std::printf(",\"max_abs\":%.10g,\"mismatches\":%d,\"first_mismatch\":%d", max_abs, mismatch, first);
        if (first >= 0) {
            auto *x = a.data() + first * V, *y = b.data() + first * V;
            int u = claim[first], v = batch[first];
            std::printf(",\"serial_gap\":%.10g,\"batch_gap\":%.10g,\"serial_at_serial_batch\":[%.10g,%.10g],"
                        "\"batch_at_serial_batch\":[%.10g,%.10g],\"repeat_and_one_row_bit_checks\":true",
                        gap(x), gap(y), x[u], x[v], y[u], y[v]);
        }
        std::printf("}\n");
        std::fflush(stdout);
    }
}
bool verify(llama_context *audit, const Tokens &prefix, const Tokens &claim, int run) {
    // The supplied answer never enters the model. Compute the full reference
    // sequence with the same decode path used for native generation.
    Tokens reference(claim.size());
    const Trial exact = decode(audit, reference, nullptr, prefix);
    auto first = std::mismatch(reference.begin(), reference.end(), claim.begin()).first;
    const int mismatch = first == reference.end() ? -1 : int(first - reference.begin());
    const char *status = mismatch < 0 ? "exact_sequential_match" : "exact_sequential_mismatch";
    std::printf("attempt=%d chunk=1 sequential_ms=%.4f sequential_mismatch=%d status=%s\n", run, exact.total,
                mismatch, status);
    return mismatch < 0;
}
int main(int argc, char **argv) {
    const bool varied = argc == 3 && std::strcmp(argv[2], "--stress") == 0;
    const bool custom = argc >= 4 && std::strcmp(argv[2], "--claim") == 0;
    if (!varied && argc < 4) {
        std::fputs("Exact: replay MODEL.gguf --claim PROMPT_LEN PROMPT_IDS... ANSWER_IDS...\n"
                   "Exact: replay MODEL.gguf {5|16|64} REPEATS ANSWER_IDS...\n"
                   "Diagnostic only: replay MODEL.gguf {5|16|64} REPEATS or replay MODEL.gguf --stress\n",
                   stderr);
        return 2;
    }
    const bool standalone = custom || argc > 4;
    const char *chunk = std::getenv("REPLAY_CHUNK");
    if (standalone && chunk && std::strcmp(chunk, "1") != 0) {
        std::fputs("status=invalid_claim_configuration REPLAY_CHUNK must be unset or 1 for exact claims\n",
                   stderr);
        return 2;
    }
    const int p = custom ? number(argv[3], 1, 192) : 0;
    const int n = custom ? argc - 4 - p : varied ? 24 : number(argv[2], 5, 64);
    const int reps = custom ? 1 : varied ? 0 : number(argv[3], 1, 20);
    require(custom ? (n >= 1 && n <= 64)
                   : varied || ((n == 5 || n == 16 || n == 64) && (argc == 4 || argc == 4 + n)),
            "expected 5, 16 or 64 draws and optional matching claim length");
    Tokens prefix = prompt;
    if (custom) {
        prefix.resize(p);
        for (int i = 0; i < p; ++i)
            prefix[i] = number(argv[4 + i], 0, V - 1);
    }
    Tokens claim(n);
    if (argc > 4)
        for (int i = 0; i < n; ++i)
            claim[i] = number(argv[4 + p + i], 0, V - 1);
    const auto t = Clock::now();
    llama_backend_init();
    ggml_backend_load_all();
    require(llama_supports_gpu_offload(), "no GPU backend");
    auto mp = llama_model_default_params();
    mp.n_gpu_layers = 999;
    mp.split_mode = LLAMA_SPLIT_MODE_NONE;
    mp.main_gpu = 0;
    auto *model = llama_model_load_from_file(argv[1], mp);
    require(model && llama_model_n_layer(model) == 64 &&
                llama_vocab_n_tokens(llama_model_get_vocab(model)) == V,
            "model shape");
    auto cp = llama_context_default_params();
    cp.n_ctx = cp.n_batch = cp.n_ubatch = 256;
    cp.n_threads = cp.n_threads_batch = 8;
    cp.flash_attn_type = LLAMA_FLASH_ATTN_TYPE_AUTO;
    auto *audit = llama_init_from_model(model, cp);
    require(audit, "audit context");
    int fail = 0;
    if (varied) {
        auto *serial = llama_init_from_model(model, cp);
        require(serial, "serial context");
        stress(model, serial, audit);
        llama_free(serial);
    } else if (standalone) {
        std::printf("load_ms=%.4f\n", ms(t));
        for (int run = 0; run < reps; ++run) {
            if (!verify(audit, prefix, claim, run)) {
                fail = 1;
                break;
            }
        }
    } else {
        auto *serial = llama_init_from_model(model, cp);
        require(serial, "serial context");
        std::printf("mode=diagnostic_only load_two_contexts_ms=%.4f draws=%d positions=%d\n", ms(t), n,
                    n + 4);
        std::vector<float> a(n * V), b(n * V);
        decode(serial, claim, &a);
        require(std::equal(claim.begin(), claim.begin() + std::min(expected.size(), claim.size()),
                           expected.begin()),
                "unexpected native prefix");
        auto first = diagnostic_replay(audit, claim, &b);
        compare(claim, a, b);
        std::printf("warmup_mismatch=%d\n", first.mismatch);
        if (first.mismatch >= 0)
            fail = 1;
        Tokens repeated(n);
        for (int run = 1; run <= reps; ++run) {
            Trial v, s;
            if (run % 2) {
                v = diagnostic_replay(audit, claim);
                s = decode(serial, repeated, nullptr);
            } else {
                s = decode(serial, repeated, nullptr);
                v = diagnostic_replay(audit, claim);
            }
            require(repeated == claim, "unstable native sequence");
            std::printf("run=%d serial_ms=%.4f first_ms=%.4f replay_ms=%.4f mismatch=%d\n", run, s.total,
                        s.first, v.total, v.mismatch);
            std::fflush(stdout);
            if (v.mismatch >= 0)
                fail = 1;
        }
        // A diagnostic disagreement on the native sequence makes first-error
        // localization on an edited answer ambiguous.
        if (first.mismatch < 0)
            for (int i : {0, n / 2, n - 1}) {
                auto bad = claim;
                bad[i] ^= 1;
                auto check = diagnostic_replay(audit, bad);
                std::printf("changed=%d first_mismatch=%d\n", i, check.mismatch);
                if (check.mismatch != i)
                    fail = 1;
            }
        llama_free(serial);
    }
    llama_free(audit);
    llama_model_free(model);
    llama_backend_free();
    return fail;
}
