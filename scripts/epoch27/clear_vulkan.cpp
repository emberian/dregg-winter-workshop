// Exact token-ID control for the 27B fixture, using the Prism PTQ1_0 fork.
// Uses native llama.cpp arithmetic. The caller authenticates the GGUF.
// The time to first token includes all five prompt rows. Greedy draws
// deliberately continue past EOS to match the fixed-length job.
//
// With the matching release Vulkan libraries and headers, set B to the
// build/bin directory and L to the Prism llama.cpp source root, then run:
// g++ -O3 -std=c++17 -I"$L/include" -I"$L/ggml/include" -L"$B" -Wl,-rpath,"$B" clear_vulkan.cpp -o bench -lllama -lggml -lggml-base
// ./bench "$model" 5 7
// ./bench "$model" 16 3
// Check the loader's stderr for Vulkan0 and complete layer offload.
#include "ggml-backend.h"
#include "llama.h"
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>

using Clock = std::chrono::steady_clock;
static double elapsed(Clock::time_point t) {
    return std::chrono::duration<double, std::milli>(Clock::now() - t).count();
}

int main(int argc, char **argv) {
    if (argc != 4) {
        std::fprintf(stderr, "usage: vk-baseline MODEL.gguf DRAWS WARM_TRIALS\n");
        return 2;
    }
    int draws = std::atoi(argv[2]), repeats = std::atoi(argv[3]);
    if (draws < 2 || draws > 128 || repeats < 1 || repeats > 30)
        return 2;
    const auto start = Clock::now();
    llama_backend_init();
    ggml_backend_load_all();
    if (!llama_supports_gpu_offload())
        throw std::runtime_error("no GPU backend");
    auto mp = llama_model_default_params();
    mp.n_gpu_layers = 999;
    mp.split_mode = LLAMA_SPLIT_MODE_NONE;
    mp.main_gpu = 0;
    auto *m = llama_model_load_from_file(argv[1], mp);
    if (!m)
        return 3;
    auto cp = llama_context_default_params();
    cp.n_ctx = cp.n_batch = cp.n_ubatch = 256;
    cp.n_threads = cp.n_threads_batch = 8;
    cp.flash_attn_type = LLAMA_FLASH_ATTN_TYPE_AUTO;
    auto *ctx = llama_init_from_model(m, cp);
    if (!ctx)
        return 4;
    const auto vocab = llama_vocab_n_tokens(llama_model_get_vocab(m));
    const auto layers = llama_model_n_layer(m);
    if (vocab != 248320 || (layers != 64 && layers != 65))
        return 5;
    llama_synchronize(ctx);
    std::printf("layers=%d vocab=%d setup_ms=%.6f\n", layers, vocab, elapsed(start));
    for (int run = 0; run <= repeats; run++) {
        llama_memory_clear(llama_get_memory(ctx), true);
        llama_synchronize(ctx);
        std::array<llama_token, 5> prompt{760, 6511, 314, 9338, 369};
        std::array<llama_token, 128> output{};
        std::array<double, 128> times{};
        const auto t0 = Clock::now();
        for (int i = 0; i < draws; i++) {
            auto batch = i ? llama_batch_get_one(&output[i - 1], 1) : llama_batch_get_one(prompt.data(), 5);
            if (llama_decode(ctx, batch) != 0)
                return 6;
            llama_synchronize(ctx);
            const float *logits = llama_get_logits_ith(ctx, -1);
            if (!logits)
                return 7;
            int best = 0;
            for (int j = 0; j < vocab; j++) {
                if (!std::isfinite(logits[j]))
                    return 8;
                if (logits[j] > logits[best])
                    best = j;
            }
            output[i] = best;
            times[i] = elapsed(t0);
        }
        double total = times[draws - 1];
        std::printf("run=%d draws=%d first_ms=%.6f decode_ms=%.6f total_ms=%.6f tokens=", run, draws,
                    times[0], (total - times[0]) / (draws - 1), total);
        for (int i = 0; i < draws; i++)
            std::printf("%s%d", i ? "," : "", output[i]);
        std::printf(" steps_ms=");
        for (int i = 0; i < draws; i++)
            std::printf("%s%.6f", i ? "," : "", times[i] - (i ? times[i - 1] : 0.));
        std::printf("\n");
        std::fflush(stdout);
    }
    llama_free(ctx);
    llama_model_free(m);
    llama_backend_free();
    return 0;
}
