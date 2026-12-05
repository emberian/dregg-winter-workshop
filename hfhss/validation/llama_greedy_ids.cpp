// Plain greedy decode of a fixed token-id prompt through libllama: prefill time, per-token decode time and the
// generated token ids. The comparator for the fully dark Bonsai 27B (notes/rns-truncation.md, "Plaintext comparator").
//
//   llama_greedy_ids <model.gguf> <threads> <n_gpu_layers> <n_gen> <reps> <id,id,...>
//
// n_gpu_layers = 0 runs on the CPU alone (no device list, no op offload); > 0 uses the default devices.
// Greedy is argmax over the full logit row (first index on a tie), no sampler. One untimed warm-up pass over the
// prompt, then `reps` timed repetitions from an empty context; the ids of every repetition must agree.
// Build against a llama.cpp tree: g++ -O2 -std=c++17 llama_greedy_ids.cpp -I<tree>/include -I<tree>/ggml/include
//   -L<tree>/build/bin -lllama -lggml -lggml-base -Wl,-rpath,<tree>/build/bin
#include "llama.h"

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <sstream>
#include <string>
#include <vector>

static double now_ms() {
    using namespace std::chrono;
    return duration<double, std::milli>(steady_clock::now().time_since_epoch()).count();
}

static llama_token argmax(llama_context * ctx, int n_vocab) {
    const float * l = llama_get_logits_ith(ctx, -1);
    if (!l) { fprintf(stderr, "no logits\n"); exit(3); }
    return (llama_token) (std::max_element(l, l + n_vocab) - l);
}

static void decode_or_die(llama_context * ctx, llama_batch b) {
    if (llama_decode(ctx, b) != 0) { fprintf(stderr, "llama_decode failed\n"); exit(4); }
    llama_synchronize(ctx);
}

int main(int argc, char ** argv) {
    if (argc != 7) {
        fprintf(stderr, "usage: %s <model.gguf> <threads> <n_gpu_layers> <n_gen> <reps> <id,id,...>\n", argv[0]);
        return 1;
    }
    const char * path = argv[1];
    const int threads = atoi(argv[2]), ngl = atoi(argv[3]), n_gen = atoi(argv[4]), reps = atoi(argv[5]);
    std::vector<llama_token> prompt;
    {
        std::stringstream ss(argv[6]);
        std::string tok;
        while (std::getline(ss, tok, ',')) prompt.push_back((llama_token) std::stol(tok));
    }
    if (prompt.empty() || n_gen < 1 || reps < 1 || threads < 1) { fprintf(stderr, "bad arguments\n"); return 1; }

    llama_backend_init();
    llama_model_params mp = llama_model_default_params();
    mp.n_gpu_layers = ngl;
    // n_gpu_layers = 0 means CPU only: no GPU device at all, so a GPU build does not offload batch ops either
    ggml_backend_dev_t no_devices[1] = { nullptr };
    if (ngl == 0) mp.devices = no_devices;
    llama_model * model = llama_model_load_from_file(path, mp);
    if (!model) { fprintf(stderr, "cannot load %s\n", path); return 2; }
    const llama_vocab * vocab = llama_model_get_vocab(model);
    const int n_vocab = llama_vocab_n_tokens(vocab);
    for (llama_token t : prompt) {
        if (t < 0 || t >= n_vocab) { fprintf(stderr, "prompt id %d outside the vocabulary (%d)\n", t, n_vocab); return 1; }
    }

    llama_context_params cp = llama_context_default_params();
    cp.n_ctx = 512;
    cp.n_batch = 512;
    cp.n_ubatch = 512;
    cp.n_threads = threads;
    cp.n_threads_batch = threads;
    if (ngl == 0) cp.op_offload = false;
    llama_context * ctx = llama_init_from_model(model, cp);
    if (!ctx) { fprintf(stderr, "cannot create context\n"); return 2; }

    // warm-up: one prompt pass, discarded
    decode_or_die(ctx, llama_batch_get_one(prompt.data(), (int32_t) prompt.size()));
    llama_memory_clear(llama_get_memory(ctx), true);

    std::vector<llama_token> ids_first;
    std::vector<double> prefill_ms, decode_ms_mean;
    bool ids_agree = true;
    for (int r = 0; r < reps; r++) {
        llama_memory_clear(llama_get_memory(ctx), true);
        std::vector<llama_token> ids;
        double t0 = now_ms();
        decode_or_die(ctx, llama_batch_get_one(prompt.data(), (int32_t) prompt.size()));
        llama_token next = argmax(ctx, n_vocab);
        double t1 = now_ms();
        ids.push_back(next);
        for (int i = 1; i < n_gen; i++) {
            decode_or_die(ctx, llama_batch_get_one(&next, 1));
            next = argmax(ctx, n_vocab);
            ids.push_back(next);
        }
        double t2 = now_ms();
        prefill_ms.push_back(t1 - t0);
        decode_ms_mean.push_back(n_gen > 1 ? (t2 - t1) / (n_gen - 1) : 0.0);
        if (r == 0) ids_first = ids; else if (ids != ids_first) ids_agree = false;
    }

    auto list = [](const std::vector<double> & v) {
        std::string s;
        char b[32];
        for (size_t i = 0; i < v.size(); i++) { snprintf(b, sizeof b, "%s%.3f", i ? ", " : "", v[i]); s += b; }
        return s;
    };
    std::string ids_s, text;
    for (size_t i = 0; i < ids_first.size(); i++) {
        ids_s += (i ? ", " : "") + std::to_string(ids_first[i]);
        char piece[256];
        int n = llama_token_to_piece(vocab, ids_first[i], piece, sizeof piece, 0, true);
        if (n > 0) text.append(piece, n);
    }
    std::string esc;
    for (char c : text) {
        if (c == '"' || c == '\\') { esc += '\\'; esc += c; }
        else if (c == '\n') esc += "\\n";
        else if ((unsigned char) c < 0x20) { char b[8]; snprintf(b, sizeof b, "\\u%04x", c); esc += b; }
        else esc += c;
    }
    printf("{\"threads\": %d, \"n_gpu_layers\": %d, \"prompt_tokens\": %zu, \"n_gen\": %d, \"reps\": %d, "
           "\"prefill_ms\": [%s], \"decode_ms_per_token\": [%s], \"ids_agree_across_reps\": %s, "
           "\"greedy_ids\": [%s], \"greedy_text\": \"%s\"}\n",
           threads, ngl, prompt.size(), n_gen, reps, list(prefill_ms).c_str(), list(decode_ms_mean).c_str(),
           ids_agree ? "true" : "false", ids_s.c_str(), esc.c_str());

    llama_free(ctx);
    llama_model_free(model);
    llama_backend_free();
    return ids_agree ? 0 : 5;
}
