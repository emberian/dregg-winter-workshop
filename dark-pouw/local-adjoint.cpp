// Private buyer-side coprocessor. No sockets, files, key material on argv,
// or public output. Both pipes carry sensitive verifier state.
#include "stream-gpu.h"
#include <cstdio>
#include <cstring>
#include <memory>
#include <openssl/crypto.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <unistd.h>

using namespace dpw;

static bool pipe_fd(int fd) {
    struct stat s{};
    return fstat(fd, &s) == 0 && S_ISFIFO(s.st_mode);
}

struct private_words : std::vector<uint64_t> {
    using std::vector<uint64_t>::vector;
    ~private_words() { if (!empty()) OPENSSL_cleanse(data(), size() * sizeof(uint64_t)); }
};

int main() {
    const uint32_t one = 1;
    const rlimit no_core{0, 0};
    if (!pipe_fd(0) || !pipe_fd(1) || *(const uint8_t *) &one != 1 ||
        setrlimit(RLIMIT_CORE, &no_core) != 0) return 1;
    if (setvbuf(stdin, nullptr, _IONBF, 0) || setvbuf(stdout, nullptr, _IONBF, 0)) return 1;
    set_threads(2);
    std::string err;
    std::unique_ptr<gpu_ctx, decltype(&gpu_free)> ctx(gpu_init(err), gpu_free);
    if (!ctx) { fprintf(stderr, "adjoint GPU: %s\n", err.c_str()); return 1; }
    auto engine = stream_gpu::open(ctx.get(), err);
    if (!engine || !engine->supports_pack_blocks_gpu(2048)) {
        fprintf(stderr, "local Vulkan adjoint unavailable: %s\n", err.c_str());
        return 1;
    }
    fprintf(stderr, "buyer local adjoint: %s\n", gpu_desc(ctx.get()).c_str());
    if (fwrite("DRGADJ01", 1, 8, stdout) != 8) return 4;
    for (;;) {
        uint64_t header[4];
        const size_t got = fread(header, 1, sizeof(header), stdin);
        if (!got && feof(stdin)) return 0;
        if (got != sizeof(header) || memcmp(header, "DRGADJ01", 8)) return 2;
        const uint64_t layer = header[1], k = header[2], n = header[3];
        if (k < 2048 || k > 16384 || k % 128 || n == 0 || n > 32768 || k * n > (1u << 26)) return 2;
        digest seed;
        std::vector<int8_t> weights(k * n);
        private_words probes(2 * ((n + 2047) / 2048) * 2048);
        if (fread(seed.data(), 1, seed.size(), stdin) != seed.size() ||
            fread(weights.data(), 1, weights.size(), stdin) != weights.size() ||
            fread(probes.data(), 8, probes.size(), stdin) != probes.size()) return 2;
        stream_weight w;
        w.k = (int64_t) k; w.n = (int64_t) n; w.w8 = weights.data();
        private_words adj, plus, minus;
        if (!engine->local_adjoint(seed, layer, w, probes, adj, plus, minus, err)) {
            fprintf(stderr, "local adjoint failed: %s\n", err.c_str());
            return 3;
        }
        if (fwrite(header, 1, sizeof(header), stdout) != sizeof(header)) return 4;
        for (auto * v : {&plus, &minus, &adj}) {
            if (fwrite(v->data(), 8, v->size(), stdout) != v->size()) return 4;
        }
        if (fflush(stdout)) return 4;
    }
}
