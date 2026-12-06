// llama-dark-pouw-worker: the untrusted miner as its own process. It holds the public PTQ1_0 weights of a GGUF file
// (on the GPU when one is compiled in) and answers the split protocol (dpw-split.h) over persistent TCP
// connections. It never receives a secret key or a plaintext activation.
//
//   llama-dark-pouw-worker --model m.gguf [--host 127.0.0.1] [--port 0] [--port-file path] [--mode any|stream|zc|lpn]
//                          [--key-file path] [--manifest-root hex64] [--model-id n] [--y-ring-size n] [--verify-gpu-twice]
//                          [--no-prestage] [--no-gpu] [--no-gpu-pack] [--pack-batch-rows n] [--weight-cache-mb n] [--threads n]
//                          [--max-frame-mb n] [--max-fused-mb n] [--io-timeout-ms n] [--handshake-timeout-ms n] [--max-clients n]
//                          [--inject-fault-call n] [--once] [--verbose] [--dead-drop]
//
// The stream packing blocks are computed on the GPU; --no-gpu-pack computes them on the CPU (same blocks, for timing).
//
// --key-file holds the worker's RFC 8032 Ed448 seed as 57 raw bytes or 114 hex chars; a missing file is created with a
// fresh seed and mode 0600. Without --key-file the worker signs with an ephemeral key.
//
// --dead-drop adds the dead-drop board (dead-drop.h): epochs outlive connections, several clients may stay connected,
// and --model is optional. With --once the worker exits when its last client has left.
//
// Clients are not authenticated: listen on a loopback or private address only.
#include "dead-drop.h"
#include "dpw-split.h"
#include "ggml.h"
#include "gguf.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <climits>
#include <csignal>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <exception>
#include <limits>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>

using namespace dpw;

namespace {

constexpr uint32_t MSG_STREAM_QUERY_AUTH = 13;
// QAUTH wire: body (120) || client Ed448 pubkey (57) || Ed448 signature (114) over "DRGCHN/QAUTH/v1" || body.
constexpr size_t QAUTH_BODY_BYTES = 120;
constexpr size_t QAUTH_WIRE_BYTES = QAUTH_BODY_BYTES + 57 + 114;
constexpr size_t QAUTH_MSG_BYTES = 15 + QAUTH_BODY_BYTES;
// StreamReceipt "DRGCHN/SRCPT/v1": channel 32 | worker Ed448 pubkey 57 | model_id u64 | layer u32 | rows u32 | seq u64 |
// min_slot u64 | query_root 32 | ksk_root 32 | y_root 32 | b_star_root 32 | fee u64.
constexpr size_t STREAM_RECEIPT_BYTES = 32 + 57 + 8 + 4 + 4 + 8 + 8 + 4 * 32 + 8;
constexpr size_t SIGNED_STREAM_RECEIPT_BYTES = STREAM_RECEIPT_BYTES + 114;
static_assert(QAUTH_WIRE_BYTES == 291 && QAUTH_MSG_BYTES == 135, "QAUTH wire layout");
static_assert(STREAM_RECEIPT_BYTES == 257 && SIGNED_STREAM_RECEIPT_BYTES == 371, "StreamReceipt wire layout");
constexpr size_t SUB_CHUNK = 16;
constexpr size_t PACKED58_SUB16_BYTES = 116;
constexpr size_t MAX_FUSED_PARTS = 16;
constexpr size_t RX_GROW_STEP = 1ull << 20; // 1 MiB incremental growth prevents forged-length OOM
constexpr size_t FRAME_HEAD_BYTES = 16;
constexpr size_t MAX_TRACKED_SESSIONS = 32;

std::atomic<bool> g_stop{false};

void handle_stop_signal(int) {
    g_stop.store(true, std::memory_order_relaxed);
}

using steady_clock_t = std::chrono::steady_clock;

int64_t elapsed_ms(steady_clock_t::time_point since, steady_clock_t::time_point now) {
    return std::chrono::duration_cast<std::chrono::milliseconds>(now - since).count();
}

bool parse_u64_strict(const std::string & s, uint64_t & out) {
    if (s.empty() || s[0] == '-' || s[0] == '+') return false;
    char * end = nullptr;
    errno = 0;
    const unsigned long long v = std::strtoull(s.c_str(), &end, 10);
    if (errno != 0 || !end || *end != '\0') return false;
    out = (uint64_t) v;
    return true;
}

bool parse_int_range(const std::string & s, int lo, int hi, int & out) {
    if (s.empty()) return false;
    char * end = nullptr;
    errno = 0;
    const long long v = std::strtoll(s.c_str(), &end, 10);
    if (errno != 0 || !end || *end != '\0' || v < lo || v > hi) return false;
    out = (int) v;
    return true;
}

inline uint32_t read_u32_le(const uint8_t * p) {
    uint32_t v = 0;
    std::memcpy(&v, p, 4);
    return v;
}

inline uint64_t read_u64_le(const uint8_t * p) {
    uint64_t v = 0;
    std::memcpy(&v, p, 8);
    return v;
}

inline void write_u32_le(uint8_t * p, uint32_t v) {
    std::memcpy(p, &v, 4);
}

inline void write_u64_le(uint8_t * p, uint64_t v) {
    std::memcpy(p, &v, 8);
}

bool set_nonblocking(int fd) {
    const int flags = ::fcntl(fd, F_GETFL, 0);
    if (flags < 0) return false;
    return ::fcntl(fd, F_SETFL, flags | O_NONBLOCK) == 0;
}

// ---------------------------------------------------------------- Dispute58 canonical commitments (opt-in on QAUTH)

bool pack58_sub16(const uint64_t * vals, uint8_t out[PACKED58_SUB16_BYTES]) {
    std::memset(out, 0, PACKED58_SUB16_BYTES);
    size_t bit_pos = 0;
    for (size_t i = 0; i < SUB_CHUNK; ++i) {
        if (vals[i] >= STREAM_Q) return false;
        uint64_t x = vals[i];
        size_t rem = 58;
        while (rem > 0) {
            const size_t byte_idx = bit_pos >> 3;
            const size_t bit_off = bit_pos & 7;
            const size_t take = std::min(rem, 8 - bit_off);
            const uint64_t mask = (1ull << take) - 1;
            out[byte_idx] |= (uint8_t) ((x & mask) << bit_off);
            x >>= take;
            bit_pos += take;
            rem -= take;
        }
    }
    return true;
}

digest merkle58_root(const char * node_dom, std::vector<digest> leaves) {
    if (leaves.empty()) return digest{};
    size_t pow2 = 1;
    while (pow2 < leaves.size()) pow2 <<= 1;
    leaves.resize(pow2, digest{});
    while (leaves.size() > 1) {
        std::vector<digest> next(leaves.size() / 2);
        for (size_t i = 0; i < next.size(); ++i) {
            sha256_hasher h;
            h.update_str(node_dom);
            h.update(leaves[2 * i].data(), 32);
            h.update(leaves[2 * i + 1].data(), 32);
            next[i] = h.finalize();
        }
        leaves = std::move(next);
    }
    return leaves[0];
}

bool compute_q58_root(const std::vector<uint64_t> & b_mod_q, size_t rows, size_t dim_k, digest & out_root) {
    if (rows == 0 || dim_k == 0 || (dim_k % SUB_CHUNK) != 0 || b_mod_q.size() != rows * dim_k) return false;
    const size_t steps_per_row = dim_k / SUB_CHUNK;
    std::vector<digest> leaves;
    leaves.reserve(rows * steps_per_row);
    uint8_t packed[PACKED58_SUB16_BYTES];
    for (size_t t = 0; t < rows; ++t) {
        for (size_t s = 0; s < steps_per_row; ++s) {
            if (!pack58_sub16(b_mod_q.data() + t * dim_k + s * SUB_CHUNK, packed)) return false;
            sha256_hasher h;
            h.update_str("DPW/Q58/CHUNK/v1");
            h.update_u32((uint32_t) t);
            h.update_u32((uint32_t) s);
            h.update(packed, PACKED58_SUB16_BYTES);
            leaves.push_back(h.finalize());
        }
    }
    out_root = merkle58_root("DPW/Q58/NODE/v1", std::move(leaves));
    return true;
}

bool compute_ksk58_root(const std::vector<std::vector<uint64_t>> & ksk_rows, size_t rows, digest & out_root) {
    if (rows == 0 || rows > ksk_rows.size()) return false;
    const size_t row_len = ksk_rows[0].size();
    if (row_len == 0 || (row_len % SUB_CHUNK) != 0) return false;
    const size_t steps = row_len / SUB_CHUNK;
    std::vector<digest> top_leaves;
    top_leaves.reserve(rows);
    uint8_t packed[PACKED58_SUB16_BYTES];
    for (size_t t = 0; t < rows; ++t) {
        if (ksk_rows[t].size() != row_len) return false;
        std::vector<digest> row_leaves;
        row_leaves.reserve(steps);
        for (size_t s = 0; s < steps; ++s) {
            if (!pack58_sub16(ksk_rows[t].data() + s * SUB_CHUNK, packed)) return false;
            sha256_hasher h;
            h.update_str("DPW/KSK58/CHUNK/v1");
            h.update_u32((uint32_t) t);
            h.update_u32((uint32_t) s);
            h.update(packed, PACKED58_SUB16_BYTES);
            row_leaves.push_back(h.finalize());
        }
        const digest rroot = merkle58_root("DPW/KSK58/NODE/v1", std::move(row_leaves));
        sha256_hasher th;
        th.update_str("DPW/KROW/ROW/v1");
        th.update_u32((uint32_t) t);
        th.update(rroot.data(), 32);
        top_leaves.push_back(th.finalize());
    }
    out_root = merkle58_root("DPW/KROW/NODE/v1", std::move(top_leaves));
    return true;
}

bool compute_cell58_root(const char * leaf_dom, const char * node_dom, const std::vector<uint64_t> & vals, digest & out_root) {
    if (vals.empty()) return false;
    std::vector<digest> leaves;
    leaves.reserve(vals.size());
    for (size_t i = 0; i < vals.size(); ++i) {
        if (vals[i] >= STREAM_Q) return false;
        sha256_hasher h;
        h.update_str(leaf_dom);
        h.update_u32((uint32_t) i);
        h.update_u64(vals[i]);
        leaves.push_back(h.finalize());
    }
    out_root = merkle58_root(node_dom, std::move(leaves));
    return true;
}

bool unpack_bits_le(const uint8_t * src, size_t src_len, size_t count, int bits, std::vector<uint64_t> & out) {
    if (bits <= 0 || bits > 64) return false;
    if (packed_bytes(count, bits) > src_len) return false;
    out.assign(count, 0);
    const uint64_t mask = bits == 64 ? ~0ull : ((1ull << bits) - 1);
    size_t bit_pos = 0;
    for (size_t i = 0; i < count; ++i) {
        uint64_t v = 0;
        int got = 0;
        while (got < bits) {
            const size_t bi = bit_pos >> 3;
            const int bo = (int) (bit_pos & 7);
            const int take = std::min(bits - got, 8 - bo);
            const uint8_t part = (uint8_t) ((src[bi] >> bo) & ((1u << take) - 1));
            v |= ((uint64_t) part) << got;
            got += take;
            bit_pos += (size_t) take;
        }
        out[i] = v & mask;
    }
    return true;
}

struct parsed_qauth {
    digest channel{};
    uint64_t seq = 0;
    digest query_root{};
    digest ksk_root{};
    uint64_t min_slot = 0;
    uint64_t fee = 0;
    ed448_pub client_pubkey{};
    ed448_sig signature{};

    static bool parse_and_verify(const bytes & payload, parsed_qauth & out) {
        if (payload.size() != QAUTH_WIRE_BYTES) return false;
        const uint8_t * p = payload.data();
        std::memcpy(out.channel.data(), p + 0, 32);
        out.seq = read_u64_le(p + 32);
        std::memcpy(out.query_root.data(), p + 40, 32);
        std::memcpy(out.ksk_root.data(), p + 72, 32);
        out.min_slot = read_u64_le(p + 104);
        out.fee = read_u64_le(p + 112);
        std::memcpy(out.client_pubkey.data(), p + QAUTH_BODY_BYTES, out.client_pubkey.size());
        std::memcpy(out.signature.data(), p + QAUTH_BODY_BYTES + out.client_pubkey.size(), out.signature.size());

        uint8_t msg[QAUTH_MSG_BYTES];
        std::memcpy(msg, "DRGCHN/QAUTH/v1", 15);
        std::memcpy(msg + 15, p, QAUTH_BODY_BYTES);
        return ed448_verify_strict(out.client_pubkey, msg, QAUTH_MSG_BYTES, out.signature);
    }
};

struct tracked_group {
    uint64_t layer_id = 0;
    size_t k = 0;
    size_t n = 0;
    size_t ring_n = 0;
};

struct tracked_session {
    uint64_t sid = 0;
    size_t rows = 0;
    size_t ell = 0;
    size_t ring_n = 0;
    std::vector<std::vector<uint64_t>> ksk_rows;
    bool has_cached_ksk_root = false;
    size_t cached_ksk_rows = 0;
    digest cached_ksk_root{};
};

// ---------------------------------------------------------------- Model file & refcounted fused tensor cache

struct model_file {
    gguf_context * g = nullptr;
    ggml_context * meta = nullptr;
    const uint8_t * base = nullptr;
    size_t size = 0;
    size_t max_fused_bytes = 256ull << 20;

    mutable std::mutex fused_mu;
    mutable std::map<std::string, std::weak_ptr<std::vector<uint8_t>>> fused;
    mutable size_t total_fused_bytes = 0;

    model_file() = default;
    model_file(const model_file &) = delete;
    model_file & operator=(const model_file &) = delete;

    ~model_file() {
        close();
    }

    void close() {
        if (base && size > 0) {
            ::munmap(const_cast<uint8_t *>(base), size);
        }
        base = nullptr;
        size = 0;
        if (meta) {
            ggml_free(meta);
            meta = nullptr;
        }
        if (g) {
            gguf_free(g);
            g = nullptr;
        }
    }

    bool open(const char * path) {
        close();
        gguf_init_params ip{true, &meta};
        g = gguf_init_from_file(path, ip);
        if (!g || !meta) {
            close();
            return false;
        }
        const int fd = ::open(path, O_RDONLY);
        if (fd < 0) {
            close();
            return false;
        }
        struct stat st{};
        if (fstat(fd, &st) != 0 || st.st_size <= 0) {
            ::close(fd);
            close();
            return false;
        }
        size = (size_t) st.st_size;
        void * m = ::mmap(nullptr, size, PROT_READ, MAP_PRIVATE, fd, 0);
        ::close(fd);
        if (m == MAP_FAILED) {
            size = 0;
            close();
            return false;
        }
        base = (const uint8_t *) m;
        return true;
    }

    const uint8_t * ptq1_single(const std::string & name, int64_t k, int64_t n, size_t * out_nbytes = nullptr) const {
        if (!g || !meta || !base || k <= 0 || n <= 0) return nullptr;
        const int64_t blk_elems = ggml_blck_size(GGML_TYPE_PTQ1_0);
        if (blk_elems <= 0 || (k % blk_elems) != 0) return nullptr;
        const int64_t idx = gguf_find_tensor(g, name.c_str());
        if (idx < 0) return nullptr;
        const ggml_tensor * t = ggml_get_tensor(meta, name.c_str());
        if (!t || t->type != GGML_TYPE_PTQ1_0 || t->ne[0] != k || t->ne[1] != n || t->ne[2] != 1 || t->ne[3] != 1) {
            return nullptr;
        }
        const size_t data_off = gguf_get_data_offset(g);
        const size_t tensor_off = gguf_get_tensor_offset(g, idx);
        const size_t nbytes = ggml_nbytes(t);
        if (data_off > size || tensor_off > size - data_off) return nullptr;
        const size_t off = data_off + tensor_off;
        if (nbytes > size - off) return nullptr;
        if (out_nbytes) *out_nbytes = nbytes;
        return base + off;
    }

    const uint8_t * ptq1(const std::string & name, int64_t k, int64_t n,
                         std::vector<std::shared_ptr<std::vector<uint8_t>>> & client_held) const {
        if (!g) return nullptr;
        if (name.find('+') != std::string::npos) return fused_ptq1(name, k, n, client_held);
        return ptq1_single(name, k, n);
    }

    // Two-pass validated, refcounted column-wise fusion for '+'-joined tensor names.
    // Validates every part tensor and exact total dimensions BEFORE allocating, rejects duplicate parts
    // and budget overruns, and releases fused buffers automatically when the last referencing client closes.
    const uint8_t * fused_ptq1(const std::string & name, int64_t k, int64_t n,
                               std::vector<std::shared_ptr<std::vector<uint8_t>>> & client_held) const {
        if (!g || !meta || !base || k <= 0 || n <= 0) return nullptr;
        const int64_t blk_elems = ggml_blck_size(GGML_TYPE_PTQ1_0);
        if (blk_elems <= 0 || (k % blk_elems) != 0) return nullptr;
        const size_t row_sz = ggml_row_size(GGML_TYPE_PTQ1_0, k);
        if (row_sz == 0 || (uint64_t) n > std::numeric_limits<size_t>::max() / row_sz) return nullptr;
        const size_t want = row_sz * (size_t) n;

        // Pass 1: validate every part tensor and exact total column/byte count with zero tensor allocation.
        struct part_slice {
            const uint8_t * data;
            size_t nbytes;
        };
        std::vector<part_slice> slices;
        std::unordered_set<std::string> seen_parts;
        int64_t cols = 0;
        size_t total_bytes = 0;
        for (size_t start = 0;;) {
            if (slices.size() >= MAX_FUSED_PARTS) return nullptr;
            const size_t end = name.find('+', start);
            const std::string part = name.substr(start, end == std::string::npos ? std::string::npos : end - start);
            if (part.empty() || !seen_parts.insert(part).second) return nullptr;
            const ggml_tensor * t = ggml_get_tensor(meta, part.c_str());
            if (!t || t->ne[1] <= 0) return nullptr;
            size_t nb = 0;
            const uint8_t * p = ptq1_single(part, k, t->ne[1], &nb);
            if (!p) return nullptr;
            if (t->ne[1] > n - cols || nb > want - total_bytes) return nullptr;
            cols += t->ne[1];
            total_bytes += nb;
            slices.push_back({p, nb});
            if (end == std::string::npos) break;
            start = end + 1;
        }
        if (slices.size() < 2 || cols != n || total_bytes != want) return nullptr;

        // Pass 2: reuse live cached allocation or allocate under strict fused-memory cap.
        std::shared_ptr<std::vector<uint8_t>> sp;
        {
            std::lock_guard<std::mutex> lk(fused_mu);
            const auto it = fused.find(name);
            if (it != fused.end()) {
                sp = it->second.lock();
                if (sp && sp->size() == want) {
                    if (std::find(client_held.begin(), client_held.end(), sp) == client_held.end()) {
                        client_held.push_back(sp);
                    }
                    return sp->data();
                }
                fused.erase(it);
            }
            if (want > max_fused_bytes || total_fused_bytes > max_fused_bytes - want) {
                fprintf(stderr, "dark-pouw worker: fused tensor %s (%zu B) exceeds fused cache cap (%zu B)\n",
                        name.c_str(), want, max_fused_bytes);
                return nullptr;
            }
            try {
                auto * raw_vec = new std::vector<uint8_t>();
                raw_vec->resize(want);
                size_t off = 0;
                for (const part_slice & ps : slices) {
                    std::memcpy(raw_vec->data() + off, ps.data, ps.nbytes);
                    off += ps.nbytes;
                }
                total_fused_bytes += want;
                const model_file * self = this;
                std::string key = name;
                sp = std::shared_ptr<std::vector<uint8_t>>(raw_vec, [self, key, want](std::vector<uint8_t> * ptr) {
                    delete ptr;
                    std::lock_guard<std::mutex> dlk(self->fused_mu);
                    if (self->total_fused_bytes >= want) {
                        self->total_fused_bytes -= want;
                    } else {
                        self->total_fused_bytes = 0;
                    }
                    auto fit = self->fused.find(key);
                    if (fit != self->fused.end() && fit->second.expired()) {
                        self->fused.erase(fit);
                    }
                });
                fused[name] = sp;
            } catch (const std::bad_alloc &) {
                fprintf(stderr, "dark-pouw worker: OOM allocating fused tensor %s (%zu B)\n", name.c_str(), want);
                return nullptr;
            }
        }
        client_held.push_back(sp);
        return sp->data();
    }
};

// ---------------------------------------------------------------- Non-blocking per-client connection state

struct client_conn {
    int fd = -1;
    // Declaration order matters: `service` MUST be declared after `held_fused` so `~miner_service()`
    // joins its background packer thread before any fused tensor buffers are released.
    std::vector<std::shared_ptr<std::vector<uint8_t>>> held_fused;
    std::unique_ptr<miner_service> service;

    steady_clock_t::time_point accepted_at = steady_clock_t::now();
    bool seen_first_frame = false;

    // Non-blocking incremental frame reader
    uint8_t rx_hdr[FRAME_HEAD_BYTES]{};
    size_t rx_hdr_got = 0;
    uint32_t rx_type = 0;
    size_t rx_len = 0;
    bytes rx_buf;
    size_t rx_got = 0;
    bool rx_active = false;
    steady_clock_t::time_point rx_started_at{};

    // Non-blocking outgoing frame queue
    std::deque<bytes> tx_queue;
    size_t tx_off = 0;
    steady_clock_t::time_point tx_started_at{};

    // Optional Dispute58 QAUTH tracking (active only when client sends MSG_STREAM_QUERY_AUTH)
    std::unordered_map<uint64_t, tracked_group> groups;
    std::deque<tracked_session> sessions;
    bool has_pending_qauth = false;
    parsed_qauth pending_qauth{};
    std::string pending_qauth_err;

    uint64_t frames = 0, in_bytes = 0, out_bytes = 0;

    void enqueue_frame(uint32_t type, const bytes & payload) {
        bytes frame(FRAME_HEAD_BYTES + payload.size());
        write_u32_le(frame.data() + 0, WIRE_MAGIC);
        write_u32_le(frame.data() + 4, type);
        write_u64_le(frame.data() + 8, (uint64_t) payload.size());
        if (!payload.empty()) {
            std::memcpy(frame.data() + FRAME_HEAD_BYTES, payload.data(), payload.size());
        }
        if (tx_queue.empty()) {
            tx_started_at = steady_clock_t::now();
        }
        tx_queue.push_back(std::move(frame));
    }

    // Attempt to flush queued output without blocking. Returns false on fatal socket error.
    bool flush_tx() {
        while (!tx_queue.empty()) {
            const bytes & front = tx_queue.front();
            const size_t left = front.size() - tx_off;
#ifdef MSG_NOSIGNAL
            const int flags = MSG_NOSIGNAL;
#else
            const int flags = 0;
#endif
            const ssize_t n = ::send(fd, front.data() + tx_off, left, flags);
            if (n > 0) {
                tx_off += (size_t) n;
                if (tx_off == front.size()) {
                    tx_queue.pop_front();
                    tx_off = 0;
                    if (!tx_queue.empty()) {
                        tx_started_at = steady_clock_t::now();
                    }
                }
            } else if (n < 0 && errno == EINTR) {
                continue;
            } else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
                return true;
            } else {
                return false;
            }
        }
        return true;
    }

    // Read available bytes into current frame without blocking.
    // Returns: 1 = complete frame ready, 0 = need more data (EAGAIN), -1 = EOF or fatal/malformed error.
    int poll_rx(size_t max_frame_bytes, uint32_t & out_type, bytes & out_payload) {
        for (;;) {
            if (rx_hdr_got < FRAME_HEAD_BYTES) {
                const ssize_t n = ::recv(fd, rx_hdr + rx_hdr_got, FRAME_HEAD_BYTES - rx_hdr_got, 0);
                if (n > 0) {
                    if (!rx_active) {
                        rx_active = true;
                        rx_started_at = steady_clock_t::now();
                    }
                    rx_hdr_got += (size_t) n;
                    if (rx_hdr_got == FRAME_HEAD_BYTES) {
                        const uint32_t magic = read_u32_le(rx_hdr + 0);
                        rx_type = read_u32_le(rx_hdr + 4);
                        const uint64_t len64 = read_u64_le(rx_hdr + 8);
                        if (magic != WIRE_MAGIC || len64 > max_frame_bytes || len64 > WIRE_MAX_FRAME) {
                            return -1;
                        }
                        rx_len = (size_t) len64;
                        rx_got = 0;
                        rx_buf.clear();
                        if (rx_len == 0) {
                            out_type = rx_type;
                            out_payload.clear();
                            rx_hdr_got = 0;
                            rx_active = false;
                            seen_first_frame = true;
                            return 1;
                        }
                    }
                    continue;
                }
                if (n == 0) return -1;
                if (errno == EINTR) continue;
                if (errno == EAGAIN || errno == EWOULDBLOCK) return 0;
                return -1;
            }

            if (rx_got < rx_len) {
                if (rx_buf.size() <= rx_got) {
                    const size_t target = std::min(rx_len, rx_got + RX_GROW_STEP);
                    try {
                        rx_buf.resize(target);
                    } catch (const std::bad_alloc &) {
                        return -1;
                    }
                }
                const ssize_t n = ::recv(fd, rx_buf.data() + rx_got, rx_buf.size() - rx_got, 0);
                if (n > 0) {
                    rx_got += (size_t) n;
                    if (rx_got == rx_len) {
                        rx_buf.resize(rx_len);
                        out_type = rx_type;
                        out_payload = std::move(rx_buf);
                        rx_buf.clear();
                        rx_hdr_got = 0;
                        rx_len = 0;
                        rx_got = 0;
                        rx_active = false;
                        seen_first_frame = true;
                        return 1;
                    }
                    continue;
                }
                if (n == 0) return -1;
                if (errno == EINTR) continue;
                if (errno == EAGAIN || errno == EWOULDBLOCK) return 0;
                return -1;
            }
        }
    }

    void track_register(const bytes & payload) {
        wire_in in(payload);
        group_desc d;
        if (!d.read(in)) return;
        if (d.scheme != split_scheme::stream || d.chunks() != 1 || d.members.size() != 1) return;
        groups[d.id] = tracked_group{
            d.layers[0],
            (size_t) d.members[0].k,
            (size_t) d.members[0].n,
            (size_t) d.n,
        };
    }

    void track_session(const bytes & payload) {
        wire_in in(payload);
        tracked_session ts;
        ts.sid = in.u64();
        const uint32_t ring_n = in.u32();
        const uint32_t z_bits = in.u32();
        const uint32_t ell = in.u32();
        const bool prod = in.u8() != 0;
        (void) in.dig(); // seed
        const uint32_t rows = in.u32();
        const stream_params sp{(int) ring_n, (int) z_bits, (int) ell, prod};
        if (!in.ok || !sp.valid() || rows < 1 || rows > 4096) return;
        ts.rows = rows;
        ts.ell = ell;
        ts.ring_n = ring_n;
        ts.ksk_rows.resize(rows);
        for (auto & krow : ts.ksk_rows) {
            krow.resize((size_t) ell * ring_n);
            if (!in.packed(krow.data(), krow.size(), STREAM_Q_BITS)) return;
            for (uint64_t v : krow) {
                if (v >= STREAM_Q) return;
            }
        }
        sessions.push_back(std::move(ts));
        while (sessions.size() > MAX_TRACKED_SESSIONS) {
            sessions.pop_front();
        }
    }

    tracked_session * find_session(uint64_t sid) {
        for (auto it = sessions.rbegin(); it != sessions.rend(); ++it) {
            if (it->sid == sid) return &(*it);
        }
        return nullptr;
    }
};

void write_error_reply(const std::string & msg, uint32_t & rt, bytes & reply) {
    wire_out o;
    o.str(msg);
    rt = MSG_ERROR;
    reply = std::move(o.b);
}

bool handle_client_frame(client_conn & c, uint32_t type, const bytes & payload,
                         const worker_identity & id, const y_ring_buffer & y_ring,
                         uint64_t model_id, uint32_t & rt, bytes & reply) {
    if (type == MSG_STREAM_QUERY_AUTH) {
        parsed_qauth qa;
        if (!parsed_qauth::parse_and_verify(payload, qa)) {
            c.has_pending_qauth = true;
            c.pending_qauth_err = "invalid QAUTH wire payload or Ed448 signature";
        } else {
            c.has_pending_qauth = true;
            c.pending_qauth = qa;
            c.pending_qauth_err.clear();
        }
        return false; // pipelined pre-execution frame, no reply
    }

    // Enforce pending QAUTH strictly against the immediately following MSG_STREAM_QUERY.
    const bool use_qauth = (type == MSG_STREAM_QUERY && c.has_pending_qauth);
    parsed_qauth qauth{};
    std::string qauth_err;
    if (use_qauth) {
        qauth = c.pending_qauth;
        qauth_err = std::move(c.pending_qauth_err);
        c.has_pending_qauth = false;
        c.pending_qauth_err.clear();
    }

    uint64_t q_sid = 0, q_gid = 0;
    size_t q_rows = 0;
    tracked_group tg{};
    if (use_qauth) {
        if (!qauth_err.empty()) {
            write_error_reply(qauth_err, rt, reply);
            return true;
        }
        if (payload.size() < 20) {
            write_error_reply("truncated stream query under QAUTH", rt, reply);
            return true;
        }
        q_sid = read_u64_le(payload.data() + 0);
        q_gid = read_u64_le(payload.data() + 8);
        q_rows = (size_t) read_u32_le(payload.data() + 16);
        const auto git = c.groups.find(q_gid);
        tracked_session * ts = c.find_session(q_sid);
        if (git == c.groups.end() || !ts || q_rows == 0 || q_rows > ts->rows) {
            write_error_reply("unknown stream group or session for QAUTH", rt, reply);
            return true;
        }
        tg = git->second;
        std::vector<uint64_t> b_mod_q;
        if (!unpack_bits_le(payload.data() + 20, payload.size() - 20, q_rows * tg.k, STREAM_Q_BITS, b_mod_q)) {
            write_error_reply("truncated stream query residues under QAUTH", rt, reply);
            return true;
        }
        digest q_root{};
        if (!compute_q58_root(b_mod_q, q_rows, tg.k, q_root) || q_root != qauth.query_root) {
            write_error_reply("QAUTH query_root mismatch", rt, reply);
            return true;
        }
        if (!ts->has_cached_ksk_root || ts->cached_ksk_rows != q_rows) {
            if (!compute_ksk58_root(ts->ksk_rows, q_rows, ts->cached_ksk_root)) {
                write_error_reply("failed to compute KSK root for QAUTH", rt, reply);
                return true;
            }
            ts->cached_ksk_rows = q_rows;
            ts->has_cached_ksk_root = true;
        }
        if (ts->cached_ksk_root != qauth.ksk_root) {
            write_error_reply("QAUTH ksk_root mismatch", rt, reply);
            return true;
        }
    }

    bool has_reply = false;
    try {
        has_reply = c.service->handle(type, payload, rt, reply);
    } catch (const std::exception & e) {
        fprintf(stderr, "dark-pouw worker: unhandled exception in frame type %u: %s\n", type, e.what());
        write_error_reply(std::string("worker internal error: ") + e.what(), rt, reply);
        return true;
    }

    if (type == MSG_REGISTER && has_reply && rt == MSG_OK) {
        c.track_register(payload);
    } else if (type == MSG_SESSION) {
        c.track_session(payload);
    }

    if (use_qauth && has_reply && rt == MSG_OK) {
        if (reply.size() < 24 + WORKER_RECEIPT_WIRE_BYTES) {
            write_error_reply("malformed worker stream reply", rt, reply);
            return true;
        }
        worker_receipt wr;
        const size_t wr_off = reply.size() - WORKER_RECEIPT_WIRE_BYTES;
        if (!worker_receipt::from_bytes(reply.data() + wr_off, WORKER_RECEIPT_WIRE_BYTES, wr)) {
            write_error_reply("failed to parse WorkerReceipt for SignedStreamReceipt", rt, reply);
            return true;
        }
        const size_t blocks = (tg.n + tg.ring_n - 1) / tg.ring_n;
        const size_t padded_cols = blocks * tg.ring_n;
        const size_t bs_count = q_rows * padded_cols;
        const size_t bs_bytes = packed_bytes(bs_count, STREAM_Q_BITS);
        if (wr_off != 24 + bs_bytes) {
            write_error_reply("unexpected b* length for SignedStreamReceipt", rt, reply);
            return true;
        }
        std::vector<uint64_t> bs_padded;
        if (!unpack_bits_le(reply.data() + 24, bs_bytes, bs_count, STREAM_Q_BITS, bs_padded)) {
            write_error_reply("failed to unpack b* for SignedStreamReceipt", rt, reply);
            return true;
        }
        std::vector<uint64_t> b_star_live(q_rows * tg.n);
        for (size_t r = 0; r < q_rows; ++r) {
            std::memcpy(b_star_live.data() + r * tg.n, bs_padded.data() + r * padded_cols, tg.n * sizeof(uint64_t));
        }

        // Reconstruct row-major Y from the worker's Y ring buffer (must be enabled via --y-ring-size > 0).
        std::vector<uint64_t> y_row_major(q_rows * tg.n);
        for (size_t col = 0; col < tg.n; ++col) {
            y_col_opening op;
            if (!y_ring.open(wr.seq, (uint32_t) col, op) || op.rows != q_rows || op.values.size() != q_rows) {
                write_error_reply("Y ring unavailable for SignedStreamReceipt (enable --y-ring-size > 0)", rt, reply);
                return true;
            }
            for (size_t r = 0; r < q_rows; ++r) {
                y_row_major[r * tg.n + col] = op.values[r];
            }
        }

        digest y_root{}, b_star_root{};
        if (!compute_cell58_root("DPW/Y58/CELL/v1", "DPW/Y58/NODE/v1", y_row_major, y_root) ||
            !compute_cell58_root("DPW/B58/CELL/v1", "DPW/B58/NODE/v1", b_star_live, b_star_root)) {
            write_error_reply("non-canonical Y or b* residue for SignedStreamReceipt", rt, reply);
            return true;
        }

        uint8_t sr[STREAM_RECEIPT_BYTES];
        std::memcpy(sr + 0, qauth.channel.data(), 32);
        std::memcpy(sr + 32, id.pubkey.data(), 57);
        write_u64_le(sr + 89, model_id);
        write_u32_le(sr + 97, (uint32_t) tg.layer_id);
        write_u32_le(sr + 101, (uint32_t) q_rows);
        write_u64_le(sr + 105, qauth.seq);
        write_u64_le(sr + 113, qauth.min_slot);
        std::memcpy(sr + 121, qauth.query_root.data(), 32);
        std::memcpy(sr + 153, qauth.ksk_root.data(), 32);
        std::memcpy(sr + 185, y_root.data(), 32);
        std::memcpy(sr + 217, b_star_root.data(), 32);
        write_u64_le(sr + 249, qauth.fee);

        sha256_hasher dh;
        dh.update_str("DRGCHN/SRCPT/v1");
        dh.update(sr, STREAM_RECEIPT_BYTES);
        const digest rdigest = dh.finalize();

        uint8_t attest[47];
        std::memcpy(attest, "DRGCHN/SATTS/v1", 15);
        std::memcpy(attest + 15, rdigest.data(), 32);
        const ed448_sig sig = id.sign(attest, sizeof(attest));

        const size_t old_sz = reply.size();
        reply.resize(old_sz + SIGNED_STREAM_RECEIPT_BYTES);
        std::memcpy(reply.data() + old_sz, sr, STREAM_RECEIPT_BYTES);
        std::memcpy(reply.data() + old_sz + STREAM_RECEIPT_BYTES, sig.data(), sig.size());
    }

    return has_reply;
}

[[noreturn]] void usage() {
    fprintf(stderr, "usage: llama-dark-pouw-worker --model m.gguf [--host h] [--port p] [--port-file f] [--mode any|stream|zc|lpn]\n"
                    "       [--key-file path] [--manifest-root hex64] [--model-id n] [--y-ring-size n] [--verify-gpu-twice]\n"
                    "       [--no-prestage] [--no-gpu] [--no-gpu-pack] [--pack-batch-rows n] [--weight-cache-mb n] [--threads n]\n"
                    "       [--max-frame-mb n] [--max-fused-mb n] [--io-timeout-ms n] [--handshake-timeout-ms n] [--max-clients n]\n"
                    "       [--inject-fault-call n] [--zc-expand-mb n] [--once] [--verbose] [--dead-drop]\n");
    exit(2);
}

} // namespace

int main(int argc, char ** argv) {
    std::string model, host = "127.0.0.1", port = "0", port_file, key_file, manifest_root_hex;
    miner_options opt;
    bool use_gpu = true, once = false, drop = false;
    uint64_t model_id = 1;
    uint64_t max_frame_mb = 256;
    uint64_t max_fused_mb = 0; // 0 => auto (max(model_file.size, 256 MiB))
    int64_t io_timeout_ms = 30000;
    int64_t handshake_timeout_ms = 10000;
    size_t max_clients = 128;

    for (int i = 1; i < argc; ++i) {
        const std::string a = argv[i];
        auto value = [&]() -> std::string {
            if (i + 1 >= argc) usage();
            return argv[++i];
        };
        if (a == "--model") model = value();
        else if (a == "--host") host = value();
        else if (a == "--port") port = value();
        else if (a == "--port-file") port_file = value();
        else if (a == "--key-file") key_file = value();
        else if (a == "--manifest-root") manifest_root_hex = value();
        else if (a == "--model-id") {
            if (!parse_u64_strict(value(), model_id)) usage();
        } else if (a == "--y-ring-size") {
            uint64_t v = 0;
            if (!parse_u64_strict(value(), v) || v > 100000) usage();
            opt.y_ring_size = (size_t) v;
        } else if (a == "--verify-gpu-twice") opt.verify_gpu_twice = true;
        else if (a == "--mode") opt.mode = value();
        else if (a == "--no-prestage") opt.prestage = false;
        else if (a == "--no-gpu") use_gpu = false;
        else if (a == "--no-gpu-pack") opt.stream_gpu = false;
        else if (a == "--pack-batch-rows") {
            if (!parse_int_range(value(), 1, 65536, opt.pack_batch_rows)) usage();
        } else if (a == "--weight-cache-mb") {
            if (!parse_int_range(value(), 0, 1 << 20, opt.weight_cache_mb)) usage();
        } else if (a == "--threads") {
            int n = 0;
            if (!parse_int_range(value(), 1, 1024, n)) usage();
            set_threads(n);
        } else if (a == "--inject-fault-call") {
            uint64_t v = 0;
            if (!parse_u64_strict(value(), v) || v > (uint64_t) INT64_MAX) usage();
            opt.fault_call = (int64_t) v;
        } else if (a == "--zc-expand-mb") {
            if (!parse_int_range(value(), 0, 1 << 20, opt.zc_expand_mb)) usage();
        } else if (a == "--max-frame-mb") {
            if (!parse_u64_strict(value(), max_frame_mb) || max_frame_mb < 1 || max_frame_mb > 4096) usage();
        } else if (a == "--max-fused-mb") {
            if (!parse_u64_strict(value(), max_fused_mb) || max_fused_mb > (1ull << 20)) usage();
        } else if (a == "--io-timeout-ms") {
            uint64_t v = 0;
            if (!parse_u64_strict(value(), v) || v > 86400000ull) usage();
            io_timeout_ms = (int64_t) v;
        } else if (a == "--handshake-timeout-ms") {
            uint64_t v = 0;
            if (!parse_u64_strict(value(), v) || v > 86400000ull) usage();
            handshake_timeout_ms = (int64_t) v;
        } else if (a == "--max-clients") {
            uint64_t v = 0;
            if (!parse_u64_strict(value(), v) || v < 1 || v > 4096) usage();
            max_clients = (size_t) v;
        } else if (a == "--once") once = true;
        else if (a == "--dead-drop") drop = true;
        else if (a == "--verbose") opt.verbose = true;
        else usage();
    }
    if ((model.empty() && !drop) || (opt.mode != "any" && opt.mode != "stream" && opt.mode != "zc" && opt.mode != "lpn")) usage();

    std::signal(SIGPIPE, SIG_IGN);
    std::signal(SIGINT, handle_stop_signal);
    std::signal(SIGTERM, handle_stop_signal);

    auto id = std::make_shared<worker_identity>();
    {
        std::string id_err;
        const bool ok = key_file.empty() ? worker_identity::generate(*id, id_err) : worker_identity::load_or_create(key_file, *id, id_err);
        if (!ok) {
            fprintf(stderr, "dark-pouw worker: identity error: %s\n", id_err.c_str());
            return 1;
        }
    }
    opt.identity = id;
    if (!manifest_root_hex.empty()) {
        if (!parse_hex32(manifest_root_hex, opt.manifest_root)) {
            fprintf(stderr, "dark-pouw worker: --manifest-root must be 64 hex chars\n");
            return 2;
        }
        opt.has_manifest_root = true;
    }
    opt.y_ring = std::make_shared<y_ring_buffer>(opt.y_ring_size);
    opt.seq_counter = std::make_shared<std::atomic<uint64_t>>(0);

    model_file mf;
    if (!model.empty() && !mf.open(model.c_str())) {
        fprintf(stderr, "dark-pouw worker: cannot read %s\n", model.c_str());
        return 1;
    }
    if (max_fused_mb > 0) {
        mf.max_fused_bytes = (size_t) max_fused_mb << 20;
    } else {
        mf.max_fused_bytes = std::max<size_t>(mf.size, 256ull << 20);
    }
    const size_t max_frame_bytes = (size_t) std::min<uint64_t>(max_frame_mb << 20, WIRE_MAX_FRAME);

    gpu_ctx * g = nullptr;
    std::string backend = "cpu";
#ifdef DPW_HAVE_GPU
    if (use_gpu) {
        std::string err;
        g = gpu_init(err);
        if (!g) {
            fprintf(stderr, "dark-pouw worker: GPU unavailable: %s (--no-gpu runs on the CPU)\n", err.c_str());
            return 1;
        }
        backend = gpu_desc(g);
    }
#else
    (void) use_gpu;
#endif

    addrinfo hints{}, * res = nullptr;
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = AI_PASSIVE;
    if (getaddrinfo(host.c_str(), port.c_str(), &hints, &res) != 0 || !res) {
        fprintf(stderr, "dark-pouw worker: cannot resolve %s:%s\n", host.c_str(), port.c_str());
#ifdef DPW_HAVE_GPU
        if (g) gpu_free(g);
#endif
        return 1;
    }
    const int ls = ::socket(res->ai_family, res->ai_socktype, res->ai_protocol);
    const int one = 1;
    if (ls < 0 || setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one)) != 0 || ::bind(ls, res->ai_addr, res->ai_addrlen) != 0 ||
        ::listen(ls, 64) != 0 || !set_nonblocking(ls)) {
        fprintf(stderr, "dark-pouw worker: cannot listen on %s:%s (%s)\n", host.c_str(), port.c_str(), strerror(errno));
        if (ls >= 0) ::close(ls);
        freeaddrinfo(res);
#ifdef DPW_HAVE_GPU
        if (g) gpu_free(g);
#endif
        return 1;
    }
    freeaddrinfo(res);
    sockaddr_storage ss{};
    socklen_t sl = sizeof(ss);
    getsockname(ls, (sockaddr *) &ss, &sl);
    char svc[16] = {};
    getnameinfo((sockaddr *) &ss, sl, nullptr, 0, svc, sizeof(svc), NI_NUMERICSERV);
    const std::string pk_hex = hex_encode(id->pubkey.data(), id->pubkey.size());
    fprintf(stderr, "dark-pouw worker: %s, mode %s, prestage %d, stream packing on the %s, verify_twice %d, y_ring %zu, worker_pubkey=%s, listening on %s:%s\n",
            backend.c_str(), opt.mode.c_str(), opt.prestage ? 1 : 0, g && opt.stream_gpu ? "GPU" : "CPU",
            opt.verify_gpu_twice ? 1 : 0, opt.y_ring_size, pk_hex.c_str(), host.c_str(), svc);
    if (!port_file.empty()) {
        const std::string tmp = port_file + ".tmp";
        FILE * f = fopen(tmp.c_str(), "w");
        if (!f) {
            ::close(ls);
#ifdef DPW_HAVE_GPU
            if (g) gpu_free(g);
#endif
            return 1;
        }
        fprintf(f, "%s\n", svc);
        fclose(f);
        rename(tmp.c_str(), port_file.c_str());
    }

    dead_drop_store store(opt.verbose);
    if (drop) opt.drop = &store;
    // Registrations and sessions live as long as their connection; held_fused releases when the client closes.
    std::vector<std::unique_ptr<client_conn>> clients;
    bool served = false;

    auto close_client = [&](size_t idx, const char * reason) {
        client_conn & c = *clients[idx];
        ::close(c.fd);
        c.fd = -1;
        fprintf(stderr, "dark-pouw worker: connection closed (%s) after %llu frames, %llu bytes in, %llu bytes out\n",
                reason, (unsigned long long) c.frames, (unsigned long long) c.in_bytes, (unsigned long long) c.out_bytes);
        clients.erase(clients.begin() + (ptrdiff_t) idx);
    };

    while (!g_stop.load(std::memory_order_relaxed)) {
        // Without a dead-drop board the worker takes one connection at a time; with --dead-drop cap at max_clients.
        const bool listening = drop ? (clients.size() < max_clients) : clients.empty();
        std::vector<pollfd> fds;
        fds.reserve(clients.size() + (listening ? 1 : 0));

        const auto now0 = steady_clock_t::now();
        int poll_timeout_ms = -1;
        auto clamp_timeout = [&](int64_t remain_ms) {
            const int rem = remain_ms <= 0 ? 0 : (int) std::min<int64_t>(remain_ms, INT_MAX);
            if (poll_timeout_ms < 0 || rem < poll_timeout_ms) poll_timeout_ms = rem;
        };

        for (const auto & cp : clients) {
            short events = POLLIN;
            if (!cp->tx_queue.empty()) events |= POLLOUT;
            fds.push_back({cp->fd, events, 0});
            if (!cp->seen_first_frame && handshake_timeout_ms > 0) {
                clamp_timeout(handshake_timeout_ms - elapsed_ms(cp->accepted_at, now0));
            }
            if (cp->rx_active && io_timeout_ms > 0) {
                clamp_timeout(io_timeout_ms - elapsed_ms(cp->rx_started_at, now0));
            }
            if (!cp->tx_queue.empty() && io_timeout_ms > 0) {
                clamp_timeout(io_timeout_ms - elapsed_ms(cp->tx_started_at, now0));
            }
        }
        if (listening) fds.push_back({ls, POLLIN, 0});

        const int ready = ::poll(fds.data(), (nfds_t) fds.size(), poll_timeout_ms);
        if (ready < 0) {
            if (errno == EINTR) continue;
            break;
        }

        const auto now = steady_clock_t::now();
        for (size_t i = clients.size(); i-- > 0;) {
            client_conn & c = *clients[i];
            const short rev = fds[i].revents;
            bool open = true;
            const char * close_reason = "eof";

            if (rev & (POLLERR | POLLNVAL)) {
                open = false;
                close_reason = "socket error";
            }
            if (open && (rev & POLLOUT)) {
                if (!c.flush_tx()) {
                    open = false;
                    close_reason = "send error";
                }
            }
            if (open && (rev & (POLLIN | POLLHUP))) {
                // Drain complete frames ready in socket buffer, bounded per poll tick for fairness across clients.
                const int max_frames_per_tick = drop ? 8 : 64;
                for (int handled = 0; open && handled < max_frames_per_tick; ++handled) {
                    uint32_t type = 0;
                    bytes payload;
                    const int rc = c.poll_rx(max_frame_bytes, type, payload);
                    if (rc == 0) break;
                    if (rc < 0) {
                        open = false;
                        close_reason = "eof or bad frame";
                        break;
                    }
                    ++c.frames;
                    c.in_bytes += payload.size();
                    uint32_t rt = 0;
                    bytes reply;
                    if (handle_client_frame(c, type, payload, *id, *opt.y_ring, model_id, rt, reply)) {
                        c.out_bytes += reply.size();
                        c.enqueue_frame(rt, reply);
                        if (!c.flush_tx()) {
                            open = false;
                            close_reason = "send error";
                            break;
                        }
                    }
                    // Stop reading more frames from this client if its outbound buffer is backpressured.
                    if (!c.tx_queue.empty()) break;
                }
            }
            if (open) {
                if (!c.seen_first_frame && handshake_timeout_ms > 0 && elapsed_ms(c.accepted_at, now) >= handshake_timeout_ms) {
                    open = false;
                    close_reason = "handshake timeout";
                } else if (c.rx_active && io_timeout_ms > 0 && elapsed_ms(c.rx_started_at, now) >= io_timeout_ms) {
                    open = false;
                    close_reason = "frame receive timeout";
                } else if (!c.tx_queue.empty() && io_timeout_ms > 0 && elapsed_ms(c.tx_started_at, now) >= io_timeout_ms) {
                    open = false;
                    close_reason = "frame send timeout";
                }
            }
            if (!open) {
                close_client(i, close_reason);
            }
        }

        if (listening && (fds.back().revents & POLLIN)) {
            for (;;) {
                const bool can_accept = drop ? (clients.size() < max_clients) : clients.empty();
                if (!can_accept) break;
                const int fd = ::accept(ls, nullptr, nullptr);
                if (fd < 0) {
                    if (errno == EINTR) continue;
                    if (errno == EAGAIN || errno == EWOULDBLOCK || errno == ECONNABORTED) break;
                    break;
                }
                wire_tune_socket(fd);
                if (!set_nonblocking(fd)) {
                    ::close(fd);
                    continue;
                }
                auto cc = std::make_unique<client_conn>();
                cc->fd = fd;
                cc->accepted_at = steady_clock_t::now();
                client_conn * raw_cc = cc.get();
                cc->service = std::make_unique<miner_service>(
                    g, backend,
                    [&mf, raw_cc](const std::string & name, int64_t k, int64_t n) {
                        return mf.ptq1(name, k, n, raw_cc->held_fused);
                    },
                    opt);
                served = true;
                clients.push_back(std::move(cc));
            }
        }
        if (once && served && clients.empty()) break;
    }

    // Destroy all clients (joining packer threads and releasing fused tensor shared_ptrs) before mf and gpu_ctx.
    for (size_t i = clients.size(); i-- > 0;) {
        close_client(i, "shutdown");
    }
    ::close(ls);
#ifdef DPW_HAVE_GPU
    if (g) gpu_free(g);
#endif
    return 0;
}
