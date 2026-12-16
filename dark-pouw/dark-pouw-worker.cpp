// llama-dark-pouw-worker: the untrusted miner as its own process. It holds the public PTQ1_0 weights of a GGUF file
// (on the GPU when one is compiled in) and answers the split protocol (dpw-split.h) over persistent TCP
// connections. It never receives a secret key or a plaintext activation.
//
//   llama-dark-pouw-worker --model m.gguf [--host 127.0.0.1] [--port 0] [--port-file path] [--mode any|stream|zc|lpn]
//                          [--key-file path] [--manifest-root hex64] [--model-id n] [--y-ring-size n] [--verify-gpu-twice]
//                          [--pool5-window operator-credit-file [--pool5-admissions dir] [--pool5-resident | --pool5-ticks 4|8|12|16 | --pool5-base 24|48|72 --pool5-ticks 3|2|1]] [--no-prestage] [--no-gpu] [--no-gpu-pack] [--pack-batch-rows n] [--weight-cache-mb n] [--threads n]
//                          [--packed-cache-mb n] [--max-frame-mb n] [--max-fused-mb n] [--io-timeout-ms n] [--handshake-timeout-ms n] [--max-clients n]
//                          [--inject-fault-call n] [--private-socket] [--once] [--verbose] [--dead-drop]
//
// The stream packing blocks are computed on the GPU; --no-gpu-pack computes them on the CPU (same blocks, for timing).
// The quantized weights of packed (S4) registrations and their GPU copies are shared by all connections; up to
// --packed-cache-mb of them (default 4096) stay after their last connection closes, for the next one.
//
// --key-file holds the worker's RFC 8032 Ed448 seed as 57 raw bytes or 114 hex chars; a missing file is created with a
// fresh seed and mode 0600. Without --key-file the worker signs with an ephemeral key.
//
// --dead-drop adds the dead-drop board (dead-drop.h): epochs outlive connections, several clients may stay connected,
// and --model is optional. With --once the worker exits when its last client has left.
//
// --private-socket accepts one connection on an inherited AF_UNIX socket pair (stdin) instead
// of listening on TCP. The supervisor handles authentication before handing it any requests.
//
// Clients are not authenticated: listen on a loopback or private address only.
#include "dead-drop.h"
#include "dpw-resident-journal.h"
#include "dpw-split.h"
#ifdef DPW_HAVE_GPU
#include "stream-gpu.h"
#endif
#include "ggml.h"
#include "gguf.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <climits>
#include <condition_variable>
#include <csignal>
#include <ctime>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <exception>
#include <limits>
#include <map>
#include <set>
#include <tuple>
#include <memory>
#include <mutex>
#include <string>
#include <thread>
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

constexpr uint32_t MSG_STREAM_QUERY_AUTH     = DPW_MSG_STREAM_QUERY_AUTH_CONST;
constexpr uint32_t MSG_STAGE_PACKED_KSK      = DPW_MSG_STAGE_PACKED_KSK_CONST;
constexpr uint32_t MSG_STREAM_PACKED_QUERY   = DPW_MSG_STREAM_PACKED_QUERY_CONST;
constexpr uint32_t MSG_PAY_TAB_TICK          = DPW_MSG_PAY_TAB_TICK_CONST;
constexpr uint32_t MSG_REGISTER_TAB_VERIFIER = DPW_MSG_REGISTER_TAB_VERIFIER_CONST;
constexpr uint32_t MSG_REGISTER_PACKED_GROUP = DPW_MSG_REGISTER_PACKED_GROUP_CONST;
constexpr uint32_t MSG_QUERY_PACKED_MULTI    = DPW_MSG_QUERY_PACKED_MULTI_CONST;
constexpr size_t   MAX_TAB_VERIFIERS         = 4096;
// QAUTH wire: body (120) || client Ed448 pubkey (57) || Ed448 signature (114) over "DRGCHN/QAUTH/v1" || body.
constexpr size_t QAUTH_BODY_BYTES = 120;
constexpr size_t QAUTH_WIRE_BYTES = QAUTH_BODY_BYTES + 57 + 114;
constexpr size_t QAUTH_MSG_BYTES = 15 + QAUTH_BODY_BYTES;
// StreamReceipt "DRGCHN/SRCPT/v2": channel 32 | worker Ed448 pubkey 57 | model_id u64 | layer u32 | rows u32 | seq u64 |
// min_slot u64 | query_root 32 | ksk_root 32 | y_root 32 | b_star_root 32 | fee u64 | SHA-256(ML-DSA-44 pubkey) 32.
// Signed wire: body | Ed448 signature 114 | ML-DSA-44 pubkey 1312 | ML-DSA-44 signature 2420, both signatures over
// "DRGCHN/SATTS/v1" || SHA-256("DRGCHN/SRCPT/v2" || body), the ML-DSA-44 one under STREAM_RECEIPT_MLDSA44_CTX.
constexpr size_t STREAM_RECEIPT_BYTES = 32 + 57 + 8 + 4 + 4 + 8 + 8 + 4 * 32 + 8 + 32;
constexpr size_t SIGNED_STREAM_RECEIPT_BYTES = STREAM_RECEIPT_BYTES + 114 + MLDSA44_PK_BYTES + MLDSA44_SIG_BYTES;
static_assert(QAUTH_WIRE_BYTES == 291 && QAUTH_MSG_BYTES == 135, "QAUTH wire layout");
// On a connection whose HELLO set DPW_HELLO_FLAG_COMPACT_RECEIPTS the ML-DSA-44 pubkey is left out; the client
// holds it from the HELLO reply (checked against the body's pubkey hash) and reinserts it for court evidence.
constexpr size_t COMPACT_STREAM_RECEIPT_BYTES = STREAM_RECEIPT_BYTES + 114 + MLDSA44_SIG_BYTES;
static_assert(STREAM_RECEIPT_BYTES == 289 && SIGNED_STREAM_RECEIPT_BYTES == 4135, "StreamReceipt wire layout");
static_assert(COMPACT_STREAM_RECEIPT_BYTES == 2823, "compact StreamReceipt wire layout");
constexpr size_t SUB_CHUNK = 16;
constexpr size_t PACKED58_SUB16_BYTES = 116;
constexpr size_t MAX_FUSED_PARTS = 16;
constexpr size_t RX_GROW_STEP = 1ull << 20; // 1 MiB incremental growth prevents forged-length OOM
constexpr size_t FRAME_HEAD_BYTES = 16;
// Sessions one connection keeps, least recently used first out. A decode step holds one session
// per activation limb and queries it for every matrix of the step.
constexpr size_t MAX_TRACKED_SESSIONS = 256;
// Trailing byte of the MSG_REGISTER_TAB_VERIFIER reply, present when it is non-zero: the registering connection does
// not hold the Tab's barrier credit and claims it by delivering a tick the worker has not seen.
constexpr uint8_t TAB_REG_FLAG_CLAIM_REQUIRED = 1;
constexpr uint64_t PRESTAGE_CREDIT_MAX = 1ull << 20;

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

// What the barrier gate charged for one packed query. A SignedStreamReceipt states the QAUTH's fee, so a billed
// query is only signed for when the two are the same number.
struct query_charge {
    bool billed = false; // a Tab on the connection was charged
    bool exact = true;   // false when a barrier's fee does not divide by its queries
    uint64_t fee = 0;
    std::string check(uint64_t declared) const {
        if (!billed || (exact && declared == fee)) return {};
        return "QAUTH fee " + std::to_string(declared) + " is not the fee this worker charges for the query (" +
               (exact ? std::to_string(fee) : std::string("the barrier fee does not divide by its queries")) + ")";
    }
};

bool checked_receipt_slot(const miner_options & opt, const parsed_qauth & qauth, uint64_t & issued_slot, std::string & err) {
    issued_slot = qauth.min_slot;
    if (!opt.receipt_slot_clock) return true;
    uint64_t current = 0;
    if (!opt.receipt_slot_clock(current)) {
        err = "worker slot clock unavailable; refusing to sign a receipt";
        return false;
    }
    const uint64_t skew = opt.receipt_max_slot_skew;
    const uint64_t oldest = current > skew ? current - skew : 0;
    const uint64_t newest = skew > UINT64_MAX - current ? UINT64_MAX : current + skew;
    if (qauth.min_slot < oldest || qauth.min_slot > newest) {
        err = "QAUTH min_slot " + std::to_string(qauth.min_slot) + " outside worker slot window [" +
              std::to_string(oldest) + ", " + std::to_string(newest) + "]";
        return false;
    }
    issued_slot = std::max(current, qauth.min_slot);
    return true;
}

// Signed StreamReceipt for a QAUTH-bound query, written to `out` (room for SIGNED_STREAM_RECEIPT_BYTES).
// Returns the bytes written: SIGNED_STREAM_RECEIPT_BYTES, or COMPACT_STREAM_RECEIPT_BYTES when `compact`.
size_t sign_stream_receipt(const worker_identity & id, const parsed_qauth & qauth, uint64_t issued_slot,
                           uint64_t model_id, uint32_t layer, uint32_t rows, const digest & y_root,
                           const digest & b_star_root, bool compact, uint8_t * out) {
    uint8_t * sr = out;
    std::memcpy(sr + 0, qauth.channel.data(), 32);
    std::memcpy(sr + 32, id.pubkey.data(), 57);
    write_u64_le(sr + 89, model_id);
    write_u32_le(sr + 97, layer);
    write_u32_le(sr + 101, rows);
    write_u64_le(sr + 105, qauth.seq);
    write_u64_le(sr + 113, issued_slot);
    std::memcpy(sr + 121, qauth.query_root.data(), 32);
    std::memcpy(sr + 153, qauth.ksk_root.data(), 32);
    std::memcpy(sr + 185, y_root.data(), 32);
    std::memcpy(sr + 217, b_star_root.data(), 32);
    write_u64_le(sr + 249, qauth.fee);
    std::memcpy(sr + 257, id.mldsa44_pk_hash.data(), 32);

    sha256_hasher dh;
    dh.update_str("DRGCHN/SRCPT/v2");
    dh.update(sr, STREAM_RECEIPT_BYTES);
    const digest rdigest = dh.finalize();

    uint8_t attest[47];
    std::memcpy(attest, "DRGCHN/SATTS/v1", 15);
    std::memcpy(attest + 15, rdigest.data(), 32);
    const ed448_sig   sig    = id.sign(attest, sizeof(attest));
    const mldsa44_sig pq_sig = id.sign_mldsa44(attest, sizeof(attest), STREAM_RECEIPT_MLDSA44_CTX);
    uint8_t * p = out + STREAM_RECEIPT_BYTES;
    std::memcpy(p, sig.data(), sig.size());
    p += sig.size();
    if (!compact) {
        std::memcpy(p, id.mldsa44->pk.data(), MLDSA44_PK_BYTES);
        p += MLDSA44_PK_BYTES;
    }
    std::memcpy(p, pq_sig.data(), pq_sig.size());
    p += pq_sig.size();
    return (size_t) (p - out);
}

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

    const uint8_t * typed_single(const std::string & name, int64_t k, int64_t n, ggml_type want_type,
                                 size_t * out_nbytes = nullptr) const {
        if (!g || !meta || !base || k <= 0 || n <= 0) return nullptr;
        const int64_t blk_elems = ggml_blck_size(want_type);
        if (blk_elems <= 0 || (k % blk_elems) != 0) return nullptr;
        const int64_t idx = gguf_find_tensor(g, name.c_str());
        if (idx < 0) return nullptr;
        const ggml_tensor * t = ggml_get_tensor(meta, name.c_str());
        if (!t || t->type != want_type || t->ne[0] != k || t->ne[1] != n || t->ne[2] != 1 || t->ne[3] != 1) {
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

    const uint8_t * ptq1_single(const std::string & name, int64_t k, int64_t n, size_t * out_nbytes = nullptr) const {
        return typed_single(name, k, n, GGML_TYPE_PTQ1_0, out_nbytes);
    }

    const uint8_t * ptq1(const std::string & name, int64_t k, int64_t n,
                         std::vector<std::shared_ptr<std::vector<uint8_t>>> & client_held) const {
        if (!g) return nullptr;
        if (name.find('+') != std::string::npos) return fused_typed(name, k, n, GGML_TYPE_PTQ1_0, client_held);
        return ptq1_single(name, k, n);
    }

    // Resolve either PTQ1_0 or Q4_0 (single or homogeneously '+'-fused) raw GGUF block bytes.
    const uint8_t * quantized_blocks(const std::string & name, int64_t k, int64_t n, ggml_type & out_type,
                                     std::vector<std::shared_ptr<std::vector<uint8_t>>> & client_held) const {
        if (!g || !meta || !base || k <= 0 || n <= 0) return nullptr;
        const size_t plus = name.find('+');
        const std::string first_name = plus == std::string::npos ? name : name.substr(0, plus);
        if (first_name.empty()) return nullptr;
        const ggml_tensor * t0 = ggml_get_tensor(meta, first_name.c_str());
        if (!t0) return nullptr;
        if (t0->type != GGML_TYPE_PTQ1_0 && t0->type != GGML_TYPE_Q4_0) return nullptr;
        out_type = t0->type;
        if (plus != std::string::npos) return fused_typed(name, k, n, out_type, client_held);
        return typed_single(name, k, n, out_type);
    }

    // Two-pass validated, refcounted column-wise fusion for '+'-joined tensor names of homogeneous `want_type`.
    // Validates every part tensor and exact total dimensions BEFORE allocating, rejects duplicate parts
    // and budget overruns, and releases fused buffers automatically when the last referencing client closes.
    const uint8_t * fused_typed(const std::string & name, int64_t k, int64_t n, ggml_type want_type,
                                std::vector<std::shared_ptr<std::vector<uint8_t>>> & client_held) const {
        if (!g || !meta || !base || k <= 0 || n <= 0) return nullptr;
        const int64_t blk_elems = ggml_blck_size(want_type);
        if (blk_elems <= 0 || (k % blk_elems) != 0) return nullptr;
        const size_t row_sz = ggml_row_size(want_type, k);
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
            const uint8_t * p = typed_single(part, k, t->ne[1], want_type, &nb);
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

// ---------------------------------------------------------------- Server-wide PQ Tab / PayWord Verifier Store

struct tab_verifier_key {
    digest tab_id{};
    digest allowance_id{};
    bool operator<(const tab_verifier_key & o) const {
        if (tab_id != o.tab_id) return tab_id < o.tab_id;
        return allowance_id < o.allowance_id;
    }
};

class tab_verifier_store {
  public:
    // With attestors pinned, a connection uses GPU work only after registering a Tab that carries a valid
    // TabOpenAttestation, or one the operator registered with --tab-verifier.
    void pin_attestor(const ed448_pub & pk) { attestors_.push_back(pk); }
    bool enforcing() const { return !attestors_.empty(); }
    const std::vector<ed448_pub> & attestors() const { return attestors_; }
    void mark_operator_pinned(const digest & tab_id, const digest & allowance_id) {
        std::lock_guard<std::mutex> lk(mu_);
        operator_pinned_.insert(tab_verifier_key{tab_id, allowance_id});
    }
    bool operator_pinned(const digest & tab_id, const digest & allowance_id) const {
        std::lock_guard<std::mutex> lk(mu_);
        return operator_pinned_.count(tab_verifier_key{tab_id, allowance_id}) != 0;
    }

    bool register_verifier(const digest & tab_id, const digest & allowance_id, const digest & chain_id,
                           const digest & pay_root, uint32_t max_ticks, uint64_t unit_price,
                           uint32_t max_step_ticks, uint32_t & out_resolved_step, uint32_t & out_highest_tick,
                           std::string & err) {
        const uint32_t step = max_step_ticks == 0 ? TAB_DEFAULT_MAX_STEP_TICKS_CONST : max_step_ticks;
        if (step > TAB_DEFAULT_MAX_STEP_TICKS_CONST) {
            err = "max_step_ticks exceeds 4096 cap";
            return false;
        }
        tab_tick_verifier v;
        if (!v.init(tab_id, allowance_id, chain_id, pay_root, max_ticks, unit_price, step)) {
            err = "invalid TabTickVerifier parameters or budget overflow";
            return false;
        }
        std::lock_guard<std::mutex> lk(mu_);
        const tab_verifier_key key{tab_id, allowance_id};
        const auto held = verifiers_.find(key);
        if (held != verifiers_.end()) {
            // A payer reconnecting with the terms already held keeps the verifier and its progress.
            const tab_tick_verifier & h = held->second;
            if (h.chain_id() != chain_id || h.pay_root() != pay_root || h.max_ticks() != max_ticks ||
                h.unit_price() != unit_price || h.max_step_ticks() != step) {
                err = "TabTickVerifier already registered for (tab_id, allowance_id) with different terms";
                return false;
            }
            out_resolved_step = step;
            out_highest_tick = h.highest_tick();
            return true;
        }
        if (verifiers_.size() >= MAX_TAB_VERIFIERS) {
            err = "TabTickVerifier registry full";
            return false;
        }
        verifiers_.emplace(key, std::move(v));
        out_resolved_step = step;
        out_highest_tick = 0;
        return true;
    }

    // Price per packed query (atomic units) a barrier must declare; UINT64_MAX (default) means the tab's unit price.
    void set_min_query_fee(uint64_t fee) { min_query_fee_ = fee; }

    // Attach connection `conn` to a registered tab. The registration frame is a bearer token (its attestation names
    // no connection and no payer key), so it does not by itself let a connection spend the tab's barrier credit. The
    // first connection ever to attach a tab holds the credit; any later one holds it once it has delivered a tick
    // this worker had not seen, which takes the PayWord chain only the payer has. Returns whether `conn` holds it.
    bool attach(const tab_verifier_key & key, uint64_t conn) {
        std::lock_guard<std::mutex> lk(mu_);
        barrier_ledger & led = ledgers_[key];
        if (!led.ever_held) {
            led.ever_held = true;
            led.first_conn = conn;
            led.holders.insert(conn);
        }
        return led.holders.count(conn) != 0;
    }

    // A closed connection holds nothing.
    void drop_connection(uint64_t conn) {
        std::lock_guard<std::mutex> lk(mu_);
        for (auto & kv : ledgers_) kv.second.holders.erase(conn);
    }

    // Lag-one barrier gate. Admits a barrier of `queries` packed queries declaring `fee` against (tab_id, allowance_id)
    // only from a connection that holds the tab's credit (see attach) and only if every barrier already served
    // against that tab is paid, and charges `fee` to it.
    // "Paid" allows less than one tick of shortfall: ticks are indivisible and a PayWord payer rounds its owed fee up
    // to whole ticks, so a payer may hold up to unit_price - 1 of credit the worker cannot see. The ledger starts
    // when the tab's first barrier arrives, after the payer re-presented its earlier ticks, at the accrued payout
    // less one tick: a payer that claimed the tab with a tick ahead of its first barrier has that tick as credit.
    std::string admit_barrier(const tab_verifier_key & key, uint64_t conn, uint64_t fee, uint32_t queries) {
        std::lock_guard<std::mutex> lk(mu_);
        const auto it = verifiers_.find(key);
        if (it == verifiers_.end()) return "barrier gate: no PayWord verifier for this connection's Tab";
        {
            const auto lit = ledgers_.find(key);
            if (lit == ledgers_.end() || lit->second.holders.count(conn) == 0) {
                return "barrier gate: this Tab's credit is held by another connection; deliver a fresh DTIK0001 tick on "
                       "this connection to claim it";
            }
        }
        const uint64_t unit = it->second.unit_price();
        const uint64_t floor = min_query_fee_ == UINT64_MAX ? unit : min_query_fee_;
        if (queries == 0 || (floor != 0 && queries > UINT64_MAX / floor) || fee < floor * queries) {
            return "barrier fee " + std::to_string(fee) + " is below this worker's price of " + std::to_string(floor) +
                   " per packed query";
        }
        barrier_ledger & led = ledgers_[key];
        const uint64_t accrued = it->second.accrued_payout();
        if (!led.started) {
            led.started = true;
            led.paid_base = accrued - std::min(accrued, unit);
        }
        const uint64_t paid = accrued - led.paid_base;
        if (led.owed > paid && led.owed - paid >= unit) {
            return "previous query barrier unpaid: " + std::to_string(led.owed - paid) +
                   " owed on this Tab; send its DTIK0001 tick before the next barrier";
        }
        if (led.owed > UINT64_MAX - fee) return "barrier gate: owed fee overflow";
        led.owed += fee;
        return {};
    }

    // Undo admit_barrier for a barrier that failed before its reply was produced.
    void refund_barrier(const tab_verifier_key & key, uint64_t fee) {
        std::lock_guard<std::mutex> lk(mu_);
        const auto it = ledgers_.find(key);
        if (it != ledgers_.end()) it->second.owed -= std::min(fee, it->second.owed);
    }

    // Charge for a single DPW_MSG_STREAM_PACKED_QUERY, which declares no fee of its own.
    uint64_t single_query_fee(const tab_verifier_key & key) const {
        std::lock_guard<std::mutex> lk(mu_);
        if (min_query_fee_ != UINT64_MAX) return min_query_fee_;
        const auto it = verifiers_.find(key);
        return it == verifiers_.end() ? 0 : it->second.unit_price();
    }

    // Verify a tick delivered on connection `conn`. A tick that advances the chain makes `conn` a holder of the
    // tab's barrier credit.
    bool verify_wire_tick(uint64_t conn, const uint8_t * data, size_t len, uint32_t & out_delta, uint32_t & out_highest_tick,
                          uint64_t & out_accrued_payout, std::string & err) {
        tab_tick_frame frame;
        if (!tab_tick_frame::from_wire_bytes(data, len, frame)) {
            err = "malformed 108 B DTIK0001 TabTickFrame";
            return false;
        }
        std::lock_guard<std::mutex> lk(mu_);
        const tab_verifier_key key{frame.tab_id, frame.allowance_id};
        const auto it = verifiers_.find(key);
        if (it == verifiers_.end()) {
            err = "unknown (tab_id, allowance_id) PayWord verifier";
            return false;
        }
        const uint64_t accrued_before = it->second.accrued_payout();
        if (!it->second.verify_tick(frame, out_delta, err)) {
            return false;
        }
        out_highest_tick = it->second.highest_tick();
        out_accrued_payout = it->second.accrued_payout();
        if (out_delta > 0) {
            barrier_ledger & led = ledgers_[key];
            if (led.first_conn != 0 && led.first_conn != conn) {
                // The first connection to attach never showed the chain. What it ran up is not billed to the payer.
                if (led.started) led.owed = std::min(led.owed, accrued_before - led.paid_base);
                led.holders.erase(led.first_conn);
            }
            led.first_conn = 0;
            led.ever_held = true;
            led.holders.insert(conn);
        }
        return true;
    }

    size_t count() const {
        std::lock_guard<std::mutex> lk(mu_);
        return verifiers_.size();
    }

  private:
    struct barrier_ledger {
        bool started = false;
        uint64_t paid_base = 0; // tab accrued payout when its first barrier was admitted
        uint64_t owed = 0;      // fees of every barrier admitted since
        bool ever_held = false;       // some connection has attached this tab
        uint64_t first_conn = 0;      // the connection that attached first, until any connection delivers a tick
        std::set<uint64_t> holders;   // live connections that may spend this tab's credit
    };
    mutable std::mutex mu_;
    std::map<tab_verifier_key, tab_tick_verifier> verifiers_;
    std::map<tab_verifier_key, barrier_ledger> ledgers_;
    uint64_t min_query_fee_ = UINT64_MAX; // set before the listener starts
    std::set<tab_verifier_key> operator_pinned_;
    std::vector<ed448_pub> attestors_; // set before the listener starts, read-only afterwards
};

bool parse_cli_tab_verifier(const std::string & spec, tab_verifier_store & store, std::string & err) {
    // Format: tab_hex64:allowance_hex64:chain_hex64:payroot_hex64:max_ticks:unit_price[:max_step_ticks]
    std::vector<std::string> parts;
    for (size_t start = 0;;) {
        const size_t sep = spec.find(':', start);
        parts.push_back(spec.substr(start, sep == std::string::npos ? std::string::npos : sep - start));
        if (sep == std::string::npos) break;
        start = sep + 1;
    }
    if (parts.size() != 6 && parts.size() != 7) {
        err = "--tab-verifier expects tab64:aid64:chain64:root64:max_ticks:unit_price[:max_step_ticks]";
        return false;
    }
    digest tab_id{}, aid{}, chain_id{}, root{};
    if (!parse_hex32(parts[0], tab_id) || !parse_hex32(parts[1], aid) ||
        !parse_hex32(parts[2], chain_id) || !parse_hex32(parts[3], root)) {
        err = "--tab-verifier digests must be 64 hex chars";
        return false;
    }
    uint64_t max_ticks = 0, unit_price = 0, max_step = TAB_DEFAULT_MAX_STEP_TICKS_CONST;
    if (!parse_u64_strict(parts[4], max_ticks) || max_ticks == 0 || max_ticks > TAB_MAX_ALLOWANCE_TICKS_CONST ||
        !parse_u64_strict(parts[5], unit_price) || unit_price == 0) {
        err = "--tab-verifier invalid max_ticks or unit_price";
        return false;
    }
    if (parts.size() == 7 && (!parse_u64_strict(parts[6], max_step) || max_step == 0 || max_step > TAB_DEFAULT_MAX_STEP_TICKS_CONST)) {
        err = "--tab-verifier invalid max_step_ticks (must be 1..4096)";
        return false;
    }
    uint32_t resolved = 0, highest = 0;
    if (!store.register_verifier(tab_id, aid, chain_id, root, (uint32_t) max_ticks, unit_price, (uint32_t) max_step, resolved,
                                 highest, err)) {
        return false;
    }
    store.mark_operator_pinned(tab_id, aid);
    return true;
}

// ---------------------------------------------------------------- S4 Multi-Row Packed StreamReinsPIRe GPU State

digest compute_packed_group_manifest_root(uint64_t gid, uint64_t layer_id, const digest & seed,
                                          const stream_params & sp, uint8_t scale_mode, uint8_t scale_bits,
                                          const std::string & name, int64_t k, int64_t n, const digest & w_digest) {
    sha256_hasher h;
    h.update_str(WORKER_MANIFEST_DOMAIN);
    h.update_u8(1u); // stream scheme
    h.update_u64(gid);
    h.update_u8(scale_mode);
    h.update_u8(scale_bits);
    h.update(seed.data(), seed.size());
    h.update_u32((uint32_t) sp.n);
    h.update_u32((uint32_t) sp.z_bits);
    h.update_u32((uint32_t) sp.ell);
    h.update_u8(sp.production ? 1u : 0u);
    h.update_u64(layer_id);
    h.update_u32((uint32_t) name.size());
    h.update(name.data(), name.size());
    h.update_u64((uint64_t) k);
    h.update_u64((uint64_t) n);
    h.update(w_digest.data(), w_digest.size());
    return h.finalize();
}

// A quantized public weight with its digests and its device copies on the pack and the scan engine.
struct packed_weight {
    ptq1_quantized_weight qweight;
    digest w_digest{};
    digest col_scales_sha256{};
    std::shared_ptr<void> pack_dev; // used under packed_shared_state::pack_mu
    std::shared_ptr<void> scan_dev; // used under packed_shared_state::scan_mu
    size_t bytes() const {
        const size_t host = qweight.w8.size() + 2 * qweight.w16.size() + 4 * qweight.trits2.size() + qweight.trit_scales.size();
        const size_t dev_one = !qweight.trits2.empty()
            ? (4 * qweight.trits2.size() + qweight.trit_scales.size())
            : (qweight.w8.size() + 2 * qweight.w16.size());
        return host + dev_one * ((pack_dev ? 1 : 0) + (scan_dev ? 1 : 0)) + 4 * qweight.col_scale.size();
    }
};

// Online scans go ahead of background packing on the one device. The two engines have their own mutexes, but they
// share the device queue, where a 0.1 s scan submitted behind a prestage pack waits for the whole pack. A scan counts
// itself in for as long as it holds the device; a background pack asks between its slices and holds off while a scan
// is active, and for QUIET_MS after the last one (the scans of a decode step come in a burst).
struct gpu_priority_gate {
    static constexpr int64_t QUIET_MS = 4;
    // A pack slice is never held longer than this, so a steady stream of scans slows prestaging down and cannot stop it.
    static constexpr int64_t MAX_YIELD_MS = 500;

    std::atomic<uint32_t> active_online_scans{0};
    std::atomic<uint64_t> yields{0}; // background slices that waited for a scan

    struct online_scope {
        gpu_priority_gate & gate;
        explicit online_scope(gpu_priority_gate & g) : gate(g) {
            gate.active_online_scans.fetch_add(1, std::memory_order_acq_rel);
        }
        ~online_scope() {
            {
                std::lock_guard<std::mutex> lk(gate.mu);
                gate.last_scan_end = std::chrono::steady_clock::now();
                gate.active_online_scans.fetch_sub(1, std::memory_order_acq_rel);
            }
            gate.cv.notify_all();
        }
        online_scope(const online_scope &) = delete;
        online_scope & operator=(const online_scope &) = delete;
    };

    // Called by a background pack before each device submission. With `linger` false it waits for the active scans
    // alone (a query is waiting for a mask from this packer).
    void yield_to_scans(bool linger) {
        using clock = std::chrono::steady_clock;
        const auto give_up = clock::now() + std::chrono::milliseconds(MAX_YIELD_MS);
        bool waited = false;
        std::unique_lock<std::mutex> lk(mu);
        for (;;) {
            const auto now = clock::now();
            if (now >= give_up) break;
            auto until = give_up;
            if (active_online_scans.load(std::memory_order_acquire) == 0) {
                const auto quiet_at = last_scan_end + std::chrono::milliseconds(QUIET_MS);
                if (!linger || now >= quiet_at) break;
                until = std::min(until, quiet_at);
            }
            waited = true;
            cv.wait_until(lk, until);
        }
        if (waited) yields.fetch_add(1, std::memory_order_relaxed);
    }

  private:
    std::mutex mu;
    std::condition_variable cv;
    std::chrono::steady_clock::time_point last_scan_end{}; // under mu
};

// The process-wide part of the packed stream service, shared by every connection: the GPU stream engines (a stream
// device takes one thread at a time, so each has a mutex) and the quantized public weights with their device copies,
// keyed by (tensor, k, n, scale mode, scale bits), so that a reconnecting client's registrations reuse them. Weights
// that no group holds stay, least recently used out first, up to `budget` bytes.
struct packed_shared_state {
    struct key {
        std::string name;
        int64_t k = 0, n = 0;
        uint8_t mode = 0, bits = 0;
        bool operator<(const key & o) const { return std::tie(name, k, n, mode, bits) < std::tie(o.name, o.k, o.n, o.mode, o.bits); }
    };
    struct slot {
        std::shared_ptr<packed_weight> w;
        uint64_t used = 0;
    };

    gpu_ctx * g = nullptr;
    bool want_gpu = false, verify_twice = false;
    size_t budget = 0;

    std::mutex engines_mu;
    bool engines_tried = false;
#ifdef DPW_HAVE_GPU
    std::unique_ptr<stream_gpu> pack_gpu;
    std::unique_ptr<stream_gpu> scan_gpu;
#endif
    std::mutex pack_mu, scan_mu;
    gpu_priority_gate gate;

    std::mutex cache_mu;
    std::map<key, slot> cache;
    uint64_t clock = 0;

    // Staged KSKs and packed masks held by every connection, against `mask_budget`.
    std::atomic<uint64_t> live_mask_bytes{0};
    uint64_t mask_budget = 0;

    packed_shared_state(gpu_ctx * g_, const miner_options & opt)
        : g(g_), want_gpu(opt.stream_gpu), verify_twice(opt.verify_gpu_twice), budget((size_t) opt.packed_cache_mb << 20),
          mask_budget((uint64_t) opt.packed_mask_total_mb << 20) {}

    ~packed_shared_state() {
        cache.clear(); // device copies go before the engines that own their buffers
#ifdef DPW_HAVE_GPU
        pack_gpu.reset();
        scan_gpu.reset();
#endif
    }

    void open_engines() {
        std::lock_guard<std::mutex> lk(engines_mu);
        if (engines_tried) return;
        engines_tried = true;
#ifdef DPW_HAVE_GPU
        if (!g || !want_gpu) return;
        std::string err;
        pack_gpu = stream_gpu::open(g, err, verify_twice);
        if (pack_gpu) scan_gpu = stream_gpu::open(g, err, verify_twice);
        if (!pack_gpu || !scan_gpu) {
            pack_gpu.reset();
            scan_gpu.reset();
            fprintf(stderr, "dark-pouw worker: packed stream GPU kernels unavailable, using CPU fallback: %s\n", err.c_str());
        }
#endif
    }

    std::shared_ptr<packed_weight> find(const key & kk) {
        std::lock_guard<std::mutex> lk(cache_mu);
        const auto it = cache.find(kk);
        if (it == cache.end()) return nullptr;
        it->second.used = ++clock;
        return it->second.w;
    }

    // The cached weight under kk: w, or the one another connection put there first.
    std::shared_ptr<packed_weight> insert(const key & kk, std::shared_ptr<packed_weight> w) {
        std::lock_guard<std::mutex> lk(cache_mu);
        slot & sl = cache[kk];
        if (!sl.w) sl.w = std::move(w);
        sl.used = ++clock;
        trim_locked();
        return sl.w;
    }

    void trim() {
        std::lock_guard<std::mutex> lk(cache_mu);
        trim_locked();
    }

  private:
    // Weights held only here, oldest first out, until they fit the budget. A held weight is never dropped.
    void trim_locked() {
        std::vector<std::pair<uint64_t, std::map<key, slot>::iterator>> idle;
        size_t idle_bytes = 0;
        for (auto it = cache.begin(); it != cache.end(); ++it) {
            if (it->second.w.use_count() == 1) {
                idle.emplace_back(it->second.used, it);
                idle_bytes += it->second.w->bytes();
            }
        }
        std::sort(idle.begin(), idle.end(), [](const auto & a, const auto & b) { return a.first < b.first; });
        for (size_t i = 0; i < idle.size() && idle_bytes > budget; ++i) {
            idle_bytes -= idle[i].second->second.w->bytes();
            cache.erase(idle[i].second);
        }
    }
};

struct packed_group_entry {
    uint64_t gid = 0;
    uint64_t layer_id = 0;
    stream_params params;
    digest seed{};
    std::string name;
    std::shared_ptr<packed_weight> w;
    digest group_manifest_root{};
};

struct packed_mask_state {
    bool device_inputs = false, device_horner = false;
    bool done = false;
    bool consumed = false; // true once all packed_rows slots have been consumed and `m` freed
    double ms = 0.0;
    size_t block_cols = 0;
    size_t out_blocks = 0;
    // Fail-closed per-row-slot consumption bitmap (sized to session.packed_rows on first access).
    std::vector<bool> consumed_rows;
    size_t consumed_count = 0;
    std::vector<uint64_t> m; // out_blocks * ring_n
    size_t held_bytes = 0;   // counted against the mask budgets: reserved while it packs, then the size of `m`
};

struct packed_session_entry {
    uint64_t sid = 0;
    stream_params params;
    digest seed{};
    size_t packed_rows = 1;
    size_t block_cols = 0; // 0 => per-group default_packed_block_cols
    std::vector<uint64_t> ksk; // ell * ring_n canonical residues
    digest ksk_root{};
    std::map<uint64_t, packed_mask_state> masks;
    size_t held_bytes = 0; // the KSK, counted against the mask budgets
    bool evicted = false;  // dropped from the connection's sessions: a pack still running for it is discarded
};

struct packed_worker_state {
    gpu_ctx * g = nullptr;
    const model_file * mf = nullptr;
    std::vector<std::shared_ptr<std::vector<uint8_t>>> * held_fused = nullptr;
    miner_options opt;

    std::mutex mu;
    std::condition_variable cv, done_cv;
    std::thread packer;
    bool stop = false;
    std::map<uint64_t, std::shared_ptr<packed_group_entry>> groups;
    std::vector<uint64_t> order;
    std::deque<std::shared_ptr<packed_session_entry>> sessions;
    std::shared_ptr<packed_session_entry> want_s;
    uint64_t want_g = 0;
    int64_t packed_queries = 0;
    // Under `mu`. Bytes of staged KSKs and of masks (reserved or packed) this connection holds, against `mask_budget`.
    uint64_t live_mask_bytes = 0;
    uint64_t mask_budget = 0;
    // Under `mu`. On a connection that answers to a Tab, a mask no query has asked for is packed only against
    // credit, and credit comes from queries the barrier gate admitted and the worker served.
    bool prestage_metered = false;
    uint64_t prestage_credit = 0;
    uint64_t last_allowed_gid = UINT64_MAX;

    packed_shared_state * shared = nullptr;
#ifdef DPW_HAVE_GPU
    stream_gpu * pack_gpu = nullptr; // shared->pack_gpu, used under shared->pack_mu
    stream_gpu * scan_gpu = nullptr; // shared->scan_gpu, used under shared->scan_mu
#endif

    packed_worker_state(gpu_ctx * g_, const model_file * mf_,
                        std::vector<std::shared_ptr<std::vector<uint8_t>>> * held_,
                        const miner_options & opt_, packed_shared_state * shared_)
        : g(g_), mf(mf_), held_fused(held_), opt(opt_), mask_budget((uint64_t) opt_.packed_mask_mb << 20), shared(shared_) {}

    ~packed_worker_state() {
        {
            std::lock_guard<std::mutex> lk(mu);
            stop = true;
        }
        cv.notify_all();
        done_cv.notify_all();
        if (packer.joinable()) packer.join();
        shared->live_mask_bytes.fetch_sub(live_mask_bytes, std::memory_order_relaxed);
        live_mask_bytes = 0;
        // The weights stay in the shared cache (within its budget) for the next connection.
        groups.clear();
        shared->trim();
    }

    void open_engines_locked() {
        shared->open_engines();
#ifdef DPW_HAVE_GPU
        pack_gpu = shared->pack_gpu.get();
        scan_gpu = shared->scan_gpu.get();
#endif
    }

    // The quantized weight of a registration: from the shared cache, else made here (and cached).
    std::shared_ptr<packed_weight> weight_for(const std::string & name, int64_t k, int64_t n, uint8_t scale_mode, uint8_t scale_bits,
                                              bool ptq1_only, std::string & err) {
        const packed_shared_state::key kk{name, k, n, scale_mode, scale_bits};
        if (auto w = shared->find(kk)) return w;
        ggml_type ttype = GGML_TYPE_COUNT;
        const uint8_t * blocks = nullptr;
        if (mf && ptq1_only) {
            blocks = mf->ptq1(name, k, n, *held_fused);
            ttype = GGML_TYPE_PTQ1_0;
        } else if (mf) {
            blocks = mf->quantized_blocks(name, k, n, ttype, *held_fused);
        }
        if (!blocks) {
            err = (ptq1_only ? "unknown PTQ1_0 weight or shape mismatch: " : "unknown PTQ1_0/Q4_0 weight or shape mismatch: ") + name;
            return nullptr;
        }
        auto w = std::make_shared<packed_weight>();
        const double begin = now_ms();
        bool qok = false;
        if (ttype == GGML_TYPE_PTQ1_0) {
            qok = ptq1_quantize_columns(blocks, k, n, scale_mode, scale_bits, w->qweight, err);
        } else if (ttype == GGML_TYPE_Q4_0) {
            qok = q4_0_quantize_columns(blocks, k, n, scale_mode, scale_bits, w->qweight, err);
        } else {
            err = "unsupported weight quantization type for " + name;
        }
        if (!qok) return nullptr;
        const double quantized = now_ms();
        w->w_digest = w->qweight.view().w_digest();
        if (opt.verbose) fprintf(stderr, "weight setup %s quantize_ms=%.3f hash_ms=%.3f\n",
                                 name.c_str(), quantized - begin, now_ms() - quantized);
        w->col_scales_sha256 = sha256_bytes(w->qweight.col_scale.data(), w->qweight.col_scale.size() * sizeof(float));
        return shared->insert(kk, std::move(w));
    }

    static bool eligible_for(const packed_session_entry & s, const packed_group_entry & gr, size_t & out_bc) {
        if (!(gr.params == s.params) || gr.seed != s.seed) return false;
        const size_t bc = s.block_cols == 0
            ? stream_default_packed_block_cols(s.params.n, gr.w->qweight.k, s.packed_rows)
            : s.block_cols;
        if (bc == 0 || s.packed_rows * bc > (size_t) s.params.n) return false;
        out_bc = bc;
        return true;
    }

    // Bytes of the packed mask of (session, group): what stream_pack_packed allocates for it.
    static size_t mask_bytes(const packed_session_entry & s, const packed_group_entry & gr) {
        const uint64_t n = (uint64_t) s.params.n;
        const uint64_t entries = (uint64_t) s.packed_rows * (uint64_t) gr.w->qweight.n;
        return (size_t) (((entries + n - 1) / n) * n * sizeof(uint64_t));
    }

    // The mask budgets, called under `mu`. A reservation is taken against this connection's budget and the
    // process-wide one together, or not at all.
    bool fits_locked(uint64_t need) const {
        return need <= mask_budget && live_mask_bytes <= mask_budget - need &&
               shared->live_mask_bytes.load(std::memory_order_relaxed) + need <= shared->mask_budget;
    }
    bool reserve_bytes_locked(uint64_t need) {
        if (need > mask_budget || live_mask_bytes > mask_budget - need) return false;
        uint64_t cur = shared->live_mask_bytes.load(std::memory_order_relaxed);
        do {
            if (need > shared->mask_budget || cur > shared->mask_budget - need) return false;
        } while (!shared->live_mask_bytes.compare_exchange_weak(cur, cur + need, std::memory_order_relaxed));
        live_mask_bytes += need;
        return true;
    }
    void release_bytes_locked(uint64_t n) {
        live_mask_bytes -= n;
        shared->live_mask_bytes.fetch_sub(n, std::memory_order_relaxed);
    }
    bool reserve_mask_locked(packed_mask_state & ms, size_t need) {
        if (ms.held_bytes != 0) return true;
        if (!reserve_bytes_locked(need)) return false;
        ms.held_bytes = need;
        return true;
    }
    void release_mask_locked(packed_mask_state & ms) {
        if (ms.held_bytes != 0) release_bytes_locked(ms.held_bytes);
        ms.held_bytes = 0;
        ms.m.clear();
        ms.m.shrink_to_fit();
    }
    // Drop one packed mask no query has touched, to make room: from the least recently used other session first,
    // then from `keep_s` itself (never its mask of `keep_gid`). It is packed again when it is wanted.
    bool evict_one_idle_mask_locked(const packed_session_entry * keep_s, uint64_t keep_gid) {
        for (int pass = 0; pass < 2; ++pass) {
            for (auto & sp : sessions) {
                const bool is_keep = sp.get() == keep_s;
                if (is_keep != (pass == 1)) continue;
                for (auto it = sp->masks.rbegin(); it != sp->masks.rend(); ++it) {
                    packed_mask_state & ms = it->second;
                    if (is_keep && it->first == keep_gid) continue;
                    if (!ms.done || ms.consumed || ms.consumed_count != 0 || ms.held_bytes == 0) continue;
                    release_mask_locked(ms);
                    ms.done = false;
                    return true;
                }
            }
        }
        return false;
    }
    // Called under `mu` when a session leaves `sessions`.
    void retire_session_locked(packed_session_entry & s) {
        for (auto & kv : s.masks) release_mask_locked(kv.second);
        if (s.held_bytes != 0) release_bytes_locked(s.held_bytes);
        s.held_bytes = 0;
        s.evicted = true;
    }

    void limit_prestage(uint64_t last_gid) {
        {
            std::lock_guard<std::mutex> lk(mu);
            last_allowed_gid = last_gid;
        }
        cv.notify_all();
    }

    void set_prestage_metered() {
        std::lock_guard<std::mutex> lk(mu);
        prestage_metered = true;
    }
    // `queries` packed queries were admitted by the barrier gate and served.
    void grant_prestage_credit(uint64_t queries) {
        {
            std::lock_guard<std::mutex> lk(mu);
            const uint64_t add = queries * (uint64_t) std::max(0, opt.prestage_credit_per_query);
            prestage_credit = std::min<uint64_t>(PRESTAGE_CREDIT_MAX, prestage_credit + add);
        }
        cv.notify_all();
    }

    // Called under `mu`. `out_background` tells a mask no query is waiting for from the one a query wants.
    bool next_pack_locked(std::shared_ptr<packed_session_entry> & out_s,
                          std::shared_ptr<packed_group_entry> & out_gr,
                          size_t & out_bc, bool & out_background) {
        if (want_s) {
            const auto git = groups.find(want_g);
            if (git != groups.end()) {
                auto & ms = want_s->masks[want_g];
                size_t bc = 0;
                if (!ms.done && !ms.consumed && eligible_for(*want_s, *git->second, bc)) {
                    out_s = want_s;
                    out_gr = git->second;
                    out_bc = bc;
                    out_background = false;
                    return true;
                }
            }
        }
        if (!opt.prestage || (prestage_metered && prestage_credit == 0)) return false;
        for (auto & s : sessions) {
            for (uint64_t gid : order) {
                if (gid > last_allowed_gid) continue;
                const auto git = groups.find(gid);
                if (git == groups.end()) continue;
                auto & ms = s->masks[gid];
                size_t bc = 0;
                if (ms.done || ms.consumed || !eligible_for(*s, *git->second, bc)) continue;
                if (ms.held_bytes == 0 && !fits_locked(mask_bytes(*s, *git->second))) continue;
                out_s = s;
                out_gr = git->second;
                out_bc = bc;
                out_background = true;
                return true;
            }
        }
        return false;
    }

    void pack_loop() {
        std::unique_lock<std::mutex> lk(mu);
        for (;;) {
            std::shared_ptr<packed_session_entry> s;
            std::shared_ptr<packed_group_entry> gr;
            size_t bc = 0;
            bool background = false;
            cv.wait(lk, [&] { return stop || next_pack_locked(s, gr, bc, background); });
            if (stop) return;
            // A query reserved the room for the mask it wants; a background mask takes its room here, and waits
            // when another connection took it first.
            if (!reserve_mask_locked(s->masks[gr->gid], mask_bytes(*s, *gr))) {
                if (!background) {
                    want_s.reset(); // the waiting query sees its mask was not packed and refuses
                    done_cv.notify_all();
                }
                cv.wait_for(lk, std::chrono::milliseconds(200));
                continue;
            }
            if (background && prestage_metered && prestage_credit > 0) --prestage_credit;
            stream_block_engine * eng = nullptr;
            std::vector<std::shared_ptr<packed_group_entry>> batch{gr};
#ifdef DPW_HAVE_GPU
            eng = pack_gpu;
            // Only the private R1 profile guarantees a single active session,
            // ordered group ids and a hard paid-work boundary. A block takes
            // 32 MiB DFT scratch at n=2048, shared across the participating jobs.
            if (pack_gpu && pack_gpu->block_runs() == 1 && opt.prestage && !prestage_metered &&
                last_allowed_gid != UINT64_MAX && s->packed_rows == 1 && s->params.n == 2048) {
                const char * setting = std::getenv("DPW_WINDOW_BLOCKS");
                const int cap = setting ? std::clamp(std::atoi(setting), 1, 16) : 8;
                const size_t unit = (size_t) s->params.n * sizeof(uint64_t);
                size_t blocks = mask_bytes(*s, *gr) / unit;
                for (uint64_t id = gr->gid + 1; id <= last_allowed_gid; ++id) {
                    const auto it = groups.find(id);
                    if (it == groups.end()) break;
                    const auto & next = it->second;
                    size_t cols = 0;
                    if (!eligible_for(*s, *next, cols) || cols != bc) break;
                    const size_t bytes = mask_bytes(*s, *next);
                    if (blocks + bytes / unit > (size_t) cap) break;
                    auto & mask = s->masks[id];
                    if (mask.done || mask.consumed || !reserve_mask_locked(mask, bytes)) break;
                    blocks += bytes / unit;
                    batch.push_back(next);
                }
            }
#endif
            lk.unlock();

            const double t0 = now_ms();
            std::vector<stream_packed_job> jobs(batch.size());
            for (size_t i = 0; i < jobs.size(); ++i) {
                auto & job = jobs[i];
                job.want_masks = false;
                job.layer = batch[i]->layer_id;
                job.packed_rows = s->packed_rows;
                job.block_cols = bc;
                job.w = batch[i]->w->qweight.view(&batch[i]->w->pack_dev);
            }
            stream_pack_stats st;
            const uint64_t yields0 = shared->gate.yields.load(std::memory_order_relaxed);
            {
                std::unique_lock<std::mutex> plk(shared->pack_mu, std::defer_lock);
                if (eng) plk.lock();
#ifdef DPW_HAVE_GPU
                if (pack_gpu) {
                    // A mask no query has asked for yet is background work: it goes to the device in short slices
                    // and lets the scans through between them. The mask a query is waiting for is not held back.
                    const uint64_t gid = gr->gid;
                    pack_gpu->preempt_slice_blocks = s->params.n >= 4096 ? 2 : (s->params.n >= 2048 ? 4 : 8);
                    pack_gpu->preempt_point = [this, &s, gid] {
                        bool wanted_here = false, query_waiting = false;
                        {
                            std::lock_guard<std::mutex> wlk(mu);
                            if (stop) return;
                            query_waiting = want_s != nullptr;
                            wanted_here = want_s == s && want_g == gid;
                        }
                        if (!wanted_here) shared->gate.yield_to_scans(!query_waiting);
                    };
                }
#endif
                stream_pack_packed(s->params, s->seed, s->ksk.data(), jobs, eng, &st);
                if (jobs.size() > 1 && std::getenv("DPW_WINDOW_PARITY")) {
                    for (const auto & result : jobs) {
                        std::vector<stream_packed_job> single{result};
                        single.front().out.clear();
                        stream_pack_packed(s->params, s->seed, s->ksk.data(), single, eng);
                        GGML_ASSERT(result.out == single.front().out);
                    }
                    fprintf(stderr, "window parity: %zu masks matched standalone\n", jobs.size());
                }
#ifdef DPW_HAVE_GPU
                if (pack_gpu) {
                    pack_gpu->preempt_point = nullptr;
                    pack_gpu->preempt_slice_blocks = 0;
                }
#endif
            }
            const double ms = now_ms() - t0;
            if (opt.verbose) {
                fprintf(stderr, "dark-pouw worker: packed S4 prestage gid=%llu groups=%zu (R=%zu, bc=%zu, %zu blocks, device inputs=%zu horner=%zu in %.1f ms, wall %.1f ms, %llu slices yielded to scans)\n",
                        (unsigned long long) gr->gid, batch.size(), s->packed_rows, bc, st.blocks, st.engine_blocks, st.device_horner_blocks, st.engine_ms, ms,
                        (unsigned long long) (shared->gate.yields.load(std::memory_order_relaxed) - yields0));
            }

            lk.lock();
            for (size_t i = 0; i < jobs.size(); ++i) {
                packed_mask_state & mask = s->masks[batch[i]->gid];
                if (s->evicted || mask.consumed) {
                    release_mask_locked(mask);
                } else {
                    mask.block_cols = bc;
                    mask.out_blocks = jobs[i].out.size() / (size_t) s->params.n;
                    mask.m = std::move(jobs[i].out);
                    const size_t actual = mask.m.size() * sizeof(uint64_t);
                    if (actual != mask.held_bytes) {
                        // keep the books on what is really held
                        release_bytes_locked(mask.held_bytes);
                        live_mask_bytes += actual;
                        shared->live_mask_bytes.fetch_add(actual, std::memory_order_relaxed);
                        mask.held_bytes = actual;
                    }
                    mask.ms = i == 0 ? ms : 0; // count a shared dispatch once
                    // stream_pack_packed selects one path for this entire batch.
                    mask.device_inputs = st.blocks && st.engine_blocks == st.blocks;
                    mask.device_horner = st.blocks && st.device_horner_blocks == st.blocks;
                    mask.done = true;
                }
            }
            done_cv.notify_all();
        }
    }

    void mirror_standard_register(const bytes & payload) {
        wire_in in(payload);
        group_desc d;
        if (!d.read(in)) return;
        if (d.scheme != split_scheme::stream || d.chunks() != 1 || d.members.size() != 1) return;
        if (d.L != 127 || d.members[0].gain != 1) return;
        const member_desc & md = d.members[0];
        std::string qerr;
        auto w = weight_for(md.name, md.k, md.n, PTQ1_SCALE_COL_MAX_NORM7, 7, true, qerr);
        if (!w) return;
        auto gr = std::make_shared<packed_group_entry>();
        gr->w = std::move(w);
        gr->gid = d.id;
        gr->layer_id = d.layers[0];
        gr->params = d.stream();
        gr->seed = d.seed;
        gr->name = md.name;
        gr->group_manifest_root = compute_group_manifest_root(d);
        std::lock_guard<std::mutex> lk(mu);
        if (!groups.count(gr->gid) && groups.size() < (size_t) opt.max_packed_groups) {
            groups.emplace(gr->gid, std::move(gr));
            order.push_back(d.id);
            cv.notify_all();
        }
    }

    std::string do_register_packed_group(const bytes & payload, wire_out & out) {
        const double t0 = now_ms();
        wire_in in(payload);
        const uint64_t gid = in.u64();
        const uint64_t layer_id = in.u64();
        const digest seed = in.dig();
        const uint32_t ring_n = in.u32();
        const uint32_t z_bits = in.u32();
        const uint32_t ell = in.u32();
        const bool production = in.u8() != 0;
        const uint8_t scale_mode = in.u8();
        const uint8_t scale_bits = in.u8();
        const std::string name = in.str();
        const int64_t k = (int64_t) in.u64();
        const int64_t n = (int64_t) in.u64();
        const digest want_w_digest = in.dig();
        const stream_params sp{(int) ring_n, (int) z_bits, (int) ell, production};
        if (!in.ok || in.left != 0 || !sp.valid() || name.empty() || k <= 0 || n <= 0 || k > (1 << 20) || n > (1 << 20) ||
            (k % Q4_0_BLOCK_ELEMS_CONST) != 0) {
            return "malformed MSG_REGISTER_PACKED_GROUP payload";
        }
        if (opt.mode != "any" && opt.mode != "stream") {
            return std::string("this worker runs --mode ") + opt.mode + ", refused packed stream";
        }
        {
            std::lock_guard<std::mutex> lk(mu);
            if (groups.count(gid)) return "packed group id already registered";
            if (groups.size() >= (size_t) opt.max_packed_groups) {
                return "packed group limit of " + std::to_string(opt.max_packed_groups) + " per connection reached";
            }
        }
        std::string qerr;
        auto w = weight_for(name, k, n, scale_mode, scale_bits, false, qerr);
        if (!w) return qerr;
        if (w->w_digest != want_w_digest) {
            return "packed weight digest mismatch for " + name;
        }
        auto gr = std::make_shared<packed_group_entry>();
        gr->w = std::move(w);
        gr->gid = gid;
        gr->layer_id = layer_id;
        gr->params = sp;
        gr->seed = seed;
        gr->name = name;
        gr->group_manifest_root = compute_packed_group_manifest_root(
            gid, layer_id, seed, sp, gr->w->qweight.scale_mode, gr->w->qweight.scale_bits, name, k, n, gr->w->w_digest);

        const digest scales_hash = gr->w->col_scales_sha256;
        {
            std::lock_guard<std::mutex> lk(mu);
            if (groups.count(gid)) return "packed group id already registered";
            if (groups.size() >= (size_t) opt.max_packed_groups) {
                return "packed group limit of " + std::to_string(opt.max_packed_groups) + " per connection reached";
            }
            groups.emplace(gid, std::move(gr));
            order.push_back(gid);
        }
        cv.notify_all();
        out.f64(now_ms() - t0);
        out.dig(scales_hash);
        return {};
    }

    std::string do_stage_packed_ksk(const bytes & payload, wire_out & out) {
        const double t0 = now_ms();
        wire_in in(payload);
        const uint64_t sid = in.u64();
        const uint32_t ring_n = in.u32();
        const uint32_t z_bits = in.u32();
        const uint32_t ell = in.u32();
        const bool production = in.u8() != 0;
        const digest seed = in.dig();
        const uint32_t packed_rows = in.u32();
        const uint32_t block_cols = in.u32();
        const stream_params sp{(int) ring_n, (int) z_bits, (int) ell, production};
        if (!in.ok || !sp.valid() || packed_rows == 0 || packed_rows > ring_n) {
            return "malformed MSG_STAGE_PACKED_KSK header";
        }
        if (block_cols > 0 && (uint64_t) packed_rows * (uint64_t) block_cols > (uint64_t) ring_n) {
            return "MSG_STAGE_PACKED_KSK packed_rows * block_cols exceeds ring_n";
        }
        std::vector<uint64_t> ksk;
        if (!stream_ksk_from_bytes(sp, in.p, in.left, ksk)) {
            return "invalid or non-canonical KskUpload in MSG_STAGE_PACKED_KSK";
        }
        digest ksk_root{};
        const std::vector<std::vector<uint64_t>> single_row = {ksk};
        if (!compute_ksk58_root(single_row, 1, ksk_root)) {
            return "failed to compute Dispute58 ksk_root";
        }

        auto s = std::make_shared<packed_session_entry>();
        s->sid = sid;
        s->params = sp;
        s->seed = seed;
        s->packed_rows = packed_rows;
        s->block_cols = block_cols;
        s->ksk = std::move(ksk);
        s->ksk_root = ksk_root;

        uint32_t staged_groups = 0;
        {
            std::lock_guard<std::mutex> lk(mu);
            open_engines_locked();
            for (const auto & ex : sessions) {
                if (ex->sid == sid) return "duplicate packed session id";
                // Paid R1 leases reuse the matrix registrations only. A new
                // session id does not make a repeated mask safe.
                if (last_allowed_gid != UINT64_MAX && ex->ksk_root == ksk_root)
                    return "duplicate Pool5 key upload";
            }
            // The KSK is held against the mask budgets. Masks no query has touched give way to it; a connection
            // whose budget is all in use stages nothing more.
            const uint64_t ksk_bytes = (uint64_t) s->ksk.size() * sizeof(uint64_t);
            while (!reserve_bytes_locked(ksk_bytes)) {
                if (!evict_one_idle_mask_locked(nullptr, 0)) {
                    return "packed session RAM budget reached on this worker; finish the staged sessions before staging another";
                }
            }
            s->held_bytes = (size_t) ksk_bytes;
            for (uint64_t gid : order) {
                const auto git = groups.find(gid);
                size_t bc = 0;
                if (git != groups.end() && eligible_for(*s, *git->second, bc)) {
                    ++staged_groups;
                }
            }
            sessions.push_back(std::move(s));
            while (sessions.size() > MAX_TRACKED_SESSIONS) {
                retire_session_locked(*sessions.front());
                sessions.pop_front();
            }
            if (!packer.joinable()) packer = std::thread([this] { pack_loop(); });
        }
        cv.notify_all();

        out.u32(staged_groups);
        out.dig(ksk_root);
        out.f64(now_ms() - t0);
        return {};
    }

    std::string do_stream_packed_query(const bytes & raw_payload, bool has_pipelined_qauth,
                                       const parsed_qauth & pipelined_qauth, const std::string & pipelined_qauth_err,
                                       const worker_identity & id, y_ring_buffer & y_ring,
                                       std::atomic<uint64_t> & seq_counter, uint64_t model_id,
                                       bool compact_receipts, const query_charge & charge, wire_out & out) {
        const digest query_sha256 = sha256_bytes(raw_payload.data(), raw_payload.size());
        wire_in in(raw_payload);
        const uint64_t sid = in.u64();
        const uint64_t gid = in.u64();
        const uint8_t scale_mode = in.u8();
        const uint8_t scale_bits = in.u8();
        const uint8_t limb_flags = in.u8();
        (void) limb_flags;
        const uint8_t query_flags = in.u8();
        const uint8_t allowed_qflags = DPW_PACKED_QFLAG_INLINE_QAUTH_CONST | DPW_PACKED_QFLAG_ROW_SLICE_CONST;
        if (!in.ok || (query_flags & ~allowed_qflags) != 0) {
            return "malformed MSG_STREAM_PACKED_QUERY header";
        }
        const bool has_inline_qauth = (query_flags & DPW_PACKED_QFLAG_INLINE_QAUTH_CONST) != 0;
        const bool has_row_slice = (query_flags & DPW_PACKED_QFLAG_ROW_SLICE_CONST) != 0;

        bool use_qauth = false;
        parsed_qauth qauth{};
        if (has_inline_qauth) {
            bytes qauth_raw(QAUTH_WIRE_BYTES);
            if (!in.raw(qauth_raw.data(), qauth_raw.size()) || !parsed_qauth::parse_and_verify(qauth_raw, qauth)) {
                return "invalid inline QAUTH payload or Ed448 signature";
            }
            use_qauth = true;
        } else if (has_pipelined_qauth) {
            if (!pipelined_qauth_err.empty()) return pipelined_qauth_err;
            qauth = pipelined_qauth;
            use_qauth = true;
        }

        uint32_t req_row_offset = 0;
        uint32_t req_active_rows = 0;
        if (has_row_slice) {
            req_row_offset = in.u32();
            req_active_rows = in.u32();
            if (!in.ok) {
                return "malformed MSG_STREAM_PACKED_QUERY row slice header";
            }
        }

        const uint32_t q_len = in.u32();
        if (!in.ok || q_len == 0 || q_len != in.left) {
            return "truncated or trailing bytes in MSG_STREAM_PACKED_QUERY";
        }
        uint64_t q_layer = 0;
        size_t q_rows = 0, q_block_cols = 0;
        int64_t q_k = 0;
        int q_ring_n = 0;
        std::vector<uint64_t> b_mod_q;
        if (!stream_packed_query_from_bytes(in.p, q_len, q_layer, q_rows, q_k, q_block_cols, q_ring_n, b_mod_q)) {
            return "malformed PackedStreamBatchQuery";
        }

        std::shared_ptr<packed_session_entry> s;
        std::shared_ptr<packed_group_entry> gr;
        size_t resolved_bc = 0;
        size_t row_offset = 0;
        size_t active_rows = 0;
        {
            std::lock_guard<std::mutex> lk(mu);
            open_engines_locked();
            for (auto it = sessions.rbegin(); it != sessions.rend(); ++it) {
                if ((*it)->sid == sid) {
                    s = *it;
                    // A queried session moves to the back: eviction takes the front, so sessions
                    // staged later never push out one that is still in use.
                    if (it != sessions.rbegin()) {
                        sessions.erase(std::next(it).base());
                        sessions.push_back(s);
                    }
                    break;
                }
            }
            const auto git = groups.find(gid);
            if (git != groups.end()) gr = git->second;
            if (!s || !gr) return "unknown packed session or group";
            if (!eligible_for(*s, *gr, resolved_bc)) return "packed session/group parameter mismatch";
            if (gr->w->qweight.scale_mode != scale_mode || gr->w->qweight.scale_bits != scale_bits) {
                return "scale_mode/scale_bits mismatch against registered group";
            }
            row_offset = has_row_slice ? (size_t) req_row_offset : 0;
            active_rows = has_row_slice ? (size_t) req_active_rows : s->packed_rows;
            if (active_rows == 0 || row_offset >= s->packed_rows || active_rows > s->packed_rows - row_offset) {
                return "PackedStreamBatchQuery row slice out of bounds";
            }
            if (q_layer != gr->layer_id || q_rows != active_rows || q_k != gr->w->qweight.k ||
                q_block_cols != resolved_bc || q_ring_n != s->params.n) {
                return "PackedStreamBatchQuery geometry mismatch";
            }
            packed_mask_state & ms = s->masks[gid];
            if (ms.consumed) {
                return "packed mask row already consumed";
            }
            if (ms.consumed_rows.empty()) {
                ms.consumed_rows.assign(s->packed_rows, false);
            } else if (ms.consumed_rows.size() != s->packed_rows) {
                return "internal packed mask row bitmap mismatch";
            }
            for (size_t r = row_offset; r < row_offset + active_rows; ++r) {
                if (ms.consumed_rows[r]) {
                    return "packed mask row already consumed";
                }
            }
        }

        if (use_qauth) {
            digest q_root{};
            if (!compute_q58_root(b_mod_q, active_rows, (size_t) q_k, q_root) || q_root != qauth.query_root) {
                return "QAUTH packed query_root mismatch";
            }
            if (s->ksk_root != qauth.ksk_root) {
                return "QAUTH packed ksk_root mismatch";
            }
            const std::string fee_err = charge.check(qauth.fee);
            if (!fee_err.empty()) return fee_err;
        }

        uint64_t issued_slot = qauth.min_slot;
        if (use_qauth) {
            std::string slot_err;
            if (!checked_receipt_slot(opt, qauth, issued_slot, slot_err)) return slot_err;
        }

        {
            std::lock_guard<std::mutex> lk(mu);
            packed_mask_state & ms = s->masks[gid];
            if (!ms.done && ms.held_bytes == 0) {
                const size_t need = mask_bytes(*s, *gr);
                while (!reserve_mask_locked(ms, need)) {
                    if (!evict_one_idle_mask_locked(s.get(), gid)) {
                        return "packed mask RAM budget exhausted on this worker; finish the staged sessions and retry";
                    }
                }
            }
            want_s = s;
            want_g = gid;
            if (!packer.joinable()) packer = std::thread([this] { pack_loop(); });
        }
        cv.notify_all();

        std::vector<int64_t> b_centered(b_mod_q.size());
        for (size_t i = 0; i < b_mod_q.size(); ++i) {
            b_centered[i] = b_mod_q[i] > STREAM_Q / 2 ? (int64_t) b_mod_q[i] - (int64_t) STREAM_Q : (int64_t) b_mod_q[i];
        }

        const double t0 = now_ms();
        std::vector<uint64_t> y_row_major;
        bool scanned_gpu = false;
#ifdef DPW_HAVE_GPU
        if (scan_gpu && (scan_gpu->block_runs() != 1 || !std::getenv("DPW_STREAM_CPU_SCAN"))) {
            std::string serr;
            gpu_priority_gate::online_scope online(shared->gate);
            std::lock_guard<std::mutex> slk(shared->scan_mu);
            stream_weight sw = gr->w->qweight.view(&gr->w->scan_dev);
            if (scan_gpu->scan(sw, b_centered.data(), active_rows, y_row_major, serr)) {
                scanned_gpu = true;
            } else if (opt.verbose) {
                fprintf(stderr, "dark-pouw worker: packed GPU scan fallback to CPU: %s\n", serr.c_str());
            }
        }
#endif
        if (!scanned_gpu) {
            stream_scan_cpu(gr->w->qweight.view(), b_centered.data(), active_rows, y_row_major);
        }
        const double t1 = now_ms();

        const size_t n_cols = (size_t) gr->w->qweight.n;
        const size_t slice_off = row_offset * n_cols;
        const size_t total = active_rows * n_cols;
        std::vector<uint64_t> m_slice;
        double pack_ms = 0.0;
        bool device_inputs = false, device_horner = false;
        {
            std::unique_lock<std::mutex> lk(mu);
            done_cv.wait(lk, [&] { return stop || s->masks[gid].done || want_s != s; });
            if (stop) return "worker shutting down";
            packed_mask_state & ms = s->masks[gid];
            if (!ms.done) return "packed mask RAM budget exhausted on this worker; finish the staged sessions and retry";
            if (ms.consumed || ms.m.empty() || ms.consumed_rows.size() != s->packed_rows) {
                want_s.reset();
                return "packed mask row already consumed";
            }
            for (size_t r = row_offset; r < row_offset + active_rows; ++r) {
                if (ms.consumed_rows[r]) {
                    want_s.reset();
                    return "packed mask row already consumed";
                }
            }
            if (slice_off + total > ms.m.size()) {
                want_s.reset();
                return "internal packed mask slice out of bounds";
            }
            m_slice.assign(ms.m.begin() + (ptrdiff_t) slice_off,
                           ms.m.begin() + (ptrdiff_t) (slice_off + total));
            // Charge pack_ms once on the first slot consumption of this (sid, gid); subsequent sub-row reuses cost 0 ms pack.
            pack_ms = (ms.consumed_count == 0) ? ms.ms : 0.0;
            device_inputs = ms.device_inputs;
            device_horner = ms.device_horner;
            for (size_t r = row_offset; r < row_offset + active_rows; ++r) {
                ms.consumed_rows[r] = true;
                ++ms.consumed_count;
            }
            if (ms.consumed_count == s->packed_rows) {
                ms.consumed = true;
                release_mask_locked(ms);
            }
            want_s.reset();
        }
        const double t2 = now_ms();

        if (m_slice.size() != total || y_row_major.size() != total) {
            return "internal packed mask or scan size mismatch";
        }
        std::vector<uint64_t> b_star(total);
        for (size_t idx = 0; idx < total; ++idx) {
            uint64_t sum = y_row_major[idx] + m_slice[idx];
            if (sum >= STREAM_Q) sum -= STREAM_Q;
            b_star[idx] = sum;
        }
        if (opt.fault_call > 0 && ++packed_queries == opt.fault_call && !b_star.empty()) {
            b_star[0] ^= 1ull;
            fprintf(stderr, "dark-pouw worker: injected a bit flip into packed b* of query %lld\n", (long long) packed_queries);
        }

        digest y_batch_root{}, b_star_batch_root{};
        if (!compute_cell58_root("DPW/Y58/CELL/v1", "DPW/Y58/NODE/v1", y_row_major, y_batch_root) ||
            !compute_cell58_root("DPW/B58/CELL/v1", "DPW/B58/NODE/v1", b_star, b_star_batch_root)) {
            return "non-canonical packed Y or b* residue";
        }
        std::vector<digest> per_row_y_roots(active_rows);
        for (size_t r = 0; r < active_rows; ++r) {
            std::vector<uint64_t> row_y(y_row_major.begin() + (ptrdiff_t) (r * n_cols),
                                        y_row_major.begin() + (ptrdiff_t) ((r + 1) * n_cols));
            if (!compute_cell58_root("DPW/Y58/CELL/v1", "DPW/Y58/NODE/v1", row_y, per_row_y_roots[r])) {
                return "non-canonical packed row Y residue";
            }
        }

        const std::vector<uint8_t> resp_bytes = stream_packed_response_to_bytes(active_rows, n_cols, b_star.data(), y_batch_root);
        const digest b_star_sha256 = sha256_bytes(resp_bytes.data() + 8, resp_bytes.size() - 40);
        y_col_tree ytree = y_col_tree::build(active_rows, n_cols, std::move(y_row_major));
        const uint64_t seq = seq_counter.fetch_add(1, std::memory_order_relaxed) + 1;

        worker_receipt rc;
        rc.manifest_root = opt.has_manifest_root ? opt.manifest_root : gr->group_manifest_root;
        rc.layer_idx = gr->layer_id;
        rc.query_sha256 = query_sha256;
        rc.b_star_sha256 = b_star_sha256;
        rc.y_col_merkle_root = ytree.root();
        rc.seq = seq;
        // with retention on, a receipt is only signed over a Y this worker can still open when challenged
        if (y_ring.session_quota() != 0 && !y_ring.push(opt.y_session, seq, std::move(ytree))) {
            return "Y retention budget exhausted; query refused unsigned";
        }
        rc.sign_with(id);
        const auto rc_bytes = rc.to_bytes();

        out.f64(t1 - t0);
        out.f64(t2 - t1);
        out.f64(pack_ms);
        out.u32((uint32_t) resp_bytes.size());
        out.raw(resp_bytes.data(), resp_bytes.size());
        const uint16_t row_cnt16 = (uint16_t) active_rows;
        out.raw(&row_cnt16, 2);
        for (const digest & yr : per_row_y_roots) out.dig(yr);
        out.raw(rc_bytes.data(), rc_bytes.size());

        if (use_qauth) {
            uint8_t sr[SIGNED_STREAM_RECEIPT_BYTES];
            const size_t sr_len = sign_stream_receipt(id, qauth, issued_slot, model_id, (uint32_t) gr->layer_id, (uint32_t) active_rows,
                                                      y_batch_root, b_star_batch_root, compact_receipts, sr);
            out.u8(compact_receipts ? DPW_STREAM_RECEIPT_COMPACT_CONST : DPW_STREAM_RECEIPT_FULL_CONST);
            out.raw(sr, sr_len);
        } else {
            out.u8(DPW_STREAM_RECEIPT_NONE_CONST);
        }
        if (opt.verbose) {
            fprintf(stderr, "[dpw-exec] layer=%llu rows=%zu inputs=%s horner=%s scan=%s\n",
                    (unsigned long long) gr->layer_id, active_rows, device_inputs ? "device" : "cpu",
                    device_horner ? "device" : "cpu", scanned_gpu ? "device" : "cpu");
        }
        return {};
    }
};

// ---------------------------------------------------------------- Non-blocking per-client connection state

struct client_conn {
    int fd = -1;
    uint64_t conn_id = 0;   // unique per accepted connection, never reused: what a Tab's barrier credit is held by
    uint64_t y_session = 0; // this connection's session in the shared Y ring
    bool tab_attached = false; // registered an attested (or operator-pinned) Tab on this connection
    tab_verifier_key tab{};    // the Tab registered last: packed query barriers on this connection are charged to it
    bool compact_receipts = false; // HELLO flag: the client holds the ML-DSA-44 pubkey, receipts omit it
    // Declaration order matters: `service` and `packed_state` MUST be declared after `held_fused`
    // so background packer threads join and release device handles before any fused buffers are freed.
    std::vector<std::shared_ptr<std::vector<uint8_t>>> held_fused;
    std::unique_ptr<miner_service> service;
    std::unique_ptr<packed_worker_state> packed_state;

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

    // The session `sid`, moved to the back of the least-recently-used order. The pointer holds
    // until the next session is tracked.
    tracked_session * find_session(uint64_t sid) {
        for (auto it = sessions.rbegin(); it != sessions.rend(); ++it) {
            if (it->sid != sid) continue;
            if (it != sessions.rbegin()) {
                tracked_session hit = std::move(*it);
                sessions.erase(std::next(it).base());
                sessions.push_back(std::move(hit));
            }
            return &sessions.back();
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

// DPW_MSG_QUERY_PACKED_MULTI: verify the piggybacked ticks (they pay the previous barrier), admit the barrier through
// the Tab's lag-one gate, then serve its 1..=8 packed queries. A failing query fails the whole barrier and refunds it.
std::string serve_packed_multi(client_conn & c, const bytes & payload, const worker_identity & id, y_ring_buffer & y_ring,
                               std::atomic<uint64_t> & seq_counter, tab_verifier_store & tab_store, uint64_t model_id,
                               wire_out & o) {
    if (!c.packed_state) return "packed stream state unavailable";
    if (c.has_pending_qauth) return "a pipelined QAUTH cannot precede MSG_QUERY_PACKED_MULTI; send QAUTH inline per query";
    if (payload.size() < DPW_MULTI_HEADER_BYTES_CONST) return "truncated MSG_QUERY_PACKED_MULTI header";
    const uint8_t * p = payload.data();
    const uint32_t n_ticks = p[0];
    const uint32_t m = p[1];
    const uint32_t reserved = (uint32_t) p[2] | ((uint32_t) p[3] << 8);
    const uint64_t barrier_fee = read_u64_le(p + 4);
    if (n_ticks > DPW_MULTI_MAX_TICKS_CONST || m == 0 || m > DPW_MULTI_MAX_QUERIES_CONST || reserved != 0) {
        return "malformed MSG_QUERY_PACKED_MULTI header";
    }
    const size_t ticks_off = DPW_MULTI_HEADER_BYTES_CONST;
    if (payload.size() - ticks_off < (size_t) n_ticks * TAB_TICK_WIRE_BYTES_CONST) {
        return "truncated MSG_QUERY_PACKED_MULTI ticks";
    }
    std::vector<std::pair<size_t, size_t>> subs;
    size_t off = ticks_off + (size_t) n_ticks * TAB_TICK_WIRE_BYTES_CONST;
    for (uint32_t i = 0; i < m; ++i) {
        if (payload.size() - off < 4) return "truncated MSG_QUERY_PACKED_MULTI query length";
        const size_t len = read_u32_le(p + off);
        off += 4;
        if (len == 0 || payload.size() - off < len) return "truncated MSG_QUERY_PACKED_MULTI query";
        subs.emplace_back(off, len);
        off += len;
    }
    if (off != payload.size()) return "trailing bytes in MSG_QUERY_PACKED_MULTI";

    uint32_t delta_total = 0, highest_tick = 0;
    uint64_t accrued = 0;
    for (uint32_t t = 0; t < n_ticks; ++t) {
        uint32_t delta = 0;
        std::string err;
        if (!tab_store.verify_wire_tick(c.conn_id, p + ticks_off + (size_t) t * TAB_TICK_WIRE_BYTES_CONST,
                                        TAB_TICK_WIRE_BYTES_CONST, delta, highest_tick, accrued, err)) {
            return "piggybacked tick refused: " + err;
        }
        delta_total += delta;
    }

    if (c.tab_attached) {
        const std::string gerr = tab_store.admit_barrier(c.tab, c.conn_id, barrier_fee, m);
        if (!gerr.empty()) return gerr;
    }
    query_charge charge;
    charge.billed = c.tab_attached;
    charge.exact = barrier_fee % m == 0;
    charge.fee = barrier_fee / m;
    std::vector<wire_out> outs(m);
    for (uint32_t i = 0; i < m; ++i) {
        const bytes sub(p + subs[i].first, p + subs[i].first + subs[i].second);
        const std::string err = c.packed_state->do_stream_packed_query(sub, false, parsed_qauth{}, std::string(), id, y_ring,
                                                                       seq_counter, model_id, c.compact_receipts, charge,
                                                                       outs[i]);
        if (!err.empty()) {
            if (c.tab_attached) tab_store.refund_barrier(c.tab, barrier_fee);
            return "MSG_QUERY_PACKED_MULTI query " + std::to_string(i) + ": " + err;
        }
    }
    if (c.tab_attached) c.packed_state->grant_prestage_credit(m);
    o.u8((uint8_t) n_ticks);
    o.u8((uint8_t) m);
    o.u8(0);
    o.u8(0);
    o.u32(delta_total);
    o.u32(highest_tick);
    o.u64(accrued);
    for (const wire_out & so : outs) {
        o.u32((uint32_t) so.b.size());
        o.raw(so.b.data(), so.b.size());
    }
    return {};
}

// The trusted supervisor must bind --pool5-base, --pool5-ticks and the
// leaf to the accepted grant. These parameters alone confer no authority.
// Only the operator may publish this file, after checking the live Pool5 leaf
// and durably verifying the cumulative voucher. It is not a bank witness.
// Each token needs a fresh KSK for the same 96 registrations. Only the
// matrix index wraps. Query authorizations and paid credit span the lease.
struct pool5_decode_window {
    static constexpr uint64_t group_size = 24;
    static constexpr uint64_t token_size = 4 * group_size;
    std::string path;
    digest leaf{};
    uint64_t max_ticks = 4;
    // Absolute model positions: prefix starts this connection, base starts
    // this lease. They differ only on a legacy same-lease loopback restart.
    uint64_t registered = 0, answered = 0, prefix = 0, base = 0;
    bool staged = false;

    bool read_credit(digest & channel, uint8_t & paid) const {
        FILE * f = std::fopen(path.c_str(), "rb");
        if (!f) return false;
        const bool ok = std::fread(channel.data(), 1, channel.size(), f) == channel.size()
            && std::fread(&paid, 1, 1, f) == 1 && paid <= max_ticks && std::fgetc(f) == EOF && !std::ferror(f);
        std::fclose(f);
        return ok;
    }

    uint64_t group_offset() const { return (answered - prefix) % token_size; }
    uint64_t session() const { return answered / token_size + 1; }

    bool current_credit() const {
        digest channel{};
        uint8_t paid = 0;
        return read_credit(channel, paid) && channel == leaf && paid == (answered - base) / group_size;
    }

    bool admit(uint32_t type, const bytes & p) const {
        if (type == MSG_HELLO) return !registered;
        if (type == MSG_REGISTER_PACKED_GROUP)
            return prefix + registered < token_size && p.size() >= 16 && read_u64_le(p.data()) == registered + 1
                && read_u64_le(p.data() + 8) == prefix + registered;
        if (answered - base >= max_ticks * group_size) return false;
        if (type == MSG_STAGE_PACKED_KSK)
            return prefix + registered == token_size && !staged && group_offset() == 0 &&
                p.size() >= 61 && read_u64_le(p.data()) == session() && read_u32_le(p.data() + 53) == 1 &&
                current_credit();
        // Exactly one inline-authorized query per barrier, with no DRGTAB01
        // fee or ticks. serve_packed_multi verifies the signature and roots.
        constexpr size_t sub = DPW_MULTI_HEADER_BYTES_CONST + 4;
        if (!staged || type != MSG_QUERY_PACKED_MULTI ||
            p.size() < sub + 20 + QAUTH_WIRE_BYTES || p[0] != 0 || p[1] != 1 ||
            read_u64_le(p.data() + 4) != 0) return false;
        const uint8_t * q = p.data() + sub;
        const uint8_t * auth = q + 20;
        return (q[19] & DPW_PACKED_QFLAG_INLINE_QAUTH_CONST) && read_u64_le(q) == session()
            && read_u64_le(q + 8) == group_offset() + 1
            && read_u64_le(auth + 32) == answered + 1 && read_u64_le(auth + 112) == 0
            && std::equal(leaf.begin(), leaf.end(), auth) && current_credit();
    }

    void accepted(uint32_t type) {
        if (type == MSG_REGISTER_PACKED_GROUP) ++registered;
        if (type == MSG_STAGE_PACKED_KSK) staged = true;
        if (type == MSG_QUERY_PACKED_MULTI && ++answered % token_size == 0) staged = false;
    }
};

bool handle_client_frame(client_conn & c, uint32_t type, const bytes & payload,
                         const worker_identity & id, y_ring_buffer & y_ring,
                         std::atomic<uint64_t> & seq_counter, tab_verifier_store & tab_store,
                         const miner_options & opt, uint64_t model_id, uint32_t & rt, bytes & reply) {
    if (type == MSG_HELLO) {
        // wire version u32, then an optional flags u32 the miner service does not read
        if (payload.size() == 8) {
            const uint32_t flags = read_u32_le(payload.data() + 4);
            if ((flags & ~DPW_HELLO_FLAG_COMPACT_RECEIPTS_CONST) != 0) {
                write_error_reply("unknown MSG_HELLO flags", rt, reply);
                return true;
            }
            c.compact_receipts = (flags & DPW_HELLO_FLAG_COMPACT_RECEIPTS_CONST) != 0;
        } else if (payload.size() != 4) {
            write_error_reply("malformed MSG_HELLO payload", rt, reply);
            return true;
        }
    }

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

    if (type == MSG_REGISTER_TAB_VERIFIER) {
        wire_in in(payload);
        tab_terms terms;
        terms.tab_id = in.dig();
        terms.allowance_id = in.dig();
        terms.chain_id = in.dig();
        terms.pay_root = in.dig();
        terms.max_ticks = in.u32();
        terms.unit_price = in.u64();
        const uint32_t max_step_ticks = in.u32();
        if (!in.ok || (in.left != 0 && in.left != TAB_OPEN_ATTEST_BYTES_CONST)) {
            write_error_reply("malformed MSG_REGISTER_TAB_VERIFIER payload (expected 144 B, or 371 B with a TabOpenAttestation)",
                              rt, reply);
            return true;
        }
        if (tab_store.enforcing()) {
            if (in.left == TAB_OPEN_ATTEST_BYTES_CONST) {
                tab_open_attestation att;
                tab_open_attestation::from_bytes(payload.data() + TAB_VERIFIER_REG_BYTES_CONST, in.left, att);
                const std::string aerr = att.check(id.pubkey, terms, tab_store.attestors(), (uint64_t) std::time(nullptr));
                if (!aerr.empty()) {
                    write_error_reply(aerr, rt, reply);
                    return true;
                }
            } else if (!tab_store.operator_pinned(terms.tab_id, terms.allowance_id)) {
                write_error_reply("this worker requires a TabOpenAttestation from a pinned attestor", rt, reply);
                return true;
            }
        }
        uint32_t resolved_step = 0, highest_tick = 0;
        std::string err;
        if (!tab_store.register_verifier(terms.tab_id, terms.allowance_id, terms.chain_id, terms.pay_root, terms.max_ticks,
                                         terms.unit_price, max_step_ticks, resolved_step, highest_tick, err)) {
            write_error_reply(err, rt, reply);
            return true;
        }
        c.tab_attached = true;
        c.tab = tab_verifier_key{terms.tab_id, terms.allowance_id};
        if (c.packed_state) c.packed_state->set_prestage_metered();
        const bool holds_credit = tab_store.attach(c.tab, c.conn_id);
        wire_out o;
        o.u32(resolved_step);
        o.u32(highest_tick);
        if (!holds_credit) o.u8(TAB_REG_FLAG_CLAIM_REQUIRED);
        rt = MSG_OK;
        reply = std::move(o.b);
        return true;
    }

    if (type == MSG_PAY_TAB_TICK) {
        uint32_t delta = 0, highest_tick = 0;
        uint64_t accrued = 0;
        std::string err;
        if (!tab_store.verify_wire_tick(c.conn_id, payload.data(), payload.size(), delta, highest_tick, accrued, err)) {
            write_error_reply(err, rt, reply);
            return true;
        }
        wire_out o;
        o.u32(delta);
        o.u32(highest_tick);
        o.u64(accrued);
        rt = MSG_OK;
        reply = std::move(o.b);
        return true;
    }

    // Everything below may run GPU work. With attestors pinned it waits for an attested Tab on this connection.
    if (tab_store.enforcing() && !c.tab_attached && type != MSG_HELLO && type != MSG_RECEIPT_INFO && type != MSG_OPEN_Y_COL) {
        if (type == MSG_SESSION) return false; // no reply of its own: the next query is refused
        write_error_reply("register a funded Tab (TabOpenAttestation) before requesting work from this worker", rt, reply);
        return true;
    }

    if (type == MSG_QUERY_PACKED_MULTI) {
        wire_out o;
        std::string err;
        try {
            err = serve_packed_multi(c, payload, id, y_ring, seq_counter, tab_store, model_id, o);
        } catch (const std::exception & e) {
            err = std::string("packed worker internal error: ") + e.what();
        }
        if (!err.empty()) {
            write_error_reply(err, rt, reply);
            return true;
        }
        rt = MSG_OK;
        reply = std::move(o.b);
        return true;
    }

    if (type == MSG_REGISTER_PACKED_GROUP || type == MSG_STAGE_PACKED_KSK || type == MSG_STREAM_PACKED_QUERY) {
        wire_out o;
        std::string err;
        try {
            if (!c.packed_state) {
                err = "packed stream state unavailable";
            } else if (type == MSG_REGISTER_PACKED_GROUP) {
                err = c.packed_state->do_register_packed_group(payload, o);
            } else if (type == MSG_STAGE_PACKED_KSK) {
                err = c.packed_state->do_stage_packed_ksk(payload, o);
            } else {
                const bool has_pipe = c.has_pending_qauth;
                const parsed_qauth pipe_qa = c.pending_qauth;
                const std::string pipe_err = std::move(c.pending_qauth_err);
                c.has_pending_qauth = false;
                c.pending_qauth_err.clear();
                // a single query is a barrier of one, charged the worker's per-query price
                const uint64_t fee = c.tab_attached ? tab_store.single_query_fee(c.tab) : 0;
                if (c.tab_attached) err = tab_store.admit_barrier(c.tab, c.conn_id, fee, 1);
                if (err.empty()) {
                    query_charge charge;
                    charge.billed = c.tab_attached;
                    charge.fee = fee;
                    err = c.packed_state->do_stream_packed_query(payload, has_pipe, pipe_qa, pipe_err, id, y_ring,
                                                                 seq_counter, model_id, c.compact_receipts, charge, o);
                    if (!err.empty() && c.tab_attached) tab_store.refund_barrier(c.tab, fee);
                    if (err.empty() && c.tab_attached) c.packed_state->grant_prestage_credit(1);
                }
            }
        } catch (const std::exception & e) {
            err = std::string("packed worker internal error: ") + e.what();
        }
        if (!err.empty()) {
            write_error_reply(err, rt, reply);
            return true;
        }
        rt = MSG_OK;
        reply = std::move(o.b);
        return true;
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

    uint64_t issued_slot = qauth.min_slot;
    if (use_qauth) {
        std::string slot_err;
        if (!checked_receipt_slot(opt, qauth, issued_slot, slot_err)) {
            write_error_reply(slot_err, rt, reply);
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
        if (c.packed_state) c.packed_state->mirror_standard_register(payload);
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

        const size_t old_sz = reply.size();
        reply.resize(old_sz + SIGNED_STREAM_RECEIPT_BYTES);
        const size_t sr_len = sign_stream_receipt(id, qauth, issued_slot, model_id, (uint32_t) tg.layer_id, (uint32_t) q_rows, y_root,
                                                  b_star_root, c.compact_receipts, reply.data() + old_sz);
        reply.resize(old_sz + sr_len);
    }

    return has_reply;
}

[[noreturn]] void usage() {
    fprintf(stderr, "usage: llama-dark-pouw-worker --model m.gguf [--host h] [--port p] [--port-file f] [--mode any|stream|zc|lpn]\n"
                    "       [--key-file path] [--manifest-root hex64] [--model-id n] [--y-ring-size n] [--y-ring-mb n] [--verify-gpu-twice]\n"
                    "       [--tab-verifier tab64:aid64:chain64:root64:max_ticks:unit_price[:max_step_ticks]] [--tab-attestor-pubkey hex114]\n"
                    "       [--pool5-window operator-credit-file [--pool5-admissions dir] [--pool5-resident | --pool5-ticks 4|8|12|16 | --pool5-base 24|48|72 --pool5-ticks 3|2|1]] [--no-prestage] [--no-gpu] [--no-gpu-pack] [--pack-batch-rows n] [--weight-cache-mb n] [--threads n]\n"
                    "       [--packed-cache-mb n] [--max-frame-mb n] [--max-fused-mb n] [--io-timeout-ms n] [--handshake-timeout-ms n] [--max-clients n]\n"
                    "       [--inject-fault-call n] [--zc-expand-mb n] [--once] [--verbose] [--dead-drop] [--min-query-fee n]\n"
                    "       [--max-packed-groups n] [--packed-mask-mb n] [--packed-mask-total-mb n] [--prestage-credit-per-query n]\n");
    exit(2);
}

} // namespace

int main(int argc, char ** argv) {
    std::string model, host = "127.0.0.1", port = "0", port_file, key_file, manifest_root_hex;
    std::vector<std::string> tab_verifier_specs, tab_attestor_hexes;
    miner_options opt;
    pool5_decode_window window;
    // Bounded replay history per process. Exit after the last admitted
    // connection instead of evicting a leaf or staying up but refusing all.
    bool resident = false, ticks_set = false;
    uint64_t lease_limit = 4096;
    std::set<digest> admitted;
    dpw_resident_journal journal;
    bool use_gpu = true, once = false, drop = false, private_socket = false;
    uint64_t model_id = 1;
    uint64_t max_frame_mb = 256;
    uint64_t max_fused_mb = 0; // 0 => auto (max(model_file.size, 256 MiB))
    int64_t io_timeout_ms = 30000;
    int64_t handshake_timeout_ms = 10000;
    size_t max_clients = 128;
    uint64_t min_query_fee = UINT64_MAX; // default: each Tab's unit price

    for (int i = 1; i < argc; ++i) {
        const std::string a = argv[i];
        auto value = [&]() -> std::string {
            if (i + 1 >= argc) usage();
            return argv[++i];
        };
        if (a == "--model") model = value();
        else if (a == "--pool5-window") window.path = value();
        else if (a == "--pool5-resident") resident = true;
        else if (a == "--pool5-admissions") {
            if (!journal.attach(value())) {
                fprintf(stderr, "expected one persistent owner-only 0700 admission directory\n");
                return 2;
            }
        }
        else if (a == "--pool5-base") {
            const auto s = value();
            if (window.base || !parse_u64_strict(s, window.base) || s != std::to_string(window.base) ||
                !window.base || window.base >= window.token_size || window.base % window.group_size) usage();
        }
        else if (a == "--pool5-ticks") {
            const auto s = value();
            if (ticks_set || !parse_u64_strict(s, window.max_ticks) || s != std::to_string(window.max_ticks) ||
                !window.max_ticks || window.max_ticks > 16) usage();
            ticks_set = true;
        }
        else if (a == "--host") host = value();
        else if (a == "--port") port = value();
        else if (a == "--port-file") port_file = value();
        else if (a == "--key-file") key_file = value();
        else if (a == "--manifest-root") manifest_root_hex = value();
        else if (a == "--model-id") {
            if (!parse_u64_strict(value(), model_id)) usage();
        } else if (a == "--y-ring-size") {
            uint64_t v = 0;
            if (!parse_u64_strict(value(), v) || v > (1u << 20)) usage();
            opt.y_ring_size = (size_t) v;
        } else if (a == "--y-ring-mb") {
            uint64_t v = 0;
            if (!parse_u64_strict(value(), v) || v < 1 || v > (1u << 20)) usage();
            opt.y_ring_budget_mb = (size_t) v;
        } else if (a == "--verify-gpu-twice") opt.verify_gpu_twice = true;
        else if (a == "--tab-verifier") tab_verifier_specs.push_back(value());
        else if (a == "--tab-attestor-pubkey") tab_attestor_hexes.push_back(value());
        else if (a == "--mode") opt.mode = value();
        else if (a == "--no-prestage") opt.prestage = false;
        else if (a == "--no-gpu") use_gpu = false;
        else if (a == "--no-gpu-pack") opt.stream_gpu = false;
        else if (a == "--pack-batch-rows") {
            if (!parse_int_range(value(), 1, 65536, opt.pack_batch_rows)) usage();
        } else if (a == "--weight-cache-mb") {
            if (!parse_int_range(value(), 0, 1 << 20, opt.weight_cache_mb)) usage();
        } else if (a == "--packed-cache-mb") {
            if (!parse_int_range(value(), 0, 1 << 20, opt.packed_cache_mb)) usage();
        } else if (a == "--max-packed-groups") {
            if (!parse_int_range(value(), 1, 1 << 20, opt.max_packed_groups)) usage();
        } else if (a == "--packed-mask-mb") {
            if (!parse_int_range(value(), 1, 1 << 20, opt.packed_mask_mb)) usage();
        } else if (a == "--packed-mask-total-mb") {
            if (!parse_int_range(value(), 1, 1 << 20, opt.packed_mask_total_mb)) usage();
        } else if (a == "--prestage-credit-per-query") {
            if (!parse_int_range(value(), 0, 65536, opt.prestage_credit_per_query)) usage();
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
        } else if (a == "--min-query-fee") {
            if (!parse_u64_strict(value(), min_query_fee) || min_query_fee == UINT64_MAX) usage();
        } else if (a == "--once") once = true;
        else if (a == "--private-socket") private_socket = true;
        else if (a == "--dead-drop") drop = true;
        else if (a == "--verbose") opt.verbose = true;
        else usage();
    }
    if ((model.empty() && !drop) || (opt.mode != "any" && opt.mode != "stream" && opt.mode != "zc" && opt.mode != "lpn")) usage();

    // Only a fresh, privately supervised lease supports multiple steps.
    // The legacy single-step example can resume at a paid group boundary.
    if (journal.active() && window.path.empty()) usage();
    if (window.base) {
        // A new suffix lease covers exactly the rest of one token. It
        // always starts with zero local credit, even on loopback.
        if (!ticks_set || window.path.empty() || resident || drop ||
            window.base + window.max_ticks * window.group_size != window.token_size) usage();
    } else if (window.max_ticks % 4 || (window.max_ticks != 4 && (!private_socket || window.path.empty()))) usage();
    if (private_socket) {
        sockaddr_storage peer{};
        socklen_t n = sizeof(peer);
        if (drop || resident || !port_file.empty() || port != "0" || host != "127.0.0.1" || opt.mode != "stream" ||
            getpeername(STDIN_FILENO, (sockaddr *) &peer, &n) != 0 || peer.ss_family != AF_UNIX ||
            !set_nonblocking(STDIN_FILENO)) usage();
        once = true;
    }
    if (resident) {
        if (window.path.empty() || once || drop) usage();
        if (const char * count = std::getenv("DPW_RESIDENT_LEASES")) {
            if (!parse_u64_strict(count, lease_limit) || !lease_limit || lease_limit > 4096) usage();
        }
    }
    if (!window.path.empty()) {
        uint8_t paid = 0;
        if (host != "127.0.0.1" || opt.mode != "stream" || (!resident &&
            (!window.read_credit(window.leaf, paid) || paid >= window.max_ticks ||
             ((private_socket || window.base || journal.active()) && paid != 0) || window.leaf == digest{} ||
             !journal.available(window.leaf)))) usage();
        // Only the operator can restart, at a durable paid boundary with
        // the previous connection gone. GIDs restart, QAUTH sequences do not.
        window.prefix = window.answered = window.base + window.group_size * paid;
        max_clients = 1;
        once = !resident;
    }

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
    opt.y_ring = std::make_shared<y_ring_buffer>(opt.y_ring_size, opt.y_ring_budget_mb << 20);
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
#ifdef DPW_HAVE_METAL
        backend += ", metal_device=METAL";
#endif
    }
#else
    (void) use_gpu;
#endif

    int ls = -1;
    if (!private_socket) {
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
        ls = ::socket(res->ai_family, res->ai_socktype, res->ai_protocol);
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
        fprintf(stderr, "dark-pouw worker: %s, mode %s, prestage %d, stream device requested=%d, verify_twice %d, y_ring %zu per session in %zu MiB, worker_pubkey=%s, listening on %s:%s\n",
                backend.c_str(), opt.mode.c_str(), opt.prestage ? 1 : 0, g && opt.stream_gpu ? 1 : 0,
                opt.verify_gpu_twice ? 1 : 0, opt.y_ring_size, opt.y_ring_budget_mb, pk_hex.c_str(), host.c_str(), svc);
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
    }

    dead_drop_store store(opt.verbose);
    if (drop) opt.drop = &store;
    tab_verifier_store tab_store;
    tab_store.set_min_query_fee(min_query_fee);
    for (const std::string & hx : tab_attestor_hexes) {
        ed448_pub pk{};
        if (!parse_hex(hx, pk.data(), pk.size())) {
            fprintf(stderr, "dark-pouw worker: --tab-attestor-pubkey must be 114 hex chars (Ed448)\n");
            ::close(ls);
#ifdef DPW_HAVE_GPU
            if (g) gpu_free(g);
#endif
            return 2;
        }
        tab_store.pin_attestor(pk);
    }
    for (const std::string & spec : tab_verifier_specs) {
        std::string terr;
        if (!parse_cli_tab_verifier(spec, tab_store, terr)) {
            fprintf(stderr, "dark-pouw worker: %s\n", terr.c_str());
            ::close(ls);
#ifdef DPW_HAVE_GPU
            if (g) gpu_free(g);
#endif
            return 2;
        }
    }
    // Packed weights and stream engines of every connection (declared before `clients`, so it outlives them).
    packed_shared_state packed_shared(g, opt);
    // Registrations and sessions live as long as their connection; held_fused releases when the client closes.
    std::vector<std::unique_ptr<client_conn>> clients;
    bool served = false;
    uint64_t next_conn_id = 1;

    auto close_client = [&](size_t idx, const char * reason) {
        client_conn & c = *clients[idx];
        ::close(c.fd);
        c.fd = -1;
        opt.y_ring->close_session(c.y_session);
        tab_store.drop_connection(c.conn_id);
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
        if (listening) {
            if (private_socket) poll_timeout_ms = 0; // already connected
            else fds.push_back({ls, POLLIN, 0});
        }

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
                    const bool registering = !window.path.empty() && type == MSG_REGISTER_PACKED_GROUP;
                    const bool refused = !window.path.empty() && (!window.admit(type, payload) ||
                        (registering && !window.current_credit()));
                    if (!refused && !window.path.empty() && c.packed_state &&
                        (type == MSG_STAGE_PACKED_KSK || (type == MSG_QUERY_PACKED_MULTI && window.answered % window.group_size == 0))) {
                        c.packed_state->limit_prestage(window.group_offset() + window.group_size);
                    }
                    if (refused) write_error_reply("Pool5 window refused: check voucher and projection order", rt, reply);
                    if (refused || handle_client_frame(c, type, payload, *id, *opt.y_ring, *opt.seq_counter, tab_store, opt, model_id, rt, reply)) {
                        // A health probe or failed HELLO must not consume the
                        // grant. Only one client can register on this operator.
                        if (registering && rt == MSG_OK && !window.registered) {
                            // Recheck after weight preparation. If another process
                            // won, discard this connection and its prepared state.
                            if (!window.current_credit() || !journal.consume(window.leaf)) {
                                open = false;
                                close_reason = "stale or unavailable Pool5 admission";
                                break;
                            }
                            if (resident) admitted.insert(window.leaf);
                        }
                        if (!window.path.empty() && rt == MSG_OK) window.accepted(type);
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

        if (listening && (private_socket || (fds.back().revents & POLLIN))) {
            for (;;) {
                const bool can_accept = drop ? (clients.size() < max_clients) : clients.empty();
                if (!can_accept) break;
                const int fd = private_socket ? STDIN_FILENO : ::accept(ls, nullptr, nullptr);
                if (fd < 0) {
                    if (errno == EINTR) continue;
                    if (errno == EAGAIN || errno == EWOULDBLOCK || errno == ECONNABORTED) break;
                    break;
                }
                if (!private_socket) wire_tune_socket(fd);
                if (!private_socket && !set_nonblocking(fd)) {
                    ::close(fd);
                    continue;
                }
                if (resident && admitted.size() >= lease_limit) { ::close(fd); break; }
                // Resident loopback operator: only a fresh funded leaf may
                // start a connection. Public weight buffers survive; session
                // masks, receipts and online credit never cross connections.
                if (resident) {
                    pool5_decode_window fresh;
                    fresh.path = window.path;
                    uint8_t paid = 0;
                    if (!fresh.read_credit(fresh.leaf, paid) || paid != 0 || fresh.leaf == digest{} ||
                        admitted.count(fresh.leaf) != 0 || !journal.available(fresh.leaf)) {
                        ::close(fd);
                        continue;
                    }
                    window = std::move(fresh);
                }
                auto cc = std::make_unique<client_conn>();
                cc->fd = fd;
                cc->conn_id = next_conn_id++;
                cc->accepted_at = steady_clock_t::now();
                cc->y_session = opt.y_ring->open_session();
                miner_options conn_opt = opt;
                conn_opt.y_session = cc->y_session;
                client_conn * raw_cc = cc.get();
                cc->service = std::make_unique<miner_service>(
                    g, backend,
                    [&mf, raw_cc](const std::string & name, int64_t k, int64_t n) {
                        return mf.ptq1(name, k, n, raw_cc->held_fused);
                    },
                    conn_opt);
                cc->packed_state = std::make_unique<packed_worker_state>(g, &mf, &raw_cc->held_fused, conn_opt, &packed_shared);
                // With attestors pinned every connection answers to a Tab before it gets work.
                if (tab_store.enforcing()) cc->packed_state->set_prestage_metered();
                served = true;
                clients.push_back(std::move(cc));
            }
        }
        if (resident && clients.empty() && admitted.size() >= lease_limit) {
            fprintf(stderr, "dark-pouw worker: completed resident limit of %zu leases; retiring\n", admitted.size());
            break;
        }
        if (once && served && clients.empty()) break;
    }

    // Destroy all clients (joining packer threads and releasing fused tensor shared_ptrs) before mf and gpu_ctx.
    for (size_t i = clients.size(); i-- > 0;) {
        close_client(i, "shutdown");
    }
    if (ls >= 0) ::close(ls);
    packed_shared.cache.clear();
#ifdef DPW_HAVE_GPU
    packed_shared.pack_gpu.reset();
    packed_shared.scan_gpu.reset();
    if (g) gpu_free(g);
#endif
    return 0;
}
