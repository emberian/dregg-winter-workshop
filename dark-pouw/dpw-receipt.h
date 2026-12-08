// SPDX-License-Identifier: Apache-2.0 OR MIT
// Ed448 worker identity, canonical signed WorkerReceipt, column-oriented SHA-256
// Merkle commitments over Y = B_in W mod q, and per-session bounded retention of
// recent Y matrices for challenge openings.
//
// Wire layout and cryptographic semantics match hfhss/crates/dark-pouw/src/stream_reinspire.rs
// and dregg_id::ed448 (strict RFC 8032 Ed448, empty context) byte-for-byte.
#pragma once

#include "dpw-mldsa44.h"
#include "stream-reinspire.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <unordered_map>
#include <vector>

namespace dpw {

using ed448_pub = std::array<uint8_t, 57>;
using ed448_sig = std::array<uint8_t, 114>;
using ed448_seed = std::array<uint8_t, 57>;

// SHA-256 (OpenSSL EVP on Linux/POSIX, CommonCrypto on Apple).
digest sha256_bytes(const void * data, size_t len);

// SHAKE256 (FIPS 202) extendable output.
void shake256(const void * data, size_t len, uint8_t * out, size_t out_len);

// Incremental SHA-256 helper for structured domain-separated hashes.
class sha256_hasher {
  public:
    sha256_hasher();
    ~sha256_hasher();
    sha256_hasher(const sha256_hasher &) = delete;
    sha256_hasher & operator=(const sha256_hasher &) = delete;

    sha256_hasher & update(const void * data, size_t len);
    sha256_hasher & update_str(const char * s);
    sha256_hasher & update_u8(uint8_t v);
    sha256_hasher & update_u32(uint32_t v);
    sha256_hasher & update_u64(uint64_t v);
    digest finalize();

  private:
    struct state;
    state * st = nullptr;
};

// Strict RFC 8032 Ed448 with the empty context, matching dregg_id::ed448::Ed448VerifyingKey::verify_strict:
// rejects S >= L (and a nonzero sig[113]), non-canonical point encodings (y >= p, nonzero low seven bits of byte 56,
// x = 0 with the sign bit set), and small-order A or R ([4] P = identity); accepts iff [4] S B = [4] R + [4 k] A.
ed448_pub ed448_pubkey_from_seed(const ed448_seed & seed);
ed448_sig ed448_sign(const ed448_seed & seed, const void * msg, size_t msg_len);
bool ed448_verify_strict(const ed448_pub & pubkey, const void * msg, size_t msg_len, const ed448_sig & sig);

// mldsa44_derive_seed domain turning the worker's Ed448 seed into its ML-DSA-44 seed.
constexpr char WORKER_MLDSA44_SEED_DOMAIN[] = "dreggference/mldsa44-seed/v1";
// ML-DSA-44 context of the stream receipt attestation "DRGCHN/SATTS/v1" || digest.
constexpr char STREAM_RECEIPT_MLDSA44_CTX[] = "dreggference/stream-receipt";

// Worker Ed448 keypair and the ML-DSA-44 keypair derived from the same seed. Secrets are volatile-zeroized on
// destruction.
struct worker_identity {
    ed448_seed seed{};
    ed448_pub pubkey{};
    std::shared_ptr<const mldsa44_key> mldsa44;
    digest mldsa44_pk_hash{}; // SHA-256 of the ML-DSA-44 public key

    worker_identity() = default;
    worker_identity(const worker_identity &) = default;
    worker_identity & operator=(const worker_identity &) = default;
    worker_identity(worker_identity &&) noexcept = default;
    worker_identity & operator=(worker_identity &&) noexcept = default;
    ~worker_identity();

    static worker_identity from_seed(const ed448_seed & s);
    static bool generate(worker_identity & out, std::string & err);
    // Loads a 57-byte raw or 114-hex-char seed from `path`, or generates and atomically writes
    // a new 57-byte seed file with mode 0600 if `path` does not exist.
    static bool load_or_create(const std::string & path, worker_identity & out, std::string & err);

    ed448_sig sign(const void * msg, size_t len) const;
    mldsa44_sig sign_mldsa44(const void * msg, size_t len, const char * ctx) const;
};

// Canonical signed execution receipt attached to worker responses.
struct worker_receipt {
    digest manifest_root{};
    uint64_t layer_idx = 0;
    digest query_sha256{};
    digest b_star_sha256{};
    digest y_col_merkle_root{};
    uint64_t seq = 0;
    ed448_pub worker_pubkey{};
    ed448_sig signature{};

    // 158-byte canonical signing payload ("DPW/RECEIPT/v1" || fields LE).
    std::array<uint8_t, WORKER_RECEIPT_SIGNING_BYTES> signing_bytes() const;
    // 315-byte canonical wire encoding (fields LE || worker_pubkey || signature).
    std::array<uint8_t, WORKER_RECEIPT_WIRE_BYTES> to_bytes() const;
    static bool from_bytes(const uint8_t * data, size_t len, worker_receipt & out);

    void sign_with(const worker_identity & id);
    bool verify_strict() const;
};

// Column-oriented SHA-256 Merkle commitment over Y (rows x total_cols, canonical mod STREAM_Q).
struct y_col_opening {
    uint64_t seq = 0;
    uint32_t col = 0;
    uint32_t rows = 0;
    uint32_t total_cols = 0;
    std::vector<uint64_t> values;   // length = rows, values[r] = Y[r, col] mod STREAM_Q
    std::vector<digest> siblings;   // leaf-to-root sibling digests
};

class y_col_tree {
  public:
    // Builds a column-oriented Merkle tree from row-major canonical Y (size = rows * total_cols).
    static y_col_tree build(size_t rows, size_t total_cols, std::vector<uint64_t> y_row_major);

    // Builds from multiple horizontal units of equal `rows`, each unit u having `unit_cols[u]` columns
    // stored row-major in `unit_y[u]` (values mod STREAM_Q).
    static y_col_tree build_units(size_t rows, const std::vector<size_t> & unit_cols,
                                  const std::vector<std::vector<uint64_t>> & unit_y);

    digest root() const { return root_digest; }
    size_t rows() const { return n_rows; }
    size_t total_cols() const { return n_cols; }
    bool open_col(uint64_t seq, uint32_t col, y_col_opening & out) const;

    static digest leaf_digest(uint32_t col, uint32_t rows, const uint64_t * col_vals);
    static digest node_digest(const digest & left, const digest & right);
    static bool verify_opening(const digest & root, const y_col_opening & op);

    // Heap bytes held by this tree (Y values and Merkle nodes), for the ring's memory budget.
    size_t footprint_bytes() const;

  private:
    size_t n_rows = 0;
    size_t n_cols = 0;
    size_t tree_size = 0; // power of 2 >= max(1, n_cols)
    std::vector<uint64_t> y_rm;
    // Flat binary heap layout of Merkle levels: leaves at [tree_size..2*tree_size), root at [1].
    std::vector<digest> nodes;
    digest root_digest{};
};

// Per-session retention: one Bonsai 2B forward pass issues 96 queries per token and 27B about 192, so 4096 keeps a
// multi-token window challengeable.
constexpr size_t Y_RING_SESSION_QUOTA_DEFAULT = 4096;
constexpr size_t Y_RING_BUDGET_MB_DEFAULT = 4096;

// Thread-safe retention of Y matrices for challenge openings, isolated per session (one session per client
// connection, ids assigned here and never chosen by a client).
//   - A session at its quota evicts only its own oldest entry.
//   - Over the global byte budget, entries of closed sessions are evicted first (oldest close first), then the
//     pushing session's own oldest entries. Entries of another open session are never evicted.
//   - A push that still does not fit is refused, so the caller must not sign a receipt for it.
// Receipt sequence numbers are unique across sessions, so `open` needs only the sequence number.
class y_ring_buffer {
  public:
    explicit y_ring_buffer(size_t session_quota = Y_RING_SESSION_QUOTA_DEFAULT,
                           size_t budget_bytes = Y_RING_BUDGET_MB_DEFAULT << 20)
        : quota(session_quota), budget(budget_bytes) {}

    uint64_t open_session();
    // The session's entries stay openable after the close until budget pressure evicts them.
    void close_session(uint64_t session);

    // false (nothing retained) when the quota is 0, the session is unknown or closed, `seq` is already retained, or
    // the tree does not fit the budget without evicting another open session's entries.
    bool push(uint64_t session, uint64_t seq, y_col_tree tree);
    bool open(uint64_t seq, uint32_t col, y_col_opening & out) const;

    void set_session_quota(size_t session_quota);
    size_t session_quota() const;
    size_t budget_bytes() const;
    size_t size() const; // entries retained across all sessions
    size_t session_size(uint64_t session) const;
    size_t retained_bytes() const;

  private:
    struct entry {
        uint64_t seq = 0;
        size_t bytes = 0;
        y_col_tree tree;
    };
    struct session_entries {
        std::deque<entry> entries;
        bool closed = false;
    };
    void evict_front(session_entries & s);

    mutable std::mutex mu;
    size_t quota;
    size_t budget;
    size_t used = 0;
    uint64_t next_session = 1;
    uint64_t next_close = 1;
    std::unordered_map<uint64_t, session_entries> sessions;
    std::unordered_map<uint64_t, uint64_t> seq_session; // seq -> session holding it
    std::map<uint64_t, uint64_t> closed_order;          // close order -> closed session with entries left
};

// PayWord terms a DPW_MSG_REGISTER_TAB_VERIFIER registers.
struct tab_terms {
    digest tab_id{};
    digest allowance_id{};
    digest chain_id{};
    digest pay_root{};
    uint32_t max_ticks = 0;
    uint64_t unit_price = 0;
};

// Funding attestation for a Tab: an attestor that watched the escrow `escrow_id` on chain signs (Ed448, over
// TAB_OPEN_ATTEST_DOMAIN_CONST || worker_pubkey || escrow_id || terms || funded_cap || expiry_slot ||
// not_after_unix_s) that `funded_cap` atomic units back these terms for this worker. A worker pinning attestors
// registers no Tab without one, so a self-minted pay_root over an unfunded escrow is refused before any GPU work.
struct tab_open_attestation {
    digest escrow_id{};
    uint64_t funded_cap = 0;
    uint64_t expiry_slot = 0;      // the escrow's on-chain expiry, bound for the record
    uint64_t not_after_unix_s = 0; // the attestor's validity deadline, checked against the worker's clock
    ed448_pub attestor{};
    ed448_sig signature{};

    std::array<uint8_t, TAB_OPEN_ATTEST_SIGNING_BYTES_CONST> signing_bytes(const ed448_pub & worker_pubkey,
                                                                          const tab_terms & t) const;
    std::array<uint8_t, TAB_OPEN_ATTEST_BYTES_CONST> to_bytes() const;
    static bool from_bytes(const uint8_t * data, size_t len, tab_open_attestation & out);
    // Empty when `attestor` is pinned, the signature verifies strictly, funded_cap covers max_ticks * unit_price,
    // and now_unix_s < not_after_unix_s; otherwise the reason for refusal.
    std::string check(const ed448_pub & worker_pubkey, const tab_terms & t, const std::vector<ed448_pub> & pinned,
                      uint64_t now_unix_s) const;
};

// Hex encoding / decoding helpers for CLI flags and logging.
std::string hex_encode(const uint8_t * data, size_t len);
// Exactly 2 n hex digits (optionally 0x-prefixed) into out[0..n).
bool parse_hex(const std::string & hex, uint8_t * out, size_t n);
bool parse_hex32(const std::string & hex, digest & out);

} // namespace dpw
