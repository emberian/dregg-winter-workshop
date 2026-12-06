// SPDX-License-Identifier: Apache-2.0 OR MIT
// Ed448 worker identity, canonical signed WorkerReceipt, column-oriented SHA-256
// Merkle commitments over Y = B_in W mod q, and bounded ring-buffer retention of
// recent Y matrices for challenge openings.
//
// Wire layout and cryptographic semantics match hfhss/crates/dark-pouw/src/stream_reinspire.rs
// and dregg_id::ed448 (strict RFC 8032 Ed448, empty context) byte-for-byte.
#pragma once

#include "stream-reinspire.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <mutex>
#include <string>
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

// Worker Ed448 keypair. Secret seed is volatile-zeroized on destruction.
struct worker_identity {
    ed448_seed seed{};
    ed448_pub pubkey{};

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

  private:
    size_t n_rows = 0;
    size_t n_cols = 0;
    size_t tree_size = 0; // power of 2 >= max(1, n_cols)
    std::vector<uint64_t> y_rm;
    // Flat binary heap layout of Merkle levels: leaves at [tree_size..2*tree_size), root at [1].
    std::vector<digest> nodes;
    digest root_digest{};
};

// Thread-safe bounded ring buffer retaining the last `capacity` Y matrices for challenge openings.
class y_ring_buffer {
  public:
    explicit y_ring_buffer(size_t capacity = 64) : cap(capacity) {}

    void set_capacity(size_t capacity);
    size_t capacity() const;
    size_t size() const;

    void push(uint64_t seq, y_col_tree tree);
    bool open(uint64_t seq, uint32_t col, y_col_opening & out) const;

  private:
    struct entry {
        uint64_t seq = 0;
        y_col_tree tree;
    };
    mutable std::mutex mu;
    size_t cap = 64;
    std::deque<entry> entries;
};

// Hex encoding / decoding helpers for CLI flags and logging.
std::string hex_encode(const uint8_t * data, size_t len);
// Exactly 2 n hex digits (optionally 0x-prefixed) into out[0..n).
bool parse_hex(const std::string & hex, uint8_t * out, size_t n);
bool parse_hex32(const std::string & hex, digest & out);

} // namespace dpw
