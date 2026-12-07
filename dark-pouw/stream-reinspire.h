// StreamReinsPIRe-PTQ1: zero-custodian linear layers with a session upload of one Galois key and no server-resident hint.
// C++ form of crates/dark-pouw/src/stream_reinspire.rs. The public matrix is block-negacyclic, the n LWE ciphertexts of
// an output block are packed with one key ksk = (b_l = -a_l s + e_l + z^l tau_5(s)) into b* plus two public masks.
//
// The query is native mod STREAM_Q (no modulus switch), so the answer is b* alone and
//   b* = B W + H'(W) vec(ksk)   (mod q)
// is linear in everything the client sent (the Rust DirectStreamSketch relation). The client settles it with its own
// secret probes (stream_sketch) before it reads s. Unlike the Rust module, no Merkle root over Y is sent. All arithmetic
// is over STREAM_Q ~ 2^58, whose 2n-th roots of unity give a native negacyclic NTT (the server engine works in its slot
// domain, like the Rust one).
//
// The server work splits into a public part (mask polynomials and the two Horner chains, from (seed, W) alone) and a
// per-row part that only reads the uploaded key, so H' vec(ksk) can be computed before the query arrives.
#pragma once

#include "stream_reinspire_constants.h"
#include "zero-custodian.h"

#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace dpw {

constexpr uint64_t STREAM_Q = STREAM_Q_CONST;              // 58-bit Delta-aligned NTT-friendly prime: 2^58 - 9 * 2^28 + 1
constexpr int STREAM_Q_BITS = STREAM_Q_BITS_CONST;
constexpr uint64_t STREAM_Q_FOLD = STREAM_Q_FOLD_CONST;    // 2^58 - STREAM_Q = 9 * 2^28 - 1
constexpr int STREAM_ETA = STREAM_CBD_ETA_CONST;                 // Everyday80 CBD(512), variance 256 (sigma = 16)
constexpr int STREAM_ETA_STD128 = STREAM_CBD_ETA_STD128_CONST;   // Standard128 (n=4096) CBD(256), variance 128
constexpr double STREAM_FAIL_LOG2_MAX = STREAM_FAIL_LOG2_MAX_CONST;
constexpr int STREAM_SKETCH_TAU = STREAM_SKETCH_TAU_CONST;
constexpr uint64_t STREAM_SAMPLE_CAP = 1ull << 24;         // LWE samples of one secret

struct stream_params {
    int n = 0, z_bits = STREAM_DEFAULT_Z_BITS, ell = STREAM_DEFAULT_ELL;
    bool production = false;
    static stream_params everyday80() { return {STREAM_EVERYDAY80_N, STREAM_DEFAULT_Z_BITS, STREAM_DEFAULT_ELL, true}; }
    static stream_params standard128() { return {STREAM_STANDARD128_N, STREAM_DEFAULT_Z_BITS, STREAM_DEFAULT_ELL, true}; }
    static stream_params insecure_test(int n) { return {n, STREAM_DEFAULT_Z_BITS, STREAM_DEFAULT_ELL, false}; }
    bool valid() const;
    int cbd_eta() const { return n >= STREAM_STANDARD128_N ? STREAM_CBD_ETA_STD128_CONST : STREAM_CBD_ETA_CONST; }
    int blocks(int64_t n_cols) const { return (int) ((n_cols + n - 1) / n); }
    size_t upload_bytes_per_row() const { return ((size_t) ell * n * STREAM_Q_BITS + 7) / 8; }
    size_t response_row_bytes(int64_t n_cols) const { return ((size_t) blocks(n_cols) * n * STREAM_Q_BITS + 7) / 8; }
    void absorb(ts & h) const;
    bool operator==(const stream_params & o) const { return n == o.n && z_bits == o.z_bits && ell == o.ell && production == o.production; }
};

// A public weight, K x N row-major: int8 (a model weight) or int16 (a dead-drop board). `dev` is a slot where one block
// engine may keep its device copy. The caller keeps the slot no longer than the entries and the engine.
struct stream_weight {
    int64_t k = 0, n = 0;
    const int8_t * w8 = nullptr;
    const int16_t * w16 = nullptr;
    std::shared_ptr<void> * dev = nullptr;
    stream_weight() = default;
    stream_weight(const zc_weight * w) : k(w->k), n(w->n), w8(w->w.data()) {}
    stream_weight(const zc_weight & w) : stream_weight(&w) {}
    stream_weight(int64_t k_, int64_t n_, const int16_t * w) : k(k_), n(n_), w16(w) {}
    int at(int64_t r, int64_t c) const { return w16 ? w16[r * n + c] : w8[r * n + c]; }
    digest w_digest() const;
};

// The block work that a device can take over: the chain inputs W+_k and W-_k (each n/2 x n residues mod q) of output
// block jb (coefficients), from the weight and the Montgomery spectra of the A blocks over the auxiliary prime ZC_Q_RLWE
// ([(2 b + limb) n + slot], two centered 29-bit limbs).
struct stream_block_engine {
    virtual ~stream_block_engine() = default;
    virtual bool supports(int ring_n) const = 0;
    virtual bool chain_inputs(int ring_n, const std::vector<uint64_t> & a_specs, const stream_weight & w, int jb,
                              std::vector<uint64_t> out[2], std::string & err) = 0;
};

// Block b of the public matrix of `layer`: a polynomial mod q (byte-exact with Rust `expand_a_block`).
std::vector<uint64_t> stream_expand_a(const digest & seed, const stream_params & p, uint64_t layer, int b);
// Public `a_l` polynomial of the Galois key-switching key (byte-exact with Rust `expand_ksk_a`).
std::vector<uint64_t> stream_expand_ksk_a(const digest & seed, const stream_params & p, int l);
// Canonical digest of public masks `(A_1, A_2)` (byte-exact with Rust `mask_public_digest`).
digest stream_mask_public_digest(const stream_params & p, const digest & seed, uint64_t layer, const digest & w_digest,
                                 const std::vector<uint64_t> & a1, const std::vector<uint64_t> & a2);
// Canonical Merkle root over `Y = B_in W mod q` (Y_CHUNK=64, byte-exact with Rust `ScanRecord::root`).
digest stream_y_merkle_root(const digest & context, const std::vector<uint64_t> & y);

// Canonical LSB-first bit packing and strict unpacking (byte-exact with Rust `pack_bits`/`unpack_bits`).
std::vector<uint8_t> stream_pack_bits(const uint64_t * vals, size_t count, int bits);
bool stream_unpack_bits(const uint8_t * bytes, size_t len, int bits, size_t count, std::vector<uint64_t> & out);

// Canonical wire codecs matching Rust `KskUpload`, `StreamQuery`, and `StreamResponse`.
std::vector<uint8_t> stream_ksk_to_bytes(const stream_params & p, const uint64_t * ksk);
bool stream_ksk_from_bytes(const stream_params & p, const uint8_t * bytes, size_t len, std::vector<uint64_t> & out);
std::vector<uint8_t> stream_query_to_bytes(uint64_t layer, size_t rows, int64_t k, const uint64_t * b);
bool stream_query_from_bytes(const uint8_t * bytes, size_t len, uint64_t & layer, size_t & rows, int64_t & k, std::vector<uint64_t> & b);
std::vector<uint8_t> stream_response_to_bytes(size_t rows, size_t n_cols, const uint64_t * b_star_live, const digest & y_root);
bool stream_response_from_bytes(const uint8_t * bytes, size_t len, size_t & rows, size_t & n_cols, std::vector<uint64_t> & b_star_live,
                                digest & y_root);

// Public per-weight record the client derives from W. Sibling weights over one input share `layer` and Delta.
struct stream_layer {
    stream_params params;
    digest seed{};
    uint64_t layer = 0;
    int64_t k = 0, n_cols = 0;
    uint32_t delta_bits = 0;
    int64_t msg_abs_max = 0;
    uint64_t col_l1_max = 0, col_l2sq_max = 0;
    size_t max_rows = 0;
    int one_hot_max = 0; // > 0: the messages are unit vectors and every weight entry is at most this in magnitude
    digest w_digest{};
    digest mask_digest{};
    uint64_t noise_bound = 0;
    uint64_t delta() const { return 1ull << delta_bits; }
    int blocks() const { return params.blocks(n_cols); }
    // Canonical layer digest and query context (byte-exact with Rust `StreamLayerParams::{digest, query_context}`).
    digest layer_digest() const;
    digest query_context(size_t rows) const;
};
// Smallest Delta (>= 2^min_delta_bits) whose half holds the packing noise and the scan noise E W.
bool stream_derive(const stream_params & p, const digest & seed, uint64_t layer, const stream_weight & w, size_t max_rows,
                   uint32_t min_delta_bits, stream_layer & out);
// The same for a K x N matrix of any entries up to wmax that is read with unit vectors only: Delta and the noise bound
// use the worst column, so both sides derive them without the entries.
bool stream_derive_one_hot(const stream_params & p, const digest & seed, uint64_t layer, int64_t k, int64_t n, int wmax, stream_layer & out);

// ---------------------------------------------------------------- server

// out[t][jb * n + i] = (H' vec(ksk_t))_i of block jb, mod q. keys[t] holds ell * n residues. One entry per weight.
struct stream_pack_job {
    uint64_t layer = 0;
    stream_weight w;
    std::vector<uint64_t> out; // rows x blocks x n
};
struct stream_pack_stats {
    double engine_ms = 0, wall_ms = 0;
    size_t engine_blocks = 0, blocks = 0;
};
// With an engine that supports the ring degree the chain inputs come from the device while the chains of the previous
// blocks run on the CPU. The result is the same. An engine failure aborts.
void stream_pack(const stream_params & p, const digest & seed, const std::vector<const uint64_t *> & keys, std::vector<stream_pack_job> & jobs,
                 stream_block_engine * engine = nullptr, stream_pack_stats * stats = nullptr);

// The public part of one weight, kept: the digit spectra of every chain step (H' in operator form) and the masks.
// Packing a key against it costs the per-row work alone. It holds blocks * n * ell * n residues.
struct stream_prepared {
    stream_params params;
    digest seed{};
    int64_t n_cols = 0;
    std::vector<std::vector<uint64_t>> steps; // [2 jb + chain]: digit spectra over Z_q, [(k n + slot) ell + l]
    std::vector<uint64_t> a1, a2;             // blocks x n
    size_t state_bytes() const;
};
void stream_prepare(const stream_params & p, const digest & seed, uint64_t layer, const stream_weight & w, stream_prepared & out,
                    stream_block_engine * engine = nullptr, stream_pack_stats * stats = nullptr);
// H' vec(ksk_t) (rows x blocks x n), element for element what stream_pack returns.
void stream_pack_prepared(const stream_prepared & prep, const std::vector<const uint64_t *> & keys, std::vector<uint64_t> & out);

// ---------------------------------------------------------------- client

// White-box sketch of one weight, built once from W and then used without W: tau probes rho over the output, with
// v = W rho and c = H'^T rho, and the public masks A1, A2 for decryption. One rejection retires it.
struct stream_sketch {
    stream_layer lp;
    std::vector<uint64_t> rho;    // tau x blocks x n
    std::vector<uint64_t> v;      // tau x K
    std::vector<uint64_t> c;      // tau x ell x n
    std::vector<uint64_t> a1, a2; // blocks x n
    bool retired = false;
    size_t state_bytes() const { return 8 * (rho.size() + v.size() + c.size() + a1.size() + a2.size()); }
};
// One pass over each weight. `key` is secret probe entropy.
struct stream_sketch_job {
    stream_weight w;
    stream_sketch * out = nullptr; // lp filled by stream_derive
};
void stream_sketch_build(const digest & key, std::vector<stream_sketch_job> & jobs, stream_block_engine * engine = nullptr);

class stream_session;

// A verified answer; only stream_session::verify makes one, and decrypt takes nothing else.
class stream_settled {
    friend class stream_session;
    const stream_sketch * sk = nullptr;
    std::vector<uint64_t> b_star;
    size_t rows = 0;
};

// One client session: `rows` independent ephemeral secrets and their keys. A (row, layer) pair is used once.
class stream_session {
  public:
    stream_session(const stream_params & p, const digest & seed, size_t rows, const digest & entropy);
    ~stream_session();
    stream_session(const stream_session &) = delete;
    stream_session & operator=(const stream_session &) = delete;
    size_t rows() const { return rows_; }
    uint64_t sk_reads() const { return reads; }
    const std::vector<uint64_t> & upload(size_t row) const { return ksk[row]; } // ell * n residues
    // Reserve a layer: false when this session already used it or the sample cap is reached.
    bool can_use(uint64_t layer, int64_t k) const;
    // B = -s A + e + Delta x mod q for the first `rows` secrets (x is rows x K).
    bool encrypt(const stream_layer & lp, const int8_t * x, size_t rows, std::vector<uint64_t> & b);
    // b* == B W + H' vec(ksk) by the sketch. Reads no secret. A failure retires the sketch.
    bool verify(stream_sketch & sk, const std::vector<uint64_t> & b, size_t rows, std::vector<uint64_t> b_star, stream_settled & out) const;
    // Accept an answer that is byte for byte the same from every one of at least two sources: b* and the public masks
    // are a function of the query, the key and the weight. Sound when one source is honest. Reads no secret.
    bool agree(const stream_layer & lp, const std::vector<std::vector<uint64_t>> & answers, size_t rows, stream_sketch & masks,
               stream_settled & out) const;
    // x W for a verified answer (rows x n_cols).
    void decrypt(const stream_settled & st, std::vector<int64_t> & out);

  private:
    stream_params p;
    digest seed, entropy;
    size_t rows_;
    std::vector<int8_t> s; // rows x n
    std::vector<std::vector<uint64_t>> ksk;
    std::map<uint64_t, bool> used;
    uint64_t samples = 0, reads = 0;
};

// Per row of x: the sup-norm or the Cauchy-Schwarz bound keeps |x W| inside the window.
bool stream_window_ok(const stream_layer & lp, const int8_t * x, size_t rows);

} // namespace dpw
