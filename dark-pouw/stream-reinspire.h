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
constexpr int STREAM_SECRET_ETA = STREAM_SECRET_CBD_ETA_CONST;   // session secret CBD(8), variance 4 (|s| <= 8)
constexpr double STREAM_FAIL_LOG2_MAX = STREAM_FAIL_LOG2_MAX_CONST;
constexpr int STREAM_SKETCH_TAU = STREAM_SKETCH_TAU_CONST;
constexpr uint64_t STREAM_SAMPLE_CAP = 1ull << 24;         // LWE samples of one secret

// Largest gadget length a session or group may declare (stream_params::valid).
constexpr int STREAM_ELL_MAX = 63;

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
    // Optional 2-bit packed ternary PTQ1_0 ColMaxNorm7 view (when k % 128 == 0):
    //   trits2:      (k / 16) * n words, 16 signed 2-bit trits/word (00=0, 01=+1, 11=-1)
    //   trit_scales: (k / 128) * n uint8 group scales in [0..127]
    const uint32_t * trits2 = nullptr;
    const uint8_t * trit_scales = nullptr;
    std::shared_ptr<void> * dev = nullptr;
    stream_weight() = default;
    stream_weight(const zc_weight * w) : k(w->k), n(w->n), w8(w->w.data()) {}
    stream_weight(const zc_weight & w) : stream_weight(&w) {}
    stream_weight(int64_t k_, int64_t n_, const int16_t * w) : k(k_), n(n_), w16(w) {}
    int at(int64_t r, int64_t c) const {
        if (w16) return w16[r * n + c];
        if (w8) return w8[r * n + c];
        const uint32_t tw = trits2[(size_t) (r >> 4) * (size_t) n + (size_t) c];
        const uint32_t code = (tw >> (unsigned) ((r & 15) * 2)) & 3u;
        const int trit = code == 1u ? 1 : (code == 3u ? -1 : 0);
        return trit * (int) trit_scales[(size_t) (r >> 7) * (size_t) n + (size_t) c];
    }
    digest w_digest() const;
};

// The block work that a device can take over: the chain inputs W+_k and W-_k (each n/2 x n residues mod q) of output
// block jb (coefficients), from the weight and the Montgomery spectra of the A blocks over the auxiliary prime ZC_Q_RLWE
// ([(2 b + limb) n + slot], two centered 29-bit limbs).
struct stream_packed_job;
struct stream_block_engine {
    virtual ~stream_block_engine() = default;
    virtual bool supports(int ring_n) const = 0;
    virtual bool chain_inputs(int ring_n, const std::vector<uint64_t> & a_specs, const stream_weight & w, int jb,
                              std::vector<uint64_t> out[2], std::string & err) = 0;
    // Multi-row ring-slot packed (S4) chain inputs for block `jb < ceil(packed_rows * w.n / ring_n)`.
    // `a_specs` holds the Montgomery aux-prime spectra of `k_tiles = ceil(w.k / block_cols)` packed A blocks.
    virtual bool chain_inputs_packed(int ring_n, const std::vector<uint64_t> & a_specs, const stream_weight & w,
                                     int packed_rows, int block_cols, int jb,
                                     std::vector<uint64_t> out[2], std::string & err) {
        if (packed_rows == 1 && block_cols == ring_n) {
            return chain_inputs(ring_n, a_specs, w, jb, out, err);
        }
        err = "packed chain_inputs not supported by this block engine";
        return false;
    }
    // Optional full-GPU packed Horner chain + Galois key contraction across a batch of blocks `jbs`.
    // `ksk_a_hat` and `key_slots` each hold `ell * ring_n` canonical slot values in [l * ring_n + s] layout.
    // Returns false when unsupported (caller falls back to chain_inputs_packed + CPU Horner chains).
    virtual bool supports_pack_blocks_gpu(int ring_n) const {
        (void) ring_n;
        return false;
    }
    virtual bool pack_blocks_gpu(int ring_n, int z_bits, int ell,
                                 const std::vector<uint64_t> & a_specs, const stream_weight & w,
                                 int packed_rows, int block_cols,
                                 const uint64_t * ksk_a_hat, const uint64_t * key_slots,
                                 const std::vector<int> & jbs, bool want_masks,
                                 std::vector<uint64_t> & out_blocks,
                                 std::vector<uint64_t> * a1_blocks, std::vector<uint64_t> * a2_blocks,
                                 std::string & err) {
        (void) ring_n; (void) z_bits; (void) ell; (void) a_specs; (void) w;
        (void) packed_rows; (void) block_cols; (void) ksk_a_hat; (void) key_slots;
        (void) jbs; (void) want_masks; (void) out_blocks; (void) a1_blocks; (void) a2_blocks;
        err = "pack_blocks_gpu not supported by this block engine";
        return false;
    }
    // Optional joint dispatch. Each job retains its own public spectra and
    // output range. A false return selects the ordinary per-matrix path.
    virtual bool pack_window(const stream_params &, const std::vector<std::vector<uint64_t>> &,
                             const uint64_t *, const uint64_t *, std::vector<stream_packed_job> &) {
        return false;
    }
};

// Block b of the public matrix of `layer`: a polynomial mod q (byte-exact with Rust `expand_a_block`).
std::vector<uint64_t> stream_expand_a(const digest & seed, const stream_params & p, uint64_t layer, int b);
// Default packed slot width `min(ring_n / packed_rows, k)` (0 on invalid geometry).
size_t stream_default_packed_block_cols(int ring_n, int64_t k, size_t packed_rows);
// Packed multi-row public matrix tile `tb` (byte-exact with Rust `expand_packed_a_block`).
std::vector<uint64_t> stream_expand_packed_a(const digest & seed, const stream_params & p, uint64_t layer,
                                             size_t packed_rows, size_t block_cols, size_t tb);
// Public `a_l` polynomial of the Galois key-switching key (byte-exact with Rust `expand_ksk_a`).
std::vector<uint64_t> stream_expand_ksk_a(const digest & seed, const stream_params & p, int l);
// Canonical digest of public masks `(A_1, A_2)` (byte-exact with Rust `mask_public_digest`).
digest stream_mask_public_digest(const stream_params & p, const digest & seed, uint64_t layer, const digest & w_digest,
                                 const std::vector<uint64_t> & a1, const std::vector<uint64_t> & a2);
// Canonical digest of packed multi-row public masks `(A_1, A_2)` (byte-exact with Rust `packed_mask_public_digest`).
digest stream_packed_mask_public_digest(const stream_params & p, const digest & seed, uint64_t layer,
                                        size_t packed_rows, size_t block_cols, const digest & w_digest,
                                        const std::vector<uint64_t> & a1, const std::vector<uint64_t> & a2);
// Canonical Merkle root over `Y = B_in W mod q` (Y_CHUNK=64, byte-exact with Rust `ScanRecord::root`).
digest stream_y_merkle_root(const digest & context, const std::vector<uint64_t> & y);

// Canonical LSB-first bit packing and strict unpacking (byte-exact with Rust `pack_bits`/`unpack_bits`).
std::vector<uint8_t> stream_pack_bits(const uint64_t * vals, size_t count, int bits);
bool stream_unpack_bits(const uint8_t * bytes, size_t len, int bits, size_t count, std::vector<uint64_t> & out);

// Canonical wire codecs matching Rust `KskUpload`, `StreamQuery`, `StreamResponse`,
// `PackedStreamBatchQuery`, and `PackedStreamResponse`.
std::vector<uint8_t> stream_ksk_to_bytes(const stream_params & p, const uint64_t * ksk);
bool stream_ksk_from_bytes(const stream_params & p, const uint8_t * bytes, size_t len, std::vector<uint64_t> & out);
std::vector<uint8_t> stream_query_to_bytes(uint64_t layer, size_t rows, int64_t k, const uint64_t * b);
bool stream_query_from_bytes(const uint8_t * bytes, size_t len, uint64_t & layer, size_t & rows, int64_t & k, std::vector<uint64_t> & b);
std::vector<uint8_t> stream_response_to_bytes(size_t rows, size_t n_cols, const uint64_t * b_star_live, const digest & y_root);
bool stream_response_from_bytes(const uint8_t * bytes, size_t len, size_t & rows, size_t & n_cols, std::vector<uint64_t> & b_star_live,
                                digest & y_root);
std::vector<uint8_t> stream_packed_query_to_bytes(uint64_t layer, size_t packed_rows, int64_t k,
                                                  size_t block_cols, int ring_n, const uint64_t * b_mod_q);
bool stream_packed_query_from_bytes(const uint8_t * bytes, size_t len, uint64_t & layer, size_t & packed_rows,
                                    int64_t & k, size_t & block_cols, int & ring_n, std::vector<uint64_t> & b_mod_q);
std::vector<uint8_t> stream_packed_response_to_bytes(size_t packed_rows, size_t n_cols,
                                                     const uint64_t * b_star_live, const digest & y_root);
bool stream_packed_response_from_bytes(const uint8_t * bytes, size_t len, size_t & packed_rows, size_t & n_cols,
                                       std::vector<uint64_t> & b_star_live, digest & y_root);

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
    double chain_ms = 0; // CPU chain phases (stream_pack_packed): slot transform of the inputs, chains, packing
    size_t engine_blocks = 0, blocks = 0;
    // Packed jobs only. A device may compute inputs while the CPU runs Horner.
    size_t device_horner_blocks = 0;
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

// Multi-row ring-slot packed (S4) server packing: 1 shared Galois key `ksk` (ell * n residues) across `packed_rows`
// activation rows packed into disjoint negacyclic coefficient slots of width `block_cols`.
// `out` receives `out_blocks * p.n` coefficients (`out_blocks = ceil(packed_rows * w.n / p.n)`), and when
// `want_masks` is true `a1`/`a2` receive the public masks matching Rust `PackedStreamServerLayer::prestage_mask`.
struct stream_packed_job {
    uint64_t layer = 0;
    size_t packed_rows = 1;
    size_t block_cols = 0; // 0 => stream_default_packed_block_cols(p.n, w.k, packed_rows)
    stream_weight w;
    bool want_masks = false;
    std::vector<uint64_t> out; // out_blocks x n
    std::vector<uint64_t> a1;  // out_blocks x n (when want_masks)
    std::vector<uint64_t> a2;  // out_blocks x n (when want_masks)
};
// Public spectra shared by the local verifier builder and worker geometry.
void stream_r1_spectra(const stream_params & p, const digest & seed, uint64_t layer, int64_t k,
                       std::vector<uint64_t> & a_hat, std::vector<uint64_t> & ksk_a_hat);

void stream_pack_packed(const stream_params & p, const digest & seed, const uint64_t * ksk,
                        std::vector<stream_packed_job> & jobs,
                        stream_block_engine * engine = nullptr, stream_pack_stats * stats = nullptr);

// Exact CPU scan Y = B * W mod STREAM_Q (rows x w.n, row-major) supporting both int8 (ColMaxNorm7) and
// int16 (ColMaxNorm8 / ColSharedExp) weights, bit-exact with GPU stream_gpu::scan and Rust scan_mod_q.
void stream_scan_cpu(const stream_weight & w, const int64_t * b, size_t rows, std::vector<uint64_t> & out);

// Per-column PTQ1_0 scale quantization matching dreggference-node::gguf_import::quantize_ptq1_columns bit-for-bit.
struct ptq1_quantized_weight {
    int64_t k = 0, n = 0;
    uint8_t scale_mode = PTQ1_SCALE_COL_MAX_NORM7;
    uint8_t scale_bits = 7;
    std::vector<int8_t> w8;           // K x N row-major when scale_mode == PTQ1_SCALE_COL_MAX_NORM7
    std::vector<int16_t> w16;         // K x N row-major when ColMaxNorm8 or ColSharedExp
    std::vector<uint32_t> trits2;     // (K / 16) x N packed 2-bit trits when PTQ1_0 ColMaxNorm7
    std::vector<uint8_t> trit_scales; // (K / 128) x N group scales in [0..127] when PTQ1_0 ColMaxNorm7
    std::vector<float> col_scale;     // N per-column scales

    stream_weight view(std::shared_ptr<void> * dev_slot = nullptr) const {
        stream_weight sw;
        sw.k = k;
        sw.n = n;
        sw.w8 = w8.empty() ? nullptr : w8.data();
        sw.w16 = w16.empty() ? nullptr : w16.data();
        sw.trits2 = trits2.empty() ? nullptr : trits2.data();
        sw.trit_scales = trit_scales.empty() ? nullptr : trit_scales.data();
        sw.dev = dev_slot;
        return sw;
    }
};
bool ptq1_quantize_columns(const uint8_t * blocks, int64_t k, int64_t n, uint8_t scale_mode, uint8_t scale_bits,
                           ptq1_quantized_weight & out, std::string & err);
// Per-column GGUF Q4_0 quantization matching dreggference-node::gguf_import::quantize_q4_0_columns bit-for-bit.
bool q4_0_quantize_columns(const uint8_t * blocks, int64_t k, int64_t n, uint8_t scale_mode, uint8_t scale_bits,
                           ptq1_quantized_weight & out, std::string & err);

// ---------------------------------------------------------------- Post-Quantum Tab / PayWord ("DTIK0001")

// Canonical 108 B post-quantum PayWord tick frame ("DTIK0001" || tab_id || allowance_id || tick_le4 || preimage).
// Bit-for-bit identical to the Rust `dregg_tab::TabTickFrame`.
struct tab_tick_frame {
    digest tab_id{};
    digest allowance_id{};
    uint32_t tick = 0;
    digest preimage{};

    static bool from_wire_bytes(const uint8_t * data, size_t len, tab_tick_frame & out);
    std::array<uint8_t, TAB_TICK_WIRE_BYTES_CONST> to_wire_bytes() const;
};

// Evaluates H^{steps}(start) where H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x): one 24-round
// Keccak-f[1600] block with the legacy 0x01 .. 0x80 pad, the hash Solana exposes as `sol_keccak256`.
digest tab_payword_iterate(const digest & tab_id, const digest & chain_id, const digest & start, uint32_t steps);

// Streaming O(delta) PayWord tick verifier capped strictly at max_step_ticks <= 4096 before any hashing.
class tab_tick_verifier {
  public:
    bool init(const digest & tab_id, const digest & allowance_id, const digest & chain_id,
              const digest & pay_root, uint32_t max_ticks, uint64_t unit_price,
              uint32_t max_step_ticks = TAB_DEFAULT_MAX_STEP_TICKS_CONST);
    bool verify_tick(const tab_tick_frame & frame, uint32_t & out_delta, std::string & err);
    bool verify_wire_tick(const uint8_t * data, size_t len, uint32_t & out_delta, std::string & err);

    const digest & tab_id() const { return tab_id_; }
    const digest & allowance_id() const { return allowance_id_; }
    const digest & chain_id() const { return chain_id_; }
    const digest & pay_root() const { return pay_root_; }
    uint32_t max_ticks() const { return max_ticks_; }
    uint64_t unit_price() const { return unit_price_; }
    uint32_t max_step_ticks() const { return max_step_ticks_; }
    uint32_t highest_tick() const { return highest_tick_; }
    uint64_t accrued_payout() const { return (uint64_t) highest_tick_ * unit_price_; }
    const digest & highest_preimage() const { return highest_preimage_; }
    void close() { closed_ = true; }
    bool is_closed() const { return closed_; }

  private:
    digest tab_id_{}, allowance_id_{}, chain_id_{}, pay_root_{}, highest_preimage_{};
    uint64_t tab_w_[4]{}, allowance_w_[4]{}, chain_w_[4]{}, highest_preimage_w_[4]{};
    uint32_t max_ticks_ = 0;
    uint64_t unit_price_ = 0;
    uint32_t max_step_ticks_ = TAB_DEFAULT_MAX_STEP_TICKS_CONST;
    uint32_t highest_tick_ = 0;
    bool closed_ = false;
    bool initialized_ = false;
};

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
