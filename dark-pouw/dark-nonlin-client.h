// Client side of the three-custodian nonlinear-op service (`dark_custodiand` in the dark-pouw reference crate),
// request magic DNL2.
//
// TRUST MODEL — SOVEREIGN DATA-OWNER CLIENT HOOK vs. MULTI-HOST OBLIVIOUS CUSTODY:
//   - `dnl_client` terminates ALL THREE custodian channels in this single local process (either three spawned local
//     `dark_custodiand` child processes over Unix sockets or three TCP endpoints).
//   - Input handoff (`*_shares`) forwards each custodian only its own F_p61 share array, but `call_shares` receives
//     ALL THREE output shares back into this process, verifies MAC2, and when `y_opt != nullptr` (as in
//     `dark-pouw-hook.cpp` returning tensors to `ggml`) reconstructs the cleartext f32 activation locally.
//   - Accordingly, this client hook is ONLY valid on the sovereign data-owner client host reconstructing its own
//     activations — NOT as an untrusted server enforcing multi-host oblivious custody. Constructing `dnl_client` or
//     calling `call_shares` therefore requires explicit `DPW_NONLIN_CLIENT_OWNED_HOOK=1` (strictly parsed; any
//     unrecognized value aborts fail-closed).
//   - True multi-host oblivious custody requires keeping custodian shares strictly separated across 3 non-colluding
//     custodian hosts (e.g. `dpd2_decrypt(..., sealed=true, z_client=nullptr)`) without terminating all 3 share pipes
//     in one hook process.
#pragma once

#include "dark-custodian-channel.h"
#include "dark-pouw.h"

#include <array>
#include <cstdint>
#include <string>
#include <vector>

namespace dpw {

// Strict fail-closed boolean environment parser:
//   - Unset -> `def`
//   - "0"|"false"|"off"|"no" (ASCII case-insensitive) -> false
//   - "1"|"true"|"on"|"yes" (ASCII case-insensitive) -> true
//   - Any other value (including "", "3pc", "2", whitespace, garbage) -> GGML_ABORT.
bool env_bool_strict(const char * key, bool def);

// Strict fail-closed base-10 signed integer environment parser:
//   - Unset -> `def`
//   - Empty, non-numeric, trailing characters, or out of int range -> GGML_ABORT.
int env_int_strict(const char * key, int def);

enum dnl_op : uint8_t { DNL_QUIT = 0, DNL_RMS_NORM = 1, DNL_SILU = 2, DNL_SWIGLU = 3, DNL_SOFT_MAX = 4 };

// Fixed point of the service (dark_custodiand/ops.rs).
constexpr int DNL_OUT_FRAC = 24, DNL_X_FRAC = 24, DNL_C_FRAC = 32, DNL_GATE_FRAC = 17, DNL_UP_FRAC = 18, DNL_SCORE_FRAC = 18;
constexpr double DNL_GATE_ABS = 63.5, DNL_UP_ABS = 256.0, DNL_SCORE_MIN = -32.0;

struct dnl_op_stat {
    uint64_t calls = 0, elements = 0;
    double ms = 0;
};

// Homomorphically scales each custodian's additive F_p61 integer share independently into fixed-point F_p61 shares:
// out_sh[p][r * cols + c] = z_int[p][r * cols + c] * round(row_scale_x[r] * col_scale_w[c] * 2^(frac_bits - shift_exp)) mod P61.
// Never sums shares across custodians and never reconstructs plaintext Z.
void dnl_scale_int_shares(const std::array<std::vector<uint64_t>, 3> & z_int, int64_t rows, int64_t cols,
                          const float * row_scale_x, const float * col_scale_w, int frac_bits, int shift_exp,
                          std::array<std::vector<uint64_t>, 3> & out_sh);

// Data-independent public power-of-two RMSNorm scale exponent from public (eps, d, pub_abs_bound) only (no cleartext amax).
int dnl_public_rms_exp(float eps, int64_t d, double pub_abs_bound);

// Encodes custodian `party`'s DNL2 request frame carrying only that custodian's F_p61 share arrays.
std::vector<uint8_t> dnl_encode_shares_frame(dnl_op op, int64_t rows, int64_t cols, int party,
                                             const std::vector<const std::array<std::vector<uint64_t>, 3> *> & share_arrays,
                                             const std::vector<uint8_t> * mask_bits);

class dnl_client {
  public:
    // Spawns `bin --custodian i --dir <fresh dir> --threads n` for i = 0, 1, 2 and waits for their READY. Aborts on
    // failure.
    dnl_client(const std::string & bin, int threads);
    // Remote mode: connects to three already-running custodians over TCP (`host:port` each, index = party) and runs the
    // authenticated encrypted channel of dark-custodian-channel.h under `psk`. No process is spawned and this process
    // never holds a custodian's key material; each custodian is sent only its own share stream.
    dnl_client(const std::vector<std::string> & endpoints, const chan_key & psk);
    ~dnl_client();

    // Share-native API: forwards each custodian only its own F_p61 input share array (never computes cleartext Z/amax/
    // row-max on input). Receives all 3 custodian output shares in this local client-owned process, verifies MAC2,
    // stores output F_p61 shares when out_shares != nullptr, and reconstructs cleartext f32 into *y_opt when
    // y_opt != nullptr (sovereign data-owner client hook only; requires DPW_NONLIN_CLIENT_OWNED_HOOK=1).
    void rms_norm_shares(const std::array<std::vector<uint64_t>, 3> & x24_sh,
                         const std::array<std::vector<uint64_t>, 3> & x20_sh,
                         int64_t rows, int64_t d, float eps, int pub_scale_exp,
                         std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);
    void silu_shares(const std::array<std::vector<uint64_t>, 3> & g_sh, int64_t n,
                     std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);
    void swiglu_shares(const std::array<std::vector<uint64_t>, 3> & g_sh,
                       const std::array<std::vector<uint64_t>, 3> & u_sh, int64_t n,
                       std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);
    void soft_max_shares(const std::array<std::vector<uint64_t>, 3> & s_sh, const uint8_t * masked,
                         int64_t rows, int64_t len,
                         std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);

    // Encode existing F32 rows into the fixed-point input ranges before sharing each value.
    void rms_norm(const float * x, int64_t rows, int64_t d, float eps,
                  std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);
    void silu(const float * g, int64_t n, std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);
    void swiglu(const float * g, const float * u, int64_t n,
                std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);
    void soft_max(const float * s, const uint8_t * masked, int64_t rows, int64_t len,
                  std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);

    // Sends QUIT, collects the custodians' stats JSON objects and waits for the processes.
    std::vector<std::string> finish();

    // ---- remote custodian decryption (DPD2, request magic DPD2): the three custodians' Compact-MLWE partial
    // decryption and 3PC joint rounding run in the custodian processes, so this process never holds a custodian's
    // secret key share, partial decryption or (sealed) output share. The masked z values the client relays between
    // the custodians are uniform: their pads come from streams keyed by a custodian-side mesh secret derived from
    // the PSK, which this process must not know in a real deployment (the loopback stand-in shares the PSK file).
    // Asks each custodian to draw its own S_p of a fresh generation (each holds only its own share); `seed` is the
    // public keygen entropy the parties derive their shares from (the client never expands it into S_p itself).
    void dpd2_keygen(uint64_t gen, int64_t k, int d, const cipher_params & cp, security_level sec, const digest & seed);
    // Custodian p's public-key part (A S_p) mod Q of one batch, T x K per party.
    void dpd2_prep(uint64_t gen, const digest & seed_a, uint64_t batch, int64_t t_tok, int64_t k, int d,
                   const cipher_params & cp, std::array<std::vector<uint64_t>, 3> & as_mod_q);
    // Ships the public PTQ1_0 weight once per (gen, digest) so each custodian builds its own U_p = S_p W hints.
    void dpd2_weight(uint64_t gen, const digest & w_digest, const tern_weight & w);
    // One remote 3-party decrypt of a settled ciphertext. Sends the public frame, relays the masked z values, and
    // receives one F_p61 output share per custodian, summed into *z_client as it arrives (never stored as a
    // triple). Sealed outputs (out_id) stay at their custodian for later nonlinear routing.
    bool dpd2_decrypt(uint64_t gen, const digest & w_digest, const digest & seed_a, uint64_t batch, int64_t t_tok,
                      int64_t k, int64_t n, const cipher_params & cp, uint64_t m_bias, const digest & a_digest,
                      const std::vector<uint64_t> & b_q, const std::vector<int64_t> & y_c, const digest & nonce,
                      bool sealed, uint64_t out_id, std::vector<int64_t> * z_client);
    uint64_t dpd2_bytes_sent() const { return bytes_sent; }

    dnl_op_stat stat[5];
    uint64_t bytes_sent = 0, bytes_recv = 0, mac_checked_outputs = 0, sealed_share_calls = 0;

  private:
    struct link;
    std::vector<link *> links;
    std::vector<int> pids;
    std::string dir;
    bool done = false, remote = false;
    uint64_t rng_ctr = 0;
    uint8_t rng_seed[32];

    void share_values(const std::vector<uint64_t> & x, std::array<std::vector<uint64_t>, 3> & out);
    void call_shares(dnl_op op, int64_t rows, int64_t cols,
                     const std::vector<const std::array<std::vector<uint64_t>, 3> *> & share_arrays,
                     const std::vector<uint8_t> * mask_bits,
                     std::array<std::vector<uint64_t>, 3> * out_shares, float * y_opt);
};

} // namespace dpw
