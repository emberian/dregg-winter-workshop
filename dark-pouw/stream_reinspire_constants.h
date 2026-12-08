// SPDX-License-Identifier: Apache-2.0 OR MIT
// Shared canonical constants and domain-separation tags for StreamReinsPIRe-PTQ1
// and signed WorkerReceipt interoperability between Rust (hfhss/crates/dark-pouw)
// and C++ (dark-pouw).
//
// Every definition below is pinned, by name, to the Rust constant it must equal, and the pins
// are evaluated while the Rust crates compile: hfhss/crates/dark-pouw/src/stream_reinspire/
// cpp_header.rs pins the values this crate's constants derive from, and
// dreggference/crates/dreggference-node/src/dpw_packed_gpu/cpp_header.rs pins the wire, scale
// and Tab constants. To add a definition, add its pin to whichever crate owns the Rust
// constant; a definition that no crate pins, or a pin whose definition is gone, does not compile.
#pragma once

#include <cstddef>
#include <cstdint>

namespace dpw {

// Ciphertext and auxiliary moduli.
constexpr uint64_t STREAM_Q_CONST = 288230373735792641ull;         // (1ull << 58) - 9 * (1ull << 28) + 1 (Delta-aligned NTT-friendly prime)
constexpr int      STREAM_Q_BITS_CONST = 58;
constexpr uint64_t STREAM_Q_FOLD_CONST = 2415919103ull;            // (1ull << 58) - STREAM_Q_CONST = 9 * (1ull << 28) - 1
constexpr uint64_t STREAM_P_AUX_CONST = 2104331932528386049ull;    // 1 + 8192 * 333 * Q5
constexpr int      STREAM_RING_N_MAX_CONST = 4096;
constexpr int      STREAM_LIMB_BITS_CONST = 29;
constexpr int      STREAM_PROTH_MAX_DELTA_BITS_CONST = 28;         // Q_STREAM % 2^d == 1 for all 1 <= d <= 28
constexpr int      STREAM_CBD_ETA_CONST = 512;
constexpr int      STREAM_CBD_ETA_STD128_CONST = 256;
constexpr int      STREAM_SECRET_CBD_ETA_CONST = 8;               // RLWE secret CBD(8), variance 4, |s| <= 8
constexpr double   STREAM_FAIL_LOG2_MAX_CONST = -64.0;
constexpr int      STREAM_SKETCH_TAU_CONST = 2;
constexpr size_t   STREAM_Y_CHUNK_CONST = 64;
constexpr size_t   STREAM_OPERAND_LEAF_ENTRIES_CONST = 65536;      // 1 << 16

// Shipping profile ring & gadget parameters.
constexpr int      STREAM_EVERYDAY80_N = 2048;
constexpr int      STREAM_STANDARD128_N = 4096;
constexpr int      STREAM_DEFAULT_Z_BITS = 8;
constexpr int      STREAM_DEFAULT_ELL = 8;

// RFC 9861 TurboSHAKE256 domain separation bytes (matching hfhss_wire::keccak::ds).
constexpr uint8_t  STREAM_TS_LEAF = 0x10;
constexpr uint8_t  STREAM_TS_NODE = 0x11;
constexpr uint8_t  STREAM_TS_NOISE = 0x12;
constexpr uint8_t  STREAM_TS_FREIVALDS = 0x14;
constexpr uint8_t  STREAM_TS_KEYGEN = 0x15;
constexpr uint8_t  STREAM_TS_SEED = 0x17;

// StreamReinsPIRe TurboSHAKE256 transcript tags (absorbed without NUL terminator).
inline constexpr char STREAM_TAG_A_BLOCK[]           = "dark-pouw/stream-reinspire/a-block/v1";
inline constexpr char STREAM_TAG_PACKED_A_BLOCK[]    = "dark-pouw/stream-reinspire/packed-a-block/v1";
inline constexpr char STREAM_TAG_KSK_A[]             = "dark-pouw/stream-reinspire/ksk-a/v1";
inline constexpr char STREAM_TAG_CLIENT[]            = "dark-pouw/stream-reinspire/client/v1";
inline constexpr char STREAM_TAG_CLIENT_SECRET[]     = "secret";
inline constexpr char STREAM_TAG_CLIENT_KSK_NOISE[]  = "ksk-noise";
inline constexpr char STREAM_TAG_CLIENT_QUERY_NOISE[]= "query-noise";
inline constexpr char STREAM_TAG_LAYER[]             = "dark-pouw/stream-reinspire/layer/v1";
inline constexpr char STREAM_TAG_PACKED_LAYER[]      = "dark-pouw/stream-reinspire/packed-layer/v1";
inline constexpr char STREAM_TAG_QUERY[]             = "dark-pouw/stream-reinspire/query/v1";
inline constexpr char STREAM_TAG_PACKED_QUERY[]      = "dark-pouw/stream-reinspire/packed-query/v1";
inline constexpr char STREAM_TAG_MASK[]              = "dark-pouw/stream-reinspire/mask/v1";
inline constexpr char STREAM_TAG_PACKED_MASK[]       = "dark-pouw/stream-reinspire/packed-mask/v1";
inline constexpr char STREAM_TAG_Y_LEAF[]            = "dark-pouw/stream-reinspire/y-leaf/v1";
inline constexpr char STREAM_TAG_PROBE[]             = "dark-pouw/stream-reinspire/probe/v2";
inline constexpr char STREAM_TAG_PACKED_PROBE[]      = "dark-pouw/stream-reinspire/packed-probe/v1";
inline constexpr char STREAM_TAG_OPERAND_LEAF[]      = "dark-pouw/operand-leaf/v1";
inline constexpr char STREAM_TAG_OPERAND[]           = "dark-pouw/operand/v1";

// Canonical WorkerReceipt, column-Merkle, and Dispute58 H'_W SHA-256 domain tags (without NUL terminator).
inline constexpr char WORKER_RECEIPT_DOMAIN[]        = "DPW/RECEIPT/v1";
inline constexpr char WORKER_YCOL_LEAF_DOMAIN[]      = "DPW/YCOL/LEAF/v1";
inline constexpr char WORKER_YCOL_NODE_DOMAIN[]      = "DPW/YCOL/NODE/v1";
inline constexpr char WORKER_MANIFEST_DOMAIN[]       = "DPW/MANIFEST/v1";
inline constexpr char STREAM_HCOL_LEAF_DOMAIN[]      = "DPW/HCOL/CHUNK/v1";
inline constexpr char STREAM_HCOL_NODE_DOMAIN[]      = "DPW/HCOL/NODE/v1";
inline constexpr char STREAM_HMAT_LEAF_DOMAIN[]      = "DPW/HMAT/COL/v1";
inline constexpr char STREAM_HMAT_NODE_DOMAIN[]      = "DPW/HMAT/NODE/v1";
constexpr size_t STREAM_HCOL_CHUNK_ELEMS_CONST       = 16;
constexpr size_t STREAM_HCOL_CHUNK_BYTES_CONST       = (STREAM_HCOL_CHUNK_ELEMS_CONST * STREAM_Q_BITS_CONST) / 8; // 116 B

// Fixed byte sizes of canonical WorkerReceipt encodings.
constexpr size_t WORKER_RECEIPT_SIGNING_BYTES = 14 + 32 + 8 + 32 + 32 + 32 + 8; // 158 B
constexpr size_t WORKER_RECEIPT_WIRE_BYTES    = 32 + 8 + 32 + 32 + 32 + 8 + 57 + 114; // 315 B (Ed448 pk || sig)

// Per-column PTQ1_0 scale quantization modes (matching dreggference-node::gguf_import::ScaleQuantMode).
constexpr uint8_t PTQ1_SCALE_COL_MAX_NORM7  = 0;  // M = 7 (m in [0..=127], int8 weights)
constexpr uint8_t PTQ1_SCALE_COL_MAX_NORM8  = 1;  // M = 8 (m in [0..=255], int16 weights)
constexpr uint8_t PTQ1_SCALE_COL_SHARED_EXP = 2;  // M in [11..=14] (m in [0..=2^M-1], lossless f16 at M = 14, int16 weights)
constexpr uint8_t PTQ1_SHARED_EXP_MIN_BITS  = 11;
constexpr uint8_t PTQ1_SHARED_EXP_MAX_BITS  = 14;

// Post-quantum Tab / PayWord micropayment constants (matching the Rust `dregg-tab` crate).
inline constexpr char TAB_PAYWORD_TAG_CONST[8]       = {'D', 'T', 'A', 'B', 'P', 'W', '0', '1'};
inline constexpr char TAB_TICK_WIRE_MAGIC_CONST[8]   = {'D', 'T', 'I', 'K', '0', '0', '0', '1'};
inline constexpr char TAB_VOUCHER_WIRE_MAGIC_CONST[8]= {'D', 'V', 'C', 'H', '0', '0', '0', '1'};
constexpr size_t   TAB_TICK_WIRE_BYTES_CONST         = 8 + 32 + 32 + 4 + 32; // 108 B
constexpr uint32_t TAB_DEFAULT_MAX_STEP_TICKS_CONST  = 4096;
constexpr uint32_t TAB_MAX_ALLOWANCE_TICKS_CONST     = 1u << 20;
// Legacy Keccak-256 pad byte (0x01 .. 0x80 over rate 136, 24 rounds): the Solana `sol_keccak256` hash.
constexpr uint8_t  TAB_KECCAK256_PAD_CONST           = 0x01;

// TabOpenAttestation optionally appended to the 144 B DPW_MSG_REGISTER_TAB_VERIFIER payload: an attestor the worker
// pins (--tab-attestor-pubkey) signs with Ed448 that a funded escrow backs these PayWord terms for this worker.
inline constexpr char TAB_OPEN_ATTEST_DOMAIN_CONST[] = "DPW/TABOPEN/v1";
constexpr size_t   TAB_VERIFIER_REG_BYTES_CONST      = 32 * 4 + 4 + 8 + 4;             // 144 B
constexpr size_t   TAB_OPEN_ATTEST_BYTES_CONST       = 32 + 8 + 8 + 8 + 57 + 114;      // 227 B
constexpr size_t   TAB_OPEN_ATTEST_SIGNING_BYTES_CONST = 14 + 57 + 32 * 5 + 4 + 8 * 4; // 267 B

// Canonical DPW1 binary framing opcodes for S4 packed StreamReinsPIRe & PQ TabTickFrame.
constexpr uint32_t DPW_MSG_STREAM_QUERY_AUTH_CONST     = 13;
constexpr uint32_t DPW_MSG_STAGE_PACKED_KSK_CONST      = 14;
constexpr uint32_t DPW_MSG_STREAM_PACKED_QUERY_CONST   = 15;
constexpr uint32_t DPW_MSG_PAY_TAB_TICK_CONST          = 16;
constexpr uint32_t DPW_MSG_REGISTER_TAB_VERIFIER_CONST = 17;
constexpr uint32_t DPW_MSG_REGISTER_PACKED_GROUP_CONST = 18;
// One barrier: 1..=8 independent DPW_MSG_STREAM_PACKED_QUERY payloads served together, plus up to
// DPW_MULTI_MAX_TICKS DTIK0001 ticks settling the previous barrier. Request:
//   n_ticks u8 | m u8 | reserved u16 (0) | barrier_fee u64 | n_ticks x 108 B tick | m x (len u32 | query payload)
// Reply:
//   n_ticks u8 | m u8 | reserved u16 | delta_ticks u32 | highest_tick u32 | accrued u64 | m x (len u32 | query reply)
constexpr uint32_t DPW_MSG_QUERY_PACKED_MULTI_CONST    = 19;
constexpr uint32_t DPW_MULTI_MAX_QUERIES_CONST         = 8;
constexpr uint32_t DPW_MULTI_MAX_TICKS_CONST           = 4;
constexpr size_t   DPW_MULTI_HEADER_BYTES_CONST        = 1 + 1 + 2 + 8;
constexpr size_t   DPW_MULTI_REPLY_HEADER_BYTES_CONST  = 1 + 1 + 2 + 4 + 4 + 8;

// Header flag bits for DPW_MSG_STREAM_PACKED_QUERY (byte offset 19).
constexpr uint8_t DPW_PACKED_QFLAG_INLINE_QAUTH_CONST  = 0x01;
constexpr uint8_t DPW_PACKED_QFLAG_ROW_SLICE_CONST     = 0x02;

// Optional u32 after the HELLO wire version. Bit 0: the client keeps the worker's ML-DSA-44 public key from
// the HELLO reply, so stream receipts on this connection omit it (2,823 B instead of 4,135 B).
constexpr uint32_t DPW_HELLO_FLAG_COMPACT_RECEIPTS_CONST = 0x01;
// has_stream_receipt byte in a packed query reply.
constexpr uint8_t DPW_STREAM_RECEIPT_NONE_CONST        = 0;
constexpr uint8_t DPW_STREAM_RECEIPT_FULL_CONST        = 1;
constexpr uint8_t DPW_STREAM_RECEIPT_COMPACT_CONST     = 2;

// Standard GGUF Q4_0 block geometry (32 4-bit weights + 1 f16 scale = 18 B).
constexpr int64_t Q4_0_BLOCK_ELEMS_CONST               = 32;
constexpr size_t  Q4_0_BLOCK_BYTES_CONST               = 18;

} // namespace dpw
