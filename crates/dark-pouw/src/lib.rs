// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `dark-pouw`: End-to-end Encrypted Prime-`Ozaki-II` Matrix-FHE x Low-Rank Tile-Transcript
//! Proofs of Useful Work (`Dark-PoUW`), featuring:
//!   - Gaussian-period `C_127^(7)[Y]/(Y^256+1)` (`N_sec = 4608`, `Q = p61`) RLWE matrix encryption
//!     with 32-byte PRG-seeded `a`-masks and L1-norm-filtered keys (`ring_fhe`),
//!   - 18 all-prime 8-bit `Ozaki-II` finite-field planes `p_t in [251..=157]` (`field`, `crt`),
//!   - Honest fused L1/register tile-digest mining (`ProductTile` & `RunningSum`) + `4 n^2 r`
//!     skinny denoising alongside our **Stacked-`H_{i,l}` Cache-Reuse Cheater** (`pouw`, `cheater`),
//!   - Winning sub-tile strip openings (`O(r)` bytes, `O(r^2)` verify, `TurboSHAKE256` Merkle) in strict
//!     Deterministic CBOR (`RFC 8949 §4.2`), and key-free integer GEMM settlement (range check + Freivalds
//!     modulo `p61` and `M61`) (`proof_freivalds`, `cbor`),
//!   - Compact Matrix-LWE activations with offline key-weight hints and an enforced per-key sample cap (`compact_mlwe`).
//!   - Five-plane `Q5` Matrix-LWE (`d_LWE = 2560`) for ternary-basis (`Ternary Bonsai` g128) weights: local signed
//!     `H_1024` on shares, stacked projections, quotient-lift dual-prime settlement (`bonsai_ternary_pouw`).
//!   - Actively secure share encryption and partial decryption for `Q5`: pair-derived key shares, co-held
//!     components and fingerprint checks taken before decryption (`coheld5`).
//!   - A Vulkan compute port of the fused K-loop miner over PTQ1_0 ternary weights, bit-exact with the CPU
//!     miner, loaded through `dlopen` with no build-time dependency (`vulkan_miner`, `vulkan_ffi`).
//!   - A zero-custodian mode for open weights: public hint `A * W`, an ephemeral client secret encrypted as
//!     constant-term RLWE messages, and two public settlements checked before the client decrypts
//!     (`zero_custodian_pouw`).
//!   - Two or three bilinear GLU blocks per client round trip on one server, certified exact over the integers
//!     (`c127_glu_leapfrog`).
//!   - Table lookups on encrypted activations with a server and a weightless non-colluding helper: blinded scalar
//!     decryption and one negacyclic monomial product, no blind rotation (`half_server_fhe`).
//!   - An authenticated vault for quantized KV prefixes and recurrent state, and the exact two-segment softmax
//!     merge (`kv_prefix_vault`).

pub mod barrett;
pub mod bonsai_ternary_pouw;
pub mod bounty_pool;
pub mod c127_bootstrap;
pub mod c127_coeff_gemm;
pub mod c127_ctct_lora;
pub mod c127_glu_leapfrog;
pub mod c127_gpu;
pub mod rns_bconv;
pub mod c127_cyclic_algebra;
pub mod cbor;
pub mod chain;
pub mod cheater;
pub mod coheld5;
pub mod edge_head;
pub mod epoch_pouw;
pub mod compact_mlwe;
pub mod crt;
pub mod field;
pub mod gemm;
pub mod half_server_fhe;
pub mod keccak_x4;
pub mod kv_prefix_vault;
pub mod limb_gemm;
pub mod lpn_digits;
pub mod lpn_mask;
pub mod lpn_pouw;
pub use dark_3pc_core::par;
pub mod partial_uplift;
pub mod pouw;
pub mod pouw_receipt;
pub mod private_finetune;
pub mod proof_freivalds;
pub mod qwen35_clear;
pub mod request_ceremony;
pub mod ring_fhe;
pub mod sandwich_pack;
pub mod single_server_fhe;
pub mod deferred_rmsnorm;
pub mod stream_reinspire;
pub mod stream_reinspire_gpu;
pub mod subring_ct_pt;
pub mod threshold_decrypt;
pub mod threshold_service;
pub mod vulkan_ffi;
pub mod vulkan_miner;
pub mod weight_binding;
pub mod xof;
pub mod zero_custodian_pouw;

use crate::crt::{centered_residue, Crt};
use crate::field::{Prime, NUM_PLANES, PRIMES18};
use crate::par::par_map;

/// Slice a matrix over `Z_{p61}` (`[0, p61)`) into its 18 centered all-prime residue planes.
pub fn slice_planes(x: &[u64], crt: &Crt) -> Vec<Vec<u8>> {
    par_map(NUM_PLANES, |t| {
        let f = &crt.primes[t];
        x.iter().map(|&v| centered_residue(v, f) as u8).collect()
    })
}

/// Reconstruct exact centered integer products across 18 prime planes and project modulo `p61`.
pub fn crt_mod_p61(planes: &[Vec<u32>], crt: &Crt) -> Vec<u64> {
    assert_eq!(planes.len(), NUM_PLANES);
    let len = planes[0].len();
    par_map(len, |idx| {
        let res: [u32; NUM_PLANES] = std::array::from_fn(|t| planes[t][idx]);
        crt.to_mod_p61(&res)
    })
}

/// Reconstruct centered integer products and apply BFV rescaling `round(2^tb * P / p61) mod p61`.
pub fn crt_scale_p61(planes: &[Vec<u32>], crt: &Crt, tb: u32) -> Vec<u64> {
    assert_eq!(planes.len(), NUM_PLANES);
    let len = planes[0].len();
    par_map(len, |idx| {
        let res: [u32; NUM_PLANES] = std::array::from_fn(|t| planes[t][idx]);
        crt.scale_round_p61(&res, tb)
    })
}

pub fn primes18() -> Vec<Prime> {
    PRIMES18.iter().map(|&p| Prime::new(p)).collect()
}
