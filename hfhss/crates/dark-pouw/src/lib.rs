// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `dark-pouw`: Encrypted Prime-`Ozaki-II` Matrix-FHE, StreamReinsPIRe, and Low-Rank Tile-Transcript
//! Proofs of Useful Work (`Dark-PoUW`), featuring:
//!   - StreamReinsPIRe (`stream_reinspire`, `stream_reinspire_gpu`) and edge-head helpers (`edge_head`),
//!   - 18 all-prime 8-bit `Ozaki-II` finite-field planes `p_t in [251..=157]` (`field`, `crt`),
//!   - Honest fused L1/register tile-digest mining (`ProductTile` & `RunningSum`) + `4 n^2 r`
//!     skinny denoising alongside our **Stacked-`H_{i,l}` Cache-Reuse Cheater** (`pouw`, `cheater`),
//!   - Winning sub-tile strip openings (`O(r)` bytes, `O(r^2)` verify, `TurboSHAKE256` Merkle) in strict
//!     Deterministic CBOR (`RFC 8949 §4.2`), and key-free integer GEMM settlement (range check + Freivalds
//!     modulo `p61` and `M61`) (`proof_freivalds`, `cbor`),
//!   - Compact Matrix-LWE activations with offline key-weight hints and an enforced per-key sample cap (`compact_mlwe`),
//!   - Five-plane `Q5` Matrix-LWE (`d_LWE = 2560`) for ternary-basis (`Ternary Bonsai` g128) weights: local signed
//!     `H_1024` on shares, stacked projections, quotient-lift dual-prime settlement (`bonsai_ternary_pouw`),
//!   - Actively secure share encryption and partial decryption for `Q5`: pair-derived key shares, co-held
//!     components and fingerprint checks taken before decryption (`coheld5`, `threshold_decrypt`, `threshold_service`),
//!   - A Vulkan compute port of the fused K-loop miner over PTQ1_0 ternary weights, bit-exact with the CPU
//!     miner, loaded through `dlopen` with no build-time dependency (`vulkan_miner`, `vulkan_ffi`).

pub mod barrett;
pub mod bonsai_ternary_pouw;
pub mod bounty_pool;
pub mod cbor;
pub mod chain;
pub mod cheater;
pub mod coheld5;
pub mod compact_mlwe;
pub mod crt;
pub mod edge_head;
pub mod field;
pub mod gemm;
pub mod keccak_x4;
pub mod limb_gemm;
pub mod lpn_mask;
pub mod lpn_pouw;
pub use dark_3pc_core::par;
pub mod pouw;
pub mod pouw_receipt;
pub mod proof_freivalds;
pub mod stream_reinspire;
pub mod stream_reinspire_gpu;
pub mod subring_ct_pt;
pub mod threshold_decrypt;
pub mod threshold_service;
pub mod vulkan_ffi;
pub mod vulkan_miner;
pub mod weight_binding;
pub mod xof;

// Crate-internal volatile zeroization helper invoked by `stream_reinspire::StreamSession::drop`.
pub(crate) mod c127_ctct_lora {
    #[inline(never)]
    pub(crate) fn zeroize_slice<T: Copy>(buf: &mut [T], zero: T) {
        for v in buf.iter_mut() {
            // SAFETY: `v` is a valid, aligned, exclusively borrowed element.
            unsafe { std::ptr::write_volatile(v, zero) };
        }
        std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
    }
}

// Uninhabited crate-internal verdict token referenced by `stream_reinspire::StreamSession::decrypt_with_raa_verdict`.
#[allow(dead_code)]
pub(crate) mod request_ceremony {
    use crate::stream_reinspire::{StreamLayerParams, StreamPending, StreamResponse};

    pub(crate) struct RaaVerifiedVerdict(std::convert::Infallible);

    impl RaaVerifiedVerdict {
        pub(crate) fn matches(&self, _lp: &StreamLayerParams, _pending: &StreamPending, _resp: &StreamResponse) -> bool {
            match self.0 {}
        }
    }
}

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
