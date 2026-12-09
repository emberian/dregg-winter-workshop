// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Authoritative `#![no_std]`-first cryptographic identity, directory, fraud slashing, and
//! hybrid post-quantum transport core (`Ed448`, `X448`, `Decaf448`, `ML-KEM-768`/`ML-KEM-1024`,
//! `NodeDescriptor`, `EpochDirectory`, `FraudProofEnvelope`, and `DRGNET01`).
//!
//! ## Feature Ladder
//! - `default-features = false` (`no_std`, strictly zero-allocator): `ed448`, `x448`, `decaf448`,
//!   `node` (`OperatorId`, `ExecutionDomain`, `NodeDescriptor`), `slash` (`FraudKind`,
//!   `FraudStatement`, `verify_signed_statement`, `verify_equivocation`).
//! - `alloc`: adds `mlkem768` and `mlkem1024` (FIPS 203 ML-KEM-768 / ML-KEM-1024, re-exported from
//!   the single `dsig-realcrypto` implementation), `ed448::verify_batch_ctx_strict`,
//!   `node::{DirectoryEntry, EntryProof, EpochDirectory}`, and `slash::FraudProofEnvelope`.
//! - `std` (default): adds `transport` (`DRGNET01` hybrid PQ authenticated streaming channel),
//!   OS CSPRNG key generation helpers, and `std::error::Error` / `std::io::Error` bridges.

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub mod error;
pub use error::IdError;

pub(crate) mod curve;
#[cfg(not(target_os = "solana"))]
pub(crate) mod field;
#[cfg(target_os = "solana")]
#[path = "field_sbf.rs"]
pub(crate) mod field;
pub(crate) mod scalar;
pub(crate) mod tables;

pub mod decaf448;
pub mod ed448;
pub mod node;
pub mod slash;
pub mod x448;

#[cfg(feature = "alloc")]
pub mod mlkem1024;
#[cfg(feature = "alloc")]
pub mod mlkem768;

#[cfg(all(feature = "alloc", target_os = "solana"))]
compile_error!("dregg-id `alloc` needs ML-KEM, which dsig-realcrypto does not build for SBF");

#[cfg(feature = "std")]
pub mod transport;

#[cfg(all(test, not(target_os = "solana")))]
#[allow(dead_code)]
#[path = "field_sbf.rs"]
mod field_sbf_test;

#[cfg(all(test, not(target_os = "solana")))]
mod sbf_field_parity_tests {
    use crate::field::FieldElement as HostFe;
    use crate::field_sbf_test as field_sbf;
    use field_sbf::FieldElement as SbfFe;

    fn splitmix64(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[test]
    fn sbf_mul_wide_64bit_carry_edges_and_random() {
        let edges: &[(u64, u64)] = &[
            (0, 0),
            (1, u64::MAX),
            (u64::MAX, u64::MAX),
            (0xffff_ffff_ffff_ffff, 0x8000_0000_0000_0001),
            (0xffff_ffff_0000_0000, 0x0000_0000_ffff_ffff),
            (0xffff_ffff_ffff_ffff, 0xffff_ffff_0000_0001),
            (0x8000_0000_ffff_ffff, 0xffff_ffff_8000_0000),
        ];
        for &(x, y) in edges {
            assert_eq!(field_sbf::mul_wide(x, y), (x as u128) * (y as u128));
        }
        let mut st = 0x1234_5678_9abc_def0u64;
        for _ in 0..512 {
            let x = splitmix64(&mut st);
            let y = splitmix64(&mut st);
            assert_eq!(field_sbf::mul_wide(x, y), (x as u128) * (y as u128));
        }
    }

    #[test]
    fn sbf_field_256_iter_bit_identical_to_host() {
        let mut st = 0xfedc_ba98_7654_3210u64;
        for _ in 0..256 {
            let mut ab = [0u8; 56];
            let mut bb = [0u8; 56];
            for chunk in ab.chunks_exact_mut(8) {
                chunk.copy_from_slice(&splitmix64(&mut st).to_le_bytes());
            }
            for chunk in bb.chunks_exact_mut(8) {
                chunk.copy_from_slice(&splitmix64(&mut st).to_le_bytes());
            }
            let (_ha, hc) = HostFe::from_bytes_canonical(&ab);
            let (_sa, sc) = SbfFe::from_bytes_canonical(&ab);
            assert_eq!(bool::from(hc), bool::from(sc));

            let ha = HostFe::from_bytes_mod_p(&ab);
            let hb = HostFe::from_bytes_mod_p(&bb);
            let sa = SbfFe::from_bytes_mod_p(&ab);
            let sb = SbfFe::from_bytes_mod_p(&bb);

            assert_eq!(ha.to_bytes(), sa.to_bytes());
            assert_eq!(ha.add(&hb).to_bytes(), sa.add(&sb).to_bytes());
            assert_eq!(ha.sub(&hb).to_bytes(), sa.sub(&sb).to_bytes());
            assert_eq!(ha.double().to_bytes(), sa.double().to_bytes());
            assert_eq!(ha.neg().to_bytes(), sa.neg().to_bytes());
            assert_eq!(ha.mul(&hb).to_bytes(), sa.mul(&sb).to_bytes());
            assert_eq!(ha.sqr().to_bytes(), sa.sqr().to_bytes());
            assert_eq!(ha.mul_u64(39082).to_bytes(), sa.mul_u64(39082).to_bytes());
            // Unreduced add_raw fed into mul / sqr / sub
            let h_raw = ha.add_raw(&hb);
            let s_raw = sa.add_raw(&sb);
            assert_eq!(h_raw.mul(&hb).to_bytes(), s_raw.mul(&sb).to_bytes());
            assert_eq!(h_raw.sqr().to_bytes(), s_raw.sqr().to_bytes());
            assert_eq!(h_raw.sub_raw(&ha).to_bytes(), s_raw.sub_raw(&sa).to_bytes());
        }
        // Spot-check invert & sqrt_ratio_i
        let mut ab = [0u8; 56];
        ab[0] = 42;
        ab[55] = 7;
        let ha = HostFe::from_bytes_mod_p(&ab);
        let sa = SbfFe::from_bytes_mod_p(&ab);
        assert_eq!(ha.invert().to_bytes(), sa.invert().to_bytes());
        let (hr, hok) = HostFe::sqrt_ratio_i(&ha, &HostFe::EDWARDS_D);
        let (sr, sok) = SbfFe::sqrt_ratio_i(&sa, &SbfFe::EDWARDS_D);
        assert_eq!(bool::from(hok), bool::from(sok));
        assert_eq!(hr.to_bytes(), sr.to_bytes());
    }
}
