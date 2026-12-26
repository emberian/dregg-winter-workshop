//! `dsig-lattice-pcs`: OuterLab71, a lattice polynomial commitment scheme in the LaBRADOR /
//! Greyhound family: a two-tier Ajtai commitment over the field ring
//! `R_{p61} = Z_{p61}[X] / Phi_71(X) = GF(p61^70)`, opened by an outer-committed `LaBRADOR`
//! recursion with Johnson-Lindenstrauss norm projections and an exact-`l_2` final round.
//!
//! Binding rests on Module-SIS over `Z_{p61}[X] / Phi_71(X)`, with every tier and every folding
//! round sized via [`ring71::sis_rank_ring71_for_tier`] to the [`ring71::SecurityTier`] its caller
//! names (there is no default): [`ring71::SecurityTier::Everyday80`] is `delta_0 <= 1.0045`
//! (`beta = 335`, `97.8`-bit classical BDGL16 / `86.1`-bit quantum CL21 Core-SVP, a fold error of
//! `2^-123.33` a round with its 64 nonces), and [`ring71::SecurityTier::Standard128`] is
//! `delta_0 <= 1.003409` (`beta = 499`, `145.7`-bit classical / `128.2`-bit quantum Core-SVP,
//! `2^-131.69` a round with its 32 nonces, a whole opening below `2^-128`). The table at
//! [`ring71::SecurityTier`] has every figure beside its source.
//!
//! With `default-features = false` the crate is `no_std` without a heap: the [`ring71`] arithmetic,
//! the [`golomb_rice`] codec, and the [`outer_lab_nostd`] and [`pikkufold`] verifiers with the
//! [`radix8_ajtai`] arithmetic they read. `alloc` adds the provers, `std` (the default) the threads.

#![cfg_attr(not(feature = "std"), no_std)]
#![deny(warnings)]

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
pub mod ajtai_int8;
#[cfg(feature = "alloc")]
pub mod ajtai_verkle;
#[cfg(feature = "std")]
pub mod co_outerlab71;
#[cfg(feature = "alloc")]
pub mod commit;
#[cfg(feature = "std")]
pub mod conf_transfer;
#[cfg(feature = "alloc")]
pub mod dovetail_lift;
#[cfg(feature = "keccak")]
pub mod keccak_dovetail;
#[cfg(feature = "alloc")]
pub mod fastbool;
#[cfg(feature = "alloc")]
pub mod fold_rel;
#[cfg(feature = "vulkan")]
pub mod gpu;
pub mod golomb_rice;
#[cfg(feature = "alloc")]
pub mod jl;
#[cfg(feature = "std")]
pub mod lnp_lite;
#[cfg(feature = "alloc")]
pub mod micro_payment_fold;
#[cfg(feature = "std")]
pub mod mlwe_hiding;
#[cfg(feature = "alloc")]
pub mod outer_lab;
pub mod outer_lab_nostd;
#[cfg(feature = "alloc")]
pub mod params;
pub mod pikkufold;
#[cfg(feature = "alloc")]
pub mod prover;
pub mod radix8_ajtai;
pub mod ring71;
#[cfg(feature = "alloc")]
pub mod sumcheck;
#[cfg(feature = "alloc")]
pub mod ternary_bonsai;
#[cfg(feature = "alloc")]
pub mod verifier;
#[cfg(feature = "alloc")]
pub mod wire;
#[cfg(feature = "keccak")]
pub mod zk_dovetail;

#[cfg(all(test, feature = "alloc"))]
mod pcs_tests;

#[cfg(all(test, feature = "alloc"))]
mod ring_tests {
    use dsig_field::fp::Fp;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use crate::ring71::{
        CHAL71_L1, CHAL71_L2_SQ, CHAL71_T1, CHAL71_T2, DEG71, Ring71Coeff, chal71_split_set_log2,
        decompose_balanced71, sample_chal71_28_9,
    };

    #[test]
    fn ring71_chal_28_9_and_balanced_decomposition() {
        assert!(chal71_split_set_log2(CHAL71_T1, CHAL71_T2) > 130.3);
        let mut tr = Transcript::new(b"test-chal71");
        for i in 0..40u32 {
            let c = sample_chal71_28_9(&mut tr, b"d", &i.to_le_bytes());
            assert_eq!(c.norm_l1(), CHAL71_L1 as u128);
            let sq: u64 = c.centered().iter().map(|&v| (v * v) as u64).sum();
            assert_eq!(sq, CHAL71_L2_SQ);
            let cs = c.centered();
            assert_eq!(cs.iter().filter(|&&v| v.abs() == 1).count(), CHAL71_T1);
            assert_eq!(cs.iter().filter(|&&v| v.abs() == 2).count(), CHAL71_T2);
        }

        let mut rng = SplitMix64::new(77);
        let elem = Ring71Coeff(core::array::from_fn(|_| rng.fp()));
        let limbs = decompose_balanced71(&elem, 11, 6);
        let mut rec = [Fp::ZERO; DEG71];
        for (l, limb) in limbs.iter().enumerate() {
            assert!(limb.norm_inf() <= (1 << 10));
            let scale = Fp::new(1u64 << (11 * l));
            for i in 0..DEG71 {
                rec[i] += limb.0[i] * scale;
            }
        }
        assert_eq!(Ring71Coeff(rec), elem);
    }
}
