//! The prime fields of the curves the sidecar proves, as [`MontFp`] instances with their pinned
//! elliptic-curve FFT trees.
//!
//! * [`Fp25519`]: `2^255 - 19`, the base field of Ed25519 (Solana and Tower BFT votes).
//! * [`FpSecp256k1`]: `2^256 - 2^32 - 977`, the base field of secp256k1 (Ethereum transactions).
//! * [`FpBls381`]: the 381-bit base field of BLS12-381 (Alpenglow certificates, the Ethereum
//!   sync committee).
//!
//! None of the three has a large power of two dividing `p - 1` or `p + 1`, so each folds over an
//! ECFFT tree ([`crate::ecfft`]) found by `examples/ecfft_curve_search.rs` and checked on load
//! ([`crate::ecfft::EcfftParams::check`]).

use crate::field::{EcfftRaw, Ext2, MontFp, MontParams};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct P25519;

impl MontParams<4> for P25519 {
    const MODULUS: [u64; 4] = [0xffff_ffff_ffff_ffed, u64::MAX, u64::MAX, 0x7fff_ffff_ffff_ffff];
    const MODULUS_BITS: u32 = 255;
    /// `p = 5 mod 8`, so `2` is a non-residue (`-1` is a residue).
    const EXT2_NR: i64 = 2;
    const ECFFT: Option<EcfftRaw<4>> = None;
    const NAME: &'static str = "2^255-19";
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PSecp256k1;

impl MontParams<4> for PSecp256k1 {
    const MODULUS: [u64; 4] = [0xffff_fffe_ffff_fc2f, u64::MAX, u64::MAX, u64::MAX];
    const MODULUS_BITS: u32 = 256;
    /// `p = 3 mod 4`, so `-1` is a non-residue.
    const EXT2_NR: i64 = -1;
    const ECFFT: Option<EcfftRaw<4>> = None;
    const NAME: &'static str = "secp256k1";
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PBls381;

impl MontParams<6> for PBls381 {
    const MODULUS: [u64; 6] = [
        0xb9fe_ffff_ffff_aaab,
        0x1eab_fffe_b153_ffff,
        0x6730_d2a0_f6b0_f624,
        0x6477_4b84_f385_12bf,
        0x4b1b_a7b6_434b_acd7,
        0x1a01_11ea_397f_e69a,
    ];
    const MODULUS_BITS: u32 = 381;
    /// `p = 3 mod 4`, so `-1` is a non-residue (`F_p2 = F_p[u] / (u^2 + 1)`, as in BLS12-381).
    const EXT2_NR: i64 = -1;
    const ECFFT: Option<EcfftRaw<6>> = None;
    const NAME: &'static str = "bls12-381";
}

pub type Fp25519 = MontFp<4, P25519>;
pub type Fp25519Ext2 = Ext2<Fp25519>;
pub type FpSecp256k1 = MontFp<4, PSecp256k1>;
pub type FpSecp256k1Ext2 = Ext2<FpSecp256k1>;
pub type FpBls381 = MontFp<6, PBls381>;
pub type FpBls381Ext2 = Ext2<FpBls381>;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{HasExt2, PrimeField};

    fn arith_laws<F: PrimeField + HasExt2>() {
        let mut rng = dsig_field::rng::XofRng::from_seed([7; 32]);
        for _ in 0..64 {
            let a = <F as PrimeField>::sample_rng(&mut rng);
            let b = <F as PrimeField>::sample_rng(&mut rng);
            let c = <F as PrimeField>::sample_rng(&mut rng);
            assert_eq!((a + b) * c, a * c + b * c);
            assert_eq!(a - a, <F as PrimeField>::ZERO);
            if !PrimeField::is_zero(a) {
                assert_eq!(a * PrimeField::inverse(a), <F as PrimeField>::ONE);
            }
            let mut buf = vec![0u8; <F as PrimeField>::BYTES];
            a.write_le(&mut buf);
            assert_eq!(F::read_le(&buf), Some(a));
        }
        assert_eq!(<F as PrimeField>::INV2 * F::from_u64(2), <F as PrimeField>::ONE);
        assert_eq!(<F as PrimeField>::INV6 * F::from_u64(6), <F as PrimeField>::ONE);
        let mut fact = <F as PrimeField>::ONE;
        for k in 1..=15u64 {
            fact *= F::from_u64(k);
            assert_eq!(fact * <F as PrimeField>::INV_FACT[k as usize], <F as PrimeField>::ONE);
        }
    }

    #[test]
    fn montgomery_fields_satisfy_field_laws_and_pinned_constants() {
        arith_laws::<Fp25519>();
        arith_laws::<FpSecp256k1>();
        arith_laws::<FpBls381>();
        assert_eq!(Fp25519::from_u64(2).legendre(), -1);
        assert_eq!((-Fp25519::ONE).legendre(), 1);
        assert_eq!((-FpSecp256k1::ONE).legendre(), -1);
        assert_eq!((-FpBls381::ONE).legendre(), -1);
        let mut rng = dsig_field::rng::XofRng::from_seed([9; 32]);
        for _ in 0..32 {
            let a = <Fp25519 as PrimeField>::sample_rng(&mut rng);
            let euler = a.pow_limbs(&[0xffff_ffff_ffff_fff6, u64::MAX, u64::MAX, 0x3fff_ffff_ffff_ffff]);
            let want = if PrimeField::is_zero(a) { 0 } else if euler == Fp25519::ONE { 1 } else { -1 };
            assert_eq!(a.legendre(), want);
        }
        let x = Fp25519::from_u64(1234567);
        let s = (x * x).sqrt().unwrap();
        assert!(s == x || s == -x);
    }
}
