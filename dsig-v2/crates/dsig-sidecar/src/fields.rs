//! The prime fields of the curves the sidecar proves, as [`MontFp`] instances with their pinned
//! elliptic-curve FFT trees; `2^255 - 19` and secp256k1's prime hold values ([`Form::Value`]),
//! BLS12-381's base field Montgomery form.
//!
//! * [`Fp25519`]: `2^255 - 19`, the base field of Ed25519 (Solana and Tower BFT votes).
//! * [`FpSecp256k1`]: `2^256 - 2^32 - 977`, the base field of secp256k1 (Ethereum transactions).
//! * [`FpBls381`]: the 381-bit base field of BLS12-381 (Alpenglow certificates, the Ethereum
//!   sync committee).
//!
//! None of the three has a large power of two dividing `p - 1` or `p + 1`, so each folds over an
//! ECFFT tree ([`crate::ecfft`]) found by `examples/ecfft_curve_search.rs` and checked on load
//! ([`crate::ecfft::EcfftParams::check`]).

use crate::field::{EcfftRaw, Ext2, Form, MontFp, MontParams};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct P25519;

impl MontParams<4> for P25519 {
    const MODULUS: [u64; 4] = [0xffff_ffff_ffff_ffed, u64::MAX, u64::MAX, 0x7fff_ffff_ffff_ffff];
    const MODULUS_BITS: u32 = 255;
    const FORM: Form = Form::Value;
    /// `p = 5 mod 8`, so `2` is a non-residue (`-1` is a residue).
    const EXT2_NR: i64 = 2;
    /// `y^2 = x (x - 1) (x - 0x731c24)`: found by `ecfft_search_25519` on hbox after 8,055,826
    /// curves (24 threads, 1,156 s).
    const ECFFT: Option<EcfftRaw<4>> = Some(EcfftRaw {
        a2: [0xffffffffff8ce3c8, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff],
        a4: [0x0000000000731c24, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        a6: [0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        gx: [0x22a08f8f3d18e90a, 0x4b96e1a1e78d2c1b, 0x0dcc5054acca514c, 0x4f0b78eea87f891d],
        gy: [0xa57d383d3ec41398, 0xfac5e95b96ad9825, 0x60209d670586a084, 0x0cde87a2aa7c5525],
        px: [0x0000000000000004, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        py: [0x0df3fe8814cdf0d3, 0x7d7573226e850134, 0xc34ab96dcbd83f32, 0x7c6e6b9e55001a6f],
        log_order: 22,
    });
    const NAME: &'static str = "2^255-19";
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PSecp256k1;

impl MontParams<4> for PSecp256k1 {
    const MODULUS: [u64; 4] = [0xffff_fffe_ffff_fc2f, u64::MAX, u64::MAX, u64::MAX];
    const MODULUS_BITS: u32 = 256;
    const FORM: Form = Form::Value;
    /// `p = 3 mod 4`, so `-1` is a non-residue.
    const EXT2_NR: i64 = -1;
    /// `y^2 = x (x - 1) (x - 0x10f220)`: found by `ecfft_search_secp256k1` on hbox after
    /// 1,118,398 curves (24 threads, 116 s).
    const ECFFT: Option<EcfftRaw<4>> = Some(EcfftRaw {
        a2: [0xfffffffeffef0a0e, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff],
        a4: [0x000000000010f220, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        a6: [0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        gx: [0x3f4b3f71316744c9, 0xa3d91ec56da4b803, 0x78df9f42f643d789, 0x8225a41732ace416],
        gy: [0x05c74e17be5edf14, 0xc8c139d05db979c6, 0x5b3aa703e4d5a1a3, 0xedc361108e5a43ac],
        px: [0x0000000000000002, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        py: [0x5214deb423c9ed96, 0x0452507bea0da48d, 0xc106d0e62aed94b0, 0xe5067f1aa0b9ae69],
        log_order: 22,
    });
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
    /// `y^2 = x (x - 1) (x - 0xfdab6)`: found by `ecfft_search_bls381` on hbox after 1,044,317
    /// curves (24 threads, 538 s).
    const ECFFT: Option<EcfftRaw<6>> = Some(EcfftRaw {
        a2: [0xb9feffffffefcff4, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a],
        a4: [0x00000000000fdab6, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        a6: [0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        gx: [0xf0c73ef33aaa8a94, 0x222cf965c14725e1, 0xfefc83f33739c2fb, 0xa1fe45b48e0408f6, 0x2bdffe34ee216206, 0x103b981296effe2b],
        gy: [0x9cc3dc10edc0c9d4, 0x7246307c5b9c6aa7, 0x51ee826ef053a60a, 0xb8968977094913f8, 0x0f04b1bfa7d82873, 0x0647d1b5e7695230],
        px: [0x0000000000000003, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000],
        py: [0x882596fe987f7180, 0x31c686a51d3dbe1c, 0xf38e1b923c44d74c, 0x7cad2ed0e45c1987, 0x59cab0a6f6455ba9, 0x198cedad022831d3],
        log_order: 22,
    });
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
    use crate::domain::PairTwiddles;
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

    /// The pinned 2^255-19 tree: the encoder agrees with direct evaluation of the basis
    /// `prod_s x_s(i >> s)^(bit s of k)`, fibers fold in lockstep with coefficient folding, on a
    /// single coset and on a union of cosets.
    #[test]
    fn ecfft_25519_domain_encodes_and_folds_in_lockstep_and_path_twiddles_match() {
        use crate::domain::fold_coeffs_base;
        use crate::ecfft::ecfft_domain;
        use crate::field::Scalar;
        let params = Fp25519::ecfft_params();
        assert!(params.check());
        let mut rng = dsig_field::rng::XofRng::from_seed([0x51; 32]);
        for (log_n, log_m, shrink) in [(4usize, 7usize, 0usize), (5, 9, 0), (3, 6, 19)] {
            // `shrink` walks a copy of the tree down so that `log_m` exceeds its order.
            let mut small = params;
            for _ in 0..shrink {
                let k = small.curve.dbl_n(Some(small.g), small.log_order - 1).unwrap().0;
                let iso = crate::ecfft::Iso2::new(&small.curve, k);
                small.g = iso.map(Some(small.g)).unwrap();
                small.p = iso.map(Some(small.p)).unwrap();
                small.curve = iso.image();
                small.log_order -= 1;
            }
            let dom = ecfft_domain(&small, log_m);
            assert_eq!(dom.fold_depth(), log_m.min(small.log_order));
            let coeffs: Vec<Fp25519> = (0..1 << log_n).map(|_| <Fp25519 as PrimeField>::sample_rng(&mut rng)).collect();
            let evals = dom.fft_base(&coeffs);
            for (i, &got) in evals.iter().enumerate() {
                let mut want = Fp25519::ZERO;
                for (k, &c) in coeffs.iter().enumerate() {
                    let mut basis = Fp25519::ONE;
                    for s in 0..log_n {
                        if (k >> s) & 1 == 1 {
                            basis *= dom.twiddle(s, i >> s);
                        }
                    }
                    want += c * basis;
                }
                assert_eq!(got, want, "log_m {log_m}, position {i}");
            }
            let f0 = 2usize;
            let ch: Vec<Fp25519Ext2> = (0..f0).map(|_| <Fp25519Ext2 as Scalar>::sample_rng(&mut rng)).collect();
            let folded = fold_coeffs_base(&coeffs, &ch);
            let folded_evals = dom.fft_folded_scalar(&folded, f0);
            for (fib, fiber) in evals.chunks_exact(1 << f0).enumerate() {
                assert_eq!(dom.fold_fiber(fib, fiber, &ch), folded_evals[fib], "fiber {fib}");
                assert_eq!(dom.eval_folded_at(&folded, f0, fib), folded_evals[fib]);
            }
            let idx: Vec<usize> = (0..folded_evals.len()).filter(|i| i % 3 != 1).collect();
            let batch = dom.eval_folded_batch(&folded, f0, &idx);
            for (k, &i) in idx.iter().enumerate() {
                assert_eq!(batch[k], folded_evals[i]);
            }
            // The verifier's path twiddles, computed from the tree alone, agree with the domain on
            // every pair in a window of 8 positions around each path, at every layer.
            let depth = dom.fold_depth();
            for pos0 in (0..1usize << log_m).step_by(5) {
                let mut needs = Vec::new();
                for s in 0..depth {
                    let w = 3.min(depth - s);
                    let base = ((pos0 >> s) >> w) << w;
                    needs.extend((base..base + (1 << w)).step_by(2).map(|q| (s, q >> 1)));
                }
                let path = crate::ecfft::path_twiddles(&small, log_m, &[(pos0, needs.clone())]);
                for &(s, b) in &needs {
                    assert_eq!(path.pair(s, b), dom.pair(s, b), "log_m {log_m}, position {pos0}, layer {s}, pair {b}");
                }
            }
        }
    }

    #[test]
    fn pinned_ecfft_trees_check_and_build_domains() {
        use crate::ecfft::ecfft_domain;
        assert!(Fp25519::ecfft_params().check());
        assert!(FpSecp256k1::ecfft_params().check());
        assert!(FpBls381::ecfft_params().check());
        assert_eq!(ecfft_domain(&FpSecp256k1::ecfft_params(), 12).fold_depth(), 12);
        assert_eq!(ecfft_domain(&FpBls381::ecfft_params(), 12).fold_depth(), 12);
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
