//! The SIMD-0388 BLS12-381 operations, big-endian encodings.
//!
//! On SBF these are the `sol_curve_*` syscalls. Natively they are the functions of
//! `solana-bls12-381-syscall`, the implementation those syscalls run, so the same
//! verification code is exercised in both. Each returns `None` (or `false`) exactly
//! where the syscall returns a nonzero status.
//!
//! What each checks: decompression checks the field, the curve and the subgroup;
//! addition and subtraction check the field and the curve but not the subgroup;
//! the pairing checks the field, the curve and the subgroup of every input.

use crate::{G1, G2};

/// Twelve `Fp` elements, big-endian, highest-degree coefficient first.
pub(crate) type Gt = [u8; 576];

/// The big-endian encoding of one in Gt.
pub(crate) fn gt_is_one(gt: &Gt) -> bool {
    gt[..575].iter().all(|&b| b == 0) && gt[575] == 1
}

#[cfg(target_os = "solana")]
mod imp {
    use super::{Gt, G1, G2};
    use solana_define_syscall::curve_constants::{
        BLS12_381_BE, BLS12_381_G1_BE, BLS12_381_G2_BE, GROUP_OP_ADD, GROUP_OP_SUB,
    };
    use solana_define_syscall::definitions::{
        sol_curve_decompress, sol_curve_group_op, sol_curve_pairing_map,
    };

    pub(crate) fn g1_decompress(c: &[u8; 48]) -> Option<G1> {
        let mut out = [0u8; 96];
        // SAFETY: the syscall reads 48 bytes and writes 96.
        let rc = unsafe { sol_curve_decompress(BLS12_381_G1_BE, c.as_ptr(), out.as_mut_ptr()) };
        (rc == 0).then_some(out)
    }

    pub(crate) fn g2_decompress(c: &[u8; 96]) -> Option<G2> {
        let mut out = [0u8; 192];
        // SAFETY: the syscall reads 96 bytes and writes 192.
        let rc = unsafe { sol_curve_decompress(BLS12_381_G2_BE, c.as_ptr(), out.as_mut_ptr()) };
        (rc == 0).then_some(out)
    }

    fn group_op<const N: usize>(curve: u64, op: u64, a: &[u8; N], b: &[u8; N]) -> Option<[u8; N]> {
        let mut out = [0u8; N];
        // SAFETY: the syscall reads two N-byte points and writes one.
        let rc =
            unsafe { sol_curve_group_op(curve, op, a.as_ptr(), b.as_ptr(), out.as_mut_ptr()) };
        (rc == 0).then_some(out)
    }

    pub(crate) fn g1_add(a: &G1, b: &G1) -> Option<G1> {
        group_op(BLS12_381_G1_BE, GROUP_OP_ADD, a, b)
    }

    pub(crate) fn g2_add(a: &G2, b: &G2) -> Option<G2> {
        group_op(BLS12_381_G2_BE, GROUP_OP_ADD, a, b)
    }

    pub(crate) fn g2_sub(a: &G2, b: &G2) -> Option<G2> {
        group_op(BLS12_381_G2_BE, GROUP_OP_SUB, a, b)
    }

    pub(crate) fn pairing(g1: &[G1; 2], g2: &[G2; 2], out: &mut Gt) -> bool {
        // SAFETY: the syscall reads two G1 and two G2 points and writes 576 bytes.
        let rc = unsafe {
            sol_curve_pairing_map(
                BLS12_381_BE,
                2,
                g1.as_ptr() as *const u8,
                g2.as_ptr() as *const u8,
                out.as_mut_ptr(),
            )
        };
        rc == 0
    }
}

#[cfg(not(target_os = "solana"))]
mod imp {
    use super::{Gt, G1, G2};
    use solana_bls12_381_syscall as s;
    use solana_bls12_381_syscall::{Endianness::BE, Version::V0};

    pub(crate) fn g1_decompress(c: &[u8; 48]) -> Option<G1> {
        s::bls12_381_g1_decompress(V0, &s::PodG1Compressed(*c), BE).map(|p| p.0)
    }

    pub(crate) fn g2_decompress(c: &[u8; 96]) -> Option<G2> {
        s::bls12_381_g2_decompress(V0, &s::PodG2Compressed(*c), BE).map(|p| p.0)
    }

    pub(crate) fn g1_add(a: &G1, b: &G1) -> Option<G1> {
        s::bls12_381_g1_addition_unchecked(V0, &s::PodG1Point(*a), &s::PodG1Point(*b), BE)
            .map(|p| p.0)
    }

    pub(crate) fn g2_add(a: &G2, b: &G2) -> Option<G2> {
        s::bls12_381_g2_addition_unchecked(V0, &s::PodG2Point(*a), &s::PodG2Point(*b), BE)
            .map(|p| p.0)
    }

    pub(crate) fn g2_sub(a: &G2, b: &G2) -> Option<G2> {
        s::bls12_381_g2_subtraction_unchecked(V0, &s::PodG2Point(*a), &s::PodG2Point(*b), BE)
            .map(|p| p.0)
    }

    pub(crate) fn pairing(g1: &[G1; 2], g2: &[G2; 2], out: &mut Gt) -> bool {
        let p1 = [s::PodG1Point(g1[0]), s::PodG1Point(g1[1])];
        let p2 = [s::PodG2Point(g2[0]), s::PodG2Point(g2[1])];
        match s::bls12_381_pairing_map(V0, &p1, &p2, BE) {
            Some(gt) => {
                *out = gt.0;
                true
            }
            None => false,
        }
    }
}

pub(crate) use imp::{g1_add, g1_decompress, g2_add, g2_decompress, g2_sub, pairing};
