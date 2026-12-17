//! RFC 9380 `hash_to_curve` for G2 with the Ethereum signature suite
//! `BLS12381G2_XMD:SHA-256_SSWU_RO_`, computed from off-chain hints.
//!
//! The receiver computes hash_to_field (expand_message_xmd with SHA-256) itself. The
//! two operations it cannot afford on SBF, square roots and field inversions, come in
//! as hints that it checks with a multiplication each:
//!
//! * `y_i`, the y-coordinate on the isogenous curve E2' for `u_i`. Squaring it decides
//!   the SSWU branch: `y^2 = g(x1)` selects x1, and `y^2 = g(x2)` selects x2 only when
//!   `Z^2 u^4 + Z u^2 != 0` and `g(x1) != 0`. There `g(x2) = Z^3 u^6 g(x1)` with
//!   `Z^3 u^6` a non-square (Z is one and u is not zero), so a root of `g(x2)` shows
//!   that `g(x1)` is not a square, which is exactly when the RFC takes x2. Its sign
//!   must satisfy the RFC's rule: `sgn0(y) = sgn0(u)` unless `y = 0`.
//! * `inv_1 = (d_0 d_1)^{-1}` with `d_i = Z^2 u_i^4 + Z u_i^2`, replaced by 1 when zero.
//!   It yields the RFC's `tv1 = inv0(d_i)` for both inputs; the exceptional `tv1 = 0`
//!   sets `x1 = B / (Z A)` as in RFC 9380 section 6.6.2, step 3.
//! * `inv_add`, the inverse of the slope denominator for `Q'_0 + Q'_1` on E2' (`x'_1 - x'_0`
//!   for a chord, `2 y'_0` for a tangent, 1 when the sum is the identity). The RFC maps
//!   each point through the 3-isogeny and adds on E2; the isogeny is a group
//!   homomorphism, so adding first and mapping once gives the same point for half the
//!   isogeny evaluations.
//! * `inv_iso = (x_den(x'_s) y_den(x'_s))^{-1}` for the sum's x-coordinate, 1 when that
//!   product is zero or the sum is the identity; a zero denominator maps to the identity.
//!
//! Every hint is a canonical encoding and each is the unique value passing its check,
//! so each message has exactly one accepted hint string. The cofactor of the point on
//! E2 is cleared with the G2 group syscalls (RFC 9380 appendix G.3, with the Frobenius
//! endomorphism psi computed here).

use crate::fp::{sgn0_be, Fp, Fp2};
use crate::{ops, G2};

/// The domain separation tag of Ethereum consensus BLS signatures (proof-of-possession suite).
pub const DST: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";

/// Bytes of the hint string: `y_0 || y_1 || inv_1 || inv_add || inv_iso`, each a 96-byte
/// `Fp2` in the big-endian `c1 || c0` encoding.
pub const HINT_BYTES: usize = 5 * 96;

/// SSWU parameters for E2': A = 240 u, B = 1012 (1 + u), Z = -(2 + u).
pub(crate) const SSWU_A: Fp2 = Fp2::mont(
    [0; 6],
    [
        0xe53a_0000_0313_5242,
        0x0108_0c0f_def8_0285,
        0xe788_9edb_e340_f6bd,
        0x0b51_3751_2631_0601,
        0x02d6_9857_17c7_44ab,
        0x1220_b4e9_79ea_5467,
    ],
);
const SSWU_B_LIMBS: [u64; 6] = [
    0x22ea_0000_0cf8_9db2,
    0x6ec8_32df_7138_0aa4,
    0x6e1b_9440_3db5_a66e,
    0x75bf_3c53_a794_73ba,
    0x3dd3_a569_412c_0a34,
    0x125c_db5e_74dc_4fd1,
];
pub(crate) const SSWU_B: Fp2 = Fp2::mont(SSWU_B_LIMBS, SSWU_B_LIMBS);
pub(crate) const SSWU_Z: Fp2 = Fp2::mont(
    [
        0x87eb_ffff_fff9_555c,
        0x656f_ffe5_da8f_fffa,
        0x0fd0_7493_45d3_3ad2,
        0xd951_e663_0665_76f4,
        0xde29_1a3d_41e9_80d3,
        0x0815_664c_7dfe_040d,
    ],
    [
        0x43f5_ffff_fffc_aaae,
        0x32b7_fff2_ed47_fffd,
        0x07e8_3a49_a2e9_9d69,
        0xeca8_f331_8332_bb7a,
        0xef14_8d1e_a0f4_c069,
        0x040a_b326_3eff_0206,
    ],
);
/// -B / A.
pub(crate) const MINUS_B_OVER_A: Fp2 = Fp2::mont(
    [
        0x903c_5555_5547_4fb3,
        0x5f98_cc95_ce45_1105,
        0x9f8e_582e_efe0_fade,
        0xc689_46b6_aebb_d062,
        0x467a_4ad1_0ee6_de53,
        0x0e71_46f4_83e2_3a05,
    ],
    [
        0x29c2_aaaa_aab8_5af8,
        0xbf13_3368_e30e_eefa,
        0xc7a2_7a72_06cf_fb45,
        0x9dee_04ce_44c9_425c,
        0x04a1_5ce5_3464_ce83,
        0x0b8f_caf5_b59d_ac95,
    ],
);
/// B / (Z A), the RFC's x1 when tv1 = 0.
pub(crate) const B_OVER_Z_A: Fp2 = Fp2::mont(
    [
        0xf2d8_4444_4441_4324,
        0x2585_c283_93a6_9d00,
        0x5dd3_5cd0_5d97_2c42,
        0xfd96_3b74_4ea8_9b53,
        0x07f5_d9fd_91c1_fa91,
        0x127d_b28a_3ce0_62c4,
    ],
    [
        0x5574_3333_333b_3695,
        0xeb72_b871_5908_28fc,
        0x1c18_6171_cb4d_5da5,
        0x34a3_3031_ee95_6644,
        0xc971_692a_149d_16d0,
        0x168a_1e1f_f5de_8b82,
    ],
);

/// 3-isogeny E2' -> E2, coefficients from the constant term up (RFC 9380 appendix E.3).
const ISO_XNUM: [Fp2; 4] = [
    Fp2::mont(
        [
            0x47f6_71c7_1ce0_5e62,
            0x06dd_5707_1206_393e,
            0x7c80_cd2a_f3fd_71a2,
            0x0481_03ea_9e6c_d062,
            0xc545_16ac_c8d0_37f6,
            0x1380_8f55_0920_ea41,
        ],
        [
            0x47f6_71c7_1ce0_5e62,
            0x06dd_5707_1206_393e,
            0x7c80_cd2a_f3fd_71a2,
            0x0481_03ea_9e6c_d062,
            0xc545_16ac_c8d0_37f6,
            0x1380_8f55_0920_ea41,
        ],
    ),
    Fp2::mont(
        [0; 6],
        [
            0x5fe5_5555_554c_71d0,
            0x873f_ffdd_236a_aaa3,
            0x6a6b_4619_b26e_f918,
            0x21c2_8884_0887_4945,
            0x2836_cda7_028c_abc5,
            0x0ac7_3310_a7fd_5abd,
        ],
    ),
    Fp2::mont(
        [
            0x0a0c_5555_5559_71c3,
            0xdb0c_0010_1f9e_aaae,
            0xb1fb_2f94_1d79_7997,
            0xd396_0742_ef41_6e1c,
            0xb700_40e2_c205_56f4,
            0x149d_7861_e581_393b,
        ],
        [
            0xaff2_aaaa_aaa6_38e8,
            0x439f_ffee_91b5_5551,
            0xb535_a30c_d937_7c8c,
            0x90e1_4442_0443_a4a2,
            0x941b_66d3_8146_55e2,
            0x0563_9988_53fe_ad5e,
        ],
    ),
    Fp2::mont(
        [
            0x40aa_c71c_71c7_25ed,
            0x1909_5555_7a84_e38e,
            0xd817_050a_8f41_abc3,
            0xd864_85d4_c87f_6fb1,
            0x696e_b479_f885_d059,
            0x198e_1a74_3280_02d2,
        ],
        [0; 6],
    ),
];
const ISO_XDEN: [Fp2; 3] = [
    Fp2::mont(
        [0; 6],
        [
            0x1f3a_ffff_ff13_ab97,
            0xf25b_fc61_1da3_ff3e,
            0xca37_57cb_3819_b208,
            0x3e64_2736_6f8c_ec18,
            0x0397_7bc8_6095_b089,
            0x04f6_9db1_3f39_a952,
        ],
    ),
    Fp2::mont(
        [
            0x4476_0000_0027_552e,
            0xdcb8_009a_4348_0020,
            0x6f7e_e9ce_4a6e_8b59,
            0xb103_30b7_c0a9_5bc6,
            0x6140_b1fc_fb1e_54b7,
            0x0381_be09_7f0b_b4e1,
        ],
        [
            0x7588_ffff_ffd8_557d,
            0x41f3_ff64_6e0b_ffdf,
            0xf7b1_e8d2_ac42_6aca,
            0xb374_1acd_32db_b6f8,
            0xe9da_f5b9_482d_581f,
            0x167f_53e0_ba74_31b8,
        ],
    ),
    Fp2::ONE,
];
const ISO_YNUM: [Fp2; 4] = [
    Fp2::mont(
        [
            0x96d8_f684_bdfc_77be,
            0xb530_e4f4_3b66_d0e2,
            0x184a_88ff_3796_52fd,
            0x57cb_23ec_fae8_04e1,
            0x0fd2_e39e_ada3_eba9,
            0x08c8_055e_31c5_d5c3,
        ],
        [
            0x96d8_f684_bdfc_77be,
            0xb530_e4f4_3b66_d0e2,
            0x184a_88ff_3796_52fd,
            0x57cb_23ec_fae8_04e1,
            0x0fd2_e39e_ada3_eba9,
            0x08c8_055e_31c5_d5c3,
        ],
    ),
    Fp2::mont(
        [0; 6],
        [
            0xbf0a_71c7_1c91_b406,
            0x4d6d_55d2_8b76_38fd,
            0x9d82_f98e_5f20_5aee,
            0xa27a_a27b_1d1a_18d5,
            0x02c3_b2b2_d293_8e86,
            0x0c7d_1342_0b09_807f,
        ],
    ),
    Fp2::mont(
        [
            0xd7f9_5555_5553_1c74,
            0x21cf_fff7_48da_aaa8,
            0x5a9a_d186_6c9b_be46,
            0x4870_a221_0221_d251,
            0x4a0d_b369_c0a3_2af1,
            0x02b1_ccc4_29ff_56af,
        ],
        [
            0xe205_aaaa_aaac_8e37,
            0xfcdc_0007_6879_5556,
            0x0c96_011a_8a15_37dd,
            0x1c06_a963_f163_406e,
            0x010d_f44c_82a8_81e6,
            0x174f_4526_0f80_8feb,
        ],
    ),
    Fp2::mont(
        [
            0xa470_bda1_2f67_f35c,
            0xc0fe_38e2_3327_b425,
            0xc9d3_d0f2_c6f0_678d,
            0x1c55_c993_5b5a_982e,
            0x27f6_c0e2_f074_6764,
            0x117c_5e6e_28aa_9054,
        ],
        [0; 6],
    ),
];
const ISO_YDEN: [Fp2; 4] = [
    Fp2::mont(
        [
            0x0162_ffff_fa76_5adf,
            0x8f7b_ea48_0083_fb75,
            0x561b_3c22_59e9_3611,
            0x11e1_9fc1_a9c8_75d5,
            0xca71_3efc_0036_7660,
            0x03c6_a03d_41da_1151,
        ],
        [
            0x0162_ffff_fa76_5adf,
            0x8f7b_ea48_0083_fb75,
            0x561b_3c22_59e9_3611,
            0x11e1_9fc1_a9c8_75d5,
            0xca71_3efc_0036_7660,
            0x03c6_a03d_41da_1151,
        ],
    ),
    Fp2::mont(
        [0; 6],
        [
            0x5db0_ffff_fd3b_02c5,
            0xd713_f523_58eb_fdba,
            0x5ea6_0761_a84d_161a,
            0xbb2c_75a3_4ea6_c44a,
            0x0ac6_7359_21c1_119b,
            0x0ee3_d913_bdac_fbf6,
        ],
    ),
    Fp2::mont(
        [
            0x66b1_0000_003a_ffc5,
            0xcb14_00e7_64ec_0030,
            0xa73e_5eb5_6fa5_d106,
            0x8984_c913_a0fe_09a9,
            0x11e1_0afb_78ad_7f13,
            0x0542_9d0e_3e91_8f52,
        ],
        [
            0x534d_ffff_ffc4_aae6,
            0x5397_ff17_4c67_ffcf,
            0xbff2_73eb_870b_251d,
            0xdaf2_8271_5287_0915,
            0x393a_9cba_ca9e_2dc3,
            0x14be_74db_faee_5748,
        ],
    ),
    Fp2::ONE,
];

/// psi(x, y) = (conj(x) * PSI_X, conj(y) * PSI_Y): PSI_X = 1 / (u + 1)^((p - 1) / 3).
const PSI_X: Fp2 = Fp2::mont(
    [0; 6],
    [
        0x890d_c9e4_8675_45c3,
        0x2af3_2253_3285_a5d5,
        0x5088_0866_309b_7e2c,
        0xa20d_1b8c_7e88_1024,
        0x14e4_f04f_e2db_9068,
        0x14e5_6d3f_1564_853a,
    ],
);
/// PSI_Y = 1 / (u + 1)^((p - 1) / 2).
const PSI_Y: Fp2 = Fp2::mont(
    [
        0x3e2f_585d_a55c_9ad1,
        0x4294_213d_86c1_8183,
        0x3828_44c8_8b62_3732,
        0x92ad_2afd_1910_3e18,
        0x1d79_4e4f_ac7c_f0b9,
        0x0bd5_92fc_7d82_5ec8,
    ],
    [
        0x7bcf_a7a2_5aa3_0fda,
        0xdc17_dec1_2a92_7e7c,
        0x2f08_8dd8_6b4e_bef1,
        0xd1ca_2087_da74_d4a7,
        0x2da2_5966_96ce_bc1d,
        0x0e2b_7eed_bbfd_87d2,
    ],
);
/// psi^2(x, y) = (x * PSI2_X, -y): PSI2_X = 1 / 2^((p - 1) / 3).
const PSI2_X: Fp = Fp::mont([
    0xcd03_c9e4_8671_f071,
    0x5dab_2246_1fcd_a5d2,
    0x5870_42af_d385_1b95,
    0x8eb6_0ebe_01ba_cb9e,
    0x03f9_7d6e_83d0_50d2,
    0x18f0_2065_5463_8741,
]);

/// |x| for the BLS parameter x = -0xd201000000010000.
const BLS_X_ABS: u64 = 0xd201_0000_0001_0000;

/// `sha256(parts[0] || parts[1] || ...)`.
#[cfg(target_os = "solana")]
fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    // SAFETY: `parts` is a slice of (pointer, length) pairs, the layout sol_sha256 reads.
    unsafe {
        solana_define_syscall::definitions::sol_sha256(
            parts.as_ptr() as *const u8,
            parts.len() as u64,
            out.as_mut_ptr(),
        );
    }
    out
}

#[cfg(not(target_os = "solana"))]
fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    use sha2::Digest;
    let mut h = sha2::Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// RFC 9380 hash_to_field with count 2 into Fp2 (expand_message_xmd, SHA-256, 256 bytes).
#[inline(never)]
pub(crate) fn hash_to_field(message: &[u8; 32]) -> [Fp2; 2] {
    let dst_len = [DST.len() as u8];
    let z_pad = [0u8; 64];
    // I2OSP(256, 2) || I2OSP(0, 1)
    let b0 = sha256(&[&z_pad, message, &[1, 0, 0], DST, &dst_len]);
    let mut okm = [0u8; 256];
    let mut prev = sha256(&[&b0, &[1], DST, &dst_len]);
    okm[..32].copy_from_slice(&prev);
    for i in 2..=8u8 {
        let mut x = [0u8; 32];
        for j in 0..32 {
            x[j] = b0[j] ^ prev[j];
        }
        prev = sha256(&[&x, &[i], DST, &dst_len]);
        okm[32 * (i as usize - 1)..32 * i as usize].copy_from_slice(&prev);
    }
    let e = |k: usize| {
        let mut b = [0u8; 64];
        b.copy_from_slice(&okm[64 * k..64 * (k + 1)]);
        Fp::from_okm(&b)
    };
    [Fp2 { c0: e(0), c1: e(1) }, Fp2 { c0: e(2), c1: e(3) }]
}

/// g(x) = x^3 + A x + B on E2'.
pub(crate) fn curve_g(x: &Fp2) -> Fp2 {
    x.square().add(&SSWU_A).mul(x).add(&SSWU_B)
}

/// `d = Z^2 u^4 + Z u^2` and `Z u^2`.
pub(crate) fn sswu_denominator(u: &Fp2) -> (Fp2, Fp2) {
    let z_usq = SSWU_Z.mul(&u.square());
    (z_usq.square().add(&z_usq), z_usq)
}

/// `v` with zero replaced by one.
fn nonzero(v: &Fp2) -> Fp2 {
    if v.is_zero() {
        Fp2::ONE
    } else {
        *v
    }
}

/// x1 from tv1 = inv0(d).
pub(crate) fn sswu_x1(tv1: &Fp2) -> Fp2 {
    if tv1.is_zero() {
        B_OVER_Z_A
    } else {
        MINUS_B_OVER_A.mul(&tv1.add(&Fp2::ONE))
    }
}

/// The SSWU point (x', y') on E2' for `u` and the hinted `y`, or `None` when `y` is not
/// the RFC's y-coordinate.
#[inline(never)]
fn sswu_checked(
    u: &Fp2,
    d: &Fp2,
    z_usq: &Fp2,
    tv1: &Fp2,
    y: &Fp2,
    y_be: &[u8],
) -> Option<(Fp2, Fp2)> {
    let x1 = sswu_x1(tv1);
    let gx1 = curve_g(&x1);
    let yy = y.square();
    let x = if yy == gx1 {
        x1
    } else {
        if d.is_zero() || gx1.is_zero() {
            return None;
        }
        let x2 = z_usq.mul(&x1);
        if yy != curve_g(&x2) {
            return None;
        }
        x2
    };
    if !y.is_zero() && sgn0_be(y_be) != u.sgn0() {
        return None;
    }
    Some((x, *y))
}

/// Horner evaluation of a polynomial with coefficients from the constant term up.
fn horner(coeffs: &[Fp2], x: &Fp2) -> Fp2 {
    let mut acc = coeffs[coeffs.len() - 1];
    for c in coeffs[..coeffs.len() - 1].iter().rev() {
        acc = acc.mul(x).add(c);
    }
    acc
}

/// The isogeny's numerators and denominators at x': (x_num, x_den, y_num, y_den).
#[inline(never)]
pub(crate) fn iso_parts(x: &Fp2) -> [Fp2; 4] {
    [horner(&ISO_XNUM, x), horner(&ISO_XDEN, x), horner(&ISO_YNUM, x), horner(&ISO_YDEN, x)]
}

/// The encoding of the identity of G1 or G2: the infinity flag and zeros.
pub(crate) fn set_identity(out: &mut [u8]) {
    out.fill(0);
    out[0] = 0x40;
}

/// The affine image on E2 of (x', y') given its isogeny parts and the plain integer
/// `1 / (x_den y_den)`. Multiplying by the plain inverse leaves the coordinates plain,
/// ready to encode.
pub(crate) fn iso_affine(parts: &[Fp2; 4], y: &Fp2, inv: &Fp2, out: &mut G2) {
    let [xn, xd, yn, yd] = parts;
    // 1/x_den = y_den * inv, 1/y_den = x_den * inv.
    let x = xn.mul(&yd.mul(inv));
    let yv = y.mul(yn).mul(&xd.mul(inv));
    x.to_be_plain(&mut out[..96]);
    yv.to_be_plain(&mut out[96..]);
}

/// The slope of the chord or tangent through `q0` and `q1` on E2' as (numerator,
/// denominator); a zero denominator means `q0 + q1` is the identity.
pub(crate) fn slope(q0: &(Fp2, Fp2), q1: &(Fp2, Fp2)) -> (Fp2, Fp2) {
    let dx = q1.0.sub(&q0.0);
    if !dx.is_zero() {
        return (q1.1.sub(&q0.1), dx);
    }
    if q0.1 == q1.1 && !q0.1.is_zero() {
        let xx = q0.0.square();
        return (xx.double().add(&xx).add(&SSWU_A), q0.1.double());
    }
    (Fp2::ZERO, Fp2::ZERO)
}

/// `q0 + q1` on E2' from the slope `lambda` of a chord or tangent.
pub(crate) fn add_with_slope(q0: &(Fp2, Fp2), q1: &(Fp2, Fp2), lambda: &Fp2) -> (Fp2, Fp2) {
    let x = lambda.square().sub(&q0.0).sub(&q1.0);
    let y = lambda.mul(&q0.0.sub(&x)).sub(&q0.1);
    (x, y)
}

/// psi on an affine G2 encoding (the identity maps to itself).
#[inline(never)]
fn psi(p: &G2) -> Option<G2> {
    if p[0] & 0x40 != 0 {
        return Some(*p);
    }
    // Plain coordinates times Montgomery constants give plain coordinates.
    let x = Fp2::from_be_plain(&p[..96])?;
    let y = Fp2::from_be_plain(&p[96..])?;
    let mut out = [0u8; 192];
    x.conjugate().mul(&PSI_X).to_be_plain(&mut out[..96]);
    y.conjugate().mul(&PSI_Y).to_be_plain(&mut out[96..]);
    Some(out)
}

/// psi^2 on an affine G2 encoding.
#[inline(never)]
fn psi2(p: &G2) -> Option<G2> {
    if p[0] & 0x40 != 0 {
        return Some(*p);
    }
    let x = Fp2::from_be_plain(&p[..96])?;
    let y = Fp2::from_be_plain(&p[96..])?;
    let mut out = [0u8; 192];
    x.mul_fp(&PSI2_X).to_be_plain(&mut out[..96]);
    y.neg().to_be_plain(&mut out[96..]);
    Some(out)
}

/// [|x|] P by double-and-add with the G2 addition syscall, which accepts any point
/// on E2 (the multiplication syscall requires the subgroup).
#[inline(never)]
fn mul_by_x_abs(p: &G2) -> Option<G2> {
    let mut acc = *p;
    for i in (0..63).rev() {
        let d = ops::g2_add(&acc, &acc)?;
        acc = if (BLS_X_ABS >> i) & 1 == 1 { ops::g2_add(&d, p)? } else { d };
    }
    Some(acc)
}

/// RFC 9380 clear_cofactor_bls12381_g2: with c1 = x = -|x|,
/// `h_eff P = psi^2(2P) - psi(P) + [|x|]([|x|]P - psi(P)) + [|x|]P - P`.
#[inline(never)]
fn clear_cofactor(p: &G2) -> Option<G2> {
    let xp = mul_by_x_abs(p)?;
    let psi_p = psi(p)?;
    let b = ops::g2_sub(&xp, &psi_p)?;
    let xb = mul_by_x_abs(&b)?;
    let two_p = ops::g2_add(p, p)?;
    let mut t = psi2(&two_p)?;
    t = ops::g2_sub(&t, &psi_p)?;
    t = ops::g2_add(&t, &xb)?;
    t = ops::g2_add(&t, &xp)?;
    ops::g2_sub(&t, p)
}

/// The hint fields: `inv_iso` plain, the others in Montgomery form.
struct Hints {
    y: [Fp2; 2],
    inv_1: Fp2,
    inv_add: Fp2,
    inv_iso: Fp2,
}

fn parse_hints(h: &[u8; HINT_BYTES]) -> Option<Hints> {
    Some(Hints {
        y: [Fp2::from_be(&h[..96])?, Fp2::from_be(&h[96..192])?],
        inv_1: Fp2::from_be(&h[192..288])?,
        inv_add: Fp2::from_be(&h[288..384])?,
        inv_iso: Fp2::from_be_plain(&h[384..480])?,
    })
}

/// `inv0` of `a` and `b` from `inv = (a' b')^{-1}` (zero replaced by one), after
/// checking `inv`.
fn batch_inv0(a: &Fp2, b: &Fp2, inv: &Fp2) -> Option<[Fp2; 2]> {
    let (a1, b1) = (nonzero(a), nonzero(b));
    if a1.mul(&b1).mul(inv) != Fp2::ONE {
        return None;
    }
    let ia = if a.is_zero() { Fp2::ZERO } else { inv.mul(&b1) };
    let ib = if b.is_zero() { Fp2::ZERO } else { inv.mul(&a1) };
    Some([ia, ib])
}

/// RFC 9380 hash_to_curve to G2 of the 32-byte message with [`DST`], from its hints.
/// `None` unless `hints` is the message's one accepted hint string.
pub fn hash_to_g2(message: &[u8; 32], hints: &[u8; HINT_BYTES]) -> Option<G2> {
    let h = parse_hints(hints)?;
    let u = hash_to_field(message);
    let (d0, zu0) = sswu_denominator(&u[0]);
    let (d1, zu1) = sswu_denominator(&u[1]);
    let tv1 = batch_inv0(&d0, &d1, &h.inv_1)?;
    let q0 = sswu_checked(&u[0], &d0, &zu0, &tv1[0], &h.y[0], &hints[..96])?;
    let q1 = sswu_checked(&u[1], &d1, &zu1, &tv1[1], &h.y[1], &hints[96..192])?;
    let (num, den) = slope(&q0, &q1);
    if nonzero(&den).mul(&h.inv_add) != Fp2::ONE {
        return None;
    }
    let sum = (!den.is_zero()).then(|| add_with_slope(&q0, &q1, &num.mul(&h.inv_add)));
    let mut parts = [Fp2::ZERO; 4];
    let mut e = Fp2::ZERO;
    if let Some((x, _)) = &sum {
        parts = iso_parts(x);
        e = parts[1].mul(&parts[3]);
    }
    if nonzero(&e).mul(&h.inv_iso) != Fp2::PLAIN_ONE {
        return None;
    }
    let mut r = [0u8; 192];
    match sum {
        Some((_, y)) if !e.is_zero() => iso_affine(&parts, &y, &h.inv_iso, &mut r),
        _ => set_identity(&mut r),
    }
    clear_cofactor(&r)
}

/// The hint string of `message`, computed off chain with exponentiation.
#[cfg(not(target_os = "solana"))]
pub fn hints(message: &[u8; 32]) -> [u8; HINT_BYTES] {
    let invert = |v: &Fp2| nonzero(v).invert().expect("nonzero");
    let inv0 = |v: &Fp2| if v.is_zero() { Fp2::ZERO } else { invert(v) };
    let u = hash_to_field(message);
    let mut out = [0u8; HINT_BYTES];
    let mut q = [(Fp2::ZERO, Fp2::ZERO); 2];
    let (d0, _) = sswu_denominator(&u[0]);
    let (d1, _) = sswu_denominator(&u[1]);
    invert(&nonzero(&d0).mul(&nonzero(&d1))).to_be(&mut out[192..288]);
    for i in 0..2 {
        let (d, z_usq) = sswu_denominator(&u[i]);
        let x1 = sswu_x1(&inv0(&d));
        let (x, y) = match curve_g(&x1).sqrt() {
            Some(y) => (x1, y),
            None => {
                let x2 = z_usq.mul(&x1);
                (x2, curve_g(&x2).sqrt().expect("g(x2) is a square when g(x1) is not"))
            }
        };
        let y = if !y.is_zero() && y.sgn0() != u[i].sgn0() { y.neg() } else { y };
        y.to_be(&mut out[96 * i..96 * (i + 1)]);
        q[i] = (x, y);
    }
    let (num, den) = slope(&q[0], &q[1]);
    let inv_add = invert(&den);
    inv_add.to_be(&mut out[288..384]);
    let e = if den.is_zero() {
        Fp2::ZERO
    } else {
        let (x, _) = add_with_slope(&q[0], &q[1], &num.mul(&inv_add));
        let parts = iso_parts(&x);
        parts[1].mul(&parts[3])
    };
    invert(&e).to_be(&mut out[384..480]);
    out
}
