// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Curve448 Edwards arithmetic: untwisted Ed448 (`a = 1, d = -39081`) and its
//! 4-isogenous twisted Edwards curve (`a = -1, d'\'' = -39082`) used for both
//! Antipa half-size strict Ed448 verification/signing and prime-order Decaf448.

use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

use crate::error::IdError;
use crate::field::FieldElement;
use crate::scalar::Scalar;
use crate::tables::{BASE_COMB_TABLES, VERIFY_BASE_HI_ODD_TABLE, VERIFY_BASE_ODD_TABLE};

/// Projective point `(X : Y : Z)` on the untwisted Ed448 curve `x^2 + y^2 = 1 - 39081 * x^2 * y^2`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UntwistedPoint {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
    pub(crate) z: FieldElement,
}

impl UntwistedPoint {
    /// Strict RFC 8032 §5.2.3 Ed448 57-byte point decoding.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub(crate) fn from_ed448_bytes(bytes: &[u8; 57]) -> Result<Self, IdError> {
        if (bytes[56] & 0x7f) != 0 {
            return Err(IdError::InvalidEncoding);
        }
        let sign = bytes[56] >> 7;
        let mut y_bytes = [0u8; 56];
        y_bytes.copy_from_slice(&bytes[..56]);
        let (y, canonical) = FieldElement::from_bytes_canonical(&y_bytes);
        if !bool::from(canonical) {
            return Err(IdError::NonCanonicalFieldElement);
        }

        // x^2 * (1 + 39081 * y^2) = 1 - y^2
        let yy = y.sqr();
        let u = FieldElement::ONE.sub(&yy);
        let v = yy.mul_u64(39081).add(&FieldElement::ONE);
        let (mut x, was_square) = FieldElement::sqrt_ratio_i(&u, &v);
        if !bool::from(was_square) {
            return Err(IdError::InvalidEncoding);
        }
        if bool::from(x.is_zero()) && sign == 1 {
            return Err(IdError::InvalidEncoding);
        }

        let x_odd = x.is_negative();
        let want_odd = Choice::from(sign);
        x.conditional_negate(x_odd ^ want_odd);

        Ok(Self {
            x,
            y,
            z: FieldElement::ONE,
        })
    }

    /// Encode as canonical 57-byte RFC 8032 Ed448 point.
    pub(crate) fn to_ed448_bytes(&self) -> [u8; 57] {
        let z_inv = self.z.invert();
        let x = self.x.mul(&z_inv);
        let y = self.y.mul(&z_inv);
        let mut out = [0u8; 57];
        out[..56].copy_from_slice(&y.to_bytes());
        out[56] = x.is_negative().unwrap_u8() << 7;
        out
    }

    /// Degree-4 isogeny `psi: E_{1, -39081} -> E_{-1, -39082}` (`ker(psi) = E[4]`).
    #[cfg_attr(target_os = "solana", inline(never))]
    pub(crate) fn to_twisted(&self) -> TwistedPoint {
        let xx = self.x.sqr();
        let yy = self.y.sqr();
        let zz = self.z.sqr();
        let x_num = self.x.mul(&self.y).double_raw();
        let x_den = yy.sub_raw(&xx);
        let y_num = yy.add_raw(&xx);
        let y_den = zz.double_raw().sub_raw(&y_num);
        TwistedPoint {
            x: x_num.mul(&y_den),
            y: y_num.mul(&x_den),
            z: x_den.mul(&y_den),
            t: x_num.mul(&y_num),
        }
    }
}

/// Extended projective point `(X : Y : Z : T)` on the twisted Edwards curve
/// `y^2 - x^2 = 1 - 39082 * x^2 * y^2`, with `x = X/Z`, `y = Y/Z`, `x*y = T/Z`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TwistedPoint {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
    pub(crate) z: FieldElement,
    pub(crate) t: FieldElement,
}

/// Completed point `((X:Z), (Y:T))` representing `(X/Z, Y/T)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CompletedPoint {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
    pub(crate) z: FieldElement,
    pub(crate) t: FieldElement,
}

/// Precomputed affine Niels coordinates `(y + x, y - x, 2 * d'\'' * x * y)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct AffineNiels {
    pub(crate) y_plus_x: FieldElement,
    pub(crate) y_minus_x: FieldElement,
    pub(crate) t2d: FieldElement,
}

/// Precomputed projective Niels coordinates `(Y + X, Y - X, 2 * Z, 2 * d'\'' * T)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ProjectiveNiels {
    pub(crate) y_plus_x: FieldElement,
    pub(crate) y_minus_x: FieldElement,
    pub(crate) z2: FieldElement,
    pub(crate) t2d: FieldElement,
}

impl AffineNiels {
    pub(crate) const IDENTITY: Self = Self {
        y_plus_x: FieldElement::ONE,
        y_minus_x: FieldElement::ONE,
        t2d: FieldElement::ZERO,
    };

    #[inline]
    pub(crate) fn conditional_negate(&mut self, choice: Choice) {
        FieldElement::conditional_swap(&mut self.y_plus_x, &mut self.y_minus_x, choice);
        self.t2d.conditional_negate(choice);
    }
}

impl ConditionallySelectable for AffineNiels {
    #[inline]
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            y_plus_x: FieldElement::conditional_select(&a.y_plus_x, &b.y_plus_x, choice),
            y_minus_x: FieldElement::conditional_select(&a.y_minus_x, &b.y_minus_x, choice),
            t2d: FieldElement::conditional_select(&a.t2d, &b.t2d, choice),
        }
    }
}

impl ProjectiveNiels {
    pub(crate) const IDENTITY: Self = Self {
        y_plus_x: FieldElement::ONE,
        y_minus_x: FieldElement::ONE,
        z2: FieldElement::from_u64(2),
        t2d: FieldElement::ZERO,
    };

    #[cfg(not(target_os = "solana"))]
    #[inline]
    pub(crate) fn conditional_negate(&mut self, choice: Choice) {
        FieldElement::conditional_swap(&mut self.y_plus_x, &mut self.y_minus_x, choice);
        self.t2d.conditional_negate(choice);
    }
}

impl ConditionallySelectable for ProjectiveNiels {
    #[inline]
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            y_plus_x: FieldElement::conditional_select(&a.y_plus_x, &b.y_plus_x, choice),
            y_minus_x: FieldElement::conditional_select(&a.y_minus_x, &b.y_minus_x, choice),
            z2: FieldElement::conditional_select(&a.z2, &b.z2, choice),
            t2d: FieldElement::conditional_select(&a.t2d, &b.t2d, choice),
        }
    }
}

impl CompletedPoint {
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline(always))]
    pub(crate) fn write_extended(&self, dst: &mut TwistedPoint) {
        dst.x = self.x.mul(&self.t);
        dst.y = self.y.mul(&self.z);
        dst.z = self.z.mul(&self.t);
        dst.t = self.x.mul(&self.y);
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline(always))]
    pub(crate) fn write_projective(&self, dst: &mut TwistedPoint) {
        dst.x = self.x.mul(&self.t);
        dst.y = self.y.mul(&self.z);
        dst.z = self.z.mul(&self.t);
    }

    #[inline(always)]
    pub(crate) fn to_extended(&self) -> TwistedPoint {
        let mut out = TwistedPoint::IDENTITY;
        self.write_extended(&mut out);
        out
    }
}

impl TwistedPoint {
    pub(crate) const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
        z: FieldElement::ONE,
        t: FieldElement::ZERO,
    };

    /// `TWISTED_EDWARDS_BASE_POINT = psi(B)` (exact match with RFC 9496 / `ed448-goldilocks-plus`).
    pub(crate) const BASEPOINT: Self = Self {
        x: FieldElement::from_limbs([
            0x00000000000000,
            0x00000000000000,
            0x00000000000000,
            0x80000000000000,
            0xfffffffffffffe,
            0xffffffffffffff,
            0xffffffffffffff,
            0x7fffffffffffff,
        ]),
        y: FieldElement::from_limbs([
            0x6079b4dfdd4a64,
            0x0c1e3ab470a1c8,
            0x44d73f48e5199b,
            0x50452714141818,
            0x4c74c393d5242c,
            0x24080526437050,
            0xd48d06c13078ca,
            0x8508de14f04286,
        ]),
        z: FieldElement::ONE,
        t: FieldElement::from_limbs([
            0xe3c816dc198105,
            0x62071833f4e093,
            0x4dde98e3421403,
            0xa319b57519c985,
            0x794be956382384,
            0xe1ddc2b86da60f,
            0x50e23d5682a9ff,
            0x6d3669e173c6a4,
        ]),
    };

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub(crate) fn is_identity(&self) -> Choice {
        self.x.is_zero() & self.y.ct_eq(&self.z)
    }

    #[inline]
    pub(crate) fn is_on_curve(&self) -> Choice {
        let xy = self.x.mul(&self.y);
        let zt = self.z.mul(&self.t);
        let yy = self.y.sqr();
        let xx = self.x.sqr();
        let zz = self.z.sqr();
        let tt = self.t.sqr();
        let lhs = yy.sub(&xx);
        let rhs = zz.sub(&tt.mul_u64(39082));
        xy.ct_eq(&zt) & lhs.ct_eq(&rhs)
    }

    #[cfg(feature = "alloc")]
    #[inline]
    pub(crate) fn ct_eq_projective(&self, other: &Self) -> Choice {
        self.x
            .mul(&other.z)
            .ct_eq(&other.x.mul(&self.z))
            & self.y.mul(&other.z).ct_eq(&other.y.mul(&self.z))
    }

    #[inline]
    pub(crate) fn neg(&self) -> Self {
        Self {
            x: self.x.neg(),
            y: self.y,
            z: self.z,
            t: self.t.neg(),
        }
    }

    #[inline]
    pub(crate) fn neg_inplace(&mut self) {
        self.x = self.x.neg();
        self.t = self.t.neg();
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub(crate) fn to_proj_niels(&self) -> ProjectiveNiels {
        ProjectiveNiels {
            y_plus_x: self.y.add(&self.x),
            y_minus_x: self.y.sub(&self.x),
            z2: self.z.double(),
            // 2 * d'\'' = -78164
            t2d: self.t.mul_neg_u64(78164),
        }
    }

    /// Complete doubling on `a = -1` twisted Edwards using only `(x, y, z)` (`4S`, zero `weak_reduce`).
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline(always))]
    pub(crate) fn dbl_completed(&self) -> CompletedPoint {
        let xx = self.x.sqr();
        let yy = self.y.sqr();
        let b = self.z.sqr().double_raw();
        let xy_sq = self.x.add_raw(&self.y).sqr();
        let xx_plus_yy = xx.add_raw(&yy);
        let e = xy_sq.sub_raw(&xx_plus_yy);
        let g = yy.sub_raw(&xx);
        let t_c = b.add_raw(&xx).sub_raw(&yy);
        CompletedPoint {
            x: e,
            y: xx_plus_yy,
            z: g,
            t: t_c,
        }
    }

    #[cfg(not(target_os = "solana"))]
    #[inline]
    pub(crate) fn dbl(&self) -> Self {
        self.dbl_completed().to_extended()
    }

    /// Mixed addition `self + rhs` (`3M` to `CompletedPoint`, zero `weak_reduce`).
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline(always))]
    pub(crate) fn add_affine_niels(&self, rhs: &AffineNiels) -> CompletedPoint {
        let a = self.y.sub_raw(&self.x).mul(&rhs.y_minus_x);
        let b = self.y.add_raw(&self.x).mul(&rhs.y_plus_x);
        let c = self.t.mul(&rhs.t2d);
        let d = self.z.double_raw();
        CompletedPoint {
            x: b.sub_raw(&a),
            y: b.add_raw(&a),
            z: d.add_raw(&c),
            t: d.sub_raw(&c),
        }
    }

    /// Mixed subtraction `self - rhs` (`3M` to `CompletedPoint`, zero `weak_reduce`).
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline(always))]
    pub(crate) fn sub_affine_niels(&self, rhs: &AffineNiels) -> CompletedPoint {
        let a = self.y.sub_raw(&self.x).mul(&rhs.y_plus_x);
        let b = self.y.add_raw(&self.x).mul(&rhs.y_minus_x);
        let c = self.t.mul(&rhs.t2d);
        let d = self.z.double_raw();
        CompletedPoint {
            x: b.sub_raw(&a),
            y: b.add_raw(&a),
            z: d.sub_raw(&c),
            t: d.add_raw(&c),
        }
    }

    /// Extended + ProjectiveNiels addition `self + rhs` (`4M` to `CompletedPoint`, zero `weak_reduce`).
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline(always))]
    pub(crate) fn add_proj_niels(&self, rhs: &ProjectiveNiels) -> CompletedPoint {
        let a = self.y.sub_raw(&self.x).mul(&rhs.y_minus_x);
        let b = self.y.add_raw(&self.x).mul(&rhs.y_plus_x);
        let c = self.t.mul(&rhs.t2d);
        let d = self.z.mul(&rhs.z2);
        CompletedPoint {
            x: b.sub_raw(&a),
            y: b.add_raw(&a),
            z: d.add_raw(&c),
            t: d.sub_raw(&c),
        }
    }

    /// Extended - ProjectiveNiels subtraction `self - rhs` (`4M` to `CompletedPoint`, zero `weak_reduce`).
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline(always))]
    pub(crate) fn sub_proj_niels(&self, rhs: &ProjectiveNiels) -> CompletedPoint {
        let a = self.y.sub_raw(&self.x).mul(&rhs.y_plus_x);
        let b = self.y.add_raw(&self.x).mul(&rhs.y_minus_x);
        let c = self.t.mul(&rhs.t2d);
        let d = self.z.mul(&rhs.z2);
        CompletedPoint {
            x: b.sub_raw(&a),
            y: b.add_raw(&a),
            z: d.sub_raw(&c),
            t: d.add_raw(&c),
        }
    }

    #[inline]
    pub(crate) fn add(&self, other: &Self) -> Self {
        let n = other.to_proj_niels();
        self.add_proj_niels(&n).to_extended()
    }

    #[inline]
    pub(crate) fn sub(&self, other: &Self) -> Self {
        let n = other.to_proj_niels();
        self.sub_proj_niels(&n).to_extended()
    }

    /// Dual 4-isogeny `psi_hat: E_{-1, -39082} -> E_{1, -39081}` (`psi_hat(psi(P)) = [4]P`).
    pub(crate) fn to_untwisted(&self) -> UntwistedPoint {
        let xx = self.x.sqr();
        let yy = self.y.sqr();
        let zz = self.z.sqr();
        let x_num = self.x.mul(&self.y).double_raw();
        let x_den = yy.add_raw(&xx);
        let y_num = yy.sub_raw(&xx);
        let y_den = zz.double_raw().add_raw(&xx).sub_raw(&yy);
        UntwistedPoint {
            x: x_num.mul(&y_den),
            y: y_num.mul(&x_den),
            z: x_den.mul(&y_den),
        }
    }

    #[inline]
    fn select_affine_niels(table: &[AffineNiels; 8], digit: i8) -> AffineNiels {
        let sign = ((digit as u8) >> 7) & 1;
        let mask = 0i16.wrapping_sub(sign as i16);
        let abs = (((digit as i16).wrapping_add(mask)) ^ mask) as u8;

        let mut acc = AffineNiels::IDENTITY;
        let mut k = 1u8;
        while k <= 8 {
            acc = AffineNiels::conditional_select(&acc, &table[(k - 1) as usize], abs.ct_eq(&k));
            k += 1;
        }
        acc.conditional_negate(Choice::from(sign));
        acc
    }

    #[cfg(not(target_os = "solana"))]
    #[inline]
    fn select_proj_niels(table: &[ProjectiveNiels; 8], digit: i8) -> ProjectiveNiels {
        let sign = ((digit as u8) >> 7) & 1;
        let mask = 0i16.wrapping_sub(sign as i16);
        let abs = (((digit as i16).wrapping_add(mask)) ^ mask) as u8;

        let mut acc = ProjectiveNiels::IDENTITY;
        let mut k = 1u8;
        while k <= 8 {
            acc =
                ProjectiveNiels::conditional_select(&acc, &table[(k - 1) as usize], abs.ct_eq(&k));
            k += 1;
        }
        acc.conditional_negate(Choice::from(sign));
        acc
    }

    /// Constant-time fixed-base scalar multiplication `s * BASEPOINT` using the 4-comb table.
    pub(crate) fn mul_base_ct(s: &Scalar) -> Self {
        let digits = s.to_radix_16();
        let mut acc = Self::IDENTITY;
        let mut i = 28usize;
        while i > 0 {
            i -= 1;
            if i < 27 {
                acc.dbl_completed().write_projective(&mut acc);
                acc.dbl_completed().write_projective(&mut acc);
                acc.dbl_completed().write_projective(&mut acc);
                acc.dbl_completed().write_extended(&mut acc);
            }
            let n0 = Self::select_affine_niels(&BASE_COMB_TABLES[0], digits[i]);
            acc.add_affine_niels(&n0).write_extended(&mut acc);
            let n1 = Self::select_affine_niels(&BASE_COMB_TABLES[1], digits[i + 28]);
            acc.add_affine_niels(&n1).write_extended(&mut acc);
            let n2 = Self::select_affine_niels(&BASE_COMB_TABLES[2], digits[i + 56]);
            acc.add_affine_niels(&n2).write_extended(&mut acc);
            let n3 = Self::select_affine_niels(&BASE_COMB_TABLES[3], digits[i + 84]);
            acc.add_affine_niels(&n3).write_extended(&mut acc);
        }
        acc
    }

    /// Constant-time variable-base scalar multiplication `s * self` using signed radix-16 window.
    #[cfg(not(target_os = "solana"))]
    pub(crate) fn mul_var_ct(&self, s: &Scalar) -> Self {
        let mut table = [ProjectiveNiels::IDENTITY; 8];
        let p1 = *self;
        table[0] = p1.to_proj_niels();
        let mut cur = p1;
        let mut k = 1usize;
        while k < 8 {
            cur = cur.add_proj_niels(&table[0]).to_extended();
            table[k] = cur.to_proj_niels();
            k += 1;
        }

        let digits = s.to_radix_16();
        let mut acc = Self::IDENTITY;
        let mut i = 112usize;
        while i > 0 {
            i -= 1;
            if i < 111 {
                acc.dbl_completed().write_projective(&mut acc);
                acc.dbl_completed().write_projective(&mut acc);
                acc.dbl_completed().write_projective(&mut acc);
                acc.dbl_completed().write_extended(&mut acc);
            }
            let n = Self::select_proj_niels(&table, digits[i]);
            acc.add_proj_niels(&n).write_extended(&mut acc);
        }
        acc
    }

    /// Stack-compact constant-time variable-base scalar mul on SBPFv3 (`< 800 B` frame).
    #[cfg(target_os = "solana")]
    #[inline(never)]
    pub(crate) fn mul_var_ct(&self, s: &Scalar) -> Self {
        let p_niels = self.to_proj_niels();
        let mut acc = Self::IDENTITY;
        let mut bit = 446usize;
        while bit > 0 {
            bit -= 1;
            acc.dbl_completed().write_extended(&mut acc);
            let set = Choice::from(((s.0[bit >> 6] >> (bit & 63)) & 1) as u8);
            let n = ProjectiveNiels::conditional_select(&ProjectiveNiels::IDENTITY, &p_niels, set);
            acc.add_proj_niels(&n).write_extended(&mut acc);
        }
        acc
    }

    /// Antipa half-size 223-bit 4-term Straus-Shamir verification check:
    /// returns `true` iff `w0 * B' + w1 * (2^223 B') + u * a_signed + v * r_signed == IDENTITY`.
    ///
    /// Cuts point doublings in half (`223` instead of `446`) for both host and SBPFv3!
    #[cfg(not(target_os = "solana"))]
    pub(crate) fn verify_quad_is_identity(
        w0: &[u64; 4],
        w1: &[u64; 4],
        u: &[u64; 4],
        v: &[u64; 4],
        a_signed: &Self,
        r_signed: &Self,
    ) -> bool {
        let build4 = |pt: &Self| -> [ProjectiveNiels; 4] {
            let d2 = pt.dbl().to_proj_niels();
            let mut cur = *pt;
            let n1 = cur.to_proj_niels();
            cur = cur.add_proj_niels(&d2).to_extended();
            let n3 = cur.to_proj_niels();
            cur = cur.add_proj_niels(&d2).to_extended();
            let n5 = cur.to_proj_niels();
            cur = cur.add_proj_niels(&d2).to_extended();
            let n7 = cur.to_proj_niels();
            [n1, n3, n5, n7]
        };
        let a_table = build4(a_signed);
        let r_table = build4(r_signed);

        let (w0_naf, w0_len) = pack_wnaf_223::<40>(w0, 6);
        let (w1_naf, w1_len) = pack_wnaf_223::<40>(w1, 6);
        let (u_naf, u_len) = pack_wnaf_223::<58>(u, 4);
        let (v_naf, v_len) = pack_wnaf_223::<58>(v, 4);

        let mut acc = Self::IDENTITY;
        quad_straus_core(
            &w0_naf[..w0_len],
            &w1_naf[..w1_len],
            &u_naf[..u_len],
            &v_naf[..v_len],
            &a_table,
            &r_table,
            &mut acc,
        );
        bool::from(acc.is_identity())
    }

    /// Stack-bounded SBPFv3 Antipa 223-bit 4-term Straus-Shamir check (`< 1,024 B` per frame).
    #[cfg(target_os = "solana")]
    #[inline(never)]
    pub(crate) fn verify_quad_is_identity(
        w0: &[u64; 4],
        w1: &[u64; 4],
        u: &[u64; 4],
        v: &[u64; 4],
        a_signed: &Self,
        r_signed: &Self,
    ) -> bool {
        let mut a_table = [ProjectiveNiels::IDENTITY; 2];
        build_table2(a_signed, &mut a_table);
        verify_quad_sbf_with_a(w0, w1, u, v, &a_table, r_signed)
    }
}

/// Width-3 odd-multiple table `[P, 3P]` (projective Niels), shared by the SBPFv3 one-shot
/// verifier and the resumable [`crate::ed448::Ed448VerifyCursor`].
#[cfg_attr(target_os = "solana", inline(never))]
pub(crate) fn build_table2(pt: &TwistedPoint, table: &mut [ProjectiveNiels; 2]) {
    table[0] = pt.to_proj_niels();
    let mut tmp = TwistedPoint::IDENTITY;
    pt.dbl_completed().write_extended(&mut tmp);
    let c3 = tmp.add_proj_niels(&table[0]);
    c3.write_extended(&mut tmp);
    table[1] = tmp.to_proj_niels();
}

#[cfg(target_os = "solana")]
#[inline(never)]
fn verify_quad_sbf_with_a(
    w0: &[u64; 4],
    w1: &[u64; 4],
    u: &[u64; 4],
    v: &[u64; 4],
    a_table: &[ProjectiveNiels; 2],
    r_signed: &TwistedPoint,
) -> bool {
    let mut r_table = [ProjectiveNiels::IDENTITY; 2];
    build_table2(r_signed, &mut r_table);
    verify_quad_sbf_pack_wnaf(w0, w1, u, v, a_table, &r_table)
}

#[cfg(target_os = "solana")]
#[inline(never)]
fn verify_quad_sbf_pack_wnaf(
    w0: &[u64; 4],
    w1: &[u64; 4],
    u: &[u64; 4],
    v: &[u64; 4],
    a_table: &[ProjectiveNiels; 2],
    r_table: &[ProjectiveNiels; 2],
) -> bool {
    let (w0_naf, w0_len) = pack_wnaf_223::<40>(w0, 6);
    let (w1_naf, w1_len) = pack_wnaf_223::<40>(w1, 6);
    let (u_naf, u_len) = pack_wnaf_223::<76>(u, 3);
    let (v_naf, v_len) = pack_wnaf_223::<76>(v, 3);
    verify_quad_sbf_eval(
        &w0_naf[..w0_len],
        &w1_naf[..w1_len],
        &u_naf[..u_len],
        &v_naf[..v_len],
        a_table,
        r_table,
    )
}

#[cfg(target_os = "solana")]
#[inline(never)]
fn verify_quad_sbf_eval(
    w0_naf: &[u16],
    w1_naf: &[u16],
    u_naf: &[u16],
    v_naf: &[u16],
    a_table: &[ProjectiveNiels; 2],
    r_table: &[ProjectiveNiels; 2],
) -> bool {
    let mut acc = TwistedPoint::IDENTITY;
    quad_straus_core(w0_naf, w1_naf, u_naf, v_naf, a_table, r_table, &mut acc);
    bool::from(acc.is_identity())
}

/// Pack non-zero signed wNAF digits of a 223-bit integer (`[u64; 4]`) into compact `u16` entries:
/// `(bit_pos << 7) | (is_neg << 6) | ((|digit| >> 1) & 0x3f)` (`bit_pos` in `0..=223`).
#[cfg_attr(target_os = "solana", inline(never))]
pub(crate) fn pack_wnaf_223<const CAP: usize>(scalar: &[u64; 4], width: u32) -> ([u16; CAP], usize) {
    let mut out = [0u16; CAP];
    let mut len = 0usize;
    let mut k = *scalar;
    let window_mask = (1u64 << width) - 1;
    let half = 1i16 << (width - 1);
    let full = 1i16 << width;

    let mut pos = 0usize;
    while pos < 224 {
        if (k[0] & 1) == 1 {
            let w = (k[0] & window_mask) as i16;
            let digit = if w >= half { w - full } else { w };
            let (is_neg, abs_half) = if digit < 0 {
                (1u16, ((-digit) >> 1) as u16)
            } else {
                (0u16, (digit >> 1) as u16)
            };
            out[len] = ((pos as u16) << 7) | (is_neg << 6) | (abs_half & 0x3f);
            len += 1;

            if digit > 0 {
                let mut borrow = digit as u64;
                let mut idx = 0;
                while borrow != 0 && idx < 4 {
                    let (v, b) = k[idx].overflowing_sub(borrow);
                    k[idx] = v;
                    borrow = b as u64;
                    idx += 1;
                }
            } else {
                let mut carry = (-digit) as u64;
                let mut idx = 0;
                while carry != 0 && idx < 4 {
                    let (v, c) = k[idx].overflowing_add(carry);
                    k[idx] = v;
                    carry = c as u64;
                    idx += 1;
                }
            }
        }
        k[0] = (k[0] >> 1) | (k[1] << 63);
        k[1] = (k[1] >> 1) | (k[2] << 63);
        k[2] = (k[2] >> 1) | (k[3] << 63);
        k[3] >>= 1;
        pos += 1;
    }
    (out, len)
}

/// Resumable position inside the 4-term Straus-Shamir evaluation: the current bit, the number of
/// unconsumed wNAF entries per term (`i0, i1, iu, iv`), and whether the accumulator has started.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct StrausPos {
    pub(crate) bit: u16,
    pub(crate) i0: u8,
    pub(crate) i1: u8,
    pub(crate) iu: u8,
    pub(crate) iv: u8,
    pub(crate) started: bool,
    pub(crate) done: bool,
}

impl StrausPos {
    /// Starting position for the given packed wNAF lists (top bit = highest digit position).
    pub(crate) fn start(w0_naf: &[u16], w1_naf: &[u16], u_naf: &[u16], v_naf: &[u16]) -> Self {
        let top = |naf: &[u16]| naf.last().map(|e| e >> 7).unwrap_or(0);
        let mut bit = top(w0_naf);
        bit = bit.max(top(w1_naf));
        bit = bit.max(top(u_naf));
        bit = bit.max(top(v_naf));
        Self {
            bit,
            i0: w0_naf.len() as u8,
            i1: w1_naf.len() as u8,
            iu: u_naf.len() as u8,
            iv: v_naf.len() as u8,
            started: false,
            done: w0_naf.is_empty() && w1_naf.is_empty() && u_naf.is_empty() && v_naf.is_empty(),
        }
    }
}

#[cfg_attr(target_os = "solana", inline(never))]
fn quad_straus_core(
    w0_naf: &[u16],
    w1_naf: &[u16],
    u_naf: &[u16],
    v_naf: &[u16],
    a_table: &[ProjectiveNiels],
    r_table: &[ProjectiveNiels],
    acc: &mut TwistedPoint,
) {
    *acc = TwistedPoint::IDENTITY;
    let mut pos = StrausPos::start(w0_naf, w1_naf, u_naf, v_naf);
    quad_straus_resume(
        w0_naf,
        w1_naf,
        u_naf,
        v_naf,
        a_table,
        r_table,
        acc,
        &mut pos,
        u32::MAX,
    );
}

/// Run at most `max_bits` bit-iterations of the 4-term Straus-Shamir loop from `pos`, updating
/// `acc` and `pos` in place. Returns the number of bit-iterations executed. Between calls the
/// accumulator may be left in projective-only form (`T` stale): every iteration after the first
/// begins with a doubling, which reads only `(X, Y, Z)`, so resuming is exact.
#[cfg_attr(target_os = "solana", inline(never))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn quad_straus_resume(
    w0_naf: &[u16],
    w1_naf: &[u16],
    u_naf: &[u16],
    v_naf: &[u16],
    a_table: &[ProjectiveNiels],
    r_table: &[ProjectiveNiels],
    acc: &mut TwistedPoint,
    pos: &mut StrausPos,
    max_bits: u32,
) -> u32 {
    let mut i0 = pos.i0 as usize;
    let mut i1 = pos.i1 as usize;
    let mut iu = pos.iu as usize;
    let mut iv = pos.iv as usize;
    let mut bit = pos.bit as usize;
    let mut started = pos.started;
    let mut ran = 0u32;

    while !pos.done && ran < max_bits {
        let h0 = i0 > 0 && ((w0_naf[i0 - 1] >> 7) as usize) == bit;
        let h1 = i1 > 0 && ((w1_naf[i1 - 1] >> 7) as usize) == bit;
        let hu = iu > 0 && ((u_naf[iu - 1] >> 7) as usize) == bit;
        let hv = iv > 0 && ((v_naf[iv - 1] >> 7) as usize) == bit;
        let any = h0 || h1 || hu || hv;

        if started {
            let dbl_c = acc.dbl_completed();
            if any || bit == 0 {
                dbl_c.write_extended(acc);
            } else {
                dbl_c.write_projective(acc);
            }
        }

        if h0 {
            i0 -= 1;
            let entry = w0_naf[i0];
            let idx = (entry & 0x3f) as usize;
            let neg = ((entry >> 6) & 1) != 0;
            let niels = &VERIFY_BASE_ODD_TABLE[idx];
            let c = if neg {
                acc.sub_affine_niels(niels)
            } else {
                acc.add_affine_niels(niels)
            };
            if h1 || hu || hv || bit == 0 {
                c.write_extended(acc);
            } else {
                c.write_projective(acc);
            }
            started = true;
        }

        if h1 {
            i1 -= 1;
            let entry = w1_naf[i1];
            let idx = (entry & 0x3f) as usize;
            let neg = ((entry >> 6) & 1) != 0;
            let niels = &VERIFY_BASE_HI_ODD_TABLE[idx];
            let c = if neg {
                acc.sub_affine_niels(niels)
            } else {
                acc.add_affine_niels(niels)
            };
            if hu || hv || bit == 0 {
                c.write_extended(acc);
            } else {
                c.write_projective(acc);
            }
            started = true;
        }

        if hu {
            iu -= 1;
            let entry = u_naf[iu];
            let idx = (entry & 0x3f) as usize;
            let neg = ((entry >> 6) & 1) != 0;
            let niels = &a_table[idx];
            let c = if neg {
                acc.sub_proj_niels(niels)
            } else {
                acc.add_proj_niels(niels)
            };
            if hv || bit == 0 {
                c.write_extended(acc);
            } else {
                c.write_projective(acc);
            }
            started = true;
        }

        if hv {
            iv -= 1;
            let entry = v_naf[iv];
            let idx = (entry & 0x3f) as usize;
            let neg = ((entry >> 6) & 1) != 0;
            let niels = &r_table[idx];
            let c = if neg {
                acc.sub_proj_niels(niels)
            } else {
                acc.add_proj_niels(niels)
            };
            if bit == 0 {
                c.write_extended(acc);
            } else {
                c.write_projective(acc);
            }
            started = true;
        }

        ran += 1;
        if bit == 0 {
            pos.done = true;
        } else {
            bit -= 1;
        }
    }

    pos.i0 = i0 as u8;
    pos.i1 = i1 as u8;
    pos.iu = iu as u8;
    pos.iv = iv as u8;
    pos.bit = bit as u16;
    pos.started = started;
    ran
}
