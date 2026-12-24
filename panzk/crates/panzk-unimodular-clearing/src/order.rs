// SPDX-License-Identifier: AGPL-3.0-or-later
//! An order as a committee holds it before a batch is opened: its fields, masked and packed into one element of a Mersenne prime
//! field, whose shares its members have.

use crate::ClearingError;

/// A prime field of order `2^k - 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MersenneField {
    pub p: u32,
}

impl MersenneField {
    pub const UNIT_P: u32 = 8_191; // 2^13 - 1
    pub const BLOCK_P: u32 = 524_287; // 2^19 - 1

    pub fn new(p: u32) -> Result<Self, ClearingError> {
        if !matches!(p, 7 | 31 | 127 | Self::UNIT_P | Self::BLOCK_P) {
            return Err(ClearingError::InvalidFieldElement);
        }
        Ok(Self { p })
    }

    pub const fn room_bits(self) -> u32 {
        self.p.ilog2()
    }

    pub const fn add(self, a: u32, b: u32) -> u32 {
        let s = a + b;
        if s >= self.p { s - self.p } else { s }
    }

    pub const fn sub(self, a: u32, b: u32) -> u32 {
        if a >= b { a - b } else { a + self.p - b }
    }

    pub const fn mul(self, a: u32, b: u32) -> u32 {
        ((a as u64 * b as u64) % (self.p as u64)) as u32
    }

    pub fn pow(self, mut base: u32, mut exp: u32) -> u32 {
        let mut acc = 1u32;
        base %= self.p;
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    pub fn inv(self, x: u32) -> Result<u32, ClearingError> {
        if x == 0 || x >= self.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        Ok(self.pow(x, self.p - 2))
    }

    /// Evaluate polynomial `coeffs[0] + coeffs[1] * x + ... + coeffs[d] * x^d mod P` via Horner's rule.
    pub fn eval_poly(self, coeffs: &[u32], x: u32) -> Result<u32, ClearingError> {
        if x >= self.p || coeffs.iter().any(|&c| c >= self.p) {
            return Err(ClearingError::InvalidFieldElement);
        }
        let mut acc = 0u32;
        for &c in coeffs.iter().rev() {
            acc = self.add(self.mul(acc, x), c);
        }
        Ok(acc)
    }

    /// Reconstruct `Phi(0)` from `>= d + 1` distinct points `(alpha_j, y_j)` via Lagrange interpolation.
    pub fn interpolate_at_zero(self, points: &[(u32, u32)]) -> Result<u32, ClearingError> {
        if points.is_empty() {
            return Err(ClearingError::InvalidFieldElement);
        }
        let mut acc = 0u32;
        for (i, &(xi, yi)) in points.iter().enumerate() {
            if xi == 0 || xi >= self.p || yi >= self.p {
                return Err(ClearingError::InvalidFieldElement);
            }
            let mut num = 1u32;
            let mut den = 1u32;
            for (j, &(xj, _)) in points.iter().enumerate() {
                if i != j {
                    if xi == xj || xj >= self.p {
                        return Err(ClearingError::InvalidFieldElement);
                    }
                    // (0 - x_j) / (x_i - x_j)
                    num = self.mul(num, self.sub(0, xj));
                    den = self.mul(den, self.sub(xi, xj));
                }
            }
            let li0 = self.mul(num, self.inv(den)?);
            acc = self.add(acc, self.mul(yi, li0));
        }
        Ok(acc)
    }
}

/// Order digit decomposition and packing parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderShape {
    pub price_bits: u32,
    pub digit_bits: u32,
    pub qty_bits: usize,
    pub field: MersenneField,
}

impl OrderShape {
    pub fn unit_256() -> Self {
        Self {
            price_bits: 8,
            digit_bits: 2,
            qty_bits: 0,
            field: MersenneField {
                p: MersenneField::UNIT_P,
            },
        }
    }

    pub fn block_256_q8() -> Self {
        Self {
            price_bits: 8,
            digit_bits: 2,
            qty_bits: 8,
            field: MersenneField {
                p: MersenneField::BLOCK_P,
            },
        }
    }

    /// Structural bounds every other method relies on: a supported Mersenne field, non-zero
    /// digit width, shift-safe bit counts (`qty_bits < 64`, `price_bits <= 32`, `digit_bits <= 31`),
    /// and an order that packs into one field element.
    pub fn validate(&self) -> Result<(), ClearingError> {
        MersenneField::new(self.field.p)?;
        if self.price_bits == 0
            || self.price_bits > 32
            || self.digit_bits == 0
            || self.digit_bits > 31
            || self.qty_bits >= 64
            || self.order_bits() > self.field.room_bits() as usize
        {
            return Err(ClearingError::InvalidMarketConfig);
        }
        Ok(())
    }

    /// `2^qty_bits - 1` lots (`1` in unit mode), saturating at `u64::MAX` for `qty_bits >= 64`.
    pub fn max_quantity(&self) -> u64 {
        if self.qty_bits == 0 {
            1
        } else {
            u32::try_from(self.qty_bits)
                .ok()
                .and_then(|bits| 1u64.checked_shl(bits))
                .map_or(u64::MAX, |top| top - 1)
        }
    }

    /// Big-endian price digit widths; empty for the invalid `digit_bits == 0`.
    pub fn digit_widths(&self) -> Vec<u32> {
        let mut rem = self.price_bits;
        let mut out = Vec::new();
        while rem > 0 && self.digit_bits > 0 {
            let w = rem.min(self.digit_bits);
            out.push(w);
            rem -= w;
        }
        out
    }

    pub fn order_bits(&self) -> usize {
        self.price_bits as usize + 1 + self.qty_bits
    }

    pub fn payload_len(&self) -> usize {
        self.order_bits().div_ceil(8)
    }

    /// Bit offsets `(element_index, bit_shift)` packing `(digits, side, qty_bits)` into `GF(P)`.
    /// In both `unit_256` (`room = 12 >= 9`) and `block_256_q8` (`room = 18 >= 17`), all fields
    /// pack cleanly into a single `GF(P)` element (`element_index == 0`).
    pub fn packing_offsets(&self) -> Result<Vec<u32>, ClearingError> {
        self.validate()?;
        let mut used = 0u32;
        let mut offsets = Vec::new();
        for w in self
            .digit_widths()
            .into_iter()
            .chain(std::iter::repeat_n(1u32, 1 + self.qty_bits))
        {
            offsets.push(used);
            used += w;
        }
        Ok(offsets)
    }

    /// Pack `(digits, side, qty_bits)` into a single `GF(P)` element `Phi_0(0)`.
    pub fn pack_fields(&self, fields: &MaskedOrderFields) -> Result<u32, ClearingError> {
        self.validate()?;
        let widths = self.digit_widths();
        if fields.digits.len() != widths.len()
            || fields.side > 1
            || fields.qty_bits.len() != self.qty_bits
        {
            return Err(ClearingError::InvalidEncoding);
        }
        let offsets = self.packing_offsets()?;
        let mut acc = 0u32;
        for ((&d, &w), &shift) in fields.digits.iter().zip(&widths).zip(&offsets) {
            if d >= (1u32 << w) {
                return Err(ClearingError::InvalidEncoding);
            }
            acc |= d << shift;
        }
        let side_shift = offsets[widths.len()];
        acc |= fields.side << side_shift;
        for (i, &qb) in fields.qty_bits.iter().enumerate() {
            if qb > 1 {
                return Err(ClearingError::InvalidEncoding);
            }
            acc |= qb << offsets[widths.len() + 1 + i];
        }
        if acc >= self.field.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        Ok(acc)
    }

    /// Unpack `Phi_0(0)` into `(rho_digits, beta_side, r_qty_bits)`, rejecting any nonzero spare bits!
    pub fn unpack_fields(&self, packed: u32) -> Result<MaskedOrderFields, ClearingError> {
        self.validate()?;
        if packed >= self.field.p {
            return Err(ClearingError::InvalidFieldElement);
        }
        let total_bits = self.order_bits() as u32;
        if (packed >> total_bits) != 0 {
            return Err(ClearingError::InvalidEncoding);
        }
        let widths = self.digit_widths();
        let offsets = self.packing_offsets()?;
        let digits: Vec<u32> = widths
            .iter()
            .zip(&offsets)
            .map(|(&w, &shift)| (packed >> shift) & ((1u32 << w) - 1))
            .collect();
        let side = (packed >> offsets[widths.len()]) & 1;
        let qty_bits: Vec<u32> = (0..self.qty_bits)
            .map(|i| (packed >> offsets[widths.len() + 1 + i]) & 1)
            .collect();
        Ok(MaskedOrderFields {
            digits,
            side,
            qty_bits,
        })
    }
}

/// Decomposed order, random mask, or masked difference `Delta_o`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskedOrderFields {
    pub digits: Vec<u32>,
    pub side: u32,
    pub qty_bits: Vec<u32>,
}

impl MaskedOrderFields {
    pub fn from_order(
        shape: &OrderShape,
        limit_level: u64,
        side_sell: bool,
        quantity: u64,
    ) -> Result<Self, ClearingError> {
        shape.validate()?;
        if limit_level >= (1u64 << shape.price_bits) {
            return Err(ClearingError::InvalidEncoding);
        }
        if shape.qty_bits == 0 {
            if quantity != 1 {
                return Err(ClearingError::InvalidEncoding);
            }
        } else if quantity > shape.max_quantity() {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut left = shape.price_bits;
        let digits = shape
            .digit_widths()
            .into_iter()
            .map(|w| {
                left -= w;
                ((limit_level >> left) as u32) & ((1u32 << w) - 1)
            })
            .collect();
        let qty_bits = (0..shape.qty_bits)
            .map(|i| ((quantity >> i) & 1) as u32)
            .collect();
        Ok(Self {
            digits,
            side: u32::from(side_sell),
            qty_bits,
        })
    }

    /// Compute `Delta_o = order.minus(shape, random_mask)`.
    pub fn minus(&self, shape: &OrderShape, mask: &Self) -> Self {
        let digits = self
            .digits
            .iter()
            .zip(&mask.digits)
            .zip(shape.digit_widths())
            .map(|((&a, &b), w)| a.wrapping_sub(b) & ((1u32 << w) - 1))
            .collect();
        let qty_bits = self
            .qty_bits
            .iter()
            .zip(&mask.qty_bits)
            .map(|(&a, &b)| a ^ b)
            .collect();
        Self {
            digits,
            side: self.side ^ mask.side,
            qty_bits,
        }
    }

    /// Reconstruct `(limit_level, quantity, side_sell)` from `(Delta_o, random_mask)`:
    /// `L_d = (Delta_d + rho_d) mod 2^{w_d}`, `varsigma = Delta_side ^ beta`, `q_i = Delta_{q,i} ^ r_i`.
    pub fn invert_with_mask(
        &self,
        shape: &OrderShape,
        mask: &Self,
    ) -> Result<(u64, u64, bool), ClearingError> {
        shape.validate()?;
        let widths = shape.digit_widths();
        if self.digits.len() != widths.len()
            || mask.digits.len() != widths.len()
            || self.side > 1
            || mask.side > 1
            || self.qty_bits.len() != shape.qty_bits
            || mask.qty_bits.len() != shape.qty_bits
        {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut limit_level = 0u64;
        for ((&del, &rho), w) in self.digits.iter().zip(&mask.digits).zip(widths) {
            if del >= (1u32 << w) || rho >= (1u32 << w) {
                return Err(ClearingError::InvalidEncoding);
            }
            let digit = (del + rho) & ((1u32 << w) - 1);
            limit_level = (limit_level << w) | u64::from(digit);
        }
        let side_sell = (self.side ^ mask.side) == 1;
        let quantity = if shape.qty_bits == 0 {
            1u64
        } else {
            let mut q = 0u64;
            for (i, (&dq, &rq)) in self.qty_bits.iter().zip(&mask.qty_bits).enumerate() {
                if dq > 1 || rq > 1 {
                    return Err(ClearingError::InvalidEncoding);
                }
                q |= u64::from(dq ^ rq) << i;
            }
            q
        };
        Ok((limit_level, quantity, side_sell))
    }

    pub fn encode(&self, shape: &OrderShape) -> Result<Vec<u8>, ClearingError> {
        shape.validate()?;
        let widths = shape.digit_widths();
        if self.digits.len() != widths.len()
            || self.side > 1
            || self.qty_bits.len() != shape.qty_bits
        {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut out = vec![0u8; shape.payload_len()];
        let mut bit_at = 0usize;
        let pairs = self
            .digits
            .iter()
            .copied()
            .zip(widths)
            .chain(std::iter::once((self.side, 1)))
            .chain(self.qty_bits.iter().copied().map(|b| (b, 1)));
        for (val, width) in pairs {
            if val >= (1u32 << width) {
                return Err(ClearingError::InvalidEncoding);
            }
            for b in 0..width {
                out[bit_at / 8] |= (((val >> b) & 1) as u8) << (bit_at % 8);
                bit_at += 1;
            }
        }
        Ok(out)
    }

    /// Strict decoding: rejects wrong byte length OR any nonzero spare high bits.
    pub fn decode(shape: &OrderShape, bytes: &[u8]) -> Result<Self, ClearingError> {
        shape.validate()?;
        if bytes.len() != shape.payload_len() {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut bit_at = 0usize;
        let mut read_bits = |w: u32| -> u32 {
            let mut v = 0u32;
            for b in 0..w {
                let bit = (bytes[bit_at / 8] >> (bit_at % 8)) & 1;
                v |= u32::from(bit) << b;
                bit_at += 1;
            }
            v
        };
        let digits: Vec<u32> = shape.digit_widths().into_iter().map(&mut read_bits).collect();
        let side = read_bits(1);
        let qty_bits: Vec<u32> = (0..shape.qty_bits).map(|_| read_bits(1)).collect();
        let decoded = Self {
            digits,
            side,
            qty_bits,
        };
        if decoded.encode(shape)?.as_slice() != bytes {
            return Err(ClearingError::InvalidEncoding);
        }
        Ok(decoded)
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    /// Shapes whose bit counts would overflow a shift, loop for ever, or name a field that is not supported.
    #[test]
    fn a_shape_that_cannot_be_packed_is_refused() {
        let good = OrderShape::block_256_q8();
        assert!(good.validate().is_ok() && OrderShape::unit_256().validate().is_ok());
        for shape in [
            OrderShape { qty_bits: 64, ..good },
            OrderShape { qty_bits: usize::MAX, ..good },
            OrderShape { qty_bits: 11, ..good },
            OrderShape { digit_bits: 0, ..good },
            OrderShape { digit_bits: 32, ..good },
            OrderShape { price_bits: 0, ..good },
            OrderShape { price_bits: 64, ..good },
        ] {
            assert_eq!(shape.validate(), Err(ClearingError::InvalidMarketConfig), "{shape:?}");
            assert!(shape.packing_offsets().is_err() && shape.unpack_fields(0).is_err());
            assert!(MaskedOrderFields::from_order(&shape, 1, false, 1).is_err());
            assert!(MaskedOrderFields::decode(&shape, &[0, 0, 0]).is_err());
        }
        assert_eq!(OrderShape { qty_bits: 64, ..good }.max_quantity(), u64::MAX);
        let composite = OrderShape { field: MersenneField { p: 8_190 }, ..good };
        assert_eq!(composite.validate(), Err(ClearingError::InvalidFieldElement));
    }

    /// Every masked order comes back under its mask, and bytes with a spare bit are none.
    #[test]
    fn a_masked_order_comes_back_under_its_mask() {
        let s = OrderShape::block_256_q8();
        for (i, (limit, sell, lots)) in [(0, false, 0), (255, true, 255), (77, false, 13), (128, true, 1)].into_iter().enumerate() {
            let mask = s.unpack_fields((i as u32 * 40_503 + 7) & ((1 << 17) - 1)).unwrap();
            assert_eq!(s.unpack_fields(s.pack_fields(&mask).unwrap()).unwrap(), mask);
            let bytes = MaskedOrderFields::from_order(&s, limit, sell, lots).unwrap().minus(&s, &mask).encode(&s).unwrap();
            assert_eq!(MaskedOrderFields::decode(&s, &bytes).unwrap().invert_with_mask(&s, &mask).unwrap(), (limit, lots, sell));
            let spare = [bytes[0], bytes[1], bytes[2] | 0x80];
            assert_eq!(MaskedOrderFields::decode(&s, &spare), Err(ClearingError::InvalidEncoding));
        }
        assert!(s.unpack_fields(1 << 17).is_err());
    }
}
