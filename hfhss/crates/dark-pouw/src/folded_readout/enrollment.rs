// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Direct enrollment of bounded effective weights, following
//! `Hfhss.FoldedReadout.Direct`. No assumption about a trit decomposition.

use super::{
    challenge, column, digest, opening, point, radix, release_id, Scalar, Verifier, OFFSET,
};

const DOMAIN: &[u8] = b"epoch27/readout-enrollment/byte-difference/v1";

/// An independently selected matrix whose entries have been checked to admit
/// signed lifts in [-255,255]. The check concerns the effective coefficients.
/// It says nothing about how the holder produced or trained those weights.
pub struct RegisteredReadout {
    pin: [u8; 32],
    rows: Vec<[u8; 32]>,
    width: usize,
}

// Bind the release and the complete bit commitment before either projection.
// This transcript is distinct from readout even when packet lengths coincide.
fn projections(
    pin: &[u8; 32],
    n: usize,
    width: usize,
    a: &[u8],
) -> ([u8; 64], Vec<Scalar>, Vec<Scalar>) {
    let ctx = digest(
        DOMAIN,
        &[
            pin,
            Scalar::from(n as u64).as_bytes(),
            Scalar::from(width as u64).as_bytes(),
            a,
        ],
    );
    let mix = |label: &[u8], count: usize| {
        (0..count)
            .map(|i| challenge(&[DOMAIN, label, &ctx, Scalar::from(i as u64).as_bytes()]))
            .collect()
    };
    (ctx, mix(b"row", n), mix(b"column", width))
}

// Each row-major entry is a positive byte minus a negative byte. The two
// little-endian words need not be disjoint. E.g. 137 - 137 is a legal zero.
fn coefficients(alpha: &[Scalar], beta: &[Scalar]) -> Vec<Scalar> {
    let m = (16 * alpha.len() * beta.len()).next_power_of_two();
    let mut f = Vec::with_capacity(m);
    for a in alpha {
        for b in beta {
            let t = a * b;
            radix(&mut f, t, 8);
            radix(&mut f, -t, 8);
        }
    }
    f.resize(m, Scalar::ZERO);
    f
}

#[cfg(test)]
pub(super) fn query(
    pin: &[u8; 32],
    n: usize,
    width: usize,
    a: &[u8],
) -> ([u8; 64], Vec<Scalar>, Vec<Scalar>, Vec<Scalar>) {
    let (ctx, alpha, beta) = projections(pin, n, width, a);
    let f = coefficients(&alpha, &beta);
    (ctx, alpha, beta, f)
}

impl RegisteredReadout {
    /// Size of the one-time enrollment proof for an admissible readout shape.
    pub fn proof_len(rows: usize, width: usize) -> Option<usize> {
        if rows == 0 || width == 0 || width > ((OFFSET - 1) / (511 * 255)) as usize {
            return None;
        }
        let m = rows
            .checked_mul(width)?
            .checked_mul(16)?
            .checked_next_power_of_two()?;
        Some(32 * (13 + 2 * (m.ilog2() + width.next_power_of_two().ilog2()) as usize))
    }

    /// Check once against a release ID selected independently of the provider's
    /// proof. Only the pin, compressed rows and width are retained by the result.
    /// The verifier's reusable generator cache may be dropped after enrollment.
    pub fn register(
        verifier: &mut Verifier,
        expected_pin: &[u8; 32],
        rows: &[[u8; 32]],
        width: usize,
        proof: &[u8],
    ) -> Option<Self> {
        if proof.len() != Self::proof_len(rows.len(), width)?
            || release_id(rows, width) != *expected_pin
        {
            return None;
        }
        let (a, rest) = proof.split_at(32);
        let commitment = point(a)?;
        let (packet, ipa) =
            rest.split_at(32 * (7 + 2 * width.next_power_of_two().ilog2() as usize));
        let (ctx, alpha, beta) = projections(expected_pin, rows.len(), width, a);
        verifier
            .columns
            .extend((verifier.columns.len()..width).map(column));
        if !opening::verify_opening(
            expected_pin,
            &ctx,
            rows,
            &alpha,
            &beta,
            packet,
            &verifier.columns[..width],
        ) {
            return None;
        }
        // Delay work linear in the entire matrix until the independently
        // pinned opening has passed. This equation has no affine offset.
        let f = coefficients(&alpha, &beta);
        if !verifier.verify_bits(commitment, &ctx, packet, Scalar::ZERO, &f, ipa)? {
            return None;
        }
        Some(Self {
            pin: *expected_pin,
            rows: rows.to_vec(),
            width,
        })
    }

    /// Verify the ordinary readout packet on exactly this enrolled matrix.
    /// The application still supplies the expected job and public inputs.
    pub fn verify_bound(
        &self,
        verifier: &mut Verifier,
        job: &[u8],
        xs: &[Vec<i16>],
        winners: &[usize],
        proof: &[u8],
    ) -> bool {
        xs.first().is_some_and(|x| x.len() == self.width)
            && verifier.verify(&self.pin, job, &self.rows, xs, winners, proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::folded_readout::dot;

    #[test]
    fn byte_difference_projection_matches_independent_integer_calculation() {
        // Matrix [-255, 255, 0; 1, -1, -11]. Include redundant encodings
        // and set every padding bit to one to check the zero coefficients.
        let words = [0u8, 255, 255, 0, 137, 137, 9, 8, 0, 1, 73, 84];
        let mut bits: Vec<_> = words
            .into_iter()
            .flat_map(|v| (0..8).map(move |i| Scalar::from((v >> i) & 1)))
            .collect();
        bits.resize(128, Scalar::ONE);
        let (_, _, _, f) = query(&[1; 32], 2, 3, &[2; 32]);
        // Independent SHA-512 and bigint sum of the six signed entries
        // multiplied by their row and column projection factors.
        assert_eq!(
            dot(&bits, &f).to_bytes(),
            [
                207, 122, 190, 10, 112, 214, 16, 210, 44, 62, 181, 20, 172, 142, 118, 72, 184, 203,
                149, 39, 50, 96, 89, 79, 95, 203, 14, 171, 205, 38, 87, 4,
            ]
        );
    }

    #[test]
    fn enrollment_rejects_unusable_shapes_and_unpinned_rows_before_expansion() {
        assert_eq!(RegisteredReadout::proof_len(3, 5120), Some(2400));
        assert_eq!(RegisteredReadout::proof_len(3, 5), Some(1120));
        for (n, d) in [(0, 1), (1, 0), (1, 16481), (usize::MAX, 5120)] {
            assert_eq!(RegisteredReadout::proof_len(n, d), None);
        }
        let mut v = Verifier::default();
        let rows = [[0; 32]; 3];
        let pin = release_id(&rows, 5);
        assert!(RegisteredReadout::register(&mut v, &pin, &rows, 5, &[0; 1119]).is_none());
        assert!(RegisteredReadout::register(&mut v, &pin, &rows, 5, &[0; 1121]).is_none());
        assert!(RegisteredReadout::register(&mut v, &[0; 32], &rows, 5, &[0; 1120]).is_none());
        assert!(v.columns.is_empty() && v.g.is_empty() && v.j.is_empty());
    }
}
