//! Public Boolean suffixes in a batch of MLE claims select table slots.
//! For slot j, the monomial contribution is the sum of coefficient blocks
//! indexed by submasks of j. A subset zeta transform shares those sums
//! across claims, even when their non-Boolean coordinates differ.
//!
//! Applied only to the unblinded prefix of the round-zero polynomial.
//! The padded variables of every application claim are zero. The independent
//! out-of-domain points still use the full polynomial including blinders.

use super::{Ext5, Fp, mono_entries, residue};

pub(super) struct Selectors {
    cells: Vec<Fp>,
    free: usize,
    end: usize,
}

impl Selectors {
    pub(super) fn prepare(coeffs: &[Fp], k: usize, claims: &[(Vec<Ext5>, Ext5)]) -> Option<Self> {
        let (free, end) = plan(k, claims)?;
        let count = 1 << end;
        let mut cells = Vec::new();
        cells.try_reserve_exact(count).ok()?;
        cells.extend_from_slice(&coeffs[..count]);
        for bit in free..end {
            for block in cells.chunks_exact_mut(2 << bit) {
                let (lo, hi) = block.split_at_mut(1 << bit);
                for (a, b) in lo.iter().zip(hi) {
                    *b += *a;
                }
            }
        }
        Some(Self { cells, free, end })
    }

    pub(super) fn residue(&self, point: &[Ext5], k: usize) -> Vec<Ext5> {
        let slot = point[self.free..self.end]
            .iter()
            .enumerate()
            .fold(0, |a, (i, x)| a | (usize::from(*x == Ext5::ONE) << i));
        let block = &self.cells[slot << self.free..(slot + 1) << self.free];
        residue(
            block,
            k,
            &mono_entries(&point[k..self.free], block.len() >> k),
        )
    }
}

/// The direct path already skips zero coordinates. Use only public points
/// to price the actual nonzero monomial visits. Require at least one saved
/// mixed coefficient product per copied cell and per selector addition.
/// This is a dispatch heuristic, unrelated to the proof's security budget.
fn plan(k: usize, claims: &[(Vec<Ext5>, Ext5)]) -> Option<(usize, usize)> {
    if claims.len() < 4 {
        return None;
    }
    let mut end = claims[0].0.len();
    while end > k && claims.iter().all(|(p, _)| p[end - 1] == Ext5::ZERO) {
        end -= 1;
    }
    // Bound temporary storage at 32 MiB. No extra arena on large models.
    if end > 22 || end <= k {
        return None;
    }
    let mut free = end;
    while free > k
        && claims
            .iter()
            .all(|(p, _)| p[free - 1] == Ext5::ZERO || p[free - 1] == Ext5::ONE)
    {
        free -= 1;
    }
    if free == end {
        return None;
    }
    let cost = (1u64 << end) + (end - free) as u64 * (1u64 << (end - 1));
    let mut saved = 0;
    for (p, _) in claims {
        let nz = |lo, hi| p[lo..hi].iter().filter(|x| **x != Ext5::ZERO).count();
        saved += ((1u64 << nz(free, end)) - 1) << (k + nz(k, free));
        if saved >= cost {
            return Some((free, end));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stacked_point;
    use dsig_field::rng::XofRng;

    #[test]
    fn stacked_residues_match_with_zero_axes_and_late_blinders() {
        let mut rng = XofRng::from_seed([48; 32]);
        let k = 4;
        let mut coefficients: Vec<_> = (0..(1 << 14) + 97).map(|_| rng.fp()).collect();
        let claims: Vec<_> = (0..32)
            .map(|slot| {
                let point = (0..8).map(|_| rng.ext5()).collect::<Vec<_>>();
                let mut z = stacked_point(slot, 32, &point);
                z.push(Ext5::ZERO);
                (z, Ext5::ZERO)
            })
            .collect();
        assert_eq!(plan(k, &claims), Some((8, 13)));
        let fast = Selectors::prepare(&coefficients, k, &claims).unwrap();
        for (z, _) in &claims {
            let mut padded = z.clone();
            padded.push(Ext5::ZERO);
            let expected = super::residue(
                &coefficients,
                k,
                &mono_entries(&padded[k..], coefficients.len().div_ceil(1 << k)),
            );
            assert_eq!(fast.residue(&padded, k), expected);
        }
        // A table claiming just slot zero does not need the transform.
        assert!(plan(k, &vec![claims[0].clone(); 8]).is_none());
        assert!(plan(k, &claims[..2]).is_none());
        let mut dense = claims.clone();
        dense[0].0[13] = Ext5::from_u64(2);
        assert!(plan(k, &dense).is_none());
        coefficients[0] += Fp::ONE;
        let changed = Selectors::prepare(&coefficients, k, &claims).unwrap();
        assert_ne!(
            fast.residue(&claims[3].0, k),
            changed.residue(&claims[3].0, k)
        );
    }
}
