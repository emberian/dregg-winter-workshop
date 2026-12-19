//! One hiding commitment for every mask of a protocol, valued in its challenge field.
//!
//! A [`MaskBank`] lays masks out at offsets fixed by the protocol's shape (both parties derive
//! them), the prover commits the bank with [`crate::zk_pcs`] before the first challenge that
//! depends on a mask, and every mask value the protocol reveals becomes a [`SparseQuery`] on it:
//! `g_k(r_k) = e_k` for a [`Char2Mask`] round ([`MaskBank::sumcheck_queries`]) or any linear
//! form of the stored coefficients. [`dense_queries`] turns them into the weight tables of one
//! batched [`crate::zk_pcs::open`].

use crate::ext::{BinExt, ChallengeField};
use crate::zk_pcs::LinearQuery;
use crate::zk_sumcheck::{Char2Mask, MaskQueries};

/// Mask coefficients in allocation order.
#[derive(Clone, Debug, Default)]
pub struct MaskBank<E = BinExt> {
    pub values: Vec<E>,
}

/// `sum_i coeff_i * bank[slot_i] = value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseQuery<E = BinExt> {
    pub terms: Vec<(usize, E)>,
    pub value: E,
}

/// Offsets of a [`Char2Mask`] stored in a bank: `offsets[k]` is the slot of `g_k`'s constant
/// coefficient, followed by its higher coefficients.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskLayout {
    pub offsets: Vec<usize>,
    pub degrees: Vec<usize>,
}

impl MaskLayout {
    /// The layout a bank would give a mask of `degrees` starting at `start`; returns it and the
    /// next free slot.
    pub fn at(start: usize, degrees: &[usize]) -> (Self, usize) {
        let mut offsets = Vec::with_capacity(degrees.len());
        let mut next = start;
        for &d in degrees {
            offsets.push(next);
            next += d + 1;
        }
        (Self { offsets, degrees: degrees.to_vec() }, next)
    }
}

impl<E: ChallengeField> MaskBank<E> {
    pub fn new() -> Self {
        Self::default()
    }

    /// Store `values`; returns their first slot.
    pub fn push(&mut self, values: &[E]) -> usize {
        let at = self.values.len();
        self.values.extend_from_slice(values);
        at
    }

    pub fn push_mask(&mut self, mask: &Char2Mask<E>) -> MaskLayout {
        let degrees: Vec<usize> = mask.polys.iter().map(|p| p.len() - 1).collect();
        let (layout, _) = MaskLayout::at(self.values.len(), &degrees);
        mask.polys.iter().for_each(|p| {
            self.push(p);
        });
        layout
    }

    /// The message for [`crate::zk_pcs::commit`]: the bank padded with zeros to `2^vars`.
    pub fn message(&self, vars: usize) -> Vec<E> {
        assert!(self.values.len() <= 1 << vars, "mask bank exceeds the commitment");
        let mut out = self.values.clone();
        out.resize(1 << vars, E::ZERO);
        out
    }
}

/// The queries `g_k(r_k) = e_k`, one per round, for a mask stored at `layout`.
pub fn sumcheck_queries<E: ChallengeField>(layout: &MaskLayout, q: &MaskQueries<E>) -> Vec<SparseQuery<E>> {
    assert_eq!(layout.offsets.len(), q.point.len());
    layout
        .offsets
        .iter()
        .zip(&layout.degrees)
        .zip(q.point.iter().zip(&q.evals))
        .map(|((&off, &d), (&r, &e))| {
            let mut pow = E::ONE;
            let terms = (0..=d)
                .map(|c| {
                    let t = (off + c, pow);
                    pow *= r;
                    t
                })
                .collect();
            SparseQuery { terms, value: e }
        })
        .collect()
}

/// Dense weight tables over `2^vars` slots; `None` if a query names a slot outside them.
pub fn dense_queries(queries: &[SparseQuery], vars: usize) -> Option<Vec<LinearQuery>> {
    queries
        .iter()
        .map(|q| {
            let mut w = vec![BinExt::ZERO; 1 << vars];
            for &(slot, c) in &q.terms {
                *w.get_mut(slot)? += c;
            }
            Some((w, q.value))
        })
        .collect()
}

impl<E: ChallengeField> MaskBank<E> {
    /// The honest value of a sparse query on this bank (prover side and tests).
    pub fn evaluate(&self, q: &SparseQuery<E>) -> E {
        q.terms.iter().fold(E::ZERO, |a, &(slot, c)| a + c * self.values[slot])
    }
}
