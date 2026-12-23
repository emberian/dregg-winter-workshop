// SPDX-License-Identifier: AGPL-3.0-or-later
//! `PTQ1_0` as a weight format of `dsig_projection`, whose release and routed proofs then hold for it.
//!
//! A block is 128 trits in 26 bytes and an `f16` scale; a weight is a trit times the scale's exact integer
//! `M = f16 * 2^24`.

pub use dsig_projection::folded;
pub use dsig_projection::release::*;
use dsig_projection::{Tile, WeightFormat};

use super::whir::fill_effective_weights;
use super::{
    eval_w_mle_four_russians, B61Ext5, Fp, PackedFourRussiansTernary, SumcheckVerifyError, PTQ1_0_BLOCK_BYTES,
    PTQ1_0_BLOCK_ELEMS,
};

pub enum Ptq1_0 {}

impl WeightFormat for Ptq1_0 {
    const NAME: &'static [u8] = b"ptq1_0";
    const ELEMS: usize = PTQ1_0_BLOCK_ELEMS;
    const BYTES: usize = PTQ1_0_BLOCK_BYTES;
    type Tile = PackedFourRussiansTernary;

    fn decode(rows: usize, cols: usize, raw: &[u8]) -> Result<Self::Tile, SumcheckVerifyError> {
        PackedFourRussiansTernary::from_ptq1_0_blocks(rows, cols, raw)
    }
}

impl Tile for PackedFourRussiansTernary {
    fn rows(&self) -> usize {
        self.rows
    }

    fn cols(&self) -> usize {
        self.cols
    }

    fn bind_rows(&self, eq: &[B61Ext5]) -> Vec<B61Ext5> {
        eval_w_mle_four_russians(self, eq)
    }

    fn fill(&self, region: &mut [Fp], col_vars: usize) {
        fill_effective_weights(region, self, col_vars);
    }

    fn magnitude(&self) -> u64 {
        self.group_scales_i64().unwrap_or(&[1]).iter().map(|m| m.unsigned_abs()).max().unwrap_or(0)
    }
}

#[cfg(test)]
mod tests;
