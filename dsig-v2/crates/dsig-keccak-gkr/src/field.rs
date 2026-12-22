//! The challenge fields the transparent GKR runs over: `GF(2^320)` and `GF(2^192)`.
//!
//! Every pass of a layer has one implementation over the field's words ([`crate::layer`],
//! [`crate::tail`]). A field may answer a pass with a kernel of its own ([`sealed::Kernels`]); what
//! it returns is what the common pass returns, which the tests of each kernel compare. `GF(2^320)`
//! has the GFNI and AVX-512 kernels; both have the device trace ([`crate::accel`]).

use dsig_binfield::{BinExt, BinExt192};
use dsig_field::arena::Buf;
use dsig_field::keccak::State;

use crate::accel::DeviceTrace;
use crate::layer::{Claim, Grid, Shape};
use crate::layout::{Trace, Variant};
use crate::power::{Poly5, PowerBasis};
use crate::rmfe::PRODUCT_BITS;
use crate::tail::{Sums, Weights};

pub(crate) mod sealed {
    use super::*;

    /// A field's own kernels: `None` (or `false`) where the common pass runs.
    pub trait Kernels: dsig_binfield::ChallengeField {
        /// [`crate::layer::product_sums`].
        fn product_sums(_trace: &Trace, _layer: usize, _shape: Shape, _claim: &Claim<Self>) -> Option<Vec<[Self; PRODUCT_BITS]>> {
            None
        }

        /// [`crate::layer::mixed_sums`], given the groups' weights and the weights' power-basis forms.
        fn mixed_sums(
            _trace: &Trace,
            _layer: usize,
            _shape: Shape,
            _eq_hi: &[Self],
            _wpoly: &[Poly5],
            _basis: &PowerBasis<Self>,
            _grid: &Grid,
        ) -> Option<Vec<Self>> {
            None
        }

        /// [`crate::layer::table`] of `groups` rows.
        fn table(_trace: &Trace, _layer: usize, _groups: usize, _shape: Shape, _eq_k: &[Self], _mu: &[Self]) -> Option<Buf<u64>> {
            None
        }

        /// [`crate::tail::quad_sums`].
        fn quad_sums(_weights: &Weights<Self>, _rows: [&[u64]; 4]) -> Option<Sums<Self>> {
            None
        }

        /// [`crate::tail::fold`]: whether it wrote `dst`.
        fn fold(_dst: &mut [u64], _src: &[&[u64]], _e: &[Self]) -> bool {
            false
        }

        /// The trace of `inputs` followed by zero states up to `total`, on an accelerator that
        /// takes the batch at this field.
        fn device_trace(variant: Variant, inputs: &[State], total: usize) -> Option<Box<dyn DeviceTrace<Self>>>;
    }
}

/// A challenge field of the transparent Keccak GKR ([`crate::prove_in`], [`crate::verify_in`]).
pub trait GkrField: sealed::Kernels {}

impl GkrField for BinExt {}

impl sealed::Kernels for BinExt192 {
    fn device_trace(variant: Variant, inputs: &[State], total: usize) -> Option<Box<dyn DeviceTrace<Self>>> {
        Some(crate::accel::device_trace(variant, inputs, total)?)
    }
}
impl GkrField for BinExt192 {}
