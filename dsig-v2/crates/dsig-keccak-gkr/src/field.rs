//! The challenge fields the transparent GKR runs over: `GF(2^320)` and `GF(2^192)`.
//!
//! Every pass of a layer has one implementation over the field's words ([`crate::layer`],
//! [`crate::tail`]). A field may answer a pass with a kernel of its own ([`sealed::Kernels`]); what
//! it returns is what the common pass returns, which the tests of each kernel compare. Both fields
//! have the GFNI and AVX-512 kernels (where the CPU does, and [`vector`] allows them) and the device
//! trace ([`crate::accel`]).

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

impl GkrField for BinExt192 {}

/// Whether the vector kernels may run: always, unless `DSIG_CLMUL` has chosen the portable tier
/// ([`dsig_binfield::clmul::clmul_tier`]). Each kernel asks the CPU for its own features besides.
#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
pub(crate) fn vector() -> bool {
    #[cfg(test)]
    if portable::on() {
        return false;
    }
    dsig_binfield::clmul::clmul_tier() != "portable"
}

/// One computation with the vector kernels and with the common passes, in one process.
#[cfg(test)]
pub(crate) mod portable {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, Ordering};

    static ON: AtomicBool = AtomicBool::new(false);
    /// Held over both runs, so neither meets another test's switch.
    static TURN: Mutex<()> = Mutex::new(());

    #[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
    pub(super) fn on() -> bool {
        ON.load(Ordering::SeqCst)
    }

    /// What `f` gives as the process runs it, and with every pass the common one, on whichever
    /// threads it runs.
    pub(crate) fn both<T>(f: impl Fn() -> T) -> (T, T) {
        struct Off;
        impl Drop for Off {
            fn drop(&mut self) {
                ON.store(false, Ordering::SeqCst);
            }
        }
        let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
        let kernels = f();
        let _off = Off;
        ON.store(true, Ordering::SeqCst);
        (kernels, f())
    }
}
