//! The layers' passes over the whole trace on an accelerator that keeps the trace in its own
//! memory ([`KeccakGkrAccelerator`], attached by scope with [`with_keccak_gkr_accelerator`]).
//!
//! Three things in a layer read every bit of the trace (see [`crate::layer`]): the product sums,
//! the skip rounds' mixed points, and the table of the groups folded at the skip challenges; and
//! the top claim and the bottom reduction read the output and input layers. An accelerator
//! computes the trace itself, keeps it, returns the final states ([`DeviceTrace::outputs`]),
//! contracts the boundary layers ([`DeviceTrace::fold_instances`]), and answers per layer:
//!
//! * [`DeviceTrace::grid_sums`]: for every point `t` of the skip grid `{0, 1, inf}^4` (`t = sum
//!   d_v 3^v`, `d_v = 2` at infinity) and every coefficient `c < 47`,
//!   `R[t][c] = sum_{g, j} eq_hi[g] w[j] Q_{g,t,j}[c]`, where `Q_{g,t,j}` is the carry-less product
//!   `e(D1) e(D2)` of the embeddings ([`crate::rmfe`]) of the XOR over the packs `k` of group `g`
//!   in `t`'s box of `u_k[next1[j]]` and of `u_k[next2[j]]`, plus, at a binary point (the box is
//!   one pack `k`), `e(1) e(u_k[j] + u_k[next2[j]])`. These are the product sums at the binary
//!   points and, evaluated at `s`, the mixed points' sums, so both come from one pass that runs
//!   before `s` is drawn. Every value is a sum of the same field products the CPU forms, so the
//!   proof bytes are those of the CPU prover.
//! * [`DeviceTrace::table`]: `T[g][j] = sum_{k, i} coef[16 k + i] bit_i(u_{g,k}[j])`, with
//!   `coef[16 k + i] = eq(rho, k) mu[i]`, kept on the device: the layer's remaining pack rounds
//!   ([`DeviceTrace::pack_round`], each folding at the previous round's challenge first) run
//!   there, and only the last row ([`DeviceTrace::rows`]) comes back.
//!
//! The accelerator takes batches of `Keccak24` and `TurboShake12` of at least [`MIN_INSTANCES`]
//! permutations (packs of sixteen, a skip of four); smaller batches and the checkpointed variants
//! are proved on the CPU by that rule. Inside the scope a device error is a panic, never a quiet
//! return to the CPU.

use std::cell::RefCell;
use std::rc::Rc;

use dsig_binfield::{BinExt, BinExt192, ChallengeField};
use dsig_field::keccak::State;

use crate::layout::Variant;
use crate::rmfe::PRODUCT_BITS;

/// Points of the skip grid `{0, 1, inf}^4`.
pub const GRID_POINTS: usize = 81;
/// Smallest batch an accelerator proves: one group of sixteen packs of sixteen.
pub const MIN_INSTANCES: usize = 256;

/// A trace in an accelerator's memory: `layers` = rounds + 1 layers of `count / 64` bitsliced
/// blocks, `count / 256` groups.
pub trait DeviceTrace<E: ChallengeField = BinExt> {
    /// The instances' final states.
    fn outputs(&self) -> Vec<State>;

    /// `out[i 1600 + j] = sum_y eq(point, y) bit_j(instance pack y + i)` over trace layer
    /// `layer`, for `pack` 1 (the top claim's fold of the output layer) or 16 (the bottom
    /// reduction's packs of the input layer) and `point` of `log2(count / pack)` variables.
    fn fold_instances(&self, layer: usize, pack: usize, point: &[E]) -> Vec<E>;

    /// `R[t][c]` for the linear image `u` of trace layer `layer`, `weights` (`1600`) and `eq_hi`
    /// (one per group), [`GRID_POINTS`] rows (module docs).
    fn grid_sums(&self, layer: usize, weights: &[E], eq_hi: &[E]) -> Vec<[E; PRODUCT_BITS]>;

    /// Form `T[g 1600 + j]` for the linear image of trace layer `layer` and `coef` (`256`, module
    /// docs) and keep it on the device with the layer's pack-round weights `weights` and linear
    /// terms `lin` (`1600` each): the pack rounds below run on it.
    fn table(&self, layer: usize, coef: &[E], weights: &[E], lin: &[E]);

    /// A pack round on the current table, after folding its rows in pairs at `fold` when given
    /// (`r0 + x (r0 + r1)`, the previous round's challenge): for each pair `a` of rows
    /// `r0 = T[2 a]`, `r1 = T[2 a + 1]`,
    /// `[q(r0) + <lin, r0>, q(r1) + <lin, r1> (zero unless need_one), q(r0 + r1)]` with
    /// `q(r) = sum_j weights[j] r[next1 j] r[next2 j]`: the round before its `eq` weights.
    fn pack_round(&self, fold: Option<E>, need_one: bool) -> Vec<[E; 3]>;

    /// The current table's rows, after folding them in pairs at `fold` when given.
    fn rows(&self, fold: Option<E>) -> Vec<E>;
}

/// A trace that answers at either challenge field. A proof asks at one.
pub trait DeviceTraces: DeviceTrace<BinExt> + DeviceTrace<BinExt192> {}

impl<T: DeviceTrace<BinExt> + DeviceTrace<BinExt192>> DeviceTraces for T {}

/// Builds [`DeviceTrace`]s.
pub trait KeccakGkrAccelerator {
    /// The trace of `inputs` (a power of two, at least [`MIN_INSTANCES`]) under `variant`
    /// (`Keccak24` or `TurboShake12`).
    fn trace(&self, variant: Variant, inputs: &[State]) -> Box<dyn DeviceTraces>;
}

thread_local! {
    static ACTIVE: RefCell<Option<Rc<dyn KeccakGkrAccelerator>>> = const { RefCell::new(None) };
}

/// Run `f` with `accel` attached as the calling thread's [`KeccakGkrAccelerator`]: every
/// transparent Keccak GKR proof in it ([`crate::prove`], [`crate::prove_with_r0`],
/// [`crate::prove_committed`]) whose batch the accelerator takes runs its trace and its passes
/// over the trace there.
pub fn with_keccak_gkr_accelerator<R>(accel: Rc<dyn KeccakGkrAccelerator>, f: impl FnOnce() -> R) -> R {
    struct Guard(Option<Rc<dyn KeccakGkrAccelerator>>);
    impl Drop for Guard {
        fn drop(&mut self) {
            let prev = self.0.take();
            ACTIVE.with(|slot| *slot.borrow_mut() = prev);
        }
    }
    let prev = ACTIVE.with(|slot| slot.borrow_mut().replace(accel));
    let _guard = Guard(prev);
    f()
}

/// Attach `accel` to this thread, or none, and return the one that was attached, which the caller puts back.
pub fn replace_keccak_gkr_accelerator(accel: Option<Rc<dyn KeccakGkrAccelerator>>) -> Option<Rc<dyn KeccakGkrAccelerator>> {
    ACTIVE.with(|slot| core::mem::replace(&mut *slot.borrow_mut(), accel))
}

/// The trace of `inputs` followed by zero states up to `total` on the attached accelerator, when it takes the batch.
pub(crate) fn device_trace(variant: Variant, inputs: &[State], total: usize) -> Option<Box<dyn DeviceTraces>> {
    let accel = active_for(variant, total)?;
    let mut padded = inputs.to_vec();
    padded.resize(total, [0u64; 25]);
    Some(accel.trace(variant, &padded))
}

/// The attached accelerator, when it takes a batch of `count` permutations of `variant`.
fn active_for(variant: Variant, count: usize) -> Option<Rc<dyn KeccakGkrAccelerator>> {
    if variant.mixed() || count < MIN_INSTANCES || !count.is_power_of_two() {
        return None;
    }
    ACTIVE.with(|slot| slot.borrow().clone())
}
