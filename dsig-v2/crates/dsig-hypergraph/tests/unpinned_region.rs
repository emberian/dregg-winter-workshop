//! A region outside the pin bundle, in a process of its own: where `dsigc` is in reach this starts it.

use dsig_hypergraph::dsigc;
use dsig_hypergraph::kernel_receipt::{ReceiptError, RegionKernel, pinned};
use dsig_hypergraph::pancake_catena_weld::ProofSpec;

#[test]
fn a_region_that_is_not_pinned_has_no_kernel_without_the_compiler() {
    let kernel = pinned::catena_group_delta().unwrap();
    let unpinned = ProofSpec { input_bits: vec![11; pinned::CATENA_GROUP_DELTA_INPUTS] };
    let lowered = RegionKernel::new(kernel.region.clone(), unpinned);
    // Where a compiler is in reach it was started and lowered the region; where none is, the
    // region has no circuit.
    if dsigc::current_generation() == 0 {
        assert!(matches!(lowered, Err(ReceiptError::Region(_))));
    }
    assert_eq!(RegionKernel::pinned("no such kernel", kernel.spec.clone()), Err(ReceiptError::Name));
}
