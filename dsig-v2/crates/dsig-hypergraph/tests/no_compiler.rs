// SPDX-License-Identifier: AGPL-3.0-or-later
//! Without the Lean compiler every request it would have answered fails as [`LoadError::NoCompiler`],
//! and none as a refusal of its input. In a process of its own, for the compiler is named by its
//! environment.

use dsig_field::Fp;
use dsig_hypergraph::chained_training::chain_step;
use dsig_hypergraph::kernel_receipt::pinned;
use dsig_hypergraph::optic_adjoint::AdjointError;
use dsig_hypergraph::pancake_catena_weld::{ProofSpec, pinned_region};
use dsig_hypergraph::reverse_ad_grad::training_step;
use dsig_hypergraph::{HgError, LoadError, link_of, model_circuit, optic_of, step_of, test_circuit};

#[test]
fn a_missing_compiler_is_not_a_refusal() {
    // SAFETY: the only test of this process, before anything else reads the environment.
    unsafe { std::env::set_var("DSIGC_BIN", "/no/such/program/dsigc") };
    let f = test_circuit("grad_0").unwrap();
    let eta = Fp::new(3);
    assert_eq!(model_circuit("hadamard_1024_s2026").err(), Some(LoadError::NoCompiler));
    assert_eq!(step_of(&f, 4, eta).err(), Some(LoadError::NoCompiler));
    assert_eq!(link_of(&f, 4, eta).err(), Some(LoadError::NoCompiler));
    assert_eq!(optic_of(&f).err(), Some(LoadError::NoCompiler));
    assert_eq!(training_step(&f, 4, eta).err(), Some(HgError::NoCompiler));
    assert!(matches!(chain_step(&f, 4, eta), Err(AdjointError::Graph(HgError::NoCompiler))));
    let region = pinned::catena_group_delta().unwrap().region.clone();
    let widths = ProofSpec { input_bits: vec![11; pinned::CATENA_GROUP_DELTA_INPUTS] };
    assert_eq!(pinned_region(&region, &widths).err(), Some(LoadError::NoCompiler));

    // What is wrong with the input is said without the compiler.
    assert_eq!(training_step(&f, f.inputs().len() + 1, eta).err(), Some(HgError::Boundary));
}
