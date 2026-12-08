//! The pinned kernels are built, proved and verified from the pin bundle alone, and a receipt
//! counts only for its kernel, its context and the statement that was proved.

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_hypergraph::chained_training::{Example, Reveal};
use dsig_hypergraph::dsigc::{self, KERNEL_PINS_CBOR, KERNEL_PINS_PIN};
use dsig_hypergraph::kernel_receipt::{
    ReceiptError, RegionKernel, pinned, prove_chained_learning, prove_compute, verify_chained_learning, verify_compute,
};
use dsig_hypergraph::pancake_catena_weld::{ProofSpec, Val};

/// In-regime inputs of the pinned Catena kernel
/// (`row n0 n1 tid x0 x1 w00 w01 w10 w11 s0 s1 k0 k1 q0 q1 decay rate`) and its outputs
/// (`ns0 ns1 out tag`), computed by hand from the kernel's source.
const ARGS: [u64; 18] = [7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64];
const OUT: [u64; 4] = [1, 1, 0, 15];

fn args() -> Vec<Val> {
    ARGS.map(Val::W).to_vec()
}

fn rng(seed: u8) -> XofRng {
    XofRng::from_seed([seed; 32])
}

#[test]
fn the_pinned_catena_kernel_proves_with_no_compiler_and_only_for_its_statement() {
    let kernel = pinned::catena_group_delta().unwrap();
    assert_eq!(kernel.region.inputs.len(), pinned::CATENA_GROUP_DELTA_INPUTS);
    let receipt = prove_compute(&kernel, &args(), b"call 1", &mut rng(1)).unwrap();
    assert_eq!(receipt.kernel, kernel.digest());
    assert_eq!(receipt.outputs, OUT.map(Val::W).to_vec());
    verify_compute(&kernel, &receipt, b"call 1").unwrap();

    // Another context, another output, another input.
    assert!(matches!(verify_compute(&kernel, &receipt, b"call 2"), Err(ReceiptError::Region(_))));
    let mut wrong_out = receipt.clone();
    wrong_out.outputs[3] = Val::W(14);
    assert!(matches!(verify_compute(&kernel, &wrong_out, b"call 1"), Err(ReceiptError::Region(_))));
    let mut wrong_in = receipt.clone();
    wrong_in.inputs[3] = Val::W(78);
    assert!(matches!(verify_compute(&kernel, &wrong_in, b"call 1"), Err(ReceiptError::Region(_))));
    // An input wider than the kernel's declared width is not a public input of its circuit.
    let mut wide = ARGS;
    wide[4] = 1 << 10;
    assert!(matches!(
        prove_compute(&kernel, &wide.map(Val::W), b"call 1", &mut rng(1)),
        Err(ReceiptError::Region(_))
    ));

    // The coeffect certificate is the checker's: every word of the kernel stays in the proof
    // regime at 10-bit inputs, and an edited certificate is refused.
    assert_eq!(receipt.coeffect, kernel.coeffect().unwrap());
    assert_eq!(receipt.coeffect.output_grades.len(), 4);
    let mut loose = receipt.clone();
    loose.coeffect.budget += 1;
    assert_eq!(verify_compute(&kernel, &loose, b"call 1"), Err(ReceiptError::Coeffect(None)));
    let mut regraded = receipt.clone();
    regraded.coeffect.output_grades.pop();
    assert_eq!(verify_compute(&kernel, &regraded, b"call 1"), Err(ReceiptError::Coeffect(None)));

    // The same region declared at other widths is another kernel: the receipt does not name it,
    // and relabelled for it the proof does not verify.
    let mut other = kernel.clone();
    other.spec.input_bits[0] = 9;
    assert_ne!(other.digest(), kernel.digest());
    assert_eq!(verify_compute(&other, &receipt, b"call 1"), Err(ReceiptError::Kernel));
    let mut relabelled = receipt.clone();
    relabelled.kernel = other.digest();
    assert!(verify_compute(&other, &relabelled, b"call 1").is_err());

    // Nothing above started the compiler.
    assert_eq!(dsigc::current_generation(), 0);
}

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

#[test]
fn the_pinned_lora_memory_kernel_proves_a_chain_of_committed_weight_updates() {
    let kernel = pinned::lora_memory().unwrap();
    let (p, d, o) = (kernel.step.step.n_params, kernel.step.step.n_data, kernel.step.step.n_out);
    assert_eq!((p, d, o), (12, 4, 2));
    let w0: Vec<Fp> = (0..p as u64).map(|i| Fp::new(1 + i % 5)).collect();
    let examples: Vec<Example> = (0..3u64)
        .map(|k| Example {
            x: (0..d as u64).map(|i| Fp::new(2 + i + k)).collect(),
            target: (0..o as u64).map(|i| Fp::new(40 + 3 * i + k)).collect(),
        })
        .collect();
    let (weights, receipt) =
        prove_chained_learning(&kernel, &w0, &examples, Reveal::default(), b"episode 1", &mut rng(2)).unwrap();
    verify_chained_learning(&kernel, &receipt, b"episode 1").unwrap();

    // The chain is the SGD recurrence of the pinned step, and no weights are in the receipt.
    assert_eq!(weights.len(), 4);
    for (t, ex) in examples.iter().enumerate() {
        let out = kernel.step.step.eval(&weights[t], &ex.x, &ex.target).unwrap();
        assert_eq!(out.params_next, weights[t + 1]);
        assert_eq!(out.loss, receipt.losses()[t]);
    }
    assert_ne!(weights[3], weights[0]);
    assert_eq!((receipt.proof.initial.as_ref(), receipt.proof.last.as_ref()), (None, None));
    assert_eq!(receipt.proof.commitments.len(), 4);
    assert_ne!(receipt.weights_before(), receipt.weights_after());

    // Another context, a loss the chain did not have, an example it did not train on, and the
    // end commitment of a shorter chain.
    assert!(matches!(verify_chained_learning(&kernel, &receipt, b"episode 2"), Err(ReceiptError::Chain(_))));
    let mut wrong_loss = receipt.clone();
    wrong_loss.proof.losses[2] += Fp::ONE;
    assert!(matches!(verify_chained_learning(&kernel, &wrong_loss, b"episode 1"), Err(ReceiptError::Chain(_))));
    let mut wrong_example = receipt.clone();
    wrong_example.examples[1].x[0] += Fp::ONE;
    assert!(matches!(verify_chained_learning(&kernel, &wrong_example, b"episode 1"), Err(ReceiptError::Chain(_))));
    let mut wrong_end = receipt.clone();
    wrong_end.proof.commitments[3] = wrong_end.proof.commitments[2];
    assert!(matches!(verify_chained_learning(&kernel, &wrong_end, b"episode 1"), Err(ReceiptError::Chain(_))));
    // The statement digest moves with every public part of the statement.
    assert_ne!(wrong_loss.statement_digest(), receipt.statement_digest());
    assert_ne!(wrong_end.statement_digest(), receipt.statement_digest());

    assert_eq!(dsigc::current_generation(), 0);
}

#[test]
fn a_pin_bundle_is_taken_only_under_its_pin_and_reexports_byte_for_byte() {
    assert!(dsigc::install_pins(KERNEL_PINS_CBOR, &"00".repeat(32)).is_err());
    let mut edited = KERNEL_PINS_CBOR.to_vec();
    *edited.last_mut().unwrap() ^= 1;
    assert!(dsigc::install_pins(&edited, KERNEL_PINS_PIN).is_err());
    assert!(dsigc::install_pins(KERNEL_PINS_CBOR, KERNEL_PINS_PIN).unwrap() > 0);
    assert!(dsigc::pinned_by_name(pinned::CATENA_GROUP_DELTA).is_some());
    assert!(dsigc::pinned_by_name("no such kernel").is_none());
    // A process that never started the compiler answered nothing but the bundle, so its export
    // is the bundle.
    let (bytes, pin) = dsigc::export_pins();
    if dsigc::current_generation() == 0 {
        assert_eq!((bytes.as_slice(), pin.as_str()), (KERNEL_PINS_CBOR, KERNEL_PINS_PIN));
    }
}
