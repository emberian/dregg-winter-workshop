//! Write the pinned kernel bundle `dsig-hypergraph/descriptors/kernel_pins.dsig.cbor`.
//!
//! Runs every compiler exchange the kernels of `dsig_hypergraph::kernel_receipt::pinned` need
//! (upstream catena-lang compiles the `.hex` kernel in this process; the Lean compiler `dsigc`
//! lowers it and compiles the LoRA step and chain link), checks each kernel on a sample, and
//! exports the exchanges. This is the only step that needs a `dsigc` binary (`DSIGC_BIN`); a
//! process that has the bundle needs none.
//!
//! ```text
//! DSIGC_BIN=<path to dsigc> cargo run -p dsig-catena --example pin_kernels
//! ```
//!
//! Prints the pin to put in `dsig_hypergraph::dsigc::KERNEL_PINS_PIN`.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, region_pin_key, sources};
use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_hypergraph::chained_training::{Example, Reveal};
use dsig_hypergraph::dsigc::{CMD_LOWER_CATENA_REGION, export_pins, ignore_shipped_pins, name_pin};
use dsig_hypergraph::kernel_receipt::{
    RegionKernel, pinned, prove_chained_learning, prove_compute, verify_chained_learning, verify_compute,
};
use dsig_hypergraph::pancake_catena_weld::{ProofSpec, Val};

const DEF: &str = "stdlib.qwen35.quantized.group-project-delta";
const OUT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../dsig-hypergraph/descriptors/kernel_pins.dsig.cbor");

fn main() {
    ignore_shipped_pins();
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX]),
        &[DEF],
        GpuDialect::Hip,
    )
    .expect("upstream compiles the kernel");
    let region = catena_to_region(&prog, DEF).expect("the Lean compiler lowers the kernel");
    let key = region_pin_key(&prog, DEF).expect("a pin key");
    assert!(name_pin(pinned::CATENA_GROUP_DELTA, CMD_LOWER_CATENA_REGION, &key));
    let spec = ProofSpec { input_bits: vec![pinned::CATENA_GROUP_DELTA_INPUT_BITS; pinned::CATENA_GROUP_DELTA_INPUTS] };
    let kernel = RegionKernel::new(region, spec).expect("the region lowers to a circuit");
    assert_eq!(pinned::catena_group_delta().expect("the named kernel"), kernel);
    let ins: Vec<Val> = [7u64, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64].map(Val::W).to_vec();
    let receipt = prove_compute(&kernel, &ins, b"pin_kernels", &mut XofRng::from_seed([1; 32])).expect("the kernel proves");
    verify_compute(&kernel, &receipt, b"pin_kernels").expect("the receipt verifies");
    println!("group-delta kernel {}", hex(&kernel.digest()));
    println!("  outputs {:?}", receipt.outputs);

    let chain = pinned::lora_memory().expect("the LoRA step and link compile");
    let (p, d, o) = (chain.step.step.n_params, chain.step.step.n_data, chain.step.step.n_out);
    let w0: Vec<Fp> = (0..p as u64).map(|i| Fp::new(1 + i % 5)).collect();
    let examples: Vec<Example> = (0..2u64)
        .map(|k| Example {
            x: (0..d as u64).map(|i| Fp::new(2 + i + k)).collect(),
            target: (0..o as u64).map(|i| Fp::new(40 + 3 * i + k)).collect(),
        })
        .collect();
    let (_, learned) =
        prove_chained_learning(&chain, &w0, &examples, Reveal::default(), b"pin_kernels", &mut XofRng::from_seed([2; 32]))
            .expect("the chain proves");
    verify_chained_learning(&chain, &learned, b"pin_kernels").expect("the chain verifies");
    println!("lora-memory kernel {} (params {p}, data {d}, out {o})", hex(&chain.digest()));

    let (bytes, pin) = export_pins();
    std::fs::write(OUT, &bytes).expect("the bundle is written");
    println!("wrote {} bytes to {OUT}", bytes.len());
    println!("KERNEL_PINS_PIN = {pin}");
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
