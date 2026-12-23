//! The pinned kernel bundle holds what the compiler answers now. The bundle is keyed by the request,
//! so without this test a change to the Lean lowering would leave the shipped kernel as it was.
//! `examples/pin_kernels.rs` rewrites the bundle. This file has one test: it decides for its whole
//! process whether the shipped pins are used.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, sources};
use dsig_hypergraph::dsigc::{KERNEL_PINS_CBOR, KERNEL_PINS_PIN, ignore_shipped_pins, install_pins};
use dsig_hypergraph::kernel_receipt::{RegionKernel, pinned};
use dsig_hypergraph::pancake_catena_weld::ProofSpec;

const DEF: &str = "stdlib.qwen35.quantized.group-project-delta";

#[test]
fn the_shipped_kernels_are_what_the_compiler_gives_now() {
    ignore_shipped_pins();
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[
            sources::MEMORY_HEX,
            sources::NUMERIC_HEX,
            sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX,
        ]),
        &[DEF],
        GpuDialect::Hip,
    )
    .unwrap();
    let spec =
        ProofSpec { input_bits: vec![pinned::CATENA_GROUP_DELTA_INPUT_BITS; pinned::CATENA_GROUP_DELTA_INPUTS] };
    let group_delta = RegionKernel::new(catena_to_region(&prog, DEF).unwrap(), spec).unwrap();
    let chain = pinned::lora_memory().unwrap();
    install_pins(KERNEL_PINS_CBOR, KERNEL_PINS_PIN).unwrap();
    assert_eq!(pinned::catena_group_delta().unwrap(), group_delta);
    assert_eq!(pinned::lora_memory().unwrap().digest(), chain.digest());
}
