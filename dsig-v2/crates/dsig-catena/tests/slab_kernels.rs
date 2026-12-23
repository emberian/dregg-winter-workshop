// SPDX-License-Identifier: AGPL-3.0-or-later
//! Catena kernels as slab circuits: the witness computed from the inputs gives the outputs of upstream's
//! arithmetic, the circuit proves in hiding form, and a wrong output or a failed assertion does not.

use catena_lang::codegen::GpuDialect;
use dsig_binfield::accounting::BinZkProfile;
use dsig_binfield::pcs_plan::Destination;
use dsig_catena::{CatenaProgram, SlabKernel, catena_to_slab, eval_words, sources};
use dsig_field::rng::XofRng;
use dsig_slab::{LoadedSlabCircuit, prove_slab_circuit, verify_slab_circuit};

const GROUP_DELTA: &str = "stdlib.qwen35.quantized.group-project-delta";
const F32_ADD: &str = "stdlib.models.memory.f32.add";
const F32_MUL: &str = "stdlib.models.memory.f32.mul";
const F32_DIV: &str = "stdlib.models.memory.f32.div";
const F32_LESS: &str = "stdlib.models.memory.f32.less";
const TILE_ROW: &str = "stdlib.qwen35.tile.row";
const U64_DIV: &str = "stdlib.models.memory.u64.div";
const CHECKED_MUL: &str = "stdlib.models.memory.u64.checked-mul";

const ALL: &[&str] = &[GROUP_DELTA, F32_ADD, F32_MUL, F32_DIV, F32_LESS, TILE_ROW, U64_DIV, CHECKED_MUL];

fn program() -> CatenaProgram {
    let mut texts = sources::qwen35_tile_hip();
    texts.push(sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX);
    CatenaProgram::compile(texts, ALL, GpuDialect::Hip).expect("upstream compiles the kernels")
}

struct Loaded {
    kernel: SlabKernel,
    circuit: LoadedSlabCircuit,
}

fn load(prog: &CatenaProgram, def: &str) -> Loaded {
    let kernel = catena_to_slab(prog, def, &[]).unwrap_or_else(|e| panic!("{def}: {e}"));
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&kernel.slbc).unwrap();
    println!("{def}: {} words, {} AND rows, {} multiplications", kernel.num_words, kernel.and_rows, kernel.mul_rows);
    Loaded { kernel, circuit }
}

impl Loaded {
    fn witness(&self, ins: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let w = self.circuit.run(&self.kernel.slrn, ins).unwrap();
        let io = self.circuit.pub_io_words().iter().map(|&i| w[i]).collect();
        (w, io)
    }

    fn agrees(&self, prog: &CatenaProgram, def: &str, ins: &[u64]) {
        let (w, io) = self.witness(ins);
        assert_eq!(io, eval_words(prog, def, ins).unwrap(), "{def} on {ins:x?}");
        self.circuit.check_witness(&io, &w).unwrap_or_else(|e| panic!("{def} on {ins:x?}: {e:?}"));
    }

    fn proves(&self, ins: &[u64]) {
        let (w, io) = self.witness(ins);
        let (profile, dest, ctx) = (BinZkProfile::Everyday80, Destination::Offchain, b"slab_kernels".as_slice());
        let proof = prove_slab_circuit(&self.circuit, &io, &w, ctx, profile, dest, &mut XofRng::from_seed([7; 32])).unwrap();
        println!("  hiding proof: {} bytes", proof.to_wire_bytes().len());
        verify_slab_circuit(&self.circuit, &io, ctx, profile, dest, &proof).unwrap();
        let mut other = io.clone();
        other[0] ^= 1;
        assert!(verify_slab_circuit(&self.circuit, &other, ctx, profile, dest, &proof).is_err());
        assert!(self.circuit.check_witness(&other, &w).is_err());
    }
}

/// Bit patterns that reach the branches of the float code: zeros, subnormals, ties, infinities, NaN.
const FLOATS: &[u32] = &[
    0, 0x8000_0000, 1, 0x007F_FFFF, 0x0080_0000, 0x3F80_0000, 0xBF80_0000, 0x3F80_0001, 0x4049_0FDB, 0x7F7F_FFFF, 0x7F80_0000,
    0xFF80_0000, 0x7FC0_0000, 0x3400_0000, 0xCB00_0001,
];

#[test]
fn float_kernels_compute_and_prove() {
    let prog = program();
    for def in [F32_ADD, F32_MUL, F32_DIV, F32_LESS] {
        let k = load(&prog, def);
        for &a in FLOATS {
            for &b in FLOATS {
                k.agrees(&prog, def, &[a.into(), b.into()]);
            }
        }
        k.proves(&[1.5f32.to_bits().into(), (-0.375f32).to_bits().into()]);
    }
}

#[test]
fn integer_kernels_compute_and_prove() {
    let prog = program();
    let group = [7u64, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64];
    let k = load(&prog, GROUP_DELTA);
    k.agrees(&prog, GROUP_DELTA, &group);
    k.proves(&group);
    let k = load(&prog, TILE_ROW);
    for ins in [[3, 5], [0, u64::MAX], [u64::MAX, 2]] {
        k.agrees(&prog, TILE_ROW, &ins);
    }
    k.proves(&[u64::MAX, 2]);
}

/// Upstream stops at a zero divisor and at an overflowing product; so has the circuit no witness there.
#[test]
fn a_failed_assertion_has_no_witness() {
    let prog = program();
    let k = load(&prog, U64_DIV);
    for ins in [[47, 5], [u64::MAX, 3], [2, u64::MAX], [0, 1]] {
        k.agrees(&prog, U64_DIV, &ins);
    }
    k.proves(&[u64::MAX, 3]);
    let (w, io) = k.witness(&[47, 0]);
    assert!(eval_words(&prog, U64_DIV, &[47, 0]).is_err());
    assert!(k.circuit.check_witness(&io, &w).is_err());

    let k = load(&prog, CHECKED_MUL);
    k.agrees(&prog, CHECKED_MUL, &[1 << 31, 1 << 32]);
    let (w, io) = k.witness(&[1 << 32, 1 << 32]);
    assert!(eval_words(&prog, CHECKED_MUL, &[1 << 32, 1 << 32]).is_err());
    assert!(k.circuit.check_witness(&io, &w).is_err());
}
