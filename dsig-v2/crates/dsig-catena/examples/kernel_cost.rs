//! Size of the proved circuit of each kernel, at 16-bit integer or 32-bit float inputs.
//!
//! ```text
//! cargo run -p dsig-catena --example kernel_cost
//! ```
//!
//! Columns: nodes of the lowered region (nested ones included), wires, witness wires and range
//! lookups of its circuit, milliseconds to lower the region.

use std::time::Instant;

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, sources};
use dsig_hypergraph::pancake_catena_weld::{ProofSpec, lower_region_to_circuit};

const KERNELS: &[(&str, u32)] = &[
    ("stdlib.qwen35.quantized.group-project-delta", 16),
    ("stdlib.qwen35.tile.row", 16),
    ("stdlib.qwen35.tile.col", 16),
    ("stdlib.qwen35.tile.block-layout", 16),
    ("stdlib.models.memory.u64.div", 16),
    ("stdlib.models.memory.u64.checked-mul", 16),
    ("stdlib.models.memory.u32.mul", 16),
    ("stdlib.models.memory.f32.add", 32),
    ("stdlib.models.memory.f32.mul", 32),
    ("stdlib.models.memory.f32.div", 32),
    ("stdlib.models.memory.f32.less", 32),
    ("stdlib.models.math.exp", 32),
    ("stdlib.models.math.silu", 32),
];

fn main() {
    let mut texts = sources::qwen35_tile_hip();
    texts.push(sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX);
    let roots: Vec<&str> = KERNELS.iter().map(|(k, _)| *k).collect();
    let prog = CatenaProgram::compile(texts, &roots, GpuDialect::Hip).expect("upstream compiles the kernels");
    println!("{:46} {:>6} {:>8} {:>8} {:>8} {:>8}", "kernel", "nodes", "wires", "witness", "lookups", "ms");
    for &(k, bits) in KERNELS {
        let t = Instant::now();
        let r = catena_to_region(&prog, k).expect("the kernel lowers");
        let ms = t.elapsed().as_secs_f64() * 1e3;
        let spec = ProofSpec { input_bits: vec![bits; r.inputs.len()] };
        match lower_region_to_circuit(&r, &spec) {
            Ok(c) => println!(
                "{k:46} {:>6} {:>8} {:>8} {:>8} {ms:>8.1}",
                r.deep_node_count(),
                c.hg.num_wires(),
                c.hg.inputs().len() - c.n_public,
                c.range_lookups
            ),
            Err(e) => println!("{k:46} {:>6} no circuit: {e:?}", r.deep_node_count()),
        }
    }
}
