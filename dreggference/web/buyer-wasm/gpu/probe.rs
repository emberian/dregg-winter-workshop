//! Use the buyer's pinned loader, quantizer, profile and actual CPU audit.
#![allow(dead_code, unused_imports)]

#[path = "mod.rs"]
mod gpu;

macro_rules! native {
    ($($name:ident),*) => {
        $(mod $name { include!(concat!(env!("OUT_DIR"), "/", stringify!($name), ".rs")); })*
    };
}
native!(
    bonsai_engine,
    gguf_import,
    paid_service,
    inference,
    verifiable_math,
    http_node
);

use dark_pouw::{
    stream_reinspire::{PackedStreamServerLayer, StreamReinsPireProfile},
    xof::SeedSource,
};
use std::{path::Path, time::Instant};

fn main() {
    dark_3pc_core::par::set_num_threads(1);
    let t = Instant::now();
    let model = paid_service::PaidModel::load(Path::new("/model"))
        .unwrap()
        .into_weights();
    let trunk = model.trunk_only_weights();
    println!("loaded pin in {:.2?}", t.elapsed());
    let p = StreamReinsPireProfile::Everyday80.params();
    let mut gpu = gpu::WebGpu;
    for layer in std::env::args().skip(1) {
        let layer: usize = layer.parse().unwrap();
        let w = trunk[layer];
        println!("preparing {layer} {} {}x{}", w.name, w.k, w.n);
        let (iw, _) =
            gguf_import::ptq1_with_column_roots(&w.raw_blocks, w.k, w.n, &w.name).unwrap();
        let t = Instant::now();
        PackedStreamServerLayer::setup_with_local_adjoint(
            &p,
            &http_node::STREAM_CRS,
            layer as u64,
            &iw,
            1,
            p.n,
            &SeedSource::OsEntropy,
            2,
            Some(&mut gpu),
            true,
        )
        .expect("GPU/CPU disagreement, invalid shape or device failure");
        println!(
            "layer {layer} CPU audit matched masks and both private contractions in {:.2?}",
            t.elapsed()
        );
    }
}
