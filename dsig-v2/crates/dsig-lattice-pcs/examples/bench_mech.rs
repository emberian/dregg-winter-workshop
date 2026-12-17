//! Microbenchmark of the hottest `dsig-lattice-pcs` prover loops at small shapes:
//! `DSIG_THREADS=2 cargo run --release -p dsig-lattice-pcs --example bench_mech`.

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_field::{Ext5, Fp, par};
use dsig_hypergraph::{TernaryGroupMatrix, prove_bonsai_witness_trits};
use dsig_lattice_pcs::commit::{commit_bits_packed, commit_fp};
use dsig_lattice_pcs::params::OuterLab71Params;
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::ternary_bonsai::{PackedTernaryTile, commit_ternary_packed};

fn time<R>(name: &str, reps: usize, mut f: impl FnMut() -> R) -> R {
    let mut out = f();
    let t = Instant::now();
    for _ in 0..reps {
        out = f();
    }
    println!("{name:<34} {:>10.2} ms", t.elapsed().as_secs_f64() * 1e3 / reps as f64);
    out
}

fn main() {
    let mut rng = SplitMix64::new(1);
    let nv = 18;
    let base: Vec<Fp> = (0..1 << 20).map(|_| rng.fp()).collect();
    time("par::map_range Ext5 lift 2^20", 5, || par::map_range(base.len(), 4096, |i| Ext5::from_base(base[i])));

    let norm1 = OuterLab71Params::setup_norm1(nv, [1; 32]).unwrap();
    let words: Vec<u64> = (0..norm1.shape.num_rings()).map(|_| rng.next_u64()).collect();
    let st_bits = time("ring71 commit_bits_packed 2^18", 2, || commit_bits_packed(&norm1, &words, [2; 32]));
    let tile = PackedTernaryTile::sample_bonsai_tile(1, 1 << nv, nv, 7);
    let (st_tern, _) = time("ring71 commit_ternary_packed 2^18", 2, || commit_ternary_packed(&norm1, &tile, [3; 32]));
    let point: Vec<Ext5> = (0..nv).map(|_| rng.ext5()).collect();
    time("ring71 prove_open bit 2^18", 1, || prove_open(&norm1, &st_bits, &point, &mut Transcript::new(b"b")).unwrap());
    time("ring71 prove_open ternary 2^18", 1, || prove_open(&norm1, &st_tern, &point, &mut Transcript::new(b"b")).unwrap());
    let general = OuterLab71Params::setup(16, [4; 32]).unwrap();
    let evals: Vec<Fp> = (0..general.shape.num_scalars()).map(|_| rng.fp()).collect();
    let st_fp = time("ring71 commit_fp 2^16", 1, || commit_fp(&general, &evals, [5; 32]));
    time("ring71 prove_open general 2^16", 1, || prove_open(&general, &st_fp, &point[..16], &mut Transcript::new(b"g")).unwrap());

    let layer = TernaryGroupMatrix::sample_bonsai_layer(1024, 4096, 9);
    let x: Vec<Fp> = (0..4096).map(|_| rng.fp()).collect();
    let q: Vec<Ext5> = (0..1024).map(|_| rng.ext5()).collect();
    time("bonsai forward_eval 1024x4096", 3, || layer.forward_eval(&x, 1024));
    time("bonsai pull_cotangent 1024x4096", 3, || layer.pull_cotangent(&q, 1024));
    let (wr, wc) = (256, 1024);
    let w_fp: Vec<Fp> = (0..wr * wc)
        .map(|_| match rng.next_u64() % 3 {
            0 => Fp::ZERO,
            1 => Fp::ONE,
            _ => -Fp::ONE,
        })
        .collect();
    let scales: Vec<Fp> = (0..wr * wc / 128).map(|_| Fp::new(rng.next_u64() & 0xff)).collect();
    let signs: Vec<i8> = (0..wc).map(|j| if j % 3 == 0 { -1 } else { 1 }).collect();
    let xw = &x[..wc];
    time("bonsai prove_witness_trits 256x1024", 1, || {
        prove_bonsai_witness_trits(wr, wc, &w_fp, &scales, &signs, xw, 1024, &mut Transcript::new(b"w"), &mut XofRng::from_seed([1; 32]))
            .unwrap()
    });
}
