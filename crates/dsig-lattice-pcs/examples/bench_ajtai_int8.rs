//! The int8 Ajtai backend (`ajtai_int8.rs`) against the NTT path, with the Amdahl gate first.
//!
//! 1. Amdahl: `commit_fp` and `prove_open` at `2^16` and `2^20` Fp61 entries; the end-to-end gain
//!    if the commitment cost were zero is `(commit + prove) / prove`.
//! 2. The leaf-tier product alone, NTT path (`ajtai_mul` over NTT'd limbs) against every available
//!    int8 kernel, at a cache-resident matrix (2 ring columns, `A_T` = 768 KiB) and at the `2^20`
//!    shape's `A_2`, with the multiply-add count, the achieved rate, and the bytes of `A_T`.
//!
//! `RUSTFLAGS='-C target-cpu=native' cargo run --release -p dsig-lattice-pcs --example bench_ajtai_int8`
//! (set `RAYON_NUM_THREADS=1` for one thread).

use std::time::Instant;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::ajtai_int8::{Int8Ajtai, Kernel, M_ROWS, S_PLANES, commit_fp_int8};
use dsig_lattice_pcs::commit::commit_fp;
use dsig_lattice_pcs::params::{AkitaParams, SIS_RANK};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt, dot_ring_ntt};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn best_of<T>(reps: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut best = f64::MAX;
    let mut out = None;
    for _ in 0..reps {
        let t = Instant::now();
        let v = f();
        best = best.min(ms(t));
        out = Some(v);
    }
    (best, out.expect("reps >= 1"))
}

fn kernels() -> Vec<Kernel> {
    [Kernel::Avx512Vnni, Kernel::AvxVnni, Kernel::Scalar].into_iter().filter(|k| k.available()).collect()
}

fn amdahl(log_n: usize) {
    let params = AkitaParams::setup(log_n, [0x42; 32]).unwrap();
    let int8 = Int8Ajtai::new(&params.a2_ntt);
    let n = params.shape.num_scalars();
    let mut rng = XofRng::from_seed([7; 32]);
    let evals: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
    let (c_ms, st) = best_of(3, || commit_fp(&params, &evals, [0x33; 32]));
    let mut srng = SplitMix64::new(5);
    let point: Vec<Ext5> = (0..log_n).map(|_| srng.ext5()).collect();
    let (p_ms, _) = best_of(2, || {
        let mut tr = Transcript::new(b"bench-fp");
        prove_open(&params, &st, &point, &mut tr)
    });
    let k = Kernel::best();
    let (i_ms, st8) = best_of(3, || commit_fp_int8(&params, &int8, &evals, [0x33; 32], k));
    assert_eq!(st8.root, st.root, "int8 commit differs from commit_fp");
    println!(
        "amdahl 2^{log_n}: shape d0={} d1={} d2={} | commit_fp {c_ms:.1} ms, commit_fp_int8[{k:?}] {i_ms:.1} ms, prove_open {p_ms:.1} ms | commit share {:.1}%, end-to-end gain with commit = 0: {:.3}x",
        params.shape.d0,
        params.shape.d1,
        params.shape.d2,
        100.0 * c_ms / (c_ms + p_ms),
        (c_ms + p_ms) / p_ms
    );
}

fn leaf_product(label: &str, cols: usize, slices: usize) {
    let mut rng = XofRng::from_seed([cols as u8; 32]);
    let mat: [Vec<Ring64Ntt>; SIS_RANK] = core::array::from_fn(|_| (0..cols).map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp()))).collect());
    let t = Instant::now();
    let int8 = Int8Ajtai::new(&mat);
    let pre_ms = ms(t);
    let mut srng = SplitMix64::new(cols as u64);
    let wit: Vec<Vec<Ring64Coeff>> = (0..slices)
        .map(|_| (0..cols).map(|_| Ring64Coeff::from_signed(core::array::from_fn(|_| (srng.next_u64() % 2048) as i64 - 1024))).collect())
        .collect();
    let refs: Vec<&[Ring64Coeff]> = wit.iter().map(Vec::as_slice).collect();
    // The NTT path: transform every limb, then SIS_RANK NTT-domain inner products per slice.
    let (ntt_ms, want) = best_of(3, || {
        dsig_field::par::map_range(slices, 1, |s| {
            let v: Vec<Ring64Ntt> = wit[s].iter().map(Ring64Coeff::to_ntt).collect();
            let out: [Ring64Ntt; SIS_RANK] = core::array::from_fn(|r| dot_ring_ntt(&mat[r], &v));
            out
        })
    });
    let coeffs = (cols * slices * RING_DIM) as f64;
    let macs = M_ROWS as f64 * (cols * RING_DIM) as f64 * (slices * S_PLANES) as f64;
    println!(
        "{label}: cols={cols} slices={slices} A_T {:.1} MiB (precompute {pre_ms:.0} ms) | NTT path {ntt_ms:.2} ms = {:.2} ns/coeff",
        int8.matrix_bytes() as f64 / (1 << 20) as f64,
        ntt_ms * 1e6 / coeffs
    );
    for k in kernels() {
        let (k_ms, got) = best_of(3, || {
            let mut out = Vec::with_capacity(slices);
            for chunk in refs.chunks(16) {
                out.extend(int8.commit_slices(chunk, k));
            }
            out
        });
        assert_eq!(got, want, "kernel {k:?} differs from the NTT path");
        println!(
            "    int8[{k:?}] {k_ms:.2} ms = {:.2} ns/coeff, {:.1} G int8 MAC/s, {:.2}x the NTT path",
            k_ms * 1e6 / coeffs,
            macs / (k_ms * 1e6),
            ntt_ms / k_ms
        );
    }
}

fn main() {
    println!("threads={} best kernel {:?}", dsig_field::par::threads(), Kernel::best());
    leaf_product("cache-resident", 2, 4096);
    let p20 = AkitaParams::setup(20, [0x42; 32]).unwrap();
    let cols = p20.a2_ntt[0].len();
    let slices = p20.shape.d0 * p20.shape.d1;
    drop(p20);
    leaf_product("2^20 leaf tier", cols, slices);
    amdahl(16);
    amdahl(20);
}
