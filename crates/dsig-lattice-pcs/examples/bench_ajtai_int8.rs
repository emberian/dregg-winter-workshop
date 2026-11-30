//! The int8 / int16 Ajtai leaf product (`ajtai_int8.rs`) against the NTT path, with the Amdahl
//! gate first.
//!
//! 1. Amdahl, at `2^16` and `2^20` Fp61 entries: `commit_fp` split into the limb decomposition, the
//!    leaf-tier Ajtai product (limb NTTs, `SIS_RANK` NTT-domain inner products, and the inverse
//!    NTT the next tier reads) and the rest; then `prove_open`. The leaf product is the only part
//!    the int8 path replaces, so the gate is `(commit + prove) / (commit + prove - leaf)`.
//! 2. The leaf product alone at the real `2^16` and `2^20` shapes (the same `A_2`, `cols = 6 d2`;
//!    the sizes differ only in the number of slices), every output in coefficient form: the NTT
//!    path against every available int8 (`vpdpbusd` u8 x s8) and int16 (`vpdpwssd` s16 x s16)
//!    kernel, with the multiply-add count and the `vpdp*` instruction count per coefficient.
//!
//! `RUSTFLAGS='-C target-cpu=native' DSIG_THREADS=1 cargo run --release -p dsig-lattice-pcs --example bench_ajtai_int8`
//! (`dsig_field::par` reads `DSIG_THREADS`).

use std::time::Instant;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::ajtai_int8::{A16_PLANES, Int8Ajtai, Int16Ajtai, Kernel, M_ROWS, S_PLANES};
use dsig_lattice_pcs::commit::commit_fp;
use dsig_lattice_pcs::params::{AkitaParams, GENERAL_LIMBS, LIMB_BITS, SIS_RANK};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt, decompose_balanced_into, dot_ring_ntt};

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

/// The leaf limbs of `commit_fp`, slice by slice.
fn leaf_limbs(params: &AkitaParams, evals: &[Fp]) -> Vec<Vec<Ring64Coeff>> {
    let (d2, slices) = (params.shape.d2, params.shape.d0 * params.shape.d1);
    par::map_range(slices, 2, |s| {
        let mut limbs = vec![Ring64Coeff::ZERO; GENERAL_LIMBS * d2];
        let mut split = [Ring64Coeff::ZERO; GENERAL_LIMBS];
        for i2 in 0..d2 {
            let base = (s * d2 + i2) * RING_DIM;
            let raw: [Fp; RING_DIM] = evals[base..base + RING_DIM].try_into().unwrap();
            decompose_balanced_into(&Ring64Coeff(raw), LIMB_BITS, &mut split);
            for (l, limb) in split.iter().enumerate() {
                limbs[l * d2 + i2] = *limb;
            }
        }
        limbs
    })
}

/// The NTT path's leaf product, output in coefficient form.
fn leaf_ntt(mat: &[Vec<Ring64Ntt>; SIS_RANK], limbs: &[Vec<Ring64Coeff>]) -> Vec<[Ring64Coeff; SIS_RANK]> {
    par::map_range(limbs.len(), 1, |s| {
        let v: Vec<Ring64Ntt> = limbs[s].iter().map(Ring64Coeff::to_ntt).collect();
        core::array::from_fn(|r| dot_ring_ntt(&mat[r], &v).to_coeff())
    })
}

fn amdahl_and_leaf(log_n: usize) {
    let params = AkitaParams::setup(log_n, [0x42; 32]).unwrap();
    let n = params.shape.num_scalars();
    let mut rng = XofRng::from_seed([7; 32]);
    let evals: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
    let (c_ms, st) = best_of(3, || commit_fp(&params, &evals, [0x33; 32]));
    let (d_ms, limbs) = best_of(3, || leaf_limbs(&params, &evals));
    let (l_ms, want) = best_of(3, || leaf_ntt(&params.a2_ntt, &limbs));
    let mut srng = SplitMix64::new(5);
    let point: Vec<Ext5> = (0..log_n).map(|_| srng.ext5()).collect();
    let (p_ms, _) = best_of(2, || {
        let mut tr = Transcript::new(b"bench-fp");
        prove_open(&params, &st, &point, &mut tr)
    });
    let total = c_ms + p_ms;
    println!(
        "amdahl 2^{log_n} (d0={} d1={} d2={}): commit_fp {c_ms:.1} ms = decompose {d_ms:.1} + leaf Ajtai {l_ms:.1} + rest {:.1}; prove_open {p_ms:.1} ms | leaf share {:.1}% of commit+prove, gain with a free leaf {:.3}x; with a free commit {:.3}x",
        params.shape.d0,
        params.shape.d1,
        params.shape.d2,
        c_ms - d_ms - l_ms,
        100.0 * l_ms / total,
        total / (total - l_ms),
        total / p_ms
    );

    let cols = params.a2_ntt[0].len();
    let slices = limbs.len();
    let coeffs = (cols * slices * RING_DIM) as f64;
    let refs: Vec<&[Ring64Coeff]> = limbs.iter().map(Vec::as_slice).collect();
    let t = Instant::now();
    let int8 = Int8Ajtai::new(&params.a2_ntt);
    let pre8 = ms(t);
    let t = Instant::now();
    let int16 = Int16Ajtai::new(&params.a2_ntt);
    let pre16 = ms(t);
    println!(
        "  leaf 2^{log_n}: cols={cols} slices={slices} | NTT path {l_ms:.2} ms = {:.2} ns/coeff | A_T int8 {:.0} MiB (precompute {pre8:.0} ms), int16 {:.0} MiB ({pre16:.0} ms)",
        l_ms * 1e6 / coeffs,
        int8.matrix_bytes() as f64 / (1 << 20) as f64,
        int16.matrix_bytes() as f64 / (1 << 20) as f64
    );
    const BATCH: usize = 16;
    for k in kernels() {
        let lanes32 = match k {
            Kernel::Avx512Vnni => 16.0,
            Kernel::AvxVnni => 8.0,
            Kernel::Scalar => 1.0,
        };
        let (t8, got8) = best_of(3, || refs.chunks(BATCH).flat_map(|c| int8.commit_slices_coeff(c, k)).collect::<Vec<_>>());
        assert_eq!(got8, want, "int8 {k:?} differs from the NTT path");
        let macs8 = (M_ROWS * S_PLANES) as f64;
        println!(
            "    int8 [{k:?}]  {t8:.2} ms = {:.2} ns/coeff, {:.2}x the NTT path | {macs8:.0} MAC/coeff = {:.0} vpdpbusd/coeff",
            t8 * 1e6 / coeffs,
            l_ms / t8,
            macs8 / (4.0 * lanes32)
        );
        let (t16, got16) = best_of(3, || refs.chunks(BATCH).flat_map(|c| int16.commit_slices_coeff(c, k)).collect::<Vec<_>>());
        assert_eq!(got16, want, "int16 {k:?} differs from the NTT path");
        let macs16 = (SIS_RANK * RING_DIM * A16_PLANES) as f64;
        println!(
            "    int16[{k:?}]  {t16:.2} ms = {:.2} ns/coeff, {:.2}x the NTT path | {macs16:.0} MAC/coeff = {:.0} vpdpwssd/coeff",
            t16 * 1e6 / coeffs,
            l_ms / t16,
            macs16 / (2.0 * lanes32)
        );
    }
}

fn main() {
    println!("threads={} kernels {:?}", par::threads(), kernels());
    amdahl_and_leaf(16);
    amdahl_and_leaf(20);
}
