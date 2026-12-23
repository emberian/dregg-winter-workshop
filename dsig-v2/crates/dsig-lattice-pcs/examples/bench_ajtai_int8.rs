//! Benchmark of `Ring71` `int8` / `int16` Ajtai leaf commitment (`ajtai_int8.rs`) against the
//! CRT/NTT path (`commit_fp`).
//!
//! `RUSTFLAGS='-C target-cpu=native' cargo run --release -p dsig-lattice-pcs --example bench_ajtai_int8`

use std::time::Instant;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::ajtai_int8::{
    Int8Ajtai71, Int16Ajtai71, Kernel, commit_slices_tiled_int8, commit_slices_tiled_int16,
};
use dsig_lattice_pcs::commit::{commit_fp_int16, commit_fp};
use dsig_lattice_pcs::params::{OuterLab71Params, GENERAL_LIMBS, LEAF_SCALARS_PER_RING, LIMB_BITS};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::ring71::{DEG71, Ring71Coeff, Ring71Ntt, SecurityTier, decompose_balanced71_into, dot71};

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
    [Kernel::Avx512Vnni, Kernel::AvxVnni, Kernel::Neon, Kernel::Scalar]
        .into_iter()
        .filter(|k| k.available())
        .collect()
}

fn leaf_limbs(params: &OuterLab71Params, evals: &[Fp]) -> Vec<Vec<Ring71Coeff>> {
    let (m_rows, n_col) = (params.shape.m_rows, params.shape.n_col);
    par::map_range(m_rows, 1, |row| {
        let mut limbs = vec![Ring71Coeff::ZERO; GENERAL_LIMBS * n_col];
        let mut split = [Ring71Coeff::ZERO; GENERAL_LIMBS];
        for col in 0..n_col {
            let base = (row * n_col + col) * LEAF_SCALARS_PER_RING;
            let mut raw = [Fp::ZERO; DEG71];
            raw[..LEAF_SCALARS_PER_RING].copy_from_slice(&evals[base..base + LEAF_SCALARS_PER_RING]);
            decompose_balanced71_into(&Ring71Coeff(raw), LIMB_BITS, &mut split);
            for (l, limb) in split.iter().enumerate() {
                limbs[l * n_col + col] = *limb;
            }
        }
        limbs
    })
}

fn leaf_ntt(mat: &[Vec<Ring71Ntt>], limbs: &[Vec<Ring71Coeff>]) -> Vec<Vec<Ring71Coeff>> {
    par::map_range(limbs.len(), 1, |row| {
        let v: Vec<Ring71Ntt> = limbs[row].iter().map(Ring71Coeff::to_ntt).collect();
        mat.iter().map(|r| dot71(&r[..v.len()], &v)).collect()
    })
}

fn bench_scale(log_n: usize) {
    let params = OuterLab71Params::setup_for_tier(log_n, SecurityTier::Everyday80, [0x42; 32]).unwrap();
    let n = params.shape.num_scalars();
    let mut rng = XofRng::from_seed([7; 32]);
    let evals: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();

    let (c_simd_ms, st_simd) = best_of(3, || commit_fp_int16(&params, &evals, [0x33; 32]));
    let (c_ntt_ms, st_ntt) = best_of(3, || commit_fp(&params, &evals, [0x33; 32]));
    assert_eq!(st_simd.root, st_ntt.root);
    assert_eq!(st_simd.tier1, st_ntt.tier1);

    let limbs = leaf_limbs(&params, &evals);
    let (l_ntt_ms, want) = best_of(3, || leaf_ntt(&params.a_ntt, &limbs));

    let mut srng = SplitMix64::new(5);
    let point: Vec<Ext5> = (0..log_n).map(|_| srng.ext5()).collect();
    let (p_ms, (_, pf)) = best_of(2, || {
        let mut tr = Transcript::new(b"bench-fp");
        prove_open(&params, &st_simd, &point, &mut tr).unwrap()
    });
    println!(
        "2^{log_n} ({}x{}, k0={}, k1={}): commit_fp_int16 {c_simd_ms:.1} ms vs commit_fp {c_ntt_ms:.1} ms | prove {p_ms:.1} ms | proof {:.1} KiB",
        params.shape.m_rows,
        params.shape.n_col,
        params.shape.kappa_0,
        params.shape.kappa_1,
        pf.wire_bytes() as f64 / 1024.0
    );
    println!("  leaf Ajtai NTT: {l_ntt_ms:.2} ms");
    // Also benchmark pre-packed single-tile GEMM (amortized matrix packing, 64 cols x m_rows).
    let tile_cols = 64.min(params.a_coeff[0].len());
    let tile_mat: Vec<Vec<Ring71Coeff>> = params.a_coeff.iter().map(|r| r[..tile_cols].to_vec()).collect();
    let tile_refs: Vec<&[Ring71Coeff]> = limbs.iter().map(|s| &s[..tile_cols]).collect();
    let tile_ntt_mat: Vec<Vec<Ring71Ntt>> = params.a_ntt.iter().map(|r| r[..tile_cols].to_vec()).collect();
    let tile_limbs_owned: Vec<Vec<Ring71Coeff>> = tile_refs.iter().map(|s| s.to_vec()).collect();
    let (tile_ntt_ms, tile_want) = best_of(5, || leaf_ntt(&tile_ntt_mat, &tile_limbs_owned));
    let a16 = Int16Ajtai71::from_coeffs(&tile_mat);
    let a8 = Int8Ajtai71::from_coeffs(&tile_mat);
    for k in kernels() {
        let (t16, got16) = best_of(3, || commit_slices_tiled_int16(&params.a_coeff, &limbs, k));
        assert_eq!(got16, want, "int16 {k:?} mismatch");
        let (t8, got8) = best_of(3, || commit_slices_tiled_int8(&params.a_coeff, &limbs, k));
        assert_eq!(got8, want, "int8 {k:?} mismatch");
        let (p16, pgot16) = best_of(5, || a16.commit_slices_coeff(&tile_refs, k));
        assert_eq!(pgot16, tile_want);
        let (p8, pgot8) = best_of(5, || a8.commit_slices_coeff(&tile_refs, k));
        assert_eq!(pgot8, tile_want);
        println!(
            "  leaf Ajtai [{k:?}]: streaming int16 {t16:.2} ms | int8 {t8:.2} ms || pre-packed 64-col tile: int16 {p16:.2} ms ({:.2}x NTT {:.2}ms), int8 {p8:.2} ms ({:.2}x NTT)",
            tile_ntt_ms / p16,
            tile_ntt_ms,
            tile_ntt_ms / p8,
        );
    }
}

fn main() {
    println!("threads={} kernels={:?} best={:?}", par::threads(), kernels(), Kernel::best());
    bench_scale(16);
    bench_scale(18);
}
