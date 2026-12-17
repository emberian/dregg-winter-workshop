//! Before-vs-after benchmark of `FastBool` (`ePrint 2026/3264`) packed-word Booleanity &
//! packed-trit histogram opening sumcheck vs. the legacy dense `eq(tau, x)` `ZeroCheck` baseline
//! at `N = 2^20` and `N = 2^24` for both `ColumnKind::Bit` and `ColumnKind::Ternary`.
//!
//! Run: `cargo run --release -p dsig-lattice-pcs --example bench_fastbool`

use std::time::Instant;

use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{eq_table, fold_into, mle_eval_base};
use dsig_field::rng::SplitMix64;
use dsig_field::sumcheck::multivariate_message;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::commit::{PackedWitness, commit_bits_packed};
use dsig_lattice_pcs::fastbool::{
    FastBoolParams, forward_packed_bits, sample_fastbool_lambda,
};
use dsig_lattice_pcs::params::{OuterLab71Params, ColumnKind};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::sumcheck::{
    OpeningTerms, ZeroCheck, fastbool_point_eq_k, prepare_point_eq_bits,
    prepare_point_eq_ternary, prove_opening_sumcheck, verify_opening_sumcheck,
};
use dsig_lattice_pcs::ternary_bonsai::{PackedTernaryTile, commit_ternary_packed};
use dsig_lattice_pcs::verifier::verify_open;

fn fold_swap(v: &mut Vec<Ext5>, scratch: &mut Vec<Ext5>, r: Ext5) {
    scratch.resize(v.len() / 2, Ext5::ZERO);
    fold_into(v, r, scratch);
    core::mem::swap(v, scratch);
}

/// Exact legacy dense `eq(tau, x)` `ZeroCheck` opening sumcheck (the pre-`FastBool` implementation
/// of `sumcheck.rs`, including `mle_eval_base` + `eq_table(point)` + `eq_table(tau)`).
fn legacy_dense_opening_sumcheck(w_base: &[Fp], point: &[Ext5], is_trit: bool) -> (f64, usize) {
    let m = point.len();
    let t0 = Instant::now();
    let _v = mle_eval_base(w_base, point);
    let mut eq_eval = eq_table(point);
    let mut tr = Transcript::new(b"legacy-sc");
    let c_sq = tr.challenge::<Ext5>();
    let c_eval = tr.challenge::<Ext5>();
    let c_zero = tr.challenge::<Ext5>();
    let tau: Vec<Ext5> = (0..m).map(|_| tr.challenge::<Ext5>()).collect();
    let mut eq_tau = eq_table(&tau);
    let tf: [Fp; 5] = core::array::from_fn(|t| Fp::new(t as u64));
    let pts: &[usize] = if is_trit { &[0, 2, 3, 4] } else { &[0, 2, 3] };

    let evals = par::fold_range(
        w_base.len() / 2,
        2048,
        || [Ext5::ZERO; 5],
        |mut acc, j| {
            let (w0, dw) = (w_base[2 * j], w_base[2 * j + 1] - w_base[2 * j]);
            let (e0, de) = (eq_eval[2 * j], eq_eval[2 * j + 1] - eq_eval[2 * j]);
            let (t0, dt) = (eq_tau[2 * j], eq_tau[2 * j + 1] - eq_tau[2 * j]);
            for &t in pts {
                let wt = w0 + tf[t] * dw;
                let et = e0 + de.mul_base(tf[t]);
                let tt = t0 + dt.mul_base(tf[t]);
                let z = if is_trit { wt * (wt - Fp::ONE) * (wt + Fp::ONE) } else { wt * (Fp::ONE - wt) };
                acc[t] += c_sq.mul_base(wt * wt) + (c_eval * et).mul_base(wt) + (c_zero * tt).mul_base(z);
            }
            acc
        },
        |a, b| core::array::from_fn(|i| a[i] + b[i]),
    );
    tr.absorb_field(b"legacy/r", &[evals[0], evals[2], evals[3]]);
    if is_trit {
        tr.absorb_field(b"legacy/p4", &[evals[4]]);
    }
    let r0 = tr.challenge::<Ext5>();
    let w: Vec<Ext5> = par::map_range(w_base.len() / 2, 4096, |j| {
        r0.mul_base(w_base[2 * j + 1] - w_base[2 * j]) + Ext5::from_base(w_base[2 * j])
    });
    let mut scratch = Vec::new();
    fold_swap(&mut eq_eval, &mut scratch, r0);
    fold_swap(&mut eq_tau, &mut scratch, r0);

    let peak_table_bytes = (w.len() + eq_eval.len() + eq_tau.len()) * EXT_BYTES
        + (w_base.len() * 2) * EXT_BYTES; // `eq_eval` + `eq_tau` at round 0 before fold
    let degree = if is_trit { 4 } else { 3 };
    let mut tables = vec![w, eq_eval, eq_tau];
    let summand = |v: &[Ext5]| {
        let z = if is_trit { v[0] * (v[0] - Ext5::ONE) * (v[0] + Ext5::ONE) } else { v[0] * (Ext5::ONE - v[0]) };
        c_sq * v[0].square() + c_eval * v[1] * v[0] + c_zero * v[2] * z
    };
    for _ in 1..m {
        let msg = multivariate_message(&tables, degree, &summand);
        tr.absorb_field(b"legacy/r", &msg);
        let r = tr.challenge::<Ext5>();
        for tab in &mut tables {
            fold_swap(tab, &mut scratch, r);
        }
    }
    (t0.elapsed().as_secs_f64() * 1e3, peak_table_bytes)
}

fn main() {
    println!("threads={}", par::threads());
    println!("=== FastBool (ePrint 2026/3264) & Packed-Trit Sumcheck Benchmark: Before vs After ===");
    println!(
        "{:<8} {:<10} | {:>10} {:>10} {:>8} | {:>10} {:>10} {:>7} | {:>10} {:>10} {:>9}",
        "Scale", "Kind", "Legacy ms", "Fast ms", "Speedup", "LegTbl MB", "NewTbl MB", "TblRed", "Prove ms", "Verify ms", "Proof KiB"
    );
    println!("{}", "-".repeat(122));

    for &log_n in &[20usize, 24] {
        let n = 1usize << log_n;
        let mut rng = SplitMix64::new(0xFA57_0000 + log_n as u64);
        let point: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
        let params = OuterLab71Params::setup_norm1(log_n, [0x42; 32]).unwrap();
        let fb_params = FastBoolParams::for_num_vars(log_n).unwrap();

        // 1. Dense Bit `{0, 1}` column
        let words: Vec<u64> = (0..n / 64).map(|_| rng.next_u64()).collect();
        let st_bit = commit_bits_packed(&params, &words, [0x11; 32]);

        let (leg_bit_ms, leg_bit_tbl) = legacy_dense_opening_sumcheck(&st_bit.evals, &point, false);

        // New FastBool isolated Phase-1 (prepare PointEq + 5-layer ternary projection + packed-word sumcheck)
        let k_bit = fastbool_point_eq_k(log_n, fb_params.upper_vars());
        let t_fb = Instant::now();
        let mut tr_fb = Transcript::new(b"fastbool-bench");
        let (v_bit, w_prep) = prepare_point_eq_bits(&words, &point, k_bit);
        let wt_bit: u128 = words.iter().map(|w| w.count_ones() as u128).sum();
        let fwd = forward_packed_bits(fb_params, &words, &mut tr_fb);
        let lambda = sample_fastbool_lambda(&mut tr_fb);
        let terms_bit = OpeningTerms {
            c_sq: tr_fb.challenge(),
            c_eval: tr_fb.challenge(),
            c_zero: tr_fb.challenge(),
            zero: ZeroCheck::FastBool,
        };
        let (msgs_bit, z_bit, fin_bit) = prove_opening_sumcheck(
            &mut tr_fb,
            &st_bit.evals,
            &st_bit.packed,
            w_prep,
            &terms_bit,
            Some((&fwd, &lambda)),
            &[],
        );
        let fast_bit_ms = t_fb.elapsed().as_secs_f64() * 1e3;
        // Sanity verify isolated sumcheck
        let mut vtr_fb = Transcript::new(b"fastbool-bench");
        let (cores_v, lam_v) = dsig_lattice_pcs::fastbool::verifier_absorb_and_sample(fb_params, &fwd.proof, &mut vtr_fb).unwrap();
        let tv_terms = OpeningTerms {
            c_sq: vtr_fb.challenge(),
            c_eval: vtr_fb.challenge(),
            c_zero: vtr_fb.challenge(),
            zero: ZeroCheck::FastBool,
        };
        let claim_bit = tv_terms.c_sq.mul_base(Fp::from_u128(wt_bit))
            + tv_terms.c_eval * v_bit
            + fwd.proof.dot_lambda(&lam_v);
        let (fc_bit, zv_bit) = verify_opening_sumcheck(&mut vtr_fb, claim_bit, &msgs_bit);
        assert_eq!(zv_bit, z_bit);
        assert_eq!(
            tv_terms.summand(fin_bit, dsig_field::poly::eq_eval(&point, &zv_bit), cores_v.eval_weight_at(&lam_v, &zv_bit)),
            fc_bit
        );
        let new_bit_tbl = 2 * (n >> k_bit) * EXT_BYTES; // `w_cur` + `w_eff` materialized at `N / 2^k`

        // Full end-to-end OuterLab71 `prove_open` & `verify_open`
        let tp = Instant::now();
        let (v_open_b, pf_b) = prove_open(&params, &st_bit, &point, &mut Transcript::new(b"e2e-b")).unwrap();
        let prv_b_ms = tp.elapsed().as_secs_f64() * 1e3;
        let tv = Instant::now();
        verify_open(&params, &st_bit.root, &point, v_open_b, ColumnKind::Bit, None, &pf_b, &mut Transcript::new(b"e2e-b")).unwrap();
        let vfy_b_ms = tv.elapsed().as_secs_f64() * 1e3;

        println!(
            "2^{:<6} {:<10} | {:>10.2} {:>10.2} {:>7.2}x | {:>10.2} {:>10.2} {:>6.1}x | {:>10.2} {:>10.2} {:>9.2}",
            log_n,
            "Bit {0,1}",
            leg_bit_ms,
            fast_bit_ms,
            leg_bit_ms / fast_bit_ms,
            leg_bit_tbl as f64 / (1024.0 * 1024.0),
            new_bit_tbl as f64 / (1024.0 * 1024.0),
            leg_bit_tbl as f64 / new_bit_tbl as f64,
            prv_b_ms,
            vfy_b_ms,
            pf_b.wire_bytes() as f64 / 1024.0,
        );
        drop(st_bit);

        // 2. Dense Ternary `{-1, 0, +1}` column
        let side = 1usize << (log_n / 2);
        let tile = PackedTernaryTile::sample_bonsai_tile(side, side, log_n, 0x7E24_0000 + log_n as u64);
        let (st_tern, _) = commit_ternary_packed(&params, &tile, [0x22; 32]);

        let (leg_t_ms, leg_t_tbl) = legacy_dense_opening_sumcheck(&st_tern.evals, &point, true);

        let t_tr = Instant::now();
        let mut tr_t = Transcript::new(b"trit-bench");
        let (v_t, w_prep_t) = prepare_point_eq_ternary(&tile.pos_words, &tile.neg_words, &point);
        let terms_t = OpeningTerms {
            c_sq: tr_t.challenge(),
            c_eval: tr_t.challenge(),
            c_zero: tr_t.challenge(),
            zero: ZeroCheck::Trit,
        };
        let tau_t: Vec<Ext5> = (0..log_n).map(|_| tr_t.challenge()).collect();
        let (msgs_t, z_t, fin_t) = prove_opening_sumcheck(
            &mut tr_t,
            &st_tern.evals,
            &PackedWitness::Ternary { pos: tile.pos_words.clone(), neg: tile.neg_words.clone() },
            w_prep_t,
            &terms_t,
            None,
            &tau_t,
        );
        let fast_t_ms = t_tr.elapsed().as_secs_f64() * 1e3;
        let wt_t: u128 = tile
            .pos_words
            .iter()
            .zip(&tile.neg_words)
            .map(|(p, n)| (p.count_ones() + n.count_ones()) as u128)
            .sum();
        let mut vtr_t = Transcript::new(b"trit-bench");
        let vt_terms = OpeningTerms {
            c_sq: vtr_t.challenge(),
            c_eval: vtr_t.challenge(),
            c_zero: vtr_t.challenge(),
            zero: ZeroCheck::Trit,
        };
        let vtau_t: Vec<Ext5> = (0..log_n).map(|_| vtr_t.challenge()).collect();
        let claim_t = vt_terms.c_sq.mul_base(Fp::from_u128(wt_t)) + vt_terms.c_eval * v_t;
        let (fc_t, zv_t) = verify_opening_sumcheck(&mut vtr_t, claim_t, &msgs_t);
        assert_eq!(zv_t, z_t);
        assert_eq!(
            vt_terms.summand(fin_t, dsig_field::poly::eq_eval(&point, &zv_t), dsig_field::poly::eq_eval(&vtau_t, &zv_t)),
            fc_t
        );
        // Materialized `w_cur` (`N/16`) + `eq_tau_lo` (`N/8` -> `N/16`) + `lo` (`N/16`)
        let new_t_tbl = ((n >> 3) + 2 * (n >> 4)) * EXT_BYTES;

        let tp_t = Instant::now();
        let (v_open_t, pf_t) = prove_open(&params, &st_tern, &point, &mut Transcript::new(b"e2e-t")).unwrap();
        let prv_t_ms = tp_t.elapsed().as_secs_f64() * 1e3;
        let tv_t = Instant::now();
        verify_open(&params, &st_tern.root, &point, v_open_t, ColumnKind::Ternary, None, &pf_t, &mut Transcript::new(b"e2e-t")).unwrap();
        let vfy_t_ms = tv_t.elapsed().as_secs_f64() * 1e3;

        println!(
            "2^{:<6} {:<10} | {:>10.2} {:>10.2} {:>7.2}x | {:>10.2} {:>10.2} {:>6.1}x | {:>10.2} {:>10.2} {:>9.2}",
            log_n,
            "Ternary",
            leg_t_ms,
            fast_t_ms,
            leg_t_ms / fast_t_ms,
            leg_t_tbl as f64 / (1024.0 * 1024.0),
            new_t_tbl as f64 / (1024.0 * 1024.0),
            leg_t_tbl as f64 / new_t_tbl as f64,
            prv_t_ms,
            vfy_t_ms,
            pf_t.wire_bytes() as f64 / 1024.0,
        );
    }
}
