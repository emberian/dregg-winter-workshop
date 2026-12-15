//! End-to-end benchmark of `dsig-lattice-pcs` at `N in {2^16, 2^20, 2^24}`: wire proof size (`KiB`)
//! and setup/commit/prove/verify latencies (`ms`).

use std::time::Instant;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::commit::{commit_bits_packed, commit_fp, commit_sparse_ones};
use dsig_lattice_pcs::params::{AkitaParams, ColumnKind};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::verifier::verify_open;

fn main() {
    println!(
        "=== dsig-lattice-pcs 2-Tier Ring71 + OuterLab + Exact-l2 Tail Benchmark ===",
    );
    println!(
        "{:<10} {:<18} {:>10} {:>11} {:>11} {:>11} {:>11}",
        "Scale N", "Column Kind", "Proof KiB", "Setup ms", "Commit ms", "Prove ms", "Verify ms"
    );
    println!("{}", "-".repeat(88));

    // Size control for 30 × 456 u64s padded to 2^20 bits. This opens
    // an ordinary prime-field MLE, not a cross-field parity relation.
    let row_control = std::env::args().any(|s| s == "--row-control");
    let scales: &[usize] = if row_control { &[20] } else { &[16, 20, 24] };
    for &log_n in scales {
        let t_setup = Instant::now();
        let params = if row_control {
            use dsig_lattice_pcs::ring71::SecurityTier;
            println!("Standard128 dense bit capacity control");
            if std::env::args().any(|s| s == "--norm1") {
                AkitaParams::setup_norm1_for_tier(log_n, SecurityTier::Standard128, [0x42; 32])
            } else {
                AkitaParams::setup_for_tier(log_n, SecurityTier::Standard128, [0x42; 32])
            }
        } else {
            AkitaParams::setup(log_n, [0x42; 32])
        }.unwrap();
        let setup_ms = t_setup.elapsed().as_secs_f64() * 1000.0;
        let n = params.shape.num_scalars();
        let mut rng = SplitMix64::new(1000 + log_n as u64);
        let point: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();

        if !row_control {
            // 1. Shout Sparse One-Hot (`d = 4` nonzero indicators across `N` entries!)
            let ones = [1usize, n / 7, n / 2 + 3, n - 5];
            let t_com = Instant::now();
            let st_sparse = commit_sparse_ones(&params, &ones, [0x11; 32]);
            let com_sparse_ms = t_com.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(st_sparse.tier1_muls, 0);
            assert_eq!(st_sparse.tier1_adds, 4);

            let t_prv = Instant::now();
            let mut p_tr = Transcript::new(b"bench-sparse");
            let (v_sp, pf_sp) = prove_open(&params, &st_sparse, &point, &mut p_tr).unwrap();
            let prv_sparse_ms = t_prv.elapsed().as_secs_f64() * 1000.0;

            let t_vfy = Instant::now();
            let mut v_tr = Transcript::new(b"bench-sparse");
            verify_open(&params, &st_sparse.root, &point, v_sp, ColumnKind::Bit, Some(4), &pf_sp, &mut v_tr).unwrap();
            let vfy_sparse_ms = t_vfy.elapsed().as_secs_f64() * 1000.0;
            let sp_kib = pf_sp.wire_bytes() as f64 / 1024.0;
            println!(
                "2^{:<8} {:<18} {:>9.2} {:>11.2} {:>11.3} {:>11.2} {:>11.2}",
                log_n, "Shout OneHot(d=4)", sp_kib, setup_ms, com_sparse_ms, prv_sparse_ms, vfy_sparse_ms
            );

        }
        // 2. Dense `{0, 1}` Bit Column
        let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
        let t_com_b = Instant::now();
        let st_bits = commit_bits_packed(&params, &words, [0x22; 32]);
        let com_bits_ms = t_com_b.elapsed().as_secs_f64() * 1000.0;

        let t_prv_b = Instant::now();
        let mut p_tr_b = Transcript::new(b"bench-bits");
        let (v_b, pf_b) = prove_open(&params, &st_bits, &point, &mut p_tr_b).unwrap();
        let prv_bits_ms = t_prv_b.elapsed().as_secs_f64() * 1000.0;

        let t_vfy_b = Instant::now();
        let mut v_tr_b = Transcript::new(b"bench-bits");
        verify_open(&params, &st_bits.root, &point, v_b, ColumnKind::Bit, None, &pf_b, &mut v_tr_b).unwrap();
        let vfy_bits_ms = t_vfy_b.elapsed().as_secs_f64() * 1000.0;
        println!(
            "2^{:<8} {:<18} {:>9.2} {:>11.2} {:>11.3} {:>11.2} {:>11.2}",
            log_n, "Dense Bit {0,1}", pf_b.wire_bytes() as f64 / 1024.0, setup_ms, com_bits_ms, prv_bits_ms, vfy_bits_ms
        );

        if row_control {
            report_bit_wire(&params, &pf_b);
            if std::env::args().any(|s| s == "--norm1") {
                estimate_hidden_linear();
            }
            continue;
        }
        // 3. General `Fp61` (`6` balanced base-`2^11` limbs).
        {
            let evals: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
            let t_com_f = Instant::now();
            let st_fp = commit_fp(&params, &evals, [0x33; 32]);
            let com_fp_ms = t_com_f.elapsed().as_secs_f64() * 1000.0;

            let t_prv_f = Instant::now();
            let mut p_tr_f = Transcript::new(b"bench-fp");
            let (v_f, pf_f) = prove_open(&params, &st_fp, &point, &mut p_tr_f).unwrap();
            let prv_fp_ms = t_prv_f.elapsed().as_secs_f64() * 1000.0;

            let t_vfy_f = Instant::now();
            let mut v_tr_f = Transcript::new(b"bench-fp");
            verify_open(&params, &st_fp.root, &point, v_f, ColumnKind::GeneralFp, None, &pf_f, &mut v_tr_f).unwrap();
            let vfy_fp_ms = t_vfy_f.elapsed().as_secs_f64() * 1000.0;
            println!(
                "2^{:<8} {:<18} {:>9.2} {:>11.2} {:>11.3} {:>11.2} {:>11.2}",
                log_n, "General Fp61(6L)", pf_f.wire_bytes() as f64 / 1024.0, setup_ms, com_fp_ms, prv_fp_ms, vfy_fp_ms
            );
        }
    }
}

fn report_bit_wire(params: &AkitaParams, proof: &dsig_lattice_pcs::prover::AkitaProof) {
    use dsig_field::ext5::EXT_BYTES;
    use dsig_lattice_pcs::outer_lab::{HCommitMsg, TCommitMsg};
    use dsig_lattice_pcs::ring71::RING71_WIRE_BYTES as R;

    let s = &params.shape;
    println!("{} rows × {} rings, {} leaf limbs, root {} B (separate)",
        s.m_rows, s.n_col, s.leaf_limbs, params.commit_wire_bytes());
    let fields = [
        ("tag", 1),
        ("weight", proof.weight.unwrap().to_le_bytes().len()),
        ("FastBool", proof.fastbool_proj.as_ref().unwrap().to_bytes().len()),
        ("sumcheck + final", proof.sumcheck_msgs.wire_bytes() + EXT_BYTES),
        ("row evaluations", proof.row_evals.len() * EXT_BYTES),
        ("u_v", proof.u_v.len() * R),
        ("row nonce", 1),
    ];
    let mut total = 0;
    for (label, bytes) in fields {
        println!("{label}: {bytes} B");
        total += bytes;
    }
    let plan = params.lab_for(ColumnKind::Bit).0;
    println!("OuterLab (bytes): n_in arity t projection traces h nonce");
    for (r, p) in proof.outer_lab.rounds.iter().zip(&plan.rounds) {
        let t = R * match &r.t_msg {
            TCommitMsg::Outer(c) => c.len(),
            TCommitMsg::Direct(cs) => cs.iter().map(Vec::len).sum(),
        };
        let h = R * match &r.h_msg {
            HCommitMsg::Outer(c) => c.len(),
            HCommitMsg::Direct(hs) => hs.len(),
        };
        let projection = r.jl.projection.len();
        let traces = r.jl.trace_elems.len() * R;
        println!("{} {} {t} {projection} {traces} {h} 1", p.n_in, p.arity);
        total += t + projection + traces + h + 1;
    }
    let z = proof.outer_lab.final_witness.len();
    println!("Final witness: {z} B");
    total += z;
    assert_eq!(total, proof.to_bytes().len());
    assert_eq!(total, proof.wire_bytes());
    println!("Proof body: {total} bytes");
}

// A separate sizing exercise. LnpSegment.inf describes the honest witness.
// LNP-Lite alone does not enforce caller bitness or a prior data commitment.
fn estimate_hidden_linear() {
    use dsig_lattice_pcs::lnp_lite::{LnpLiteShape, LnpSegment};
    use dsig_lattice_pcs::ring71::SecurityTier;

    const WORDS: usize = 9_130;
    const CARRY_BITS: usize = 320 * 19;
    let segments = [
        LnpSegment { rings: WORDS, inf: 1 },
        LnpSegment { rings: CARRY_BITS / 64, inf: 1 },
    ];
    let bound_sq = (WORDS * 64 + CARRY_BITS) as u128;
    match LnpLiteShape::new(SecurityTier::Standard128, &segments, bound_sq) {
        Some(shape) => println!(
            "Separate LNP-Lite linear estimate (no caller bit check): {} rings, {} tail rings, {} B",
            WORDS + CARRY_BITS / 64, shape.tail_plan.n0, shape.estimate_bytes()
        ),
        None => println!("No Standard128 LNP-Lite shape for the linear estimate"),
    }
}
