// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bit column of `N = 2^16 .. 2^22` two ways.
//!
//! * Measured: the `OuterLab71` opening, whose bit test is `FastBool` (the norm of the column is
//!   certified by the projection, then one unweighted sum).
//! * Sized from the plan, not run: the same bits as the round-0 witness of `OuterLab` with the
//!   `Phi_71` trace chain `(b, 71 sigma(b), E, sigma(E), e*, f)`. Its norm is certified by the
//!   round-0 Johnson-Lindenstrauss projection, so the unweighted sum needs no other projection, but
//!   the verifier combines that projection over the whole witness.
use std::time::Instant;

use dsig_field::ext5::Ext5;
use dsig_field::fp::P;
use dsig_field::rng::SplitMix64;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::commit::commit_bits_packed;
use dsig_lattice_pcs::fastbool::{FASTBOOL_CHAINS, FASTBOOL_WIDTHS, FastBoolParams};
use dsig_lattice_pcs::jl::{JL_ROWS, jl_proven_sq};
use dsig_lattice_pcs::outer_lab::{OuterLabPlan, estimate_outer_lab_bytes};
use dsig_lattice_pcs::params::{ColumnKind, OuterLab71Params};
use dsig_lattice_pcs::prover::prove_open;
use dsig_lattice_pcs::ring71::{DEG71, SecurityTier};
use dsig_lattice_pcs::verifier::verify_open;

fn fastbool_core_entries(p: &FastBoolParams) -> usize {
    let d = p.radices();
    let mut per_chain = FASTBOOL_WIDTHS[0] * d[0];
    for i in 1..d.len() {
        per_chain += FASTBOOL_WIDTHS[i] * FASTBOOL_WIDTHS[i - 1] * d[i];
    }
    FASTBOOL_CHAINS * per_chain
}

fn main() {
    println!("threads={}", dsig_field::par::threads());
    println!(
        "{:>5} | {:>9} {:>9} {:>9} {:>12} | {:>9} {:>14} {:>10} {:>7}",
        "log N", "prove ms", "verify ms", "proof KiB", "core entries", "wit rings", "JL entries", "est KiB", "no-wrap"
    );
    let tier = SecurityTier::Everyday80;
    for log_n in [16usize, 18, 20, 22] {
        let n = 1usize << log_n;
        let mut rng = SplitMix64::new(0xB175 + log_n as u64);
        let params = OuterLab71Params::setup_norm1_for_tier(log_n, SecurityTier::Everyday80, [0x42; 32]).unwrap();
        let words: Vec<u64> = (0..params.shape.num_rings()).map(|_| rng.next_u64()).collect();
        let state = commit_bits_packed(&params, &words, [0x11; 32]);
        let point: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
        let mut tr = Transcript::new(b"bits-bench");
        let t = Instant::now();
        let (v, proof) = prove_open(&params, &state, &point, &mut tr).unwrap();
        let prove_ms = t.elapsed().as_secs_f64() * 1e3;
        let mut tr = Transcript::new(b"bits-bench");
        let t = Instant::now();
        verify_open(&params, &state.root, &point, v, ColumnKind::Bit, None, &proof, &mut tr).unwrap();
        let verify_ms = t.elapsed().as_secs_f64() * 1e3;
        let cores = fastbool_core_entries(&FastBoolParams::for_num_vars(log_n).unwrap());

        // The direct witness: `n_b` bit rings and their conjugate copies, `n_e` rings each of the
        // packing `E`, `sigma(E)`, `e*`, `f`.
        let n_b = n.div_ceil(DEG71);
        let n_e = n_b.div_ceil(DEG71);
        let n0 = 2 * n_b + 4 * n_e;
        let d = DEG71 as u128;
        let in_bound_sq = n as u128 + 71 * 71 * d * n_b as u128 + n_e as u128 * (2 * d * d * d + 2 * (d * d) * (d * d));
        let plan = OuterLabPlan::build_for_tier(n0, in_bound_sq, tier);
        let no_wrap = jl_proven_sq(in_bound_sq).is_some_and(|b| 2 * b < P as u128);
        match plan {
            Some(plan) => {
                let jl = tier.jl_reps() * JL_ROWS * DEG71 * plan.round0_padded_len();
                println!(
                    "{log_n:>5} | {prove_ms:>9.1} {verify_ms:>9.2} {:>9.1} {cores:>12} | {n0:>9} {jl:>14} {:>10.1} {no_wrap:>7}",
                    proof.wire_bytes() as f64 / 1024.0,
                    estimate_outer_lab_bytes(&plan) as f64 / 1024.0,
                );
            }
            None => println!(
                "{log_n:>5} | {prove_ms:>9.1} {verify_ms:>9.2} {:>9.1} {cores:>12} | {n0:>9} no plan at this size",
                proof.wire_bytes() as f64 / 1024.0
            ),
        }
    }
}
