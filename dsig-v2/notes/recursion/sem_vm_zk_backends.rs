//! `sem_vm`'s hiding mode on its two opening backends: `ZK-Ligero` (`ZKO2`, the shipped one) and
//! Disjoint-Coset Interleaved ZK BaseFold (`ZKB1`). Proof bytes with the opening's parts, prove
//! and verify times (min over `reps`), and, built with `--features dsig-field/opcount`, the
//! verifier's operations by phase.
//!
//! Kept beside `dsig-v2/notes/recursion.md`, not built: copy it to
//! `panzk/crates/panzk-zkvm/examples/` in a copy of the tree with `measure.patch` and
//! `zk-backend.patch` applied (`SEMVM_ZK_PCS=basefold` selects the BaseFold backend there).
//!
//! `SEMVM_ZK_PCS=<ligero|basefold> DSIG_THREADS=<n> cargo run --release -p panzk-zkvm --example sem_vm_zk_backends <tree|merkle> <e80|s128> <reps> <sizes...>`
//! (`DSIG_SLAB_TRACE=1` adds the prover's phases, `LANEV_TMARK=1` the verifier's.)

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use dsig_field::opcount::{ENABLED, OPS, mark, mark_reset, snapshot};
use dsig_slab::zk::ZkSlabOpening;
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemVmProgram, SemVmZkProof, zk_pcs_mode};

fn alloc_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.push(fst);
    arena.push(snd);
    ptr
}

fn alloc_hash(arena: &mut Vec<u64>, h: [u64; 4]) -> u64 {
    if !(arena.len() / 2).is_multiple_of(2) {
        arena.extend([0, 0]);
    }
    let ptr = (arena.len() / 2) as u64;
    arena.extend_from_slice(&h);
    ptr
}

fn sample_tree(arena: &mut Vec<u64>, depth: usize, seed: u64) -> u64 {
    if depth == 0 {
        return alloc_cons(arena, 0, seed);
    }
    let lp = sample_tree(arena, depth - 1, seed.wrapping_mul(17).wrapping_add(3));
    let rp = sample_tree(arena, depth - 1, seed.wrapping_mul(31).wrapping_add(11));
    let pair = alloc_cons(arena, lp, rp);
    alloc_cons(arena, 1, pair)
}

fn merkle_path(arena: &mut Vec<u64>, depth: usize) -> (u64, u64) {
    alloc_cons(arena, 0, 0);
    let leaf_ptr = alloc_hash(arena, [0xAA01, 0xBB02, 0xCC03, 0xDD04]);
    let mut next = 0u64;
    for d in (0..depth).rev() {
        let d = d as u64;
        let sib = alloc_hash(arena, [0x1000 + d, 0x2000 + 3 * d, 0x3000 + 7 * d, 0x4000 + 11 * d]);
        let meta = alloc_cons(arena, d & 1, sib);
        next = alloc_cons(arena, meta, next);
    }
    (leaf_ptr, next)
}

fn opening_parts(proof: &SemVmZkProof) -> String {
    match &proof.opening {
        ZkSlabOpening::Ligero(o) => {
            let l = &o.trace.ligero;
            format!(
                "ligero: batch {} | u_trace+a {} | row_sc {} | z_blind {} ({} ext) | opened_cols {} ({} words) | siblings {}",
                o.batch.byte_len(),
                320 * 8 + 40,
                l.row_sumcheck.len() * 80 + 80,
                l.z_blind.len() * 40,
                l.z_blind.len(),
                l.opened_cols.len() * 8,
                l.opened_cols.len(),
                l.siblings.len()
            )
        }
        ZkSlabOpening::CosetBaseFold(o) => {
            let b = &o.basefold;
            let salt = match o.profile {
                BinZkProfile::Everyday80 => 16,
                BinZkProfile::Standard128 => 32,
            };
            let q = b.stage0.salts.len() / salt;
            let inner_fibers: usize = b.inner.iter().map(|i| i.missing_fibers.len() * 40).sum();
            let inner_sibs: usize = b.inner.iter().map(|i| i.siblings.len()).sum();
            format!(
                "basefold: batch {} | u_trace+a+mask {} | fold_sc {} ({} folds) | inner_roots {} ({}) | final {} (2^{}) | queries {} | stage0 fibers_m {} fibers_omega {} salts {} siblings {} | inner fibers {} siblings {}",
                o.batch.byte_len(),
                320 * 8 + 80,
                b.fold_sumcheck.len() * 80,
                b.fold_sumcheck.len(),
                b.inner_roots.iter().map(|r| r.as_bytes().len()).sum::<usize>(),
                b.inner_roots.len(),
                b.final_coeffs.len() * 40,
                b.final_coeffs.len().trailing_zeros(),
                q,
                b.stage0.fibers_m.len() * 8,
                b.stage0.fibers_omega.len() * 40,
                b.stage0.salts.len(),
                b.stage0.siblings.len(),
                inner_fibers,
                inner_sibs
            )
        }
    }
}

fn report(label: &str, prog: &SemVmProgram, exec: &SemExecution, profile: BinZkProfile, prove_reps: usize, reps: usize) {
    let mode = zk_pcs_mode();
    println!("\n=== {label} | {mode:?} | {profile:?} | threads {} ===", dsig_field::par::threads());
    eprintln!("\n=== {label} | {mode:?} | {profile:?} ===");
    let layout = prog.zk_layout(exec).expect("zk layout");
    println!("zk table: data half 2^{} bits ({} words)", layout.bit_vars(), layout.words());

    let mut best_prove = f64::INFINITY;
    let mut best_verify = f64::INFINITY;
    let mut proof = None;
    for rep in 0..prove_reps {
        eprintln!("-- rep {rep} prove");
        let t0 = Instant::now();
        let p = prog.prove_zk_with_fixed_seed_for_testing(exec, profile, [0x5a; 32]).expect("prove zk");
        best_prove = best_prove.min(t0.elapsed().as_secs_f64());
        proof = Some(p);
    }
    let proof = proof.expect("one rep");
    for rep in 0..reps {
        eprintln!("-- rep {rep} verify");
        let before = snapshot();
        mark_reset();
        let t1 = Instant::now();
        prog.verify_zk(&exec.statement, profile, &proof).expect("verify zk");
        best_verify = best_verify.min(t1.elapsed().as_secs_f64());
        if ENABLED && rep == 0 {
            let after = snapshot();
            let d: Vec<String> =
                OPS.iter().zip(before.iter().zip(after)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect();
            println!("verify ops: {}", d.join(" "));
        }
    }
    println!(
        "proof {} B, opening {} B ({:.1}%), coprocessors {} B",
        proof.byte_len(),
        proof.opening.byte_len(),
        100.0 * proof.opening.byte_len() as f64 / proof.byte_len() as f64,
        proof.byte_len() - proof.opening.byte_len()
    );
    println!("opening parts: {}", opening_parts(&proof));
    println!("prove min {:.3} s (over {prove_reps}), verify min {:.2} ms (over {reps})", best_prove, 1e3 * best_verify);

    // One refusal: a flipped byte inside the opening's query payload must be rejected.
    let wire = proof.opening.to_bytes();
    let mut bad = wire.clone();
    let at = wire.len() * 3 / 4;
    bad[at] ^= 0x10;
    match ZkSlabOpening::from_bytes(&bad) {
        Some(o) => {
            let mut tampered = proof.clone();
            tampered.opening = o;
            let r = prog.verify_zk(&exec.statement, profile, &tampered);
            println!("refusal (byte {at} of {} flipped): {}", wire.len(), if r.is_err() { "rejected" } else { "ACCEPTED" });
            assert!(r.is_err(), "a tampered opening verified");
        }
        None => println!("refusal (byte {at} of {} flipped): does not decode", wire.len()),
    }
    mark("(harness end)");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let which = args.first().map_or("tree", String::as_str);
    let profile = match args.get(1).map(String::as_str) {
        Some("s128") => BinZkProfile::Standard128,
        _ => BinZkProfile::Everyday80,
    };
    let reps: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(3);
    let sizes: Vec<usize> = args.iter().skip(3).filter_map(|s| s.parse().ok()).collect();
    // One prove (and `reps` verifies) for the two large tables on one thread: their proves run for
    // minutes, and the bench lock is shared.
    let prove_reps_for = |big: bool| if big && dsig_field::par::threads() == 1 { 1 } else { reps };
    if which == "tree" {
        let prog = SemVmProgram::embedded_recursive_tree().expect("tree book");
        for depth in if sizes.is_empty() { vec![10, 13] } else { sizes } {
            let mut arena = Vec::new();
            let root = sample_tree(&mut arena, depth, 0x1234_5678_9ABC_DEF0);
            let exec = prog.execute(0, root, 0, 1 << 40, [1, 2, 3, 4], arena).expect("execute");
            report(&format!("tree {depth}"), &prog, &exec, profile, prove_reps_for(depth >= 13), reps);
        }
    } else {
        let prog = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).expect("merkle book");
        for depth in if sizes.is_empty() { vec![512, 4096] } else { sizes } {
            let mut arena = Vec::new();
            let (leaf, head) = merkle_path(&mut arena, depth);
            let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).expect("execute");
            report(&format!("merkle {depth}"), &prog, &exec, profile, prove_reps_for(depth >= 4096), reps);
        }
    }
}
