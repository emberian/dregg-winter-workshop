//! Work and disclosure on public fixtures. Pass --prove to compare full Everyday80 HOL proofs on the same public case.
//! Use --prove-lean to compare both reflected Lean upgrades.
//! Counts only region word rows, hash rows and arena words. Excludes pointer
//! tables, entry, masks, alignment, padding of the PCS domain and the opening.
use dsig_binfield::BinZkProfile;
use panzk_zkvm::{
    floor_hol::{GateStep, HolGateStatement, upgrade_gate_dag},
    sem_vm::{SemExecution, SemVmProgram},
    zolean::{ZoleanCert, ZoleanSmoothBucket, execute_hol_semvm, zkhol_semvm_program},
};
use std::collections::BTreeSet;

type Inputs = BTreeSet<[u64; 8]>;

fn report(name: &str, book: &SemVmProgram, trace: &SemExecution, bucket: &ZoleanSmoothBucket) -> Inputs {
    bucket.to_envelope().check_execution_fits(trace).unwrap();
    bucket.to_envelope().to_trace_shape(book).unwrap();
    let mut rows = Vec::new();
    for ((r, &n), &lv) in book
        .regions()
        .iter()
        .zip(&trace.activation_counts)
        .zip(&bucket.region_lane_vars)
    {
        let lanes = 1usize << lv;
        assert!(n <= lanes);
        rows.push((r.system.word_count * n, r.system.word_count * lanes, r.name.as_str()));
    }
    rows.sort_unstable_by_key(|&(used, reserved, _)| std::cmp::Reverse(reserved - used));
    let live: usize = rows.iter().map(|x| x.0).sum();
    let padded: usize = rows.iter().map(|x| x.1).sum();
    let hashes: Inputs = trace.hash_ops.iter().map(|(x, _)| *x).collect();
    let per = 25 * (book.hash_kind().rounds() + 1);
    let instances = 1usize << bucket.hash_log_instances;
    let arena = 1usize << bucket.arena_log_k;
    assert!(trace.hash_ops.len() <= instances && trace.arena_words.len() <= arena);
    let active = live + per * trace.hash_ops.len() + trace.arena_words.len();
    let reserved = padded + per * instances + arena;
    println!(
        "{name}: live/reserved words {active}/{reserved}, regions {live}/{padded}, arena {}/{arena}, hash {}/{} ({}/{} distinct, {instances} slots)",
        trace.arena_words.len(),
        per * trace.hash_ops.len(),
        per * instances,
        hashes.len(),
        trace.hash_ops.len()
    );
    for (used, capacity, label) in rows.into_iter().take(3) {
        println!("  {label} {used}/{capacity} words");
    }
    hashes
}

fn fixed_budget(book: &SemVmProgram, region_lane_vars: Vec<u8>, hash_log_instances: u8) -> ZoleanSmoothBucket {
    let mut fixed = ZoleanSmoothBucket {
        region_lane_vars,
        arena_log_k: 18,
        hash_log_instances,
        fuel_bucket: 0,
    };
    let mut envelope = fixed.to_envelope();
    envelope.fuel_bucket = None;
    fixed.fuel_bucket = envelope.resolved_fuel_bucket(book).fuel_envelope;
    fixed
}

fn measure(
    name: &str,
    bucket: &ZoleanSmoothBucket,
    prove: impl FnOnce() -> ZoleanCert,
    verify: impl FnOnce(&ZoleanCert),
) {
    let start = std::time::Instant::now();
    let cert = prove();
    let proof_time = start.elapsed();
    let bytes = cert.to_bytes();
    let start = std::time::Instant::now();
    let decoded = ZoleanCert::from_bytes(&bytes).unwrap();
    assert_eq!(decoded.smooth_bucket.as_ref(), Some(bucket));
    verify(&decoded);
    println!(
        "{name} Everyday80: {} bytes, prove {:?}, decode+verify {:?}",
        bytes.len(),
        proof_time,
        start.elapsed()
    );
}

#[cfg(feature = "full")]
fn lean() {
    use panzk_zkvm::{floor_checker::ZkLeanFloor, zklean::ZkLeanTables, zolean::zklean_semvm_program};
    let floor = ZkLeanFloor::upgrade_gate().unwrap();
    let book = zklean_semvm_program();
    // One shared public class for the two fixtures. Includes room for
    // inactive rules. Never select a per-proof subset of this vector.
    let fixed = fixed_budget(
        book,
        vec![
            3, 10, 7, 3, 13, 6, 7, 12, 9, 11, 12, 10, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
        ],
        13,
    );
    let mut seen = Inputs::new();
    for (label, text) in [
        (
            "zkLean floor",
            include_str!("../artifacts/zklean_upgrade_floorref.zlwit"),
        ),
        ("zkLean replacement", include_str!("../artifacts/zklean_upgrade.zlwit")),
    ] {
        let t = ZkLeanTables::parse(text).unwrap();
        let (statement, w) = floor.witness_for(&t).unwrap();
        let (trace, goal) = w.execute(&floor.env).unwrap();
        assert_eq!(goal, statement.goal_hash);
        let auto = ZoleanSmoothBucket::for_execution(book, &trace);
        let inputs = report(&format!("{label} automatic"), book, &trace, &auto);
        report(&format!("{label} fixed"), book, &trace, &fixed);
        if std::env::args().any(|a| a == "--prove-lean") {
            let profile = BinZkProfile::Everyday80;
            let gate = floor.upgrade_floor_gate().unwrap();
            for (class, bucket) in [("fixed", &fixed), ("automatic", &auto)] {
                measure(
                    &format!("{label} {class}"),
                    bucket,
                    || {
                        ZoleanCert::prove_zklean_zk_oblivious(&floor.env, &w, bucket.clone(), profile, [44; 32])
                            .unwrap()
                    },
                    |cert| {
                        assert_eq!(cert.goal_expr_hash, goal);
                        let installed = gate
                            .verify_and_install(cert, profile, dsig_binfield::BinTarget::Qrom128)
                            .unwrap();
                        assert_eq!(Some(installed), statement.upgrade_code);
                    },
                );
            }
        }
        if !seen.is_empty() {
            println!(
                "  {} identical hash inputs across the two statements",
                seen.intersection(&inputs).count()
            );
        }
        seen.extend(inputs);
    }
}

fn main() {
    #[cfg(feature = "full")]
    lean();
    let (dag, k) = upgrade_gate_dag(GateStep::New).unwrap();
    let st = HolGateStatement::from_dag(&dag, k).unwrap();
    let book = zkhol_semvm_program();
    // Fixed before execution. Every rule is available up to the same 2,048
    // bound. Only the table builder, which aggregates several tables, gets 4x.
    // Public control and bus capacity, hash and arena are held fixed here.
    assert_eq!(book.regions()[3].name, "hol_build_tree");
    let fixed = fixed_budget(book, vec![3, 11, 11, 13, 11, 11, 11, 11, 11, 11, 11, 3], 12);
    let (trace, goal) = execute_hol_semvm(&dag, &st.theory, k as usize).unwrap();
    assert_eq!(goal, st.goal_hash);
    let auto = ZoleanSmoothBucket::for_execution(book, &trace);
    let prove = std::env::args().any(|a| a == "--prove");
    for (name, bucket) in [("zkHOL fixed", fixed), ("zkHOL automatic", auto)] {
        report(name, book, &trace, &bucket);
        if !prove {
            continue;
        }
        let profile = BinZkProfile::Everyday80;
        measure(
            name,
            &bucket,
            || {
                ZoleanCert::prove_zkhol_zk_oblivious(&dag, &st.theory, k as usize, bucket.clone(), profile, [91; 32])
                    .unwrap()
            },
            |cert| st.verify(cert, profile).unwrap(),
        );
    }
}
