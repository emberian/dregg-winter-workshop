//! Issue one independently deliverable, padded Standard128 floor certificate.
//! Usage: upgrade_producer genesis|upgrade|hol OUTPUT
use panzk_zkvm::{
    floor_checker::{FLOOR_PROFILE, MethodShape, ZkHolFloor, ZkLeanFloor},
    floor_hol::{GateStep, upgrade_gate_dag},
    zklean::ZkLeanTables,
};
use std::{fs, io::Write, time::Instant};

fn main() {
    const METHODS: &[MethodShape] = &[(0, false, false), (1, true, false), (2, false, true)];
    let mut args = std::env::args().skip(1);
    let role = args.next().expect("expected genesis, upgrade or hol");
    let dest = args.next().expect("expected a fresh output path");
    assert!(args.next().is_none());
    let start = Instant::now();
    let cert = match role.as_str() {
        "genesis" | "upgrade" => {
            let source = if role == "genesis" {
                include_str!("../artifacts/zklean_upgrade_floorref.zlwit")
            } else {
                include_str!("../artifacts/zklean_upgrade.zlwit")
            };
            let tables = ZkLeanTables::parse(source).unwrap();
            ZkLeanFloor::upgrade_gate()
                .unwrap()
                .certify(&tables, METHODS, [12; 32])
                .unwrap()
        }
        "hol" => {
            let (dag, target) = upgrade_gate_dag(GateStep::New).unwrap();
            ZkHolFloor::upgrade_gate()
                .unwrap()
                .certify(&dag, target, METHODS, [13; 32])
                .unwrap()
        }
        _ => panic!("expected genesis, upgrade or hol"),
    };
    assert!(cert.proof.smooth_bucket.is_some());
    let bytes = cert.to_bytes();
    fs::File::create_new(dest)
        .unwrap()
        .write_all(&bytes)
        .unwrap();
    println!(
        "{role} {FLOOR_PROFILE:?} {} bytes {:?}",
        bytes.len(),
        start.elapsed()
    );
}
