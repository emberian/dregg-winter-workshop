//! A receiver-selected Lean book verifies four real q22 Qrom148 leaf PCS
//! openings inside a two-level fixed-point RAM proof. Use separate issue
//! and check processes with independently chosen book files.
use dsig_binfield::BinDigest;
use panzk_zkvm::{
    dag_pcd::DagPcdSecurityBudget,
    fixed_point_recursion::{FixedPointRegistration, FixedPointVerifier},
    gigacircuit_ram::{
        GigacircuitShardSpec, GigacircuitSparseRamSharder,
        embedded_gigacircuit_shard_program, q22_registered_fixture, sparse_dict_digests,
    },
    sem_vm::{HashSpongeKind, SemVmProgram},
};
use std::{env, fs, path::Path, time::Instant};

fn combine(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    HashSpongeKind::TurboShake12.hash64([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

fn pins(specs: &[GigacircuitShardSpec]) -> ([u64; 4], [u64; 4]) {
    assert_eq!(specs.len(), 4);
    let views: Vec<_> = specs
        .iter()
        .map(|s| sparse_dict_digests(&s.slots))
        .collect();
    (
        views[0].0,
        combine(
            combine(views[0].1, views[1].1),
            combine(views[2].1, views[3].1),
        ),
    )
}

fn main() {
    let mut args = env::args().skip(1);
    let role = args.next().expect("pin, issue or check");
    let book = args.next().expect("receiver-selected Lean book");
    let pin = args.next().expect("receiver-owned 48-byte book digest pin");
    let program_bytes = fs::read(&book).expect("registered Lean book");
    if role == "pin" {
        assert!(args.next().is_none());
        let program = SemVmProgram::from_lean_book_bytes(&program_bytes)
            .expect("selected Lean book");
        fs::write(pin, program.book_digest()).expect("retained receiver pin");
        println!("pinned receiver-selected 48-byte book digest");
        return;
    }
    let plans = args.next().expect("receiver-selected q22 advice directory");
    let receipt = args.next().expect("receipt path");
    assert!(args.next().is_none());
    let expected: BinDigest = fs::read(pin).expect("receiver book pin")
        .try_into().expect("48-byte book digest pin");
    let leaf = embedded_gigacircuit_shard_program().expect("pinned RAM leaf book");
    let registration = FixedPointRegistration::from_parallel_book(
        &program_bytes,
        &expected,
        (role == "issue").then(|| Path::new(&plans).to_path_buf()),
        leaf,
        include_bytes!("../artifacts/sem_vm/fp_parallel_q22/source.txt"),
    )
    .expect("book registration");
    let verifier = FixedPointVerifier::new_registered(leaf, registration.program())
        .expect("receiver matrix registry");
    let specs = q22_registered_fixture();
    let (pre, post) = pins(&specs);
    let budget = DagPcdSecurityBudget::ZERO_LOSS_128_1M;
    let now = Instant::now();
    match role.as_str() {
        "issue" => {
            let tree = GigacircuitSparseRamSharder::prove_ram_tree_zk(&specs, budget, [0x42; 32])
                .expect("four hiding RAM shards");
            let parent =
                GigacircuitSparseRamSharder::fold_leaves_into_closed_fixed_point_zk_registered(
                    &tree,
                    [0x77; 32],
                    &registration,
                )
                .expect("registered two-level parent");
            let bytes = verifier.encode_receipt(&parent).expect("receipt encoding");
            fs::write(receipt, &bytes).expect("receipt handoff");
            println!("issued {} bytes in {:?}", bytes.len(), now.elapsed());
        }
        "check" => {
            let bytes = fs::read(receipt).expect("latest receipt");
            verifier
                .verify_receipt(&bytes, budget, pre, post)
                .expect("registered cold decision");
            println!("accepted {} bytes in {:?}", bytes.len(), now.elapsed());
        }
        _ => panic!("expected issue or check"),
    }
}
