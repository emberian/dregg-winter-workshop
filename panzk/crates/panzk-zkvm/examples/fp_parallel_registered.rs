//! A receiver-selected Lean book verifies four real q22 Qrom148 leaf PCS
//! openings inside a two-level fixed-point RAM proof. Use separate issue
//! and check processes with independently chosen book files.
use dsig_binfield::BinDigest;
use panzk_zkvm::{
    dag_pcd::DagPcdSecurityBudget,
    fixed_point_recursion::{FixedPointRegistration, FixedPointVerifier},
    gigacircuit_ram::{
        GigacircuitShardSpec, GigacircuitSparseRamSharder, SparseRamOp,
        embedded_gigacircuit_shard_program, sparse_dict_digests,
    },
    sem_vm::{HashSpongeKind, SemVmProgram},
};
use std::{collections::BTreeMap, env, fs, path::Path, time::Instant};

fn fixture() -> Vec<GigacircuitShardSpec> {
    use SparseRamOp::{Read, Write};
    let a0 = 0x0000_1000_0000_0040;
    let a1 = 0x0000_7fff_8000_0108;
    let a2 = 0x1234_5678_9abc_def0;
    let a3 = 0xdead_beef_cafe_0008;
    let initial = BTreeMap::from([(a0, 100), (a1, 200)]);
    let ops = [
        Read { addr: a0, val: 100 },
        Write { addr: a0, val: 125 },
        Write { addr: a0, val: 150 },
        Write { addr: a1, val: 250 },
        Read { addr: a0, val: 150 },
        Write { addr: a0, val: 999 },
        Write { addr: a2, val: 777 },
        Read { addr: a2, val: 777 },
        Read { addr: a1, val: 250 },
        Write { addr: a1, val: 500 },
        Read { addr: a2, val: 777 },
        Write { addr: a2, val: 888 },
        Read { addr: a0, val: 999 },
        Read { addr: a1, val: 500 },
        Read { addr: a2, val: 888 },
        Write {
            addr: a3,
            val: 2387,
        },
    ];
    let (specs, final_ram) = GigacircuitSparseRamSharder::partition_ram_trace(&initial, &ops, 4)
        .expect("public fixture partitions");
    assert_eq!(final_ram.get(&a3), Some(&2387));
    specs
}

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
    let registration = FixedPointRegistration::from_book(
        &program_bytes,
        &expected,
        (role == "issue").then(|| Path::new(&plans).to_path_buf()),
    )
    .expect("book registration");
    let leaf = embedded_gigacircuit_shard_program().expect("pinned RAM leaf book");
    let verifier = FixedPointVerifier::new_registered(leaf, registration.program())
        .expect("receiver matrix registry");
    let specs = fixture();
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
