// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the two verifier calls independently of a specific application.
//! The synthetic 4/17 child and low-byte predicate are test fixtures only.
use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact};
use panzk_zkvm::sem_vm::{SemOutcome, SemTileCounts, SemVmProgram};
use panzk_zkvm::solana_squared::step::{
    Batch, Ledger, Moves, Root, account,
    closing::{
        Place, ProvenLeg,
        cpi::{Contract, Effect, Route, append, pair_salt},
        descriptor,
    },
    fold::{FOLD_OPENING, Keys},
    last_wire::{LastOpening, LastWireProof, hiding},
    span::recursive::mosaic::commitment,
    tx_of,
};
use panzk_zkvm::solana_squared::{Account, net};
use std::{fs, path::Path, process::Command};

fn fixture(n: u32, private: bool) -> Vec<u8> {
    let mut b = b"SLBC".to_vec();
    for w in [1u32, if private { 128 } else { n }, n, if private { 2 } else { 1 }, 0, 0, 0].into_iter().chain(0..n) {
        b.extend(w.to_le_bytes());
    }
    // The two low bytes agree even for a negative two's-complement delta.
    let row = if private {
        vec![(0u64, Some(n)), (255, None), (0, Some(n + 1)), (0, Some(10)), (255, None), (0, Some(n + 1))]
    } else {
        vec![(0, Some(n - 2)), (u64::MAX, None), (0, Some(n - 1))]
    };
    for (constant, word) in row {
        b.extend(constant.to_le_bytes());
        b.extend(u32::from(word.is_some()).to_le_bytes());
        if let Some(i) = word {
            b.extend(i.to_le_bytes());
            b.extend([0, 0]);
        }
    }
    b
}

#[path = "ssq_cpi_smoke/kv.rs"]
mod kv;

fn main() {
    let argv: Vec<_> = std::env::args_os().skip(1).collect();
    if let [emitter, scratch, runner] = &argv[..] {
        return kv::vaults(Path::new(emitter), Path::new(scratch), Path::new(runner));
    }
    let [emitter, scratch] = &argv[..] else { panic!("expected EMITTER SCRATCH") };
    let dir = Path::new(scratch);
    let guest_dir = dir.join("guest");
    let policy_dir = dir.join("policy");
    fs::create_dir(&guest_dir).unwrap();
    fs::create_dir(&policy_dir).unwrap();
    let emit = |args: &[&str]| assert!(Command::new(emitter).current_dir(dir).args(args).status().unwrap().success());
    let book = |name: &str| -> &'static SemVmProgram {
        Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&fs::read(dir.join(name)).unwrap()).unwrap()))
    };
    let code = fixture(18, false);
    let guest = LoadedSlabCircuit::from_slbc_bytes(&code).unwrap();
    let vk = MosaicVkArtifact::from_circuit(&guest);
    let args: Root = std::array::from_fn(|i| u64::from_le_bytes(vk.vk[8 * i..8 * i + 8].try_into().unwrap()));
    fs::write(dir.join("guest.slbc"), code).unwrap();
    emit(&["--mosaic-port-leg", "guest.slbc", "1", "9", "guest.semstate"]);
    let port = book("guest.semstate");
    let seed = [5; 4];
    let caller = [11; 4];
    let key = [12; 4];
    let salt = pair_salt(seed, Moves { asset: 9, lamports: 0, amount: -13 });
    let tx = tx_of(&salt, &[], [caller, key].into_iter());
    let inst = [33; 4];
    let place = Place { tx, key, nonce: 0, slot: 0, inst };
    let pre = commitment(&[19]);
    let effect = Effect { pre, post: pre, result: 0, place, moves: Moves { asset: 9, lamports: 0, amount: 13 } };
    let mut w = effect.place.outs().to_vec();
    w.extend([0, 13, 19, 19, 0, 0]);
    let exec = port.execute_with_args(0, 0, 0, &args, 1 << 32, pre, w).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    let mut counts = SemTileCounts::of(&exec);
    counts.arena_words = counts.arena_words.max(4096);
    let proof = LastWireProof::of(port, exec, LastOpening::ROOM, &counts, [23; 32]).unwrap();
    for (name, text) in proof.files().unwrap() {
        fs::write(guest_dir.join(name), text).unwrap();
    }
    emit(&["--descriptor", "guest"]);
    let circuit = LoadedSlabCircuit::from_slbc_bytes(&fixture(25, true)).unwrap();
    for (name, text) in hiding::files(&circuit, 32).unwrap() {
        fs::write(policy_dir.join(name), text).unwrap();
    }
    emit(&["--hiding", "policy"]);
    emit(&["--cpi-join", "join.semstate"]);
    let contract = Contract {
        book: book("join.semstate"),
        guest: &descriptor(dir, "guest").unwrap(),
        args,
        policy: &descriptor(dir, "policy").unwrap(),
        circuit: &circuit,
        asset: 9,
        route: Route::Callee { caller },
        before: &[],
        after: &[],
    };
    let mut words = effect.public().to_vec();
    words.push(0x838d72034498260d);
    words.push(words[10] & 255);
    words.resize(128, 0);
    let auth = contract.authorize(&effect, seed, &words).unwrap();
    let joined = contract.execute(&effect, seed, &proof, &auth).unwrap();
    assert_eq!(joined.statement.outs, effect.public()[8..]);
    println!("{} private proof bytes, {:?} activations", auth.len(), joined.activation_counts);
    assert!(contract.execute(&effect, [6; 4], &proof, &auth).is_err());
    let mut replay = effect.clone();
    replay.place.nonce += 1;
    assert!(contract.execute(&replay, seed, &proof, &auth).is_err());

    // The descriptors below are built in a controlled registration run.
    // A receiver of submitted legs uses only the resulting bound keys.
    let shape_dir = dir.join("joined");
    fs::create_dir(&shape_dir).unwrap();
    let room = SemTileCounts::of(&joined);
    println!("join room {room:?}");
    let outer = LastWireProof::of(contract.book, joined, FOLD_OPENING, &room, [33; 32]).unwrap();
    for (name, text) in outer.files().unwrap() {
        fs::write(shape_dir.join(name), text).unwrap();
    }
    emit(&["--descriptor", "joined"]);
    let shape = descriptor(dir, "joined").unwrap();
    let credit = ProvenLeg { key: contract.key(&shape), shape: shape.clone(), proof: outer };
    let sender = Contract { route: Route::Caller { callee: key }, ..contract };
    let mut debit = effect.clone();
    debit.moves.amount = -13;
    debit.place.key = caller;
    let mut w = debit.place.outs().to_vec();
    w.extend([0, (-13i64) as u64, 19, 19, 0, 0]);
    let exec = port.execute_with_args(0, 0, 0, &args, 1 << 32, pre, w).unwrap();
    let proof = LastWireProof::of(port, exec, LastOpening::ROOM, &counts, [24; 32]).unwrap();
    let mut words = debit.public().to_vec();
    words.push(0x6442436d214325f3);
    words.push(words[10] & 255);
    words.resize(128, 0);
    let auth = sender.authorize(&debit, seed, &words).unwrap();
    let payment = sender.prove(&debit, seed, &proof, &auth, &room, &shape, [34; 32]).unwrap();
    let (a, b) = (payment.key.bound_vk(), credit.key.bound_vk());
    let mut payer = account(&a, &pre);
    let Account::Vk(v) = &mut payer else { unreachable!() };
    v.port.extend([(0, 0), (9, 13)]);
    let ledger = Ledger::genesis(vec![(caller, payer), (key, account(&b, &pre))], &[a, b]).unwrap();
    let mut batch = Batch::new(inst, &ledger);
    let legs = [(&debit, &payment), (&effect, &credit)];
    println!("node bytes {} + {}", payment.node_bytes().unwrap().len(), credit.node_bytes().unwrap().len());
    assert!(append(&mut batch, salt, &[legs[1], legs[0]]).is_err());
    assert_eq!(batch.ledger().root(), ledger.root());
    let discharges = append(&mut batch, salt, &legs).unwrap();
    assert_eq!(discharges.len(), 2);
    assert_eq!(batch.claims().len(), 2);
    assert_eq!(net(&batch.ledger().get(&key).unwrap().holds(), 9), 13);
    let post = batch.ledger().root();
    assert!(append(&mut batch, salt, &legs).is_err());
    assert_eq!(batch.ledger().root(), post);
    println!("verified both node blocks, moved 13 units and rejected replay");
    if std::env::var_os("SSQ_CPI_CLOSE").is_some() {
        let keys = Keys::read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier")).unwrap();
        let mut n = 70u8;
        let child = batch
            .proving_tape()
            .prove_closed_child("open", &keys, &discharges, || {
                n += 1;
                [n; 32]
            })
            .unwrap();
        assert!(child.claims.is_empty());
        child.proof.verify().unwrap();
        println!("verified the closed child with no remaining claims");
    }
}
