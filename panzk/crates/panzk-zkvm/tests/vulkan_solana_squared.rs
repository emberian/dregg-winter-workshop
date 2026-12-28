// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches of the SolanaSquared step ledger proved on a Vulkan device, against the CPU prover.
//!
//! A proof for L1 (Keccak-256 trees and transcript) has the CPU prover's bytes at both challenge
//! fields, so what `solana_squared_e2e` shows L1 taking and refusing is of these proofs too. A hiding
//! proof mixes in fresh randomness; at a fixed seed it has the CPU prover's bytes as well.
//!
//! Run with `--features vulkan`. Without a Vulkan GPU every test fails; with
//! `DSIG_VULKAN_ALLOW_SKIP` set it says so and returns.

#![cfg(feature = "vulkan")]

dsig_field::huge_pages_allocator!();

use std::time::Instant;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_slab::gpu::{GpuScopeStats, GpuService, try_with_gpu};
use dsig_slab::zk::ZkSlabOpening;
use dsig_solana_wire::ledger_run::{Crossing, carried};
use panzk_zkvm::sem_vm::{SemHidingPolicy, SemProveOptions, SemVmZkProof};
use panzk_zkvm::solana_squared::step::l1::{L1Proof, Opening1, ROOMS, Room};
use panzk_zkvm::solana_squared::step::{Auth, Batch, Keys, Ledger, Moves, Root, StepLeg, Transaction, account, step_book, tx_of, verify_batch_zk};

const INST: Root = [1; 4];
const WHO: [Root; 2] = [[1, 0, 0, 0], [2, 0, 0, 0]];

fn gpu(test: &str) -> Option<GpuService> {
    match GpuService::start() {
        Ok(service) => {
            eprintln!("{test}: running on {}", service.info().name);
            Some(service)
        }
        Err(e) => {
            assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "{test}: no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}");
            eprintln!("{test}: skipped: {e}");
            None
        }
    }
}

fn genesis(keys: &[Keys; 2]) -> Ledger {
    Ledger::genesis(WHO.iter().zip(keys).map(|(k, v)| (*k, account(&v.vk(), &[0; 4]))).collect(), &[]).unwrap()
}

/// A deposit and as many transfers between two accounts as `room` has transactions, both sides signing while legs are left.
fn filled(room: &Room) -> (Root, Batch) {
    let keys = [1u8, 2].map(|n| Keys::new([n; 32]));
    let ledger = genesis(&keys);
    let mut b = Batch::new(INST, &ledger);
    b.deposit(WHO[0], 1_000_000).unwrap();
    for i in 0..room.transactions {
        let moves: &[(usize, i64)] = if i < room.legs - 1 - room.transactions { &[(0, -100), (1, 100)] } else { &[(0, 0)] };
        let salt = [i as u64, 7, 0, 0];
        let tx = tx_of(&salt, &[], moves.iter().map(|m| WHO[m.0]));
        let leg = |&(j, n): &(usize, i64)| {
            let (commitment, moves) = ([i as u64, 1, 0, 0], Moves::lamports(n));
            let nonce = b.ledger().get(&WHO[j]).unwrap().as_vk().unwrap().nonce;
            let digest = b.leg_digest(&tx, &WHO[j], &commitment, &moves).unwrap();
            StepLeg { key: WHO[j], commitment, moves, auth: Auth::Signed(keys[j].sign(nonce, &digest).expect("a one-time key is left")) }
        };
        let t = Transaction { salt, legs: moves.iter().map(leg).collect(), ..Transaction::default() };
        b.transaction(&t).unwrap();
    }
    (ledger.root(), b)
}

/// The table's code and trees, the grind and the zero-check of the rows ran on the device, and nothing went back to the host.
/// The lookups' sum-checks go there from `POINTER_LINK_BATCH_MIN_ELEMS` entries, which a small room's tables do not have.
fn on_the_device(s: &GpuScopeStats) {
    assert_eq!(s.cpu_fallbacks, 0);
    assert!(s.binpcs_commits >= 1 && s.binpcs_opens >= 1 && s.pow_grinds >= 1, "the table's commitment, opening and grind: {s:?}");
    assert!(s.zerocheck_regions >= 1, "the rows' zero-check: {s:?}");
}

/// The parts of a proof for L1 that differ between `a` and `b`, in the order the prover sends them, but for the opening, which is last; of
/// the wiring, its first block that differs and in what.
fn l1_parts_that_differ(a: &L1Proof, b: &L1Proof) -> Vec<String> {
    let (x, y) = (&a.proof.inner, &b.proof.inner);
    let mut differ: Vec<String> = [
        ("shape", format!("{:?}", a.proof.trace_shape), format!("{:?}", b.proof.trace_shape)),
        ("regions", format!("{:?}", x.regions), format!("{:?}", y.regions)),
        ("fields", format!("{:?}", x.fields), format!("{:?}", y.fields)),
        ("arena link", format!("{:?}", x.arena_link), format!("{:?}", y.arena_link)),
        ("keccak", format!("{:?}", x.keccak), format!("{:?}", y.keccak)),
        ("hash link", format!("{:?}", x.hash_link), format!("{:?}", y.hash_link)),
        ("intmul", format!("{:?}", x.intmul), format!("{:?}", y.intmul)),
        ("exec links", format!("{:?}", x.exec_links), format!("{:?}", y.exec_links)),
        ("adjacent", format!("{:?}", x.adjacent), format!("{:?}", y.adjacent)),
        ("perm", format!("{:?}", x.perm), format!("{:?}", y.perm)),
        ("companions", format!("{:?}", x.companions), format!("{:?}", y.companions)),
        ("aligned", format!("{:?}", x.aligned), format!("{:?}", y.aligned)),
        ("wiring", format!("{:?}", x.wiring), format!("{:?}", y.wiring)),
        ("channels", format!("{:?}", x.channels), format!("{:?}", y.channels)),
        ("twists", format!("{:?}", x.twists), format!("{:?}", y.twists)),
        ("opening", format!("{:?}", a.proof.opening.to_bytes()), format!("{:?}", b.proof.opening.to_bytes())),
    ]
    .into_iter()
    .filter(|(_, p, q)| p != q)
    .map(|(what, _, _)| what.to_string())
    .collect();
    let (pa, pb) = (&x.wiring.parts, &y.wiring.parts);
    if let Some(j) = (0..pa.len().min(pb.len())).find(|&j| pa[j] != pb[j]) {
        let what = match (0..pa[j].rounds.len().min(pb[j].rounds.len())).find(|&k| pa[j].rounds[k] != pb[j].rounds[k]) {
            _ if pa[j].sum != pb[j].sum => "sum".to_string(),
            Some(k) => format!("round {k}"),
            None => "value".to_string(),
        };
        differ.push(format!("wiring block {j} of {} ({} rounds): its {what}", pa.len(), pa[j].rounds.len()));
    }
    differ
}

/// The proof `prove` makes on the CPU, and twice in a GPU scope: the same bytes, taken by the receiver. What the first GPU scope did.
fn l1_proofs_agree(gpu: &GpuService, name: &str, opening: Opening1, prove: &dyn Fn() -> L1Proof) -> GpuScopeStats {
    let timed = || {
        let t = Instant::now();
        (prove(), t.elapsed())
    };
    let (cpu, cpu_time) = timed();
    let ((first, cold), stats) = try_with_gpu(&gpu.client(), timed).expect("a GPU scope");
    let ((again, warm), _) = try_with_gpu(&gpu.client(), timed).expect("a GPU scope");
    cpu.verify().expect("the receiver takes the CPU's proof");
    let words = cpu.words().unwrap();
    for p in [&first, &again] {
        assert_eq!(p.statement, cpu.statement);
        let differ = l1_parts_that_differ(&cpu, p);
        assert!(differ.is_empty() && p.proof.to_bytes() == cpu.proof.to_bytes(), "{name}, {opening:?}: the GPU's proof differs from the CPU's in {differ:?} ({:?})", p.verify());
        assert!(p.words().unwrap() == words, "what L1 is given");
        p.verify().expect("the receiver takes the GPU's proof");
    }
    let mut bad = first.clone();
    bad.proof.opening.pcs.openings[0].base_fibers[0].0 ^= 1;
    assert!(bad.verify().is_err(), "a changed opening is refused");
    let mut bad = first.clone();
    bad.statement.settled_root[0] ^= 1;
    assert!(bad.verify().is_err(), "another ledger's root is refused");
    eprintln!("[{name}, {:?}] {} B, the CPU's bytes | CPU {cpu_time:.2?} | GPU {cold:.2?}, then {warm:.2?} | {stats:?}", opening.target, 8 * words.len());
    stats
}

/// A batch of two accounts that fills the room `name` of ROOMS with transfers.
fn a_room_agrees(gpu: &GpuService, name: &str, opening: Opening1) -> GpuScopeStats {
    let room = ROOMS.iter().find(|r| r.0 == name).expect("a room of ROOMS").1;
    let counts = room.counts().unwrap();
    l1_proofs_agree(gpu, name, opening, &|| filled(&room).1.prove_l1(opening, &counts, [5; 32]).unwrap().0)
}

#[test]
fn a_small_batch_for_l1_has_the_cpu_bytes() {
    let Some(gpu) = gpu("a_small_batch_for_l1") else { return };
    for opening in [Opening1::EVERYDAY, Opening1::COMMON] {
        on_the_device(&a_room_agrees(&gpu, "small", opening));
    }
}

#[test]
fn a_batch_of_a_hundred_for_l1_has_the_cpu_bytes() {
    let Some(gpu) = gpu("a_batch_of_a_hundred_for_l1") else { return };
    for opening in [Opening1::EVERYDAY, Opening1::COMMON] {
        let stats = a_room_agrees(&gpu, "huge", opening);
        on_the_device(&stats);
        assert!(stats.pointer_link_batch_sessions >= 1 && stats.pointer_link_row_sessions >= 1, "the lookups' sum-checks: {stats:?}");
    }
}

/// The other rooms of ROOMS, each at the opening a network of the standard profile proves it at. The table of `span` has 2^32 bits,
/// which the host makes where the card is too small for it.
#[test]
fn every_other_room_for_l1_has_the_cpu_bytes() {
    let Some(gpu) = gpu("every_other_room_for_l1") else { return };
    for (name, _) in ROOMS.iter().filter(|r| !matches!(r.0, "small" | "huge")) {
        let stats = a_room_agrees(&gpu, name, Opening1::of_room(name));
        if stats.proofs_on_the_host == 0 {
            on_the_device(&stats);
        } else {
            assert_eq!(*name, "span", "only the room of 2^32 bits is too large for the card: {stats:?}");
        }
    }
}

/// The room of every network with markets: the venue book over a full open step, as `prove-bench --room venues` proves it, at the opening
/// a network of either profile asks for.
#[test]
fn a_batch_with_markets_for_l1_has_the_cpu_bytes() {
    use panzk_zkvm::solana_squared::step::closed::mosaic;
    let Some(gpu) = gpu("a_batch_with_markets_for_l1") else { return };
    let book = mosaic::node_book(std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/solana_squared_l1"))).unwrap();
    for opening in [Opening1::EVERYDAY, Opening1::of_room(mosaic::ROOM)] {
        on_the_device(&l1_proofs_agree(&gpu, mosaic::ROOM, opening, &|| {
            let tape = mosaic::sizing_tape().unwrap();
            mosaic::prove(book, &tape.inst, tape.pre, tape.arena(), opening, [5; 32]).unwrap()
        }));
    }
}

/// The parts of a hiding proof in the order the prover sends them, but for the opening's commitment, which comes first.
fn parts(p: &SemVmZkProof) -> Vec<(&'static str, String)> {
    let ZkSlabOpening::Uniform(o) = &p.opening;
    vec![
        ("shape", format!("{:?}", p.trace_shape)),
        ("commitment", format!("{:?}", o.commitment)),
        ("regions", format!("{:?}", p.regions)),
        ("fields", format!("{:?}", p.fields)),
        ("intmul", format!("{:?}", p.intmul)),
        ("arena link", format!("{:?}", p.arena_link)),
        ("hash link", format!("{:?}", p.hash_link)),
        ("exec links", format!("{:?}", p.exec_links)),
        ("adjacent", format!("{:?}", p.adjacent)),
        ("perm", format!("{:?}", p.perm)),
        ("aligned", format!("{:?}", p.aligned)),
        ("wiring", format!("{:?}", p.wiring)),
        ("channels", format!("{:?}", p.channels)),
        ("twists", format!("{:?}", p.twists)),
        ("claim batch", format!("{:?}", o.batch)),
        ("lanes", format!("{:?}", o.pcs.lane_evals)),
        ("sum-check", format!("{:?}", o.pcs.sumcheck)),
        ("fold terms", format!("{:?}", o.pcs.fold_terms)),
        ("inner roots", format!("{:?}", o.pcs.inner_roots)),
        ("final polynomial", format!("{:?}", o.pcs.final_coeffs)),
        ("nonce", format!("{:?}", o.pcs.pow_nonce)),
        ("queries", format!("{:?}", o.pcs.openings)),
    ]
}

#[test]
fn a_hiding_batch_has_the_cpu_bytes_at_a_fixed_seed() {
    let Some(gpu) = gpu("a_hiding_batch_at_a_fixed_seed") else { return };
    let exec = filled(&ROOMS[0].1).1.proving_tape().run().unwrap();
    let policy = || SemHidingPolicy::new(BinZkProfile::Everyday80, Destination::Offchain);
    let prove = || step_book().prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(policy(), [6; 32])).unwrap();
    let taken = |p: &SemVmZkProof| step_book().verify(&exec.statement, p, &policy());
    let cpu = prove();
    let (made, stats) = try_with_gpu(&gpu.client(), prove).expect("a GPU scope");
    let differ: Vec<&str> = parts(&cpu).iter().zip(&parts(&made)).filter(|(a, b)| a != b).map(|(a, _)| a.0).collect();
    eprintln!("the CPU's: {:?}; the GPU's: {:?}; parts that differ: {differ:?}; {stats:?}", taken(&cpu), taken(&made));
    taken(&cpu).expect("the receiver takes the CPU's proof");
    assert!(differ.is_empty(), "the GPU's proof differs from the CPU's in {differ:?}");
    assert!(made.to_bytes() == cpu.to_bytes());
    on_the_device(&stats);
    taken(&made).expect("the receiver takes the GPU's proof");
}

#[test]
fn a_hiding_batch_made_on_the_gpu_is_taken() {
    let Some(gpu) = gpu("a_hiding_batch") else { return };
    let (from, b) = filled(&ROOMS[0].1);
    let ((z, _), stats) = try_with_gpu(&gpu.client(), || b.prove(BinZkProfile::Everyday80, [6; 32]).unwrap()).expect("a GPU scope");
    on_the_device(&stats);
    // The entry as the vault above records it: it names who has the lamports back.
    let entry = |n: u64| Crossing { data: carried(&WHO[0], &[0; 4]), ..Crossing::value(WHO[0], n) };
    let check = |pre: &Root, deposit: Crossing| verify_batch_zk(&INST, pre, &[deposit], &[], BinZkProfile::Everyday80, &z);
    check(&from, entry(1_000_000)).expect("the receiver takes the GPU's batch");
    assert!(check(&from, entry(1_000_001)).is_err(), "another deposit is refused");
    assert!(check(&from, Crossing::value(WHO[0], 1_000_000)).is_err(), "a deposit that names nobody to go back to is refused");
    assert!(check(&[from[0] ^ 1, from[1], from[2], from[3]], entry(1_000_000)).is_err(), "another ledger is refused");
}

/// The root that L1 settles by, over a batch's own proof and over a closing's: the CPU's bytes, whichever makes it.
#[test]
fn a_root_has_the_cpu_bytes() {
    use panzk_zkvm::solana_squared::step::closing::{Shown, closing_book};
    use panzk_zkvm::solana_squared::step::fold::{Child, FoldBook, Keys as FoldKeys, room};
    let Some(gpu) = gpu("a_root") else { return };
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let keys = FoldKeys::read(&sem_vm.join("verifier")).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let timed = |what: &str, f: &dyn Fn() -> Child| {
        let t = Instant::now();
        let cpu = f();
        let cpu_time = t.elapsed();
        let t = Instant::now();
        let (made, _) = try_with_gpu(&gpu.client(), f).expect("a GPU scope");
        eprintln!("[{what}] CPU {cpu_time:.2?} | GPU {:.2?}", t.elapsed());
        assert!(made.to_bytes() == cpu.to_bytes(), "{what}: the GPU's proof bytes differ");
        cpu
    };
    let batch = timed("a batch of the room open", &|| filled(&room("open").unwrap()).1.prove_child("open", [5; 32]).unwrap().0);
    // Its table of 2^32 bits is more than a card of 12 GB takes. Then the host makes it, and the scope is the device's again for the next proof.
    let close = || closing_book().prove_child(&INST, &keys, &batch, &vec![Shown::Left; batch.claims.len()], [6; 32]).unwrap();
    let closed = close();
    let ((made, small), stats) = try_with_gpu(&gpu.client(), || (close(), filled(&room("small").unwrap()).1.prove_child("small", [8; 32]).unwrap().0)).expect("a GPU scope");
    eprintln!("[a closing over it in a scope] {stats:?}");
    assert!(made.to_bytes() == closed.to_bytes(), "a closing: the bytes differ");
    assert!(small.to_bytes() == filled(&room("small").unwrap()).1.prove_child("small", [8; 32]).unwrap().0.to_bytes());
    assert_eq!(stats.binpcs_commits, 2 - stats.proofs_on_the_host, "the small one is always the device's");
    if gpu.info().device_local_bytes < 14 << 30 {
        assert_eq!(stats.proofs_on_the_host, 1);
    }
    for (what, child) in [("a batch", &batch), ("a closing", &closed)] {
        let prove = || {
            let t = Instant::now();
            (root.prove_l1(&INST, &keys, child, Opening1::EVERYDAY, [7; 32]).unwrap(), t.elapsed())
        };
        let (cpu, cpu_time) = prove();
        let ((first, cold), stats) = try_with_gpu(&gpu.client(), prove).expect("a GPU scope");
        let ((again, warm), _) = try_with_gpu(&gpu.client(), prove).expect("a GPU scope");
        eprintln!("[a root over {what}] CPU {cpu_time:.2?} | GPU {cold:.2?}, then {warm:.2?} | {stats:?}");
        on_the_device(&stats);
        for p in [&first, &again] {
            assert!(p.statement == cpu.statement && p.proof.to_bytes() == cpu.proof.to_bytes(), "a root over {what}: the GPU's proof bytes differ");
            p.verify().expect("the receiver takes the GPU's root");
        }
    }
}
