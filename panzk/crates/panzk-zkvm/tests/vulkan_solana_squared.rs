// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches of the SolanaSquared step ledger proved on a Vulkan device, against the CPU prover.
//!
//! A proof for L1 (Keccak-256 trees and transcript) has the CPU prover's bytes at both challenge
//! fields, so what `solana_squared_e2e` shows L1 taking and refusing is of these proofs too. A hiding
//! proof mixes in fresh randomness, so its receiver's word is what is compared.
//!
//! Run with `--features vulkan`. Without a Vulkan GPU every test skips unless
//! `DSIG_VULKAN_REQUIRE_GPU=1` is set.

#![cfg(feature = "vulkan")]

dsig_field::huge_pages_allocator!();

use std::time::Instant;

use dsig_binfield::{BinExt, BinExt192, BinZkProfile};
use dsig_slab::gpu::{GpuScopeStats, GpuService, try_with_gpu};
use panzk_zkvm::sem_vm::SemField;
use panzk_zkvm::solana_squared::step::l1::{L1Proof, Opening1, ROOMS, Room};
use panzk_zkvm::solana_squared::step::{Auth, Batch, Keys, Ledger, Moves, Root, StepLeg, Transaction, account, tx_of, verify_batch_zk};

const INST: Root = [1; 4];
const WHO: [Root; 2] = [[1, 0, 0, 0], [2, 0, 0, 0]];

fn gpu(test: &str) -> Option<GpuService> {
    match GpuService::start() {
        Ok(service) => {
            eprintln!("{test}: running on {}", service.info().name);
            Some(service)
        }
        Err(e) => {
            assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "{test}: GPU required but unavailable: {e}");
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

fn on_the_device(s: &GpuScopeStats) {
    assert_eq!(s.cpu_fallbacks, 0);
    assert!(s.binpcs_commits >= 1 && s.binpcs_opens >= 1 && s.pow_grinds >= 1, "the table's commitment, opening and grind: {s:?}");
    assert!(s.dense_sessions_started >= 1, "the sum-checks: {s:?}");
}

fn l1_proofs_agree<E: SemField>(gpu: &GpuService, name: &str, opening: Opening1) {
    let room = ROOMS.iter().find(|r| r.0 == name).expect("a room of ROOMS").1;
    let counts = room.counts().unwrap();
    let prove = || {
        let (_, b) = filled(&room);
        let t = Instant::now();
        (b.prove_l1_in::<E>(opening, &counts, [5; 32]).unwrap().0, t.elapsed())
    };
    let (cpu, cpu_time): (L1Proof<E>, _) = prove();
    let ((first, cold), stats) = try_with_gpu(&gpu.client(), prove).expect("a GPU scope");
    let ((again, warm), _) = try_with_gpu(&gpu.client(), prove).expect("a GPU scope");
    on_the_device(&stats);
    let words = cpu.words().unwrap();
    for p in [&first, &again] {
        assert_eq!(p.statement, cpu.statement);
        assert!(p.proof.to_bytes() == cpu.proof.to_bytes(), "{name} at {} bits, {opening:?}: the GPU's proof bytes differ", E::BITS);
        assert!(p.words().unwrap() == words, "what L1 is given");
        p.verify().expect("the receiver takes the GPU's proof");
    }
    let mut bad = first.clone();
    bad.proof.opening.pcs.openings[0].base_fibers[0].0 ^= 1;
    assert!(bad.verify().is_err(), "a changed opening is refused");
    let mut bad = first.clone();
    bad.statement.settled_root[0] ^= 1;
    assert!(bad.verify().is_err(), "another ledger's root is refused");
    eprintln!("[{name}, {} actions, GF(2^{}), {:?}] {} B, the CPU's bytes | CPU {cpu_time:.2?} | GPU {cold:.2?}, then {warm:.2?} | {stats:?}", room.transactions + 1, E::BITS, opening.target, 8 * words.len());
}

#[test]
fn a_small_batch_for_l1_has_the_cpu_bytes() {
    let Some(gpu) = gpu("a_small_batch_for_l1") else { return };
    for opening in [Opening1::EVERYDAY, Opening1::COMMON] {
        l1_proofs_agree::<BinExt192>(&gpu, "small", opening);
        l1_proofs_agree::<BinExt>(&gpu, "small", opening);
    }
}

#[test]
fn a_batch_of_a_hundred_for_l1_has_the_cpu_bytes() {
    let Some(gpu) = gpu("a_batch_of_a_hundred_for_l1") else { return };
    l1_proofs_agree::<BinExt192>(&gpu, "huge", Opening1::COMMON);
    l1_proofs_agree::<BinExt>(&gpu, "huge", Opening1::EVERYDAY);
}

#[test]
fn a_hiding_batch_made_on_the_gpu_is_taken() {
    let Some(gpu) = gpu("a_hiding_batch") else { return };
    let (from, b) = filled(&ROOMS[0].1);
    let ((z, _), stats) = try_with_gpu(&gpu.client(), || b.prove(BinZkProfile::Everyday80, [6; 32]).unwrap()).expect("a GPU scope");
    on_the_device(&stats);
    let check = |pre: &Root, deposit: u64| verify_batch_zk(&INST, pre, &[(WHO[0], deposit)], &[], BinZkProfile::Everyday80, &z);
    check(&from, 1_000_000).expect("the receiver takes the GPU's batch");
    assert!(check(&from, 1_000_001).is_err(), "another deposit is refused");
    assert!(check(&[from[0] ^ 1, from[1], from[2], from[3]], 1_000_000).is_err(), "another ledger is refused");
}
