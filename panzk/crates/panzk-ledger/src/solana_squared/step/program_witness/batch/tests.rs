// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::sbpf_zk_exec::{cpi::{Programs as Images, RENT, Reserved}, elf};
use crate::solana_slot::account_proof::AccountInfoSnapshot as Image;
use crate::solana_squared::{
    deployed,
    evidence::{self, Aside, Instruction},
    step::{Batch, claims::solana_run, sbpf_evidence_book::PostedRun},
};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{bridge_vault::inbox_payload_hash_v3, claim_run::TOKEN, keccak::HostKeccak256};

const ELF: &[u8] = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/crossing_counter.elf"));
const SPL: &[u8] = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/spl_token.so"));

fn genesis() -> Chain {
    Chain {
        id: [0x42; 50],
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Images { deployed: vec![(TOKEN, elf::load(SPL).unwrap())], token: TOKEN, rent: RENT, reserved: Reserved::runtime() },
    }
}

fn instance(c: &Chain) -> Root {
    closed::Opening { id: c.id, chain: c.digest() }.instance()
}

fn wallet(seed: u8) -> Image {
    let pubkey = ed25519_dalek::SigningKey::from_bytes(&[seed; 32]).verifying_key().to_bytes();
    Image { pubkey, owner: SYSTEM_PROGRAM_ID, data: vec![], lamports: 5_000_000, executable: false }
}

// The same file at three distinct addresses. One is never mentioned.
fn deploy(batch: &mut Batch, base: &Chain) -> (Chain, [Root; 3]) {
    let c = deployed::check(ELF).unwrap();
    batch.register(deployed::vk()).unwrap();
    let keys = std::array::from_fn(|i| batch.create(deployed::vk(), None, c.name, i as u64).unwrap());
    (base.with_deployed(keys.iter().map(|k| (bytes(k), c.program.clone()))), keys)
}

fn post(batch: &mut Batch, chain: &Chain, ix: Instruction, before: Vec<Image>, credit: u64) -> Proof {
    let payer = before[0].pubkey;
    let msg = evidence::message(chain, 11, &payer, &[ix]);
    let salt = dg(&inbox_payload_hash_v3(&HostKeccak256, &msg));
    let (mut tx, proof, _) = solana_run(chain, msg, vec![], before, &Aside::default(), vec![]).unwrap();
    tx.salt = salt;
    batch.call(dg(&payer), credit, dg(&payer), &tx).unwrap();
    proof
}

fn assign(batch: &mut Batch, chain: &Chain, to: &Root, seed: u8) -> Proof {
    let payer = wallet(seed);
    let data = [&1u32.to_le_bytes()[..], &bytes(to)].concat();
    let ix = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(payer.pubkey, true, true)], data };
    post(batch, chain, ix, vec![payer], 5_000_000)
}

#[test]
fn a_stateless_prover_replays_the_counter_with_only_referenced_deployments() {
    let base = genesis();
    let payer = wallet(0x61);
    let key = deployed::home(&deployed::check(ELF).unwrap().name, 0);
    let counter = Image { pubkey: [0xc1; 32], owner: bytes(&key), data: [&payer.pubkey[..], &3u64.to_le_bytes()].concat(), ..payer.clone() };
    let before = vec![payer.clone(), counter.clone()];
    let accounts = before.iter().map(|a| (dg(&a.pubkey), evidence::step_account(&Image { lamports: 0, ..a.clone() }).unwrap())).collect();
    let mut seed = Batch::new(instance(&base), &Ledger::genesis(accounts, &[]).unwrap());
    for a in &before {
        seed.deposit(dg(&a.pubkey), a.lamports).unwrap();
    }
    let (live, [called, passed, unused]) = deploy(&mut seed, &base);
    assert_eq!(key, called);
    let mut batch = Batch::new(instance(&base), seed.ledger());
    let accounts = vec![(counter.pubkey, false, true), (payer.pubkey, true, false), (bytes(&passed), false, false)];
    let ix = Instruction { program: bytes(&called), accounts, data: vec![7] };
    let proofs = [post(&mut batch, &live, ix, before, 0)];
    let tape = batch.proving_tape();
    let mut looked = Vec::new();
    let ws = collect(&base, seed.ledger(), &tape, &proofs, |k| {
        looked.push(dg(k));
        Some(ELF)
    }).unwrap();
    assert_eq!(looked.len(), 2);
    assert_eq!(looked.into_iter().collect::<BTreeSet<_>>(), BTreeSet::from([called, passed]));
    let got = check(&base, &tape, &proofs, &ws).unwrap();
    assert_eq!(got.root(), seed.ledger().root());
    assert_eq!(got.roots().as_flattened(), &tape.tape[..12]);
    assert_eq!(got.counters(), tape.tape[12..17]);
    assert_eq!(got.chain().digest(), base.digest());
    assert_eq!(instance(got.chain()), tape.inst);
    assert!(got.chain().is_deployed_here(&bytes(&passed)));
    assert!(!got.chain().is_deployed_here(&bytes(&unused)));
    assert!(got.get(&unused).is_none());
    let (a, path) = got.get(&called).unwrap();
    assert_eq!(path.root(&called, a), Some(tape.pre));
    let Proof::Solana(p) = &proofs[0] else { unreachable!() };
    let run = PostedRun::reexecute(got.chain(), &p.message, &p.before, &p.aside).unwrap();
    assert_eq!(run.after()[1].data[32..], 10u64.to_le_bytes());
    assert_eq!(run.claim(seed.ledger().slot), tape.claims[0]);
    let duplicate = [ws[0].clone(), ws[0].clone()];
    assert!(check(&base, &tape, &proofs, &duplicate).is_err());
}

#[test]
fn assign_names_its_target_only_in_data_and_only_once() {
    let base = genesis();
    let mut seed = Batch::new(instance(&base), &Ledger::default());
    let (live, [target, other, _]) = deploy(&mut seed, &base);
    let mut batch = Batch::new(instance(&base), seed.ledger());
    let proofs = [assign(&mut batch, &live, &target, 7), assign(&mut batch, &live, &target, 8)];
    let tape = batch.proving_tape();
    let Proof::Solana(p) = &proofs[0] else { unreachable!() };
    assert!(!evidence::message_accounts(&p.message).unwrap().contains(&bytes(&target)));
    let ws = collect(&base, seed.ledger(), &tape, &proofs, |_| Some(ELF)).unwrap();
    assert_eq!(ws.len(), 1);
    assert_eq!(ws[0].key, target);
    let got = check(&base, &tape, &proofs, &ws).unwrap();
    assert!(got.chain().is_deployed_here(&bytes(&target)));
    for (proof, claim) in proofs.iter().zip(&tape.claims) {
        let Proof::Solana(p) = proof else { unreachable!() };
        assert!(PostedRun::reexecute(&base, &p.message, &p.before, &p.aside).is_err());
        let run = PostedRun::reexecute(got.chain(), &p.message, &p.before, &p.aside).unwrap();
        assert_eq!(run.after()[0].owner, bytes(&target));
        assert_eq!(&run.claim(seed.ledger().slot), claim);
    }
    assert!(check(&base, &tape, &proofs, &[]).is_err());
    assert!(collect(&base, seed.ledger(), &tape, &proofs, |_| None).is_err());
    assert!(check(&live, &tape, &proofs, &ws).is_err());
    let mut extra = ws[0].clone();
    extra.key = other;
    extra.opening = seed.ledger().open(&other).to_bytes();
    assert!(check(&base, &tape, &proofs, &[extra.clone(), ws[0].clone()]).is_err());
    let refuses = |w: Witness| assert!(check(&base, &tape, &proofs, &[w]).is_err());
    refuses(extra);
    let w = &ws[0];
    refuses(Witness { elf: SPL.to_vec(), ..w.clone() });
    refuses(Witness { opening: seed.ledger().open(&other).to_bytes(), ..w.clone() });
    refuses(Witness { opening: batch.ledger().open(&target).to_bytes(), ..w.clone() });
    refuses(Witness { opening: [&w.opening[..], &[0]].concat(), ..w.clone() });
    refuses(Witness { account: [&w.account[..], &[0]].concat(), ..w.clone() });
    let mut bad = w.clone();
    bad.opening[4] ^= 1;
    refuses(bad);
}

#[test]
fn the_batch_that_deploys_cannot_use_its_own_post_state() {
    let base = genesis();
    let first = Ledger::default();
    let mut batch = Batch::new(instance(&base), &first);
    let (live, [key, ..]) = deploy(&mut batch, &base);
    let next = batch.ledger().clone();
    let proofs = [assign(&mut batch, &live, &key, 9)];
    let tape = batch.proving_tape();
    assert!(collect(&base, &first, &tape, &proofs, |_| Some(ELF)).is_err());
    assert!(collect(&base, &next, &tape, &proofs, |_| Some(ELF)).is_err());
    let mut later = Batch::new(tape.inst, &next);
    let after = [assign(&mut later, &live, &key, 9)];
    let good = later.proving_tape();
    let ws = collect(&base, &next, &good, &after, |_| Some(ELF)).unwrap();
    check(&base, &good, &after, &ws).unwrap();
    assert_eq!(tape.claims, good.claims);
    assert!(check(&base, &tape, &proofs, &ws).is_err());
}

#[test]
fn the_tape_alone_must_open_the_right_instance_and_initial_state() {
    let base = genesis();
    let tape = Batch::new(instance(&base), &Ledger::default()).proving_tape();
    let got = check(&base, &tape, &[], &[]).unwrap();
    assert_eq!(got.chain().digest(), base.digest());
    for i in 0..20 {
        let mut bad = tape.clone();
        bad.tape[i] ^= 1;
        assert!(check(&base, &bad, &[], &[]).is_err(), "header word {i}");
    }
    let mut bad = tape.clone();
    bad.tape.truncate(19);
    assert!(check(&base, &bad, &[], &[]).is_err());
    let mut bad = tape.clone();
    bad.inst[0] ^= 1;
    assert!(check(&base, &bad, &[], &[]).is_err());
    let mut bad = tape;
    bad.pre[0] ^= 1;
    assert!(check(&base, &bad, &[], &[]).is_err());
}
