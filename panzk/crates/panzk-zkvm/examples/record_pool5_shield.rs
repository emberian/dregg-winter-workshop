// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the fixed D12 Shield child from an actual pair of positive notes.
//! Read the book at run time. A fresh build has no verifier for this child.

use std::{fs, path::PathBuf, process::Command};

use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::digest50_to_words;
use panzk_orders::solana_squared::step::FUEL;
use panzk_zkvm::{
    sem_vm::{SemOutcome, SemTileCounts, SemVmProgram},
    solana_squared::{
        shielded_amm::{CIRCUITS, Opening, Shielded, ShieldedKey, WayOut, note_asset, owner_of, shield_salt, words},
        step::{
            Moves, Root, asset_of, claims::Claim, closing::{Place, ProvenLeg, descriptor, pool5_shield::{self, SHAPE, WRAP_SHAPE, ShieldBook, WrappedShieldBook, room, wrap_room}},
            last_wire::{LastOpening, LastWireProof}, short, tx_of,
            span::recursive::mosaic::portfolio_kv::RvCfgWrapper,
        },
    },
};

const INST: Root = [11; 4];
const PAYER: Root = [12; 4];
const ACCOUNT: Root = [13; 4];
const SLOT: u64 = 2;
const PAYER_NONCE: u64 = 3;
const MINT: Root = [71; 4];

fn credit() -> Moves { Moves { lamports: 41, asset: asset_of(&MINT), amount: 73 } }

struct Fixture {
    key: ShieldedKey,
    salt: Root,
    before: Root,
    after: Root,
    heap: Vec<u64>,
}

impl Fixture {
    fn new() -> Self {
        let way = WayOut::by([29; 32], 2);
        let key = ShieldedKey {
            asset: credit().asset, pool: [17; 50], slack: [8, 11], floor: 1, epoch_slots: 16, out: Some(way),
        };
        let owner = owner_of(&[3; 32], &[4; 32]);
        let notes = [
            DrgPool5Note::standard(note_asset(0), credit().lamports as u64, owner, [5; 24]),
            DrgPool5Note::standard(note_asset(credit().asset), credit().amount as u64, owner, [6; 24]),
        ];
        let salt = shield_salt(&notes, PAYER_NONCE);
        let tx = tx_of(&salt, &[], [PAYER, ACCOUNT].into_iter());
        let pool = Shielded::new(key, INST, ACCOUNT, 0);
        let opening = Opening { exits: vec![], keys: vec![PAYER, ACCOUNT] };
        let made = pool.shield(notes.to_vec(), PAYER_NONCE, opening, SLOT).unwrap();
        assert_eq!(made.moved, [credit().lamports, credit().amount]);
        let (before, after) = (pool.commitment(), made.after.commitment());
        let v = pool.view();
        assert_eq!(&v.to_bytes()[..4], &[0; 4]);
        assert_eq!(v.anchors.len(), 1);
        assert!(v.pending.is_empty());
        let mut heap = vec![0; 2 * 841];
        let mut put = |at: usize, data: &[u64]| heap[2 * at..2 * at + data.len()].copy_from_slice(data);
        put(0, &tx);
        put(2, &ACCOUNT);
        put(4, &INST);
        put(6, &[0, SLOT, PAYER_NONCE, credit().asset]);
        put(8, &short(&key.digest()));
        put(10, &PAYER);
        put(16, &after);
        put(18, &[0, 1, v.nullifiers.depth() as u64, v.nullifiers.next()]);
        put(20, &digest50_to_words(v.nullifiers.root()));
        put(24, &v.reserve);
        put(34, &before);
        for (i, n) in notes.iter().enumerate() {
            put(166 + 2 * i, &words(&n.commitment()));
            for (j, b) in n.body_bytes().as_chunks::<32>().0.iter().enumerate() {
                put(806 + 8 * i + 2 * j, &words(b));
            }
        }
        put(292, &words(&v.anchors[0]));
        put(294, &words(&made.after.view().notes.root()));
        for (at, d) in [(822, &CIRCUITS[0]), (826, &CIRCUITS[1]), (830, &key.pool)] {
            put(at, &digest50_to_words(d));
        }
        put(834, &key.slack);
        put(835, &[key.floor, key.epoch_slots]);
        put(836, &words(&way.verifier));
        put(838, &words(&way.key));
        put(840, &[way.tier.into(), 1]);
        Self { key, salt, before, after, heap }
    }

    fn place(&self) -> Place {
        Place { tx: tx_of(&self.salt, &[], [PAYER, ACCOUNT].into_iter()), key: ACCOUNT, inst: INST, nonce: 0, slot: SLOT }
    }
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let dir = PathBuf::from(args.next().expect("record_pool5_shield <sem_vm-dir> <panzk-verifier-emit>"));
    let emit = args.next().expect("path to panzk-verifier-emit");
    let bytes = fs::read(dir.join("pool5_shield_leg.semstate")).unwrap();
    let program = pool5_shield::program(&bytes).unwrap();
    let f = Fixture::new();
    let run = program.execute_with_args(0, 0, 0, &short(&f.key.digest()), FUEL, f.before, f.heap.clone()).unwrap();
    let s = &run.statement;
    assert_eq!(s.outcome, SemOutcome::Ok);
    assert_eq!(s.settled_root, f.after);
    assert_eq!(s.outs, [[3, credit().lamports as u64, credit().amount as u64].as_slice(), &f.place().outs()].concat());
    let counts = SemTileCounts::of(&run);
    eprintln!("Shield {counts:?}");
    assert_eq!(counts, room());
    let proof = LastWireProof::of(program, run, LastOpening::ROOM, &room(), [31; 32]).unwrap();
    proof.verify().unwrap();
    eprintln!("Shield proof {} bytes", proof.proof.to_bytes().len());
    let (shape, desc) = record(&dir, &emit, SHAPE, &proof);
    let wrap = fs::read(dir.join("rvcfg_wrap.semstate")).unwrap();
    let wrapper = RvCfgWrapper::new(pool5_shield::wrap_program(&wrap).unwrap(), shape.clone(), short(&f.key.digest()), f.key.asset).unwrap();
    let counts = SemTileCounts::of(&wrapper.execute(&proof).unwrap());
    eprintln!("wrapper {counts:?}");
    assert_eq!(counts, wrap_room());
    let outer = wrapper.prove(&proof, &wrap_room(), LastOpening::ROOM, [32; 32]).unwrap();
    outer.verify().unwrap();
    eprintln!("wrapper proof {} bytes", outer.proof.to_bytes().len());
    let (wrapped_shape, wrapped_desc) = record(&dir, &emit, WRAP_SHAPE, &outer);
    let book = ShieldBook::load(&bytes, &desc).unwrap();
    let key = book.key(&f.key).unwrap();
    let claim = Claim::Leg {
        tx: f.place().tx, key: ACCOUNT, nonce: 0, slot: SLOT, before: f.before, commitment: f.after,
        moves: credit(), vk: key.bound_vk(),
    };
    let leg = ProvenLeg { key, shape, proof };
    book.verify(&f.key, INST, &claim, &leg).unwrap();
    let wrapped = WrappedShieldBook::load(&bytes, &desc, &wrap, &wrapped_desc).unwrap();
    let key = wrapped.key(&f.key).unwrap();
    let mut claim = claim;
    let Claim::Leg { vk, .. } = &mut claim else { unreachable!() };
    *vk = key.bound_vk();
    let leg = ProvenLeg { key, shape: wrapped_shape, proof: outer };
    wrapped.verify(&f.key, INST, &claim, &leg).unwrap();
}

fn record(dir: &std::path::Path, emit: &std::ffi::OsStr, name: &str, proof: &LastWireProof)
    -> (panzk_zkvm::verifier_machine::Descriptor, Vec<u8>)
{
    let verifier = dir.join("verifier");
    let out = verifier.join(name);
    fs::create_dir_all(&out).unwrap();
    for (file, body) in proof.files().unwrap() {
        fs::write(out.join(file), body).unwrap();
    }
    assert!(Command::new(emit).arg("--descriptor").arg(&out).status().unwrap().success());
    let shape = descriptor(&verifier, name).unwrap();
    eprintln!("{name} descriptor {:?}, {} words", shape.digest(), shape.words().len());
    let mut block = vec![];
    assert_eq!(shape.append_main_block(&mut block, &proof.streams().unwrap()).unwrap(), 0);
    let vm = SemVmProgram::from_lean_book_bytes(&fs::read(verifier.join("verifier.sembook")).unwrap()).unwrap();
    let ret = block[9];
    let verified = vm.execute(0, 0, 0, FUEL, [0; 4], block).unwrap();
    assert_eq!(verified.statement.outcome, SemOutcome::Ok);
    assert_eq!(verified.statement.ret0, ret);
    eprintln!("{name} verifier {:?}", SemTileCounts::of(&verified));
    (shape, fs::read(out.join("verifier.desc")).unwrap())
}

/// Sign the debit in Step. The sole remaining claim must be the Shield
/// credit at index zero, and the closing must consume that very claim.
#[test]
fn signed_step_closes_the_shield_once() {
    use panzk_zkvm::solana_squared::{
        Account, NATIVE,
        step::{
            Auth, Batch, Keys, Ledger, StepLeg, Transaction, ZERO, account,
            closing::{self, Shown, closing_book}, fold,
        },
    };

    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm");
    let verifier = dir.join("verifier");
    let mut bytes = fs::read(dir.join("pool5_shield_leg.semstate")).unwrap();
    let mut desc = fs::read(verifier.join(SHAPE).join("verifier.desc")).unwrap();
    let mut wrap = fs::read(dir.join("rvcfg_wrap.semstate")).unwrap();
    let mut wd = fs::read(verifier.join(WRAP_SHAPE).join("verifier.desc")).unwrap();
    let book = WrappedShieldBook::load(&bytes, &desc, &wrap, &wd).unwrap();
    bytes[50] ^= 1;
    assert!(WrappedShieldBook::load(&bytes, &desc, &wrap, &wd).is_err());
    bytes[50] ^= 1;
    *desc.last_mut().unwrap() ^= 1;
    assert!(WrappedShieldBook::load(&bytes, &desc, &wrap, &wd).is_err());
    *desc.last_mut().unwrap() ^= 1;
    wrap[50] ^= 1;
    assert!(WrappedShieldBook::load(&bytes, &desc, &wrap, &wd).is_err());
    wrap[50] ^= 1;
    *wd.last_mut().unwrap() ^= 1;
    assert!(WrappedShieldBook::load(&bytes, &desc, &wrap, &wd).is_err());
    let f = Fixture::new();
    let k = book.key(&f.key).unwrap();
    let raw = short(&f.key.digest());
    let direct = ShieldBook::load(&bytes, &desc).unwrap().key(&f.key).unwrap();
    assert_eq!(direct.terms, raw);
    assert_ne!(k.terms, raw);
    assert_ne!(k.bound_vk(), direct.bound_vk());
    assert_ne!(k.bound_vk(), k.terms);
    assert_ne!(k.vk(), k.bound_vk());
    let payer = Keys::new([83; 32]);
    let mut cash = account(&payer.vk(), &ZERO);
    let Account::Vk(v) = &mut cash else { unreachable!() };
    v.nonce = PAYER_NONCE;
    v.port = vec![(NATIVE, 0), (credit().asset, 200)];
    let notes = account(&k.bound_vk(), &f.before);
    let genesis = Ledger::genesis_with(vec![(PAYER, cash), (ACCOUNT, notes)], &[], &[MINT]).unwrap();
    let mut initial = Batch::new(INST, &genesis);
    initial.deposit(PAYER, 300).unwrap();
    let mut batch = Batch::new(INST, initial.ledger());
    for _ in 0..SLOT { batch.tick(); }
    let debit = Moves { lamports: -credit().lamports, asset: credit().asset, amount: -credit().amount };
    let tx_id = f.place().tx;
    let message = batch.leg_digest(&tx_id, &PAYER, &ZERO, &debit).unwrap();
    let auth = Auth::Signed(payer.sign(PAYER_NONCE, &message).unwrap());
    let tx = Transaction {
        salt: f.salt,
        legs: vec![
            StepLeg { key: PAYER, commitment: ZERO, moves: debit, auth },
            StepLeg { key: ACCOUNT, commitment: f.after, moves: credit(), auth: Auth::Claimed },
        ],
        ..Transaction::default()
    };
    let mut wrong = tx.clone();
    wrong.salt[0] ^= 1;
    let mut changed = batch.clone();
    assert!(changed.transaction(&wrong).and_then(|_| changed.run().map(drop)).is_err());
    batch.transaction(&tx).unwrap();
    let [claim] = batch.claims() else { panic!("expected one residual credit") };
    let claim = claim.clone();
    assert_eq!(Place::of(&INST, &claim), Some(f.place()));
    let mut wrong_key = f.key;
    wrong_key.slack[0] += 1;
    assert!(book.execute(&wrong_key, INST, &claim, f.heap.clone()).is_err());
    let mut bad = f.heap.clone();
    for w in [0, 4, 12, 14, 15, 16, 20, 32, 40, 68, 332, 584, 1616, 1618, 1632, 1644, 1670] {
        bad[w] ^= 1;
        assert!(book.execute(&f.key, INST, &claim, bad.clone()).is_err(), "heap word {w}");
        bad[w] ^= 1;
    }
    let mut leg = book.prove(&f.key, INST, &claim, f.heap, [47; 32]).unwrap();
    book.verify(&f.key, INST, &claim, &leg).unwrap();
    assert!(book.verify(&f.key, ZERO, &claim, &leg).is_err());
    for i in 0..15 {
        let mut other = claim.clone();
        let Claim::Leg { vk, tx, key, before, commitment, moves, nonce, slot } = &mut other else { unreachable!() };
        match i {
            0 => *vk = k.terms,
            1 => *vk = k.vk(),
            2 => tx[1] ^= 1,
            3 => key[2] ^= 1,
            4 => before[3] ^= 1,
            5 => commitment[1] ^= 1,
            6 => moves.lamports += 1,
            7 => moves.amount += 1,
            8 => moves.asset ^= 1,
            9 => *nonce += 1,
            10 => *slot += 1,
            11 => moves.lamports = 0,
            12 => *vk = raw,
            13 => *vk = direct.bound_vk(),
            _ => moves.amount = 1 << 62,
        }
        assert!(book.verify(&f.key, INST, &other, &leg).is_err(), "claim field {i}");
    }
    let keys = fold::Keys::read(&verifier).unwrap();
    let (step, ledger) = batch.prove_child("open", [48; 32]).unwrap();
    let cash = ledger.get(&PAYER).unwrap().as_vk().unwrap();
    let notes = ledger.get(&ACCOUNT).unwrap().as_vk().unwrap();
    assert_eq!(cash.nonce, PAYER_NONCE + 1);
    assert_eq!(cash.port, [(NATIVE, 259), (credit().asset, 127)]);
    assert_eq!(notes.nonce, 1);
    assert_eq!(notes.port, [(NATIVE, 41), (credit().asset, 73)]);
    assert_eq!(notes.commitment, panzk_zkvm::solana_squared::step::wide(&f.after));
    assert_eq!(notes.vk, panzk_zkvm::solana_squared::step::wide(&k.bound_vk()));
    assert!(ledger.is_done(&tx_id));
    assert_eq!(step.claims, [claim.digest(&INST).unwrap()]);
    let close = |shows: &[Shown<'_>]| closing_book().run(&INST, &keys, &step, shows);
    let shown = Shown::Bound(&claim, &leg);
    let result = close(&[shown]).unwrap();
    let counts = SemTileCounts::of(&result);
    eprintln!("signed Step and Shield closing {counts:?}");
    assert!(counts.fits(&closing::room()));
    assert_eq!(counts.activations[18], 1);
    assert_eq!(result.statement.pre_root, initial.ledger().root());
    assert_eq!(result.statement.settled_root, ledger.root());
    let mut expected = step.statement().outs.clone();
    expected[1..5].copy_from_slice(&ZERO);
    assert_eq!(result.statement.outs, expected);
    drop(result);
    assert!(close(&[shown, shown]).is_err());
    assert!(close(&[Shown::Proven(&claim, &leg)]).is_err());
    leg.proof.proof.opening.commitment.root[0] ^= 1;
    assert!(book.verify(&f.key, INST, &claim, &leg).is_err());
    assert!(close(&[Shown::Bound(&claim, &leg)]).is_err());
}
