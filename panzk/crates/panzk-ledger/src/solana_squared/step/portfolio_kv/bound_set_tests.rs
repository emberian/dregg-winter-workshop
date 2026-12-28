// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record real children and a common verifier in private scratch. No activation.

use super::super::RvCfgWrapper;
use super::*;
use crate::sem_vm::SemOutcome;
use crate::solana_squared::{
    Account, NATIVE,
    flow_curve::{FlowOrderSpec, FlowSide},
    flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap},
    flow_settle::SelfTerms,
    shielded_amm::{CIRCUITS, FlowSelfSettle, Op, Opening, Shielded, View, WayOut, flow_venue, owner_of, shield_salt},
    shielded_note::{flow_self_settle_binding, note_asset, pending_root, scope, words},
    step::{
        Auth, Batch, FUEL, Keys, Ledger, Moves, StepLeg, Transaction, ZERO, account, asset_of,
        closing::{
            self, Place, Shown, closing_book,
            flow_collect::{CollectBook, FlowCollectCandidate},
        },
        fold, tx_of,
    },
};
use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::digest50_to_words;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

#[test]
fn registration_binds_each_tuple() {
    let a = ([1; 4], 0, [2; 4]);
    let b = ([3; 4], 9, [4; 4]);
    let make = |rows: &[(Root, u64, Root)]| Table::new(rows.iter().copied());
    assert!(make(&[]).is_err());
    assert!(make(&[a, b, a]).is_err());
    let rows = std::array::from_fn::<_, 9, _>(|i| (a.0, i as u64, a.2));
    assert!(make(&rows[..8]).is_ok());
    assert!(make(&rows).is_err());
    // PanZk.Zkvm.BoundSetSound, including the six empty slots.
    let vector = make(&[([1, 2, 3, 4], 0, [5, 6, 7, 8]), ([9, 10, 11, 12], 9, [13, 14, 15, 16])]).unwrap();
    assert_eq!(vector.terms(), [11366720907524130218, 2215939152388453291, 16840762570397027442, 6172945332430257161]);
    let terms = make(&[a, b]).unwrap().terms();
    for other in [
        vec![a],
        vec![b, a],
        vec![a, b, (ZERO, 0, ZERO)],
        vec![(a.0, 9, a.2), b],
        vec![a, (b.0, 0, b.2)],
        vec![(a.0, 0, b.2), b],
        vec![a, (b.0, 9, a.2)],
        vec![(b.0, 0, a.2), b],
        vec![a, (a.0, 9, b.2)],
    ] {
        assert_ne!(terms, make(&other).unwrap().terms());
    }
}

fn lean_bin(name: &str, target: &str) -> PathBuf {
    std::env::var_os(name)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin").join(target))
}

fn record(dir: &Path, name: &str, proof: &LastWireProof) -> Descriptor {
    let path = dir.join(name);
    fs::create_dir(&path).unwrap();
    for (file, body) in proof.files().unwrap() {
        fs::write(path.join(file), body).unwrap();
    }
    let emit = lean_bin("SSQ_PROGRAM_EMITTER", "panzk-verifier-emit");
    assert!(Command::new(emit).arg("--descriptor").arg(&path).status().unwrap().success());
    let shape = closing::descriptor(dir, name).unwrap();
    let streams = proof.streams().unwrap();
    let block = shape.main_block(&streams).unwrap();
    let out = 2 * block[9] as usize;
    assert_eq!(2 * block[8] as usize, out + 40);
    assert_eq!(block[out..out + 4], shape.digest());
    let mut result: Vec<_> = block[out + 4..out + 40].iter().flat_map(|w| w.to_le_bytes()).collect();
    assert_eq!(result, proof.statement.to_bytes());
    result.extend(streams[0].iter().flat_map(|w| w.to_le_bytes()));
    fs::write(path.join("result.bin"), result).unwrap();
    eprintln!(
        "{name} proof {} bytes, verifier {:?}, {} words, {:?}",
        proof.proof.to_bytes().len(),
        shape.digest(),
        shape.words().len(),
        FixedDemand::of(&shape)
    );
    shape
}

// Independent verifier names for this exact two-member recording.
const SHIELD: Root = [7772452073725727521, 11941383739845023391, 2033270954755082473, 11826479140341447295];
const COLLECT: Root = [16235664789604334473, 15857538988209667473, 7043850919534879514, 432364519320780303];
const OUTER: Root = [5712425096910792314, 14577079002278310971, 9978522039144663851, 5430263191781581474];

const INST: Root = [11; 4];
const PAYER: Root = [12; 4];
const ACCOUNT: Root = [13; 4];
const SLOT: u64 = 1;
const MINT: Root = [71; 4];

fn credit() -> Moves {
    Moves { lamports: 41, asset: asset_of(&MINT), amount: 73 }
}

fn pending(key: &ShieldedKey) -> (View, FlowSelfSettle) {
    let ladder = FlowLadder { base: 10, step: 1, size: 7 };
    let clear = FlowClear::new(&ladder, 60, 128, GRAINS).unwrap();
    let collateral_per_lot = ladder.collateral(FlowSide::Buy, 70).unwrap();
    let cap = KeeperFillCap {
        venue_id: flow_venue(key),
        spec: FlowOrderSpec { side: FlowSide::Buy, lot_qty: 2, limit_tick: 70 },
        collateral_per_lot,
        amount: 2 * collateral_per_lot + 5,
        owner: [0x11; 32],
        salt: [0x22; 24],
        to: FlowPayee { money_owner: [0x41; 32], goods_owner: [0x42; 32], salt: [0x43; 24] },
    };
    let binding = flow_self_settle_binding(&scope(&INST, &ACCOUNT));
    let of = SelfTerms { venue: flow_venue(key), money: note_asset(NATIVE), goods: note_asset(key.asset), clear };
    let (settled, amounts, proof) = of.prove_machine(&cap, &binding, [0x81; 32]).unwrap();
    let salt = [1, u64::from_le_bytes(*b"ssq-self"), 0, 0];
    let settle = FlowSelfSettle { escrow_cm: settled[0], notes: [settled[1], settled[2]], amounts, proof, salt };

    let mut view = View::new();
    view.close();
    view.add_pending(settle.escrow_cm, clear).unwrap();
    (view, settle)
}

struct Fixture {
    notes: [DrgPool5Note; 2],
    key: ShieldedKey,
    salt: Root,
    before: Root,
    after: Root,
    heap: Vec<u64>,
    view: View,
    settle: FlowSelfSettle,
}

impl Fixture {
    fn new() -> Self {
        let way = WayOut::by([29; 32], 2);
        let key =
            ShieldedKey { asset: credit().asset, pool: [17; 50], slack: [8, 11], floor: 1, epoch_slots: 16, out: Some(way) };
        let owner = owner_of(&[3; 32], &[4; 32]);
        let notes = [
            DrgPool5Note::standard(note_asset(0), credit().lamports as u64, owner, [5; 24]),
            DrgPool5Note::standard(note_asset(credit().asset), credit().amount as u64, owner, [6; 24]),
        ];
        let salt = shield_salt(&notes, 0);
        let tx = tx_of(&salt, &[], [PAYER, ACCOUNT].into_iter());
        let (view, settle) = pending(&key);
        let pool = Shielded::verifier_only(key, INST, ACCOUNT, view, 0, 0);
        let opening = Opening { exits: vec![], keys: vec![PAYER, ACCOUNT] };
        // Shield appends two notes and has no nullifier witnesses.
        let op = Op::Shield { notes: notes.to_vec(), nonce: 0, opening };
        let received = pool.follow(&op, &[], SLOT).unwrap();
        let (before, after) = (pool.commitment(), received.commitment());
        let v = pool.view();
        assert_eq!(&v.to_bytes()[..4], &[0; 4]);
        assert_eq!(v.anchors.len(), 1);
        assert_eq!(v.pending.len(), 1);
        let mut heap = vec![0; 2 * 841];
        let mut put = |at: usize, data: &[u64]| heap[2 * at..2 * at + data.len()].copy_from_slice(data);
        put(0, &tx);
        put(2, &ACCOUNT);
        put(4, &INST);
        put(6, &[0, SLOT, 0, credit().asset]);
        put(8, &short(&key.digest()));
        put(10, &PAYER);
        put(16, &after);
        put(18, &[0, 1, v.nullifiers.depth() as u64, v.nullifiers.next()]);
        put(20, &digest50_to_words(v.nullifiers.root()));
        put(24, &v.reserve);
        put(25, &[1]);
        put(26, &digest50_to_words(&pending_root(&v.pending_leaves()).unwrap()));
        put(34, &before);
        for (i, n) in notes.iter().enumerate() {
            put(166 + 2 * i, &words(&n.commitment()));
            for (j, b) in n.body_bytes().as_chunks::<32>().0.iter().enumerate() {
                put(806 + 8 * i + 2 * j, &words(b));
            }
        }
        put(292, &words(&v.anchors[0]));
        put(294, &words(&received.view().notes.root()));
        for (at, d) in [(822, &CIRCUITS[0]), (826, &CIRCUITS[1]), (830, &key.pool)] {
            put(at, &digest50_to_words(d));
        }
        put(834, &key.slack);
        put(835, &[key.floor, key.epoch_slots]);
        put(836, &words(&way.verifier));
        put(838, &words(&way.key));
        put(840, &[way.tier.into(), 1]);
        Self { notes, key, salt, before, after, heap, view: received.view().clone(), settle }
    }

    fn place(&self) -> Place {
        Place { tx: tx_of(&self.salt, &[], [PAYER, ACCOUNT].into_iter()), key: ACCOUNT, inst: INST, nonce: 0, slot: SLOT }
    }
}

fn shield(dir: &Path, f: &Fixture) -> LastWireProof {
    let bytes = fs::read(dir.join("pool5_shield_leg.semstate")).unwrap();
    let program = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap()));
    let run = program.execute_with_args(0, 0, 0, &short(&f.key.digest()), FUEL, f.before, f.heap.clone()).unwrap();
    let s = &run.statement;
    assert_eq!(s.outcome, SemOutcome::Ok);
    assert_eq!(s.settled_root, f.after);
    assert_eq!(s.outs, [[3, credit().lamports as u64, credit().amount as u64].as_slice(), &f.place().outs()].concat());
    let counts = SemTileCounts::of(&run);
    eprintln!("Shield {counts:?}");

    LastWireProof::of(program, run, LastOpening::ROOM, &counts, [31; 32]).unwrap()
}

fn credit_batch(f: &Fixture, reg: &BoundSetRegistration) -> Batch {
    let payer = Keys::new([83; 32]);
    let mut cash = account(&payer.vk(), &ZERO);
    let Account::Vk(v) = &mut cash else { unreachable!() };
    v.port = vec![(NATIVE, 0), (credit().asset, 200)];
    let notes = account(&reg.vk(), &f.before);
    let genesis = Ledger::genesis_with(vec![(PAYER, cash), (ACCOUNT, notes)], &[], &[MINT]).unwrap();
    let mut initial = Batch::new(INST, &genesis);
    initial.deposit(PAYER, 300).unwrap();
    let mut batch = Batch::new(INST, initial.ledger());
    batch.tick();
    let debit = Moves { lamports: -credit().lamports, asset: credit().asset, amount: -credit().amount };
    let message = batch.leg_digest(&f.place().tx, &PAYER, &ZERO, &debit).unwrap();
    let auth = Auth::Signed(payer.sign(0, &message).unwrap());
    let tx = Transaction {
        salt: f.salt,
        legs: vec![
            StepLeg { key: PAYER, commitment: ZERO, moves: debit, auth },
            StepLeg { key: ACCOUNT, commitment: f.after, moves: credit(), auth: Auth::Claimed },
        ],
        ..Transaction::default()
    };

    batch.transaction(&tx).unwrap();
    batch
}

fn close(batch: Batch, reg: &BoundSetRegistration, leg: ProvenLeg, keys: &fold::Keys, seed: u8) -> Ledger {
    let [claim] = batch.claims() else { panic!("expected one residual") };
    let claim = claim.clone();
    let wire = leg.node_bytes().unwrap();
    eprintln!("bound call {} bytes", wire.len());
    let call = ProgramCall::from_node_bytes(&wire).unwrap();
    reg.check(&INST, &claim, &call).unwrap();
    let plan = closing::ProgramPlan::new(keys, "open", 0).unwrap();
    let measured = plan.program(&call, closing::Companion::Raw).unwrap();
    let predicted = plan.bound(&leg.shape, reg.key(), closing::Companion::Raw).unwrap();
    assert_eq!(measured.program, predicted.program);
    eprintln!("measured {:?} vs {:?}", measured.program, measured.program_limits);
    assert!(reg.check(&ZERO, &claim, &call).is_err());
    let mut other = claim.clone();
    let Claim::Leg { vk, .. } = &mut other else { unreachable!() };
    assert_eq!(*vk, reg.vk());
    *vk = reg.key().vk();
    assert!(reg.check(&INST, &other, &call).is_err());
    for i in 0..9 {
        let mut changed = claim.clone();
        let Claim::Leg { tx, key, nonce, slot, moves, before, commitment, .. } = &mut changed else { unreachable!() };
        match i {
            0 => tx[0] ^= 1,
            1 => key[1] ^= 1,
            2 => *nonce += 1,
            3 => *slot += 1,
            4 => moves.amount += 1,
            5 => commitment[3] ^= 1,
            6 => before[3] ^= 1,
            7 => moves.lamports += 1,
            _ => moves.asset ^= 1,
        }
        assert!(reg.check(&INST, &changed, &call).is_err(), "claim field {i}");
    }
    let (step, ledger) = batch.prove_child("open", [seed; 32]).unwrap();
    assert_eq!(step.claims, [claim.digest(&INST).unwrap()]);
    let result = closing_book().run(&INST, keys, &step, &[Shown::Transmitted(&claim, &call)]).unwrap();
    let counts = SemTileCounts::of(&result);
    eprintln!("closing {counts:?} vs {:?}", closing::room());
    assert!(counts.fits(&closing::room()));
    assert_eq!(counts.activations[18], 1);
    assert_eq!(result.statement.settled_root, ledger.root());
    let mut expected = step.statement().outs.clone();
    expected[1..5].copy_from_slice(&ZERO);
    assert_eq!(result.statement.outs, expected);
    drop(result);
    let closed = closing_book().prove_child(&INST, keys, &step, &[Shown::Transmitted(&claim, &call)], [seed + 2; 32]).unwrap();
    assert!(closed.claims.is_empty());
    assert_eq!(closed.statement().settled_root, ledger.root());
    closed.holds().unwrap();
    ledger
}

/// Bypass the host's entry and argument preflight. The child block stays
/// valid. For tuple mutations even the hash is recomputed so the machine
/// has to check the *same row* against all three verified fields.
fn machine_controls(set: &BoundSet, inner: &LastWireProof) {
    let mut arena = set.table.arena();
    let base = set.members[0].descriptor.append_main_block(&mut arena, &inner.streams().unwrap()).unwrap();
    assert_eq!(base, 50);
    let accepts = |table: &Table, terms: Root| {
        let mut input = arena.clone();
        input[..PREFIX].copy_from_slice(&table.arena());
        set.book
            .execute_with_args(9, 0, 0, &terms, FUEL, inner.statement.pre_root, input)
            .is_ok_and(|run| run.statement.outcome == SemOutcome::Ok)
    };
    assert!(accepts(&set.table, set.terms()));
    for i in 0..3 {
        let mut changed = set.table.clone();
        changed.blocks.swap(i, i + 3);
        assert!(!accepts(&changed, changed.terms()), "swapped field {i}");
    }
    let mut changed = set.table.clone();
    changed.blocks[4][0] ^= 1;
    assert!(accepts(&changed, changed.terms()));
    assert!(!accepts(&changed, set.terms()));
    let mut duplicate = set.table.clone();
    duplicate.blocks.copy_within(..3, 3);
    assert!(!accepts(&duplicate, duplicate.terms()));
    let mut dirty = set.table.clone();
    dirty.blocks[6][1] = 1;
    assert!(!accepts(&dirty, dirty.terms()));
    let mut longer = set.table.clone();
    longer.count = 3;
    assert!(!accepts(&longer, set.terms()));
    let mut past = set.table.clone();
    past.count = 9;
    assert!(!accepts(&past, past.terms()));
    let mut empty = set.table.clone();
    empty.count = 0;
    assert!(!accepts(&empty, empty.terms()));
    for at in [0, 2, 3, 13, 14, 15] {
        let mut bad = arena.clone();
        bad[at] ^= 1;
        assert!(
            !set.book
                .execute_with_args(9, 0, 0, &set.terms(), FUEL, inner.statement.pre_root, bad)
                .is_ok_and(|run| run.statement.outcome == SemOutcome::Ok),
            "reserved word {at}"
        );
    }
}

#[test]
#[ignore = "records four descriptors with panzk-verifier-emit"]
fn shield_and_collect_under_one_key() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
    let verifier = dir.join("verifier");
    let keep = std::env::var_os("SSQ_BOUND_SET_RECORD");
    let base = keep.as_ref().map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(std::env::var_os("HOME").unwrap())
            .join("claude-tmp")
            .join(std::env::var_os("SWARM_LANE").unwrap_or_else(|| "bound-set".into()))
    });
    fs::create_dir_all(&base).unwrap();
    let work = base.join(format!(
        "sets-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    fs::create_dir(&work).unwrap();
    eprintln!("recording in {}", work.display());
    let mut bytes = fs::read(dir.join("bound_set.semstate")).unwrap();
    bytes[50] ^= 1;
    assert!(book(&bytes).is_err());
    bytes[50] ^= 1;
    let f = Fixture::new();
    let credit_proof = shield(&dir, &f);
    let shield_desc = record(&work, "shield", &credit_proof);
    let small = closing::descriptor(&verifier, "pool5").unwrap();
    let settlement = closing::descriptor(&verifier, "flow_self_settle").unwrap();
    let orders = OrderKey::new(&f.key, &small, &settlement).unwrap();
    let place = Place { tx: tx_of(&f.settle.salt, &[], std::iter::once(ACCOUNT)), key: ACCOUNT, inst: INST, nonce: 1, slot: 2 };
    let c = FlowCollectCandidate::prepare(&f.view, &f.key, place, &f.settle, &small, &settlement, 0).unwrap();
    let book = CollectBook::load(&fs::read(dir.join("pool5_flow_collect_leg.semstate")).unwrap()).unwrap();
    let counts = SemTileCounts::of(&c.execute(book).unwrap());
    eprintln!("collection {counts:?}");
    let collect = c.prove(book, &counts, [92; 32]).unwrap();
    assert_eq!(credit_proof.statement.settled_root, collect.statement.pre_root);
    let collect_desc = record(&work, "collect", &collect);
    assert_ne!(shield_desc.digest(), collect_desc.digest());
    let shield_pin = (&shield_desc, SHIELD);
    let collect_pin = (&collect_desc, COLLECT);
    let set = BoundSet::pool5(&bytes, &f.key, shield_pin, &orders, &[collect_pin]).unwrap();
    assert!(BoundSet::pool5(&bytes, &f.key, (&shield_desc, COLLECT), &orders, &[collect_pin]).is_err());
    assert!(BoundSet::pool5(&bytes, &f.key, shield_pin, &orders, &[(&collect_desc, SHIELD)]).is_err());
    eprintln!("common room {:?}", set.room());
    assert!(set.execute(1, &credit_proof).is_err());
    assert!(set.execute(0, &collect).is_err());
    assert!(set.execute(2, &credit_proof).is_err());
    assert!(BoundSet::pool5(&bytes, &f.key, shield_pin, &orders, &[collect_pin, collect_pin]).is_err());
    let mut other = f.key;
    other.pool[0] ^= 1;
    assert!(BoundSet::pool5(&bytes, &other, shield_pin, &orders, &[collect_pin]).is_err());
    let mut damaged = credit_proof.clone();
    damaged.proof.opening.commitment.root[0] ^= 1;
    assert!(set.execute(0, &damaged).is_err());
    machine_controls(&set, &credit_proof);
    let opening = RvCfgWrapper::default_opening();
    for (index, inner) in [&credit_proof, &collect].into_iter().enumerate() {
        let exec = set.execute(index, inner).unwrap();
        let actual = SemTileCounts::of(&exec);
        eprintln!("member {index} {actual:?}");
        assert!(actual.fits(set.room()));
        let mut small = set.room().clone();
        small.arena_words = actual.arena_words - 1;
        assert!(prove_wrapper(set.book, exec, &small, opening, [61; 32]).is_err());
    }
    let outer = set.prove(0, &credit_proof, opening, [64; 32]).unwrap();
    let descriptor = record(&work, "outer", &outer);
    let reversed = BoundSet::new(&bytes, f.key.asset, &[set.members[1], set.members[0]])
        .unwrap()
        .register(descriptor.clone(), OUTER, opening)
        .unwrap();
    assert!(FixedDemand::ordinary_single_shape(&shield_desc).is_err());
    let bad = BoundSet::new(&bytes, f.key.asset, &set.members).unwrap();
    assert!(bad.register(descriptor.clone(), COLLECT, opening).is_err());
    let reg = set.register(descriptor, OUTER, opening).unwrap();
    assert_ne!(reg.vk(), reversed.vk());
    assert_ne!(reg.vk(), short(&f.key.digest()));
    assert_eq!(reg.vk(), [12988327781460182272, 7010931283843094039, 706531760289498830, 1722753622409442825]);
    eprintln!("key {:?}", reg.vk());
    let keys = fold::Keys::read(&verifier).unwrap();
    let first = credit_batch(&f, &reg);
    let claim = &first.claims()[0];
    assert_eq!(Place::of(&INST, claim), Some(f.place()));
    assert!(reversed.leg(&INST, claim, outer.clone()).is_err());
    let mut wrong_tag = outer.clone();
    wrong_tag.statement.outs[0] ^= 1;
    assert!(reg.leg(&INST, claim, wrong_tag).is_err());
    let mut wrong_room = outer.clone();
    wrong_room.proof.trace_shape.tiles.as_mut().unwrap().arena_words -= 1;
    assert!(reg.leg(&INST, claim, wrong_room).is_err());
    let leg = reg.leg(&INST, claim, outer).unwrap();
    let ledger = close(first, &reg, leg, &keys, 80);
    let mut second = Batch::new(INST, &ledger);
    second.tick();
    let tx = Transaction {
        salt: f.settle.salt,
        legs: vec![StepLeg {
            key: ACCOUNT,
            commitment: collect.statement.settled_root,
            moves: Moves { asset: f.key.asset, ..Moves::lamports(0) },
            auth: Auth::Claimed,
        }],
        ..Transaction::default()
    };
    second.transaction(&tx).unwrap();
    let claim = &second.claims()[0];
    assert_eq!(Place::of(&INST, claim), Some(place));
    let leg = reg.wrap_leg(&INST, claim, 1, &collect, [65; 32]).unwrap();
    let second_shape = record(&work, "outer_collect", &leg.proof);
    assert_eq!(second_shape.words().len(), reg.outer.words().len());
    assert!(second_shape == reg.outer);
    let settled = close(second, &reg, leg, &keys, 81);
    let now = settled.get(&ACCOUNT).unwrap().as_vk().unwrap();
    assert_eq!(now.nonce, 2);
    assert_eq!(now.port, [(NATIVE, 41), (credit().asset, 73)]);
    assert_eq!(now.commitment, crate::solana_squared::step::wide(&collect.statement.settled_root));
    assert_eq!(now.vk, crate::solana_squared::step::wide(&reg.vk()));
    let check = lean_bin("SSQ_BOUND_SET_CHECK", "bound-set-check");
    assert!(Command::new(check).arg(&work).status().unwrap().success());
    if keep.is_none() {
        fs::remove_dir_all(&work).unwrap();
    }
}

#[path = "bound_set_spend.rs"]
mod spend;
