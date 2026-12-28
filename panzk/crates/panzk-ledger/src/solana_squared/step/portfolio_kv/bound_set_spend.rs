// SPDX-License-Identifier: AGPL-3.0-or-later
//! An offline D12 exit of the first note of the signed Shield. No collection is performed.
use super::*;
use crate::solana_squared::{
    global_nullifiers::GlobalArchive,
    shielded_note::{Owned, Spending, exit_binding},
    step::{
        closing::shielded::{Pool5LegCandidate, Pool5SpendOp, pool5_leg_program, stage},
        wide,
    },
};
use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_solana_wire::ledger_run::Crossing;

// Receiver pins from the D12 recording. The set includes Shield and exit in that order.
const SPEND: Root = [16948605384083116775, 13851965154762444370, 6752703590183653840, 3556154041511274378];
const EXIT_OUTER: Root = [10075850907038516068, 10483298278690938394, 14692691016792037439, 1895247715004965126];
const EXIT_KEY: Root = [4534509615931395889, 782482759794605203, 9820982687655153351, 3429349081600006672];

const TO: Root = [9, 8, 7, 6];
const SALT: Root = [89, 0, 0, 0];
const PAY: u64 = 40;
const FEE: u64 = 1;

fn exit_tx(asset: u64, post: Root, recipient: Root) -> Transaction {
    Transaction {
        salt: SALT,
        exits: vec![Crossing::value(recipient, PAY)],
        fee: FEE,
        legs: vec![StepLeg {
            key: ACCOUNT,
            commitment: post,
            moves: Moves { lamports: -((PAY + FEE) as i64), asset, amount: 0 },
            auth: Auth::Claimed,
        }],
        ..Transaction::default()
    }
}

// Spend the first note of the signed Shield under the D12
// terms that the account uses for owner collection.
fn spend_note(
    verifier: &Path,
    f: &Fixture,
    orders: &OrderKey,
    small: &Descriptor,
    settlement: &Descriptor,
) -> (LastWireProof, Transaction, View) {
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for n in &f.notes {
        tree.insert(n.commitment()).unwrap();
    }
    let before = &f.view;
    assert_eq!(tree.root(), before.notes.root());
    assert_eq!(before.commitment(), f.after);
    let owned = Owned { key: [3; 32], guard: [4; 32], note: f.notes[0] };
    assert_eq!(owned.note.amount, PAY + FEE);
    let pool = scope(&INST, &ACCOUNT);
    let binding = exit_binding(&pool, &TO, PAY, FEE);
    let made = std::array::from_fn(|i| DrgPool5Note::standard(note_asset(NATIVE), 0, owned.note.owner_root, [11 + i as u8; 24]));
    assert!(Spending::new(pool, binding, &owned, 1, &tree, made, PAY + FEE).is_none());
    let spend = Spending::new(pool, binding, &owned, 0, &tree, made, PAY + FEE).unwrap().prove_machine([70; 32]).unwrap();
    assert_eq!(spend.anchor, tree.root());
    let public = (&[0; 32], PAY + FEE);
    spend.check_machine_for_depth(&pool, public, &binding, false).unwrap();
    let initial = GlobalArchive::new();
    assert_eq!(initial.commitment(), before.nullifiers.commitment());
    let (archive, routed) = stage(&initial, &spend).unwrap();
    assert!(stage(&archive, &spend).is_err());
    let mut after = before.clone();
    after.spend(&spend.nullifiers, &routed).unwrap();
    assert_eq!(archive.commitment(), after.nullifiers.commitment());
    assert_eq!(after.nullifiers.next(), before.nullifiers.next() + 2);
    assert!(after.clone().spend(&spend.nullifiers, &routed).is_err());
    after.add(spend.made).unwrap();
    after.close();
    let tx = exit_tx(f.key.asset, after.commitment(), TO);
    let place = Place { tx: tx.digest(), key: ACCOUNT, inst: INST, nonce: 1, slot: SLOT + 1 };

    let wide_desc = closing::descriptor(verifier, "pool5_wide").unwrap();
    assert_eq!(orders.fields()[2], ZERO);
    let prepare = |recipient| {
        let op = Pool5SpendOp::Exit { recipient, lamports: PAY, fee: FEE, salt: SALT };
        let p = Place { tx: exit_tx(f.key.asset, after.commitment(), recipient).digest(), ..place };
        Pool5LegCandidate::prepare(before, &f.key, p, op, &spend, &routed, small, &wide_desc, settlement, false)
    };
    let book = pool5_leg_program();
    // Change both the recipient and its transaction digest. The hidden
    // spend is still bound to the original recipient.
    let mut other = TO;
    other[0] ^= 1;
    assert!(prepare(other).and_then(|leg| leg.execute(book)).is_err());
    let leg = prepare(TO).unwrap();
    assert_eq!(leg.after.commitment(), after.commitment());
    assert_eq!(leg.moves, tx.legs[0].moves);
    let exec = leg.execute(book).unwrap();
    let s = &exec.statement;
    assert_eq!(s.args, orders.terms());
    assert_eq!(s.pre_root, f.after);
    assert_eq!(s.settled_root, after.commitment());
    assert_eq!(s.outs, [[1, tx.legs[0].moves.lamports as u64, 0].as_slice(), &place.outs()].concat());
    let counts = SemTileCounts::of(&exec);
    eprintln!("D12 exit {counts:?}");
    assert!(counts.fits(&Pool5LegCandidate::room(false)));
    drop(exec);
    (leg.prove(book, [71; 32]).unwrap(), tx, after)
}

#[test]
#[ignore = "records the D12 exit and its BoundSet wrapper with panzk-verifier-emit"]
fn exit_the_credited_note_under_one_key() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
    let verifier = dir.join("verifier");
    let keep = std::env::var_os("SSQ_BOUND_SET_RECORD");
    let base = keep.as_ref().map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(std::env::var_os("HOME").unwrap())
            .join("claude-tmp")
            .join(std::env::var_os("SWARM_LANE").unwrap_or_else(|| "bound-set".into()))
    });
    let work = base.join(format!(
        "exit-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    fs::create_dir_all(&work).unwrap();
    eprintln!("recording in {}", work.display());
    let bytes = fs::read(dir.join("bound_set.semstate")).unwrap();
    let f = Fixture::new();
    let small = closing::descriptor(&verifier, "pool5").unwrap();
    let settlement = closing::descriptor(&verifier, "flow_self_settle").unwrap();
    let orders = OrderKey::new(&f.key, &small, &settlement).unwrap();
    let (spend, tx, after) = spend_note(&verifier, &f, &orders, &small, &settlement);
    assert_eq!(after.pending_leaves(), f.view.pending_leaves());
    assert_eq!(after.notes.note_count(), 5);
    let spend_desc = record(&work, "spend", &spend);
    let issued = shield(&dir, &f);
    assert_eq!(issued.statement.settled_root, spend.statement.pre_root);
    let shield_desc = record(&work, "shield", &issued);
    let set = BoundSet::pool5(&bytes, &f.key, (&shield_desc, SHIELD), &orders, &[(&spend_desc, SPEND)]).unwrap();
    assert!(BoundSet::pool5(&bytes, &f.key, (&shield_desc, SHIELD), &orders, &[(&spend_desc, COLLECT)]).is_err());
    assert!(set.execute(0, &spend).is_err());
    assert!(set.execute(1, &issued).is_err());
    let wrapper = RvCfgWrapper::default_opening();
    eprintln!("exit wrapper room {:?}", set.room());
    let outer = set.prove(0, &issued, wrapper, [72; 32]).unwrap();
    let desc = record(&work, "outer", &outer);
    let reg = set.register(desc, EXIT_OUTER, wrapper).unwrap();
    assert_eq!(reg.vk(), EXIT_KEY);
    assert_ne!(reg.vk(), short(&f.key.digest()));
    eprintln!("exit key {:?}", reg.vk());
    let keys = fold::Keys::read(&verifier).unwrap();
    let first = credit_batch(&f, &reg);
    let leg = reg.leg(&INST, &first.claims()[0], outer).unwrap();
    let credited = close(first, &reg, leg, &keys, 73);
    let payer = credited.get(&PAYER).unwrap().as_vk().unwrap();
    assert_eq!(payer.port, [(NATIVE, 259), (credit().asset, 127)]);
    let old = credited.get(&ACCOUNT).unwrap().as_vk().unwrap();
    assert_eq!(old.port, [(NATIVE, 41), (credit().asset, 73)]);
    assert_eq!(old.commitment, wide(&spend.statement.pre_root));
    assert_eq!(old.vk, wide(&reg.vk()));
    assert_eq!(old.nonce, 1);

    let mut second = Batch::new(INST, &credited);
    second.tick();
    second.transaction(&tx).unwrap();
    assert_eq!(second.exits(), &[Crossing::value(TO, PAY)]);
    let [claim] = second.claims() else { panic!("expected exactly one exit claim") };
    assert_eq!(Place::of(&INST, claim).unwrap().outs(), spend.statement.outs[3..]);
    let leg = reg.wrap_leg(&INST, claim, 1, &spend, [76; 32]).unwrap();
    let second_desc = record(&work, "outer_spend", &leg.proof);
    assert!(second_desc == reg.outer);
    // The alternate transaction also passes Step with a claimed leg, but
    // the same transmitted proof cannot authorize a different exit.
    let mut changed = TO;
    changed[0] ^= 1;
    let mut diverted = Batch::new(INST, &credited);
    diverted.tick();
    diverted.transaction(&exit_tx(f.key.asset, spend.statement.settled_root, changed)).unwrap();
    let call = ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    assert!(reg.check(&INST, &diverted.claims()[0], &call).is_err());
    let settled = close(second, &reg, leg, &keys, 77);
    assert_eq!(settled.vault, credited.vault - PAY);
    assert_eq!(settled.fees, credited.fees + FEE);
    let now = settled.get(&ACCOUNT).unwrap().as_vk().unwrap();
    assert_eq!(settled.get(&PAYER).unwrap().as_vk().unwrap().port, payer.port);
    assert_eq!(now.vk, old.vk);
    assert_eq!(now.nonce, old.nonce + 1);
    assert_eq!(now.port, [(NATIVE, 0), (credit().asset, 73)]);
    assert_eq!(now.commitment, wide(&spend.statement.settled_root));
    assert!(Batch::new(INST, &settled).transaction(&tx).is_err());
    let check = lean_bin("SSQ_BOUND_SET_CHECK", "bound-set-check");
    assert!(Command::new(check).arg("--spend").arg(&work).status().unwrap().success());
    if keep.is_none() {
        fs::remove_dir_all(&work).unwrap();
    }
}
