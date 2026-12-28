// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record a private renewal through the installed D12 hiding child.
use std::path::PathBuf;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use panzk_zkvm::solana_squared::{
    global_nullifiers::GlobalArchive,
    shielded_amm::{Opening, Shielded, ShieldedKey},
    shielded_note::{Owned, Spending, note_asset, owner_of, renew_binding, scope},
    step::closing::{Place, descriptor, masp::{MaspLegCandidate, MaspSpendOp, masp_leg_program_from_bytes, stage_masp}},
};

fn main() {
    let dir = PathBuf::from(std::env::args_os().nth(1).expect("record_masp_leg <sem_vm-dir>"));
    let program = masp_leg_program_from_bytes(&std::fs::read(dir.join("masp_leg.semstate")).unwrap()).unwrap();
    let small = descriptor(&dir.join("verifier"), "pool5").unwrap();
    let key = ShieldedKey::masp([0; 50], [0, 0], 1, 16, None);
    let (inst, acct, salt) = ([11; 4], [12; 4], [13; 4]);
    let (sk, guard) = ([1; 32], [2; 32]);
    let owner = owner_of(&sk, &guard);
    let note = |amount, salt| DrgPool5Note::standard(note_asset(7), amount, owner, [salt; 24]);
    let owned = Owned { key: sk, guard, note: note(1000, 1) };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (at, _) = tree.insert(owned.note.commitment()).unwrap();
    let pool = Shielded::new(key, inst, acct, 0).shield(vec![owned.note], 0, Opening { exits: vec![], keys: vec![acct] }, 1).unwrap().after;
    let scope = scope(&inst, &acct);
    let made = [note(700, 2), note(300, 3), note(0, 4)];
    let spend = Spending::new(scope, renew_binding(&scope), &owned, at, &tree, made, 0).unwrap().prove_machine([31; 32]).unwrap();
    let (_, runs) = stage_masp(&GlobalArchive::new(), &spend).unwrap();
    let op = MaspSpendOp::Renew { salt };
    let place = Place { tx: op.tx(acct), nonce: 1, slot: 2, key: acct, inst };
    let c = MaspLegCandidate::prepare_small(pool.view(), &key, place, op, &spend, &runs, &small).unwrap();
    let proof = c.prove(Box::leak(Box::new(program)), [0x42; 32]).unwrap();
    let out = dir.join("verifier/masp_leg");
    std::fs::create_dir_all(&out).unwrap();
    for (name, body) in proof.files().unwrap() {
        std::fs::write(out.join(name), body).unwrap();
    }
}
