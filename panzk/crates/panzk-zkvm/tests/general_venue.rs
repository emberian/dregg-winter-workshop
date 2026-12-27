// SPDX-License-Identifier: AGPL-3.0-or-later
//! A full transaction through the step and closing books. The descriptor
//! is a required input, including on a freshly emitted checkout.

use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::{
    Account, NATIVE,
    step::{Auth, Batch, Keys as Signers, Ledger, Moves, Root, StepLeg, Transaction, account, tx_of,
           claims::Claim, closing::{Place, ProgramCall, ProvenKey, Shown, closing_book, descriptor, room}, fold::Keys},
};

const ZERO: Root = [0;4];
const INST: Root = [11,22,33,44];
const POOL: Root = [1,0,0,0];
const BUYER: Root = [2,0,0,0];
const TOKEN: u64 = 77;

/// A sweep crosses more than one old four-lot block. The one-time
/// buyer signs its own leg in the step, leaving only the vault to show.
#[test]
fn general_ladder_closes_one_signed_sweep() {
    use panzk_zkvm::solana_squared::dark_ladder::{DarkLadderKey, DarkLadderVault, LadderLot};
    use panzk_zkvm::solana_squared::venue_circuit::general as venue;

    let dir = std::env::var_os("SSQ_VERIFIER_DIR").map(std::path::PathBuf::from).unwrap_or_else(||
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier"));
    let shape = descriptor(&dir, venue::LADDER_SHAPE).unwrap();
    let key = DarkLadderKey { asset: TOKEN, lot_size: 17, number: 1 };
    let vk = ProvenKey { shapes: vec![shape.digest()], terms: venue::ladder_terms(&key), asset: TOKEN }.bound_vk();
    let lots = (1..=21).map(|i| LadderLot { owner: [i as u8;32], bin_id: i, price: 100 + i }).collect();
    let before = DarkLadderVault::new(lots, 0).unwrap();
    let mut after = before.clone();
    after.move_cursor(13).unwrap();
    let mut market = account(&vk, &venue::ladder_commitment(&key, &before).unwrap());
    let Account::Vk(ref mut v) = market else { unreachable!() };
    v.port = vec![(NATIVE, 0), (TOKEN, i128::from(before.base_x * key.lot_size))];
    let buyer = Signers::new([1;32]);
    let ledger = Ledger::genesis(vec![(POOL, market),(BUYER, account(&buyer.vk(), &ZERO))], &[]).unwrap();
    let mut b = Batch::new(INST, &ledger);
    b.deposit(BUYER, 50_000).unwrap();
    let salt = [17,0,0,0];
    let tx = tx_of(&salt, &[], [BUYER,POOL].into_iter());
    let pays = Moves { lamports: -(after.quote_y as i64), asset: TOKEN, amount: (13 * key.lot_size) as i64 };
    let signed = buyer.sign(0, &b.leg_digest(&tx, &BUYER, &ZERO, &pays).unwrap()).unwrap();
    let moves = Moves { lamports: -pays.lamports, asset: TOKEN, amount: -pays.amount };
    let legs = vec![
        StepLeg { key: BUYER, commitment: ZERO, moves: pays, auth: Auth::Signed(signed) },
        StepLeg { key: POOL, commitment: venue::ladder_commitment(&key, &after).unwrap(), moves, auth: Auth::Claimed },
    ];
    b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    assert_eq!(b.claims().len(), 1);
    let claim = b.claims()[0].clone();
    let place = Place::of(&INST, &claim).unwrap().outs();
    let run = venue::sweep(&key, &before, &after, place).unwrap();
    let leg = run.bound(&INST, &claim, &shape, venue::ladder_room(), [57;32]).unwrap();
    let wire = ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    wire.check_node(&INST, &claim).unwrap();
    let (batch, _) = b.prove_child("small", [49;32]).unwrap();
    let (book, keys) = (closing_book(), Keys::read(&dir).unwrap());
    for shown in [Shown::Bound(&claim,&leg),Shown::Transmitted(&claim,&wire)] {
        let exec = book.run(&INST, &keys, &batch, &[shown]).unwrap();
        assert_eq!(exec.statement.outs[1..5], ZERO);
        assert_eq!(exec.activation_counts[18], 1);
        assert!(SemTileCounts::of(&exec).fits(&room()));
    }
    assert!(book.run(&INST, &keys, &batch, &[]).is_err());
    assert!(book.run(&INST, &keys, &batch, &[Shown::Proven(&claim,&leg)]).is_err());
    let mut wrong_gain = claim.clone();
    let Claim::Leg { moves, .. } = &mut wrong_gain else { unreachable!() };
    moves.amount += 1;
    assert!(wire.check_node(&INST, &wrong_gain).is_err());
    for shown in [Shown::Bound(&wrong_gain,&leg),Shown::Transmitted(&wrong_gain,&wire)] {
        assert!(book.run(&INST, &keys, &batch, &[shown]).is_err());
    }
    let mut wrong = claim.clone();
    let Claim::Leg { nonce, .. } = &mut wrong else { unreachable!() };
    *nonce += 1;
    assert!(wire.check_node(&INST, &wrong).is_err());
    assert!(book.run(&INST, &keys, &batch, &[Shown::Bound(&wrong,&leg)]).is_err());
}
