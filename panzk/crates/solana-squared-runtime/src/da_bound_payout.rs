// SPDX-License-Identifier: AGPL-3.0-or-later
//! Spend the native note of a signed credit. Only the V3 vault pays the
//! recipient. The signer of the claim transaction pays its own fees.
use super::*;
use dsig_solana_wire::ledger_run::Crossing;
use panzk_zkvm::solana_squared::{
    shielded_amm::Spend,
    shielded_note::{exit_binding, exit_notes},
    step::{
        asset_of, claims::Claim,
        closing::shielded::{Pool5LegCandidate, Pool5SpendOp, pool5_leg_program},
    },
};

// Independent D12 recording for this ordered [Shield, spend] set and these terms.
pub(super) const SPEND: Root = [16948605384083116775, 13851965154762444370, 6752703590183653840, 3556154041511274378];
pub(super) const OUTER: Root = [10075850907038516068, 10483298278690938394, 14692691016792037439, 1895247715004965126];
pub(super) const KEY: Root = [4534509615931395889, 782482759794605203, 9820982687655153351, 3429349081600006672];
pub(super) const MINT: Root = [71; 4];

pub(super) fn key() -> ShieldedKey {
    ShieldedKey {
        asset: asset_of(&MINT), pool: [17; 50], slack: [8, 11], floor: 1, epoch_slots: 16,
        out: Some(WayOut::by([29; 32], 2)),
    }
}

const TO: Address = [0x52; 32];
const PAY: u64 = 999_999;
const FEE: u64 = 1;
const SALT: Root = [89, 0, 0, 0];

pub(super) fn prove(
    pool: &Shielded, owned: &Owned, inst: Root, account: Root, verifier: &Path,
    small: &Descriptor, settlement: &Descriptor,
) -> (Place, LastWireProof, Spend) {
    assert_eq!((pool.notes(), pool.note_depth()), (2, 12));
    assert_eq!(pool.find_pos(&owned.note.commitment()), Some(0));
    assert_eq!((owned.note.asset_id, owned.note.amount), (note_asset(NATIVE), PAY + FEE));
    let change = exit_notes(owned, PAY + FEE, (owned.note.owner_root, [0x58; 24])).unwrap();
    let binding = exit_binding(&pool.scope(), &dg(&TO), PAY, FEE);
    let spend = pool.spending(owned, change, PAY + FEE, binding).unwrap().prove_machine([70; 32]).unwrap();
    assert!(spend.nullifiers.contains(&pool.nullifier(owned).unwrap()));
    assert_eq!(spend.anchor, pool.view().notes.root());
    spend.check_machine_for_depth(&pool.scope(), (&[0; 32], PAY + FEE), &binding, false).unwrap();
    let made = pool.exited(spend.clone(), dg(&TO), PAY, FEE, SALT, 3).unwrap();
    let wide = descriptor(verifier, "pool5_wide").unwrap();
    let order = OrderKey::new(&pool.key, small, settlement).unwrap();
    assert!(pool.key.out.is_some());
    let prepare = |recipient, lamports, fee| {
        let op = Pool5SpendOp::Exit { recipient, lamports, fee, salt: SALT };
        let place = Place { tx: op.tx(account), key: account, inst, nonce: 1, slot: 3 };
        Pool5LegCandidate::prepare(pool.view(), &pool.key, place, op, &spend, &made.leg.routed, small, &wide, settlement, false)
    };
    let book = pool5_leg_program();
    // Keep the debit fixed and recompute each transaction digest.
    assert!(prepare(dg(&[0x53; 32]), PAY, FEE).and_then(|leg| leg.execute(book)).is_err());
    assert!(prepare(dg(&TO), PAY - 1, FEE + 1).and_then(|leg| leg.execute(book)).is_err());
    let leg = prepare(dg(&TO), PAY, FEE).unwrap();
    assert_eq!(leg.after.commitment(), made.after.commitment());
    let proof = leg.prove(book, [71; 32]).unwrap();
    assert_eq!(proof.statement.args, order.terms());
    assert_eq!(proof.statement.outs[3..], leg.place.outs());
    (leg.place, proof, spend)
}

pub(super) fn transaction(pool: &Shielded, account: Root, spend: Spend) -> Transaction {
    let taken = pool.exited(spend.clone(), dg(&TO), PAY, FEE, SALT, 3).unwrap().after;
    assert_eq!((taken.notes(), taken.archived_nullifier_count()), (5, 2));
    assert!(taken.pending().is_empty());
    for (i, cm) in spend.made.iter().enumerate() {
        assert_eq!(taken.find_pos(cm), Some(2 + i as u64));
    }
    assert_eq!(taken.exited(spend, dg(&TO), PAY, FEE, SALT, 4).err().as_deref(), Some("a note spent before"));
    Transaction {
        salt: SALT, fee: FEE, exits: vec![Crossing::value(dg(&TO), PAY)],
        legs: vec![StepLeg {
            key: account, commitment: taken.commitment(), auth: Auth::Claimed,
            moves: Moves { lamports: -((PAY + FEE) as i64), asset: pool.key.asset, amount: 0 },
        }],
        ..Transaction::default()
    }
}

pub(super) fn check_exit(inst: Root, post: &Ledger, batch: &Batch, tx: &Transaction, refused: impl Fn(&Claim) -> bool) {
    assert_eq!(batch.exits(), &[Crossing::value(dg(&TO), PAY)]);
    let end = batch.ledger();
    assert_eq!((post.vault - end.vault, end.fees - post.fees), (PAY, FEE));
    assert!(Batch::new(inst, end).transaction(tx).is_err());
    // Both altered transactions pass Step with a claim, but neither
    // can be closed with the original transmitted program call.
    for (to, pay, fee) in [([0x53; 32], PAY, FEE), (TO, PAY - 1, FEE + 1)] {
        let mut other = Batch::new(inst, post);
        other.tick();
        other.transaction(&Transaction { exits: vec![Crossing::value(dg(&to), pay)], fee, ..tx.clone() }).unwrap();
        let [claim] = other.claims() else { panic!("one alternate spend") };
        assert!(refused(claim));
    }
}

pub(super) fn claim(l: &InMemoryLiteSvmL1, headers: [vault::Header; 3], exits: Vec<Exit>, frame: &clean::Frame) {
    assert_eq!((frame.statement.exits_count, frame.statement.exits_sol_total), (1, PAY));
    assert_eq!(l.balance(&TO).unwrap(), 0);
    let prepared = l.settled_payout(2, |seq| {
        let h = headers.get(seq as usize).ok_or("outside this span")?;
        Ok((*h, if seq == 2 { exits.clone() } else { vec![] }))
    }).unwrap().unwrap();
    let p = prepared.payout();
    assert_eq!((p.outbox, p.first, p.last, p.own.clone()), (0, 0, 2, 0..1));
    let tree = clean::payout_tree(&l.vault_address, p.outbox, &p.exits).unwrap();
    let [leaf] = tree.exits() else { panic!("one recovered exit") };
    assert_eq!(*leaf, clean::ExitLeaf { mint: [0; 32], decimals: 0, amount: PAY, recipient: TO, call_hash: [0; 32] });
    assert_eq!(l.unclaimed(p.outbox, 1).unwrap(), [0]);
    for wrong in [clean::ExitLeaf { amount: PAY - 1, ..*leaf }, clean::ExitLeaf { recipient: [0x53; 32], ..*leaf }] {
        assert_eq!(l.claim_exit(p.outbox, &[wrong], 0, None).unwrap_err(), "exit list does not match outbox");
    }

    // Save the actual instruction while the outbox is live. Submit it
    // again with a new blockhash so the vault sees the replay as well.
    let record = l.outbox(p.outbox).unwrap().unwrap();
    let address = l.record(vault::OUTBOX_V3_SEED, p.outbox).to_bytes();
    let accounts = vault::claim_exit_sol_v3_accounts(l.vault_address, address, TO, record.opener);
    let data = vault::encode_claim_exit_v3(p.outbox, 0, leaf, &tree.path(0).unwrap());
    let replay = l.ix(accounts.map(|m| solana_instruction::AccountMeta {
        pubkey: m.pubkey.into(), is_signer: m.is_signer, is_writable: m.is_writable,
    }).into(), data.to_vec());

    let balances = || (l.balance(&l.vault_address).unwrap(), l.balance(&TO).unwrap());
    let (vault_before, before) = balances();
    assert_eq!(before, 0);
    prepared.pay(p.own.start, None).unwrap();
    let expected = (vault_before - PAY, before + PAY);
    assert_eq!(balances(), expected);
    assert!(l.outbox(p.outbox).unwrap().is_none());
    assert_eq!(prepared.pay(0, None).unwrap_err(), "no outstanding exits");
    l.warp_slots(1).unwrap();
    let err = l.send(&[replay], &[l.payer().unwrap()], crate::l1::HEAVY_UNITS).unwrap_err();
    // Clean.claimExit rejects a closed outbox at its length/tag check.
    // An unrelated instruction failure must not satisfy this control.
    assert!(err.contains("InstructionError(0, Custom(404))"), "{err}");
    assert_eq!(balances(), expected);
    assert!(l.unclaimed(p.outbox, 1).unwrap().is_empty());
    eprintln!("D12 credit paid {PAY} lamports once, fee {FEE}, vault rejected replay ({err})");
}

#[test]
#[ignore = "signed Shield, D12 exit and V3 custody proof with a real LiteSVM payout"]
fn signed_credit_pays_once() {
    run_pair(Case::Payout);
}
