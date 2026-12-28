// SPDX-License-Identifier: AGPL-3.0-or-later
//! Collection in isolation. The starting ledger commits to a test row.
//! This does not establish that a clearing producer can insert that row.

use super::*;
use crate::{flow_claim, net::flow_self_settle_action};
use dsig_solana_wire::claim_run::shielded::{COLLECT, SELF_KEY_SBF};
use panzk_zkvm::solana_squared::{
    flow_curve::{FlowOrderSpec, FlowSide},
    flow_keeper::{FlowPayee, GRAINS},
};

fn request(body: &Value) -> MempoolAction {
    flow_self_settle_action(&serde_json::to_vec(body).unwrap()).unwrap()
}

// Exercise admission on the actual proof network settings. A refusal must
// leave no claimed transaction, new commitment, record or spent escrow.
fn refused(env: &mut Env, state: &DeskState, action: MempoolAction) -> String {
    let mut draft = Draft::new(env, state, &[]).unwrap();
    let before = draft.ledger().commitment();
    let err = draft.offer(env, action.into()).unwrap_err();
    assert_eq!(draft.ledger().commitment(), before);
    assert!(draft.w.batch.claims().is_empty() && draft.w.proofs.is_empty());
    assert!(draft.w.state.records.pool.is_empty() && draft.w.history.added.leaves.is_empty());
    assert_eq!(draft.w.state.notes.unwrap().commitment(), state.notes.as_ref().unwrap().commitment());
    err
}

#[test]
fn owner_collects_one_per_leg_escrow_after_restart() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 4, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let mut env = Env::new(&m, None, dir.path()).unwrap();
    let pool = env.pool.clone().unwrap();
    assert!(env.proved && env.claimless && !env.custody_room && pool.shielded.on_l1());
    let mut state = DeskState::genesis(&env, &m).unwrap();
    let mut owner = Trader::new(1);
    let collateral = pool.ladder.collateral(FlowSide::Buy, 61).unwrap();
    let (recipient, record) = amm::pay_to(&owner.payee(), NATIVE, collateral, &[7; 32]).unwrap();
    let cap = KeeperFillCap {
        venue_id: amm::flow_venue(&pool.shielded),
        spec: FlowOrderSpec { side: FlowSide::Buy, limit_tick: 61, lot_qty: 1 },
        collateral_per_lot: collateral, amount: collateral, owner: recipient.owner_root, salt: [9; 24],
        to: FlowPayee { money_owner: recipient.owner_root, goods_owner: recipient.owner_root, salt: recipient.salt },
    };
    let escrow = flow_claim::escrow_of(&pool, &cap);
    let payout = json!({
        "commitment": hex::encode(escrow), "leafIndex": "0",
        "ciphertext": hex::encode(&record.kem[..]), "body": hex::encode(record.body),
    });
    let clear = FlowClear::new(&pool.ladder, 61, GRAINS / 2, GRAINS).unwrap();
    let other = [0x23; 32];
    let pending = BTreeMap::from([(escrow, clear), (other, clear)]);
    let notes = Arc::make_mut(state.notes.as_mut().unwrap());
    notes.restore_pending(pending.clone());
    let scope = notes.scope();
    let before = notes.commitment();
    // A copied pending list is insufficient even after a restart.
    assert!(DeskState::from_bytes(&env, &state.to_bytes()).is_err());
    let accounts = state.ledger.accounts().map(|(k, a)| {
        let mut a = a.clone();
        if *k == pool.notes {
            let Account::Vk(v) = &mut a else { panic!("not a notes account") };
            v.commitment = wide(&before);
        }
        (*k, a)
    }).collect();
    state.ledger = Ledger::genesis(accounts, &[]).unwrap();
    let state = DeskState::from_bytes(&env, &state.to_bytes()).unwrap();
    let body = flow_claim::settlement(&pool, &scope, &cap, &payout, &clear, env.profile()).unwrap();
    let paid = cap.mint(&clear, &amm::note_asset(NATIVE), &amm::note_asset(pool.shielded.asset)).unwrap();
    assert_eq!([paid.money.amount, paid.goods.amount], [collateral / 2, clear.size * (GRAINS / 2)]);
    let outputs = [paid.money.commitment(), paid.goods.commitment()];
    let action = request(&body);
    let mut changed = cap.clone();
    changed.to.goods_owner[0] ^= 1;
    assert!(flow_claim::settlement(&pool, &scope, &changed, &payout, &clear, env.profile()).is_err());
    for field in ["moneyRecord", "goodsRecord"] {
        let mut bad = body.clone();
        bad[field]["commitment"] = json!(hex::encode([0x31; 32]));
        refused(&mut env, &state, request(&bad));
        bad = body.clone();
        bad[field]["sealed"] = Value::Null;
        assert!(refused(&mut env, &state, request(&bad)).contains("missing sealed"));
    }
    let mut bad = body.clone();
    let mut proof = hex::decode(body["proof"].as_str().unwrap()).unwrap();
    *proof.last_mut().unwrap() ^= 1;
    bad["proof"] = json!(hex::encode(proof));
    refused(&mut env, &state, request(&bad));
    for (inst, at) in [([9; 4], pool.notes), (env.inst, [9; 4])] {
        let mut foreign = state.clone();
        let mut notes = Shielded::new(pool.shielded, inst, at, 0);
        notes.restore_pending(pending.clone());
        assert_eq!(notes.commitment(), before);
        foreign.notes = Some(Arc::new(notes));
        assert!(refused(&mut env, &foreign, action.clone()).contains("this ledger's notes account"));
    }
    // A valid proof for the same escrow but a different ration is not a
    // proof at the clearing committed by this account.
    let changed = FlowClear { k_buy: clear.k_buy - 1, ..clear };
    let wrong = flow_claim::settlement(&pool, &scope, &cap, &payout, &changed, env.profile()).unwrap();
    refused(&mut env, &state, request(&wrong));

    let public = PublicPart {
        slot: state.tip.slot + 1, inbox: state.ledger.inbox, prices: [1, 1, 1_000],
        items: vec![action.clone().into()], ..PublicPart::default()
    };
    let batch = assemble(&mut env, &state, &public, &[], true).unwrap();
    assert_eq!(batch.results.len(), 1);
    let result = batch.results[0].as_ref().unwrap();
    assert_eq!(result["escrow_cm"], hex::encode(escrow));
    assert_eq!(result["money"], hex::encode(outputs[0]));
    assert_eq!(result["goods"], hex::encode(outputs[1]));
    batch.tape.run().unwrap();
    let after = DeskState::from_bytes(&env, &batch.after.to_bytes()).unwrap();
    assert_eq!(after.ledger.commitment(), batch.header.post_state);
    assert_eq!(after.notes.as_ref().unwrap().pending(), &BTreeMap::from([(other, clear)]));
    assert_eq!(after.leaves.iter().copied().collect::<Vec<_>>(), outputs);
    assert!(after.spent.iter().next().is_none());
    let account = vk_account(&after.ledger, &pool.notes).unwrap();
    let prior = vk_account(&state.ledger, &pool.notes).unwrap();
    assert_eq!(account.nonce, prior.nonce + 1);
    assert_eq!(account.port, prior.port);
    assert_eq!(account.commitment, wide(&after.notes.as_ref().unwrap().commitment()));
    let claims = batch.batch.claims();
    let [Claim::Leg { key, before: was, commitment, vk, tx, moves, nonce, .. }] = claims else { panic!("one collection leg") };
    assert_eq!((*key, *was, wide(commitment), wide(vk)), (pool.notes, before, account.commitment, prior.vk));
    assert_eq!((*nonce, moves.lamports, moves.amount), (prior.nonce, 0, 0));
    assert_eq!(*tx, tx_of(&[prior.nonce, SELF_SETTLE_SALT, 0, 0], &[], [pool.notes].into_iter()));
    let script = l1_claims::script(&env.world, &env.of, claims, &batch.proofs, &Default::default()).unwrap();
    let [l1_claims::Show::Notes { leg, .. }] = &script.shows[..] else { panic!("one notes proof") };
    assert_eq!(leg.op[dsig_solana_wire::note_out::KEY], COLLECT);
    let shown = crate::l1_shown::Shown::of(&env, claims, &batch.proofs).unwrap().unwrap();
    assert_eq!(shown.checks.len(), 1);
    assert_eq!(shown.checks[0].verifier, pool.shielded.out.unwrap().verifier);
    assert_eq!(shown.checks[0].proof.vk_digest, SELF_KEY_SBF);
    assert_eq!(hex::encode(&shown.checks[0].proof.proof_bytes), body["proof"]);
    shown.whole(&env.instance).unwrap();

    let reopened = Trader::new(1);
    let outsider = Trader::new(2);
    assert_eq!(after.records.pool.len(), 2);
    for (i, r) in after.records.pool.iter().enumerate() {
        assert_eq!(r.leaf_index, i as u64);
        let record = NoteRecord {
            kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()),
            body: decode_hex_exact("", &r.body_hex).unwrap(),
            cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
        };
        assert_eq!(record.cm, outputs[i]);
        let mut memo = hex::decode(r.sealed_hex.as_ref().unwrap()).unwrap();
        let open = |w: &Trader, memo: &[u8]| record.open_payout(&w.wallet, &w.sk, memo, [NATIVE, pool.shielded.asset]);
        let mine = open(&reopened, &memo);
        assert_eq!(mine.len(), 1);
        assert_eq!(mine[0].note, [paid.money, paid.goods][i]);
        assert!(after.notes.as_ref().unwrap().nullifier(&mine[0]).is_some());
        assert!(open(&outsider, &memo).is_empty());
        memo[0] ^= 1;
        assert!(open(&reopened, &memo).is_empty());
    }
    assert!(refused(&mut env, &after, action).contains("no pending"));
}
