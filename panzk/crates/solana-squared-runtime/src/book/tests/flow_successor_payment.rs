// SPDX-License-Identifier: AGPL-3.0-or-later
//! The independent install fixture supplies synthetic authorization and
//! finality. The TCP reshare, funded spends, input seal, paid note transition
//! and proof check use the ordinary implementations. The proof of this batch
//! does not authorize rotation and this test does not submit it to a vault.

use super::*;
use crate::anchor::{AnchorVote, Sealers};
use crate::cli::GeneratedCluster;
use crate::core::NodeCore;
use crate::inputs::Inputs;
use panzk_zkvm::solana_squared::{blind_seq::Weights, flow_handover::ceremony::Public, flow_share_proof::verify_flow_share};
use std::path::Path;
use zeroize::Zeroizing;

// Open exactly the signed inputs. Each physical owner reads its own file,
// checks the whole bundle and contributes only signed, proved rows.
fn open_pair(
    m: &NetworkManifest,
    made: &GeneratedCluster,
    out: &Path,
    env: &Env,
    seq: u64,
    successor: &Public,
    public: &mut PublicPart,
) {
    let ids = m.member_pubkeys().unwrap();
    let stakes = m.stakes();
    let weights = Weights {
        total: stakes.iter().sum(),
        of: stakes,
        before: vec![],
    };
    let sealers = Sealers::new(&ids, &weights, None);
    let inputs = public.inputs();
    let locked = Inputs::read(env, None, seq, &inputs).unwrap();
    let sum = locked.sum.unwrap();
    assert_eq!(locked.orders.len(), 2);
    let seal = crate::anchor::batch_seal(&env.instance, seq, &inputs).unwrap();
    let votes = [0, 1, 2].map(|i| {
        let key = load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
        assert_eq!(key.verifying_key().to_bytes(), ids[i]);
        AnchorVote::Ed25519 {
            seat: i as u16,
            voter_pk: ids[i],
            sig: key.sign(&seal.to_bytes()).to_bytes(),
        }
    });
    assert!(sealers.assemble(&seal, &votes[..2]).is_none());
    let certificate = sealers.assemble(&seal, &votes).unwrap();
    let pool = env.pool.as_ref().unwrap();
    let seating = pool.flow_seating.as_ref().unwrap();
    let checks = pool.flow_checks.as_ref().unwrap();
    assert_eq!(checks, successor.checks());
    assert_eq!(pool.flow_key.as_ref(), Some(successor.key()));
    assert_eq!(seq, checks.first);
    let mut rows = vec![];
    for owner in 0..3 {
        sealers.check(&certificate, &seal).unwrap();
        let file = out.join(format!("{owner}/keys/committee-{owner}.flow.key"));
        let bytes = Zeroizing::new(std::fs::read(file).unwrap());
        let shares = crate::flow_member::decode(&bytes).unwrap();
        assert!(shares.iter().map(|s| u32::from(s.seat)).eq(seating.of(owner)));
        for s in shares {
            assert!(s.is_of(successor.key()));
            let prover = s.share_prover(checks.first, checks.slots).unwrap();
            assert!(prover.is_of(checks));
            let row = s.partial_decrypt_in_slot(&prover, &sum, seq).unwrap();
            let proof = s.prove_share(&prover, &sum, &row).unwrap();
            assert!(verify_flow_share(checks, &sum, &row, &proof));
            rows.push(row.to_bytes().into());
        }
    }
    assert_eq!(rows.len(), seating.threshold as usize);
    public.flow_shares_hex = rows;
    assert_eq!(public.inputs(), inputs);
}

#[test]
fn weighted_pair_paid_after_successor() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (made, m, old, new, out, checked) = GeneratedCluster::weighted_flow_fixture(dir);
    let env = |name: &str| Env::new(&m, None, &dir.join(name)).unwrap();
    let mut sequencer = env("sequencer");
    assert!(sequencer.keeps_caps() && sequencer.venues);
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    // Two::new creates a different test key. Keep the TCP genesis instead.
    let mut t = Two {
        state: DeskState::genesis(&sequencer, &m).unwrap(),
        member: env("member"),
        sequencer,
        records: vec![],
        seats: vec![],
    };
    let mut deposits: Vec<([u8; 32], u64)> = m
        .genesis_pool
        .as_ref()
        .unwrap()
        .deposits()
        .unwrap()
        .iter()
        .map(|(to, n)| (to[..32].try_into().unwrap(), *n))
        .collect();
    deposits.extend(m.genesis_markets.as_ref().map(|g| g.deposits().unwrap()).into_iter().flatten());
    deposits.extend(m.genesis_agent.as_ref().map(|a| a.deposit()).transpose().unwrap());
    let genesis = t.batch(&deposits, vec![], &[]);
    let mut traders = [0, 1, 2].map(Trader::new);
    let fund = traders
        .iter_mut()
        .map(|w| MempoolAction::ShieldedFaucet {
            payment_address_hex: hex::encode(w.payee().0),
        })
        .collect();
    let funded = t.batch(&[], fund, &[]);
    assert_eq!(funded.results.len(), 3);
    assert!(funded.results.iter().all(Result::is_ok));
    assert_eq!(t.state.seq, 2);
    assert_eq!(t.state.ledger.commitment(), funded.header.post_state);
    assert!(!crate::inputs::opens_sums_at(&t.member, t.state.seq));

    // Sign in the original aggregate context. One intent expires before
    // the next draft. Its expiry is part of the original spend proof.
    let ladder = t.member.pool.as_ref().unwrap().ladder;
    let buy = ladder.collateral(FlowSide::Buy, 63).unwrap();
    let sell = ladder.collateral(FlowSide::Sell, 63).unwrap();
    let until = t.state.ledger.slot + 3;
    let bid = traders[0].offer_with(&t, false, buy, 63, until, FlowOrderCrowd::TradeNow);
    let expired = traders[2].offer_with(&t, false, buy, 63, t.state.ledger.slot, FlowOrderCrowd::TradeNow);
    let requests = vec![bid.0.clone(), expired.0.clone()];
    let (pool, mut queued) = NodeCore::with_flow_successor_fixture(
        &m,
        &made,
        &t.state,
        &[genesis.header, funded.header],
        &old,
        &new,
        &out.join("0"),
        requests.clone(),
        &[genesis.script, funded.script],
        &checked,
    )
    .unwrap();
    assert!(serde_json::to_vec(&queued).unwrap() == serde_json::to_vec(&requests).unwrap());
    let previous = t.member;
    t.member = env("restarted-member");
    t.sequencer = env("restarted-producer");
    t.member.pool = Some(pool.clone());
    t.sequencer.pool = Some(pool.clone());
    let before = t.state.to_bytes();
    t.state = DeskState::from_bytes(&t.member, &before).unwrap();
    assert_eq!(t.state.to_bytes(), before);
    assert_eq!(pool.flow_checks.as_ref(), Some(new.checks()));
    let ask = traders[1].offer_with(&t, true, sell, 63, until, FlowOrderCrowd::TradeNow);

    let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    let expired_item = draft.item(&t.sequencer, queued.pop().unwrap(), None).unwrap();
    assert!(
        draft
            .offer(&mut t.sequencer, expired_item)
            .unwrap_err()
            .contains("past its last slot")
    );
    assert!(draft.items().is_empty());
    for order in [queued.pop().unwrap(), ask.0.clone()] {
        let item = draft.item(&t.sequencer, order, None).unwrap();
        draft.offer(&mut t.sequencer, item).unwrap();
    }
    let items = draft.items().to_vec();
    assert!(
        items
            .iter()
            .all(|i| matches!(&i.action, MempoolAction::FlowCurveOrder { keeper_cap_hex: None, .. }))
    );
    let mut public = PublicPart {
        slot: t.state.tip.slot + 1,
        inbox: t.state.ledger.inbox,
        prices: [1, 1, 1_000],
        tables: t.sequencer.tables_in(&items),
        items,
        flow_items: draft.flow_items(&t.sequencer, &BTreeSet::new()),
        ..PublicPart::default()
    };
    assert_eq!(public.flow_items, [0, 1]);
    assert!(
        Inputs::read(&previous, None, t.state.seq, &public.inputs())
            .err()
            .unwrap()
            .contains(crate::inputs::NO_PAD)
    );
    open_pair(&m, &made, &out, &t.member, t.state.seq, &new, &mut public);
    let paid = assemble(&mut t.sequencer, &t.state, &public, &[], true).unwrap().flow_paid.unwrap();
    let clear = FlowPaid::from_bytes(&paid).unwrap().clear;
    public.flow_paid_hex = Some(paid.into());
    let batch = assemble(&mut t.sequencer, &t.state, &public, &[], true).unwrap();
    let peer = assemble(&mut t.member, &t.state, &public, &[], false).unwrap();
    assert_eq!(peer.header, batch.header);
    assert!(!batch.flow_owed && batch.header.prev_state == funded.header.post_state);
    assert_eq!(batch.header.seq, new.checks().first);
    let replay = again(&mut t.member, &t.state, &batch.script, &batch.header).unwrap();
    assert_eq!(replay.to_bytes(), batch.after.to_bytes());
    let orders = [bid, ask];
    let caps = caps_of(&orders);
    let fees = flow_audit(&pool, &t.state, &replay, &clear, &caps);
    assert_eq!(fees.crossed, [0, 0]);
    assert_eq!(batch.results.len(), 2);
    let spent = |nf: &Hash| replay.spent.iter().filter(|entry| entry.0 == *nf).count();
    assert_eq!(replay.spent.len(), t.state.spent.len() + 4);
    assert!(expired.1.nullifiers.iter().all(|nf| spent(nf) == 0));
    for (i, cap) in caps.iter().enumerate() {
        assert!(orders[i].1.nullifiers.iter().all(|nf| spent(nf) == 1));
        let paid = cap
            .mint(&clear, &amm::note_asset(NATIVE), &amm::note_asset(pool.shielded.asset))
            .unwrap();
        assert!(if i == 0 { paid.goods.amount > 0 } else { paid.money.amount > 0 });
        let result = batch.results[i].as_ref().unwrap();
        for (field, note) in [("money", paid.money), ("goods", paid.goods)] {
            let cm = note.commitment();
            assert_eq!(result[field], hex::encode(cm));
            assert_eq!(
                replay.leaves.iter().skip(t.state.leaves.len()).filter(|leaf| **leaf == cm).count(),
                1
            );
        }
    }
    let (_, proof, shown) = proved(&m, &t.member, batch, false);
    assert!(!proof.is_empty() && shown.is_some());
}
