// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paid orders for two tests of the weighted TCP reshare. The standalone
//! test supplies synthetic authorization and finality and checks a proof at
//! the cut. The register test supplies the replayed head and checked operators
//! one batch later. Its caller proves and settles on the original L1.

use super::*;
use crate::anchor::{AnchorVote, Sealers};
use crate::cli::GeneratedCluster;
use crate::core::NodeCore;
use crate::inputs::Inputs;
use panzk_zkvm::solana_squared::{
    blind_seq::Weights, flow_curve::FlowError, flow_handover::ceremony::Public, flow_share_proof::verify_flow_share,
};
use zeroize::Zeroizing;

// Open exactly the signed inputs. Each physical owner reads its own file,
// checks the whole bundle and contributes only signed, proved rows.
fn open_pair(
    m: &NetworkManifest,
    made: &GeneratedCluster,
    mut seats: impl FnMut(u32) -> Vec<FlowSeatSecret>,
    env: &Env,
    seq: u64,
    successor: &Public,
    public: &mut PublicPart,
) {
    let ids = m.member_pubkeys().unwrap();
    assert_eq!(ids.len(), 5);
    assert_eq!(successor.instance(), env.instance);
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
    assert_eq!(seating.seats, [3, 3, 2, 2, 1]);
    assert_eq!(seating.threshold, 8);
    assert_eq!(successor.key().threshold_weight, 8);
    assert!(checks.covers(seq));
    let mut rows = vec![];
    for owner in 0..3 {
        sealers.check(&certificate, &seal).unwrap();
        let shares = seats(owner);
        assert!(shares.iter().map(|s| u32::from(s.seat)).eq(seating.of(owner)));
        for s in shares {
            assert!(s.is_of(successor.key()));
            let prover = s.share_prover(checks.first, checks.slots).unwrap();
            assert!(prover.is_of(checks));
            let row = s.partial_decrypt_in_slot(&prover, &sum, seq).unwrap();
            let proof = s.prove_share(&prover, &sum, &row).unwrap();
            assert!(verify_flow_share(checks, &sum, &row, &proof));
            assert_eq!((row.seat, row.log_seq), (s.seat, seq));
            if seq != checks.first {
                // The register occupied the first slot. Even in the same
                // window, a proof for the trade cannot be moved there.
                let mut at_cut = row.clone();
                at_cut.log_seq = checks.first;
                assert!(!verify_flow_share(checks, &sum, &at_cut, &proof));
            }
            rows.push(row);
        }
    }
    assert_eq!(rows.len(), seating.threshold as usize);
    assert!(matches!(
        reconstruct_excess_demand(successor.key(), &sum, seq, &rows[..7]),
        Err(FlowError::InsufficientQuorumWeight { got: 7, need: 8 })
    ));
    public.flow_shares_hex = rows.iter().map(|row| row.to_bytes().into()).collect();
    assert_eq!(public.inputs(), inputs);
    let shows = crate::inputs::Shows { seal: Some(certificate), ..Default::default() };
    assert!(crate::inputs::check_opened(env, None, &sealers, seq, public, &shows).unwrap().is_some());
}

// Derive the same three addresses both times. Advancing each trader's
// address counter here also keeps its payout and change addresses fresh.
fn funding() -> ([Trader; 3], Vec<MempoolAction>) {
    let mut traders = [0, 1, 2].map(Trader::new);
    let fund = traders
        .iter_mut()
        .map(|w| MempoolAction::ShieldedFaucet {
            payment_address_hex: hex::encode(w.payee().0),
        })
        .collect();
    (traders, fund)
}

struct Bids {
    bid: (MempoolAction, Spend),
    expired: (MempoolAction, Spend),
    until: u64,
}

impl Bids {
    // Sign in the parent aggregate context. Expiry is part of the spend.
    fn sign(t: &Two, traders: &mut [Trader; 3]) -> Self {
        let ladder = t.member.pool.as_ref().unwrap().ladder;
        let buy = ladder.collateral(FlowSide::Buy, 63).unwrap();
        let until = t.state.ledger.slot + 3;
        let bid = traders[0].offer_with(t, false, buy, 63, until, FlowOrderCrowd::TradeNow);
        let expired = traders[2].offer_with(t, false, buy, 63, t.state.ledger.slot, FlowOrderCrowd::TradeNow);
        Self { bid, expired, until }
    }

    fn requests(&self) -> Vec<MempoolAction> {
        vec![self.bid.0.clone(), self.expired.0.clone()]
    }
}

impl Env {
    /// Header 1 has no deposits. The faucet signs each payment at its
    /// position after all earlier payments have passed ordinary admission.
    pub(crate) fn funded_pair_items(
        m: &NetworkManifest,
        made: &GeneratedCluster,
        head: &DeskState,
    ) -> Result<Vec<PublicItem>, String> {
        assert_eq!(head.seq, 1);
        let dir = tempfile::tempdir().map_err(why)?;
        let mut env = Env::new(m, None, dir.path())?;
        let key = load_ed25519_signing_key(made.keys_dir.join("faucet.key"))?;
        assert_eq!(key.verifying_key().to_bytes(), env.pool.as_ref().unwrap().faucet);
        env.faucet = Some(key);
        let mut draft = Draft::new(&mut env, head, &[])?;
        for action in funding().1 {
            let item = draft.item(&env, action, Some(hex::encode([3; 32])))?;
            draft.offer(&mut env, item)?;
        }
        assert_eq!(draft.items().len(), 3);
        assert_eq!(draft.w.state.records.pool.len(), 6);
        Ok(draft.items().to_vec())
    }

    /// Call after the register check. Only header 1's replay has the
    /// faucet records. Header 2's replay supplies the current tree and spent log.
    pub(crate) fn paid_pair(
        m: &NetworkManifest,
        made: &GeneratedCluster,
        seats: impl FnMut(u32) -> Vec<FlowSeatSecret>,
        (member, sequencer): (Env, Env),
        head: &DeskState,
        successor: &Public,
        funded: &[ShieldedRecordWire],
    ) -> Result<(PublicPart, Assembled), String> {
        assert_eq!((successor.checks().first, head.seq), (2, 3));
        assert_eq!(funded.len(), 6);
        let dir = tempfile::tempdir().map_err(why)?;
        let pool = member.pool.as_ref().ok_or("missing checked member pool")?;
        let mut t = Two {
            state: head.clone(),
            member: Env::new(m, None, &dir.path().join("parent"))?,
            sequencer,
            records: funded.to_vec(),
            seats: vec![], last: None };
        assert!(t.member.keeps_caps() && t.member.venues);
        assert!(!crate::inputs::opens_sums_at(&t.member, head.seq));
        let parent = t.member.pool.as_ref().unwrap();
        assert_eq!(parent.ladder, pool.ladder);
        assert_eq!(parent.notes, pool.notes);
        let (mut traders, _) = funding();
        for trader in &traders {
            for (asset, amount) in [NATIVE, parent.shielded.asset].into_iter().zip(parent.pays) {
                let notes = trader.notes(&t, asset);
                assert_eq!(notes.len(), 1);
                assert_eq!(notes[0].note.amount, amount);
            }
        }
        // Fresh requests, with no pending install or retained queue across
        // restart. Both original spends must reach the ordinary draft.
        let bids = Bids::sign(&t, &mut traders);
        let queued = bids.requests();
        let previous = t.member;
        t.member = member;
        let (public, batch) = pay_pair(&mut t, &previous, &mut traders, bids, queued, |member, seq, public| {
            open_pair(m, made, seats, member, seq, successor, public)
        })?;
        assert_eq!(batch.header.seq, 3);
        Ok((public, batch))
    }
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
        seats: vec![], last: None };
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
    let (mut traders, fund) = funding();
    let funded = t.batch(&[], fund, &[]);
    assert_eq!(funded.results.len(), 3);
    assert!(funded.results.iter().all(Result::is_ok));
    assert_eq!(t.state.seq, 2);
    assert_eq!(t.state.ledger.commitment(), funded.header.post_state);
    assert!(!crate::inputs::opens_sums_at(&t.member, t.state.seq));

    let bids = Bids::sign(&t, &mut traders);
    let requests = bids.requests();
    let (pool, queued) = NodeCore::with_flow_successor_fixture(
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
    let (_, batch) = pay_pair(&mut t, &previous, &mut traders, bids, queued, |member, seq, public| {
        let seats = |owner| {
            let file = out.join(format!("{owner}/keys/committee-{owner}.flow.key"));
            let bytes = Zeroizing::new(std::fs::read(file).unwrap());
            crate::flow_member::decode(&bytes).unwrap()
        };
        open_pair(&m, &made, seats, member, seq, &new, public)
    }).unwrap();
    assert_eq!(batch.header.prev_state, funded.header.post_state);
    assert_eq!(batch.header.seq, new.checks().first);
    let (_, proof, shown) = proved(&m, &t.member, batch, false);
    assert!(!proof.is_empty() && shown.is_some());
}

// Admission, opening, payment and replay are identical at both positions.
// Only the standalone test uses the synthetic install and its Held queue.
fn pay_pair(
    t: &mut Two,
    previous: &Env,
    traders: &mut [Trader; 3],
    Bids { bid, expired, until }: Bids,
    mut queued: Vec<MempoolAction>,
    open: impl FnOnce(&Env, u64, &mut PublicPart),
) -> Result<(PublicPart, Assembled), String> {
    let pool = t.member.pool.as_ref().unwrap().clone();
    let sell = pool.ladder.collateral(FlowSide::Sell, 63).unwrap();
    let ask = traders[1].offer_with(t, true, sell, 63, until, FlowOrderCrowd::TradeNow);
    let mut draft = Draft::new(&mut t.sequencer, &t.state, &[])?;
    let expired_item = draft.item(&t.sequencer, queued.pop().unwrap(), None)?;
    assert!(
        draft
            .offer(&mut t.sequencer, expired_item)
            .unwrap_err()
            .contains("past its last slot")
    );
    assert!(draft.items().is_empty());
    for order in [queued.pop().unwrap(), ask.0.clone()] {
        let item = draft.item(&t.sequencer, order, None)?;
        draft.offer(&mut t.sequencer, item)?;
    }
    assert!(queued.is_empty());
    let items = draft.items().to_vec();
    assert_eq!(items.len(), 2);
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
        Inputs::read(previous, None, t.state.seq, &public.inputs())
            .err()
            .unwrap()
            .contains(crate::inputs::NO_PAD)
    );
    let inputs = public.inputs();
    open(&t.member, t.state.seq, &mut public);
    let paid = assemble(&mut t.sequencer, &t.state, &public, &[], true)?
        .flow_paid
        .ok_or("the two orders did not clear")?;
    let payment = FlowPaid::from_bytes(&paid).unwrap();
    assert!(payment.waiting_escrows.is_empty() && !payment.runs.is_empty());
    assert_eq!(payment.notes.len(), 2);
    let clear = payment.clear;
    public.flow_paid_hex = Some(paid.into());
    assert_eq!(public.inputs(), inputs);
    let batch = assemble(&mut t.sequencer, &t.state, &public, &[], true)?;
    let public = PublicPart::from_bytes(&public.to_bytes())?;
    let peer = assemble(&mut t.member, &t.state, &public, &[], false)?;
    assert_eq!(peer.header, batch.header);
    assert!(!batch.flow_owed && !peer.flow_owed);
    assert_eq!(batch.header.prev_state, t.state.ledger.commitment());
    assert_eq!(peer.after.to_bytes(), batch.after.to_bytes());
    let script = Script::from_bytes(&batch.script.to_bytes()).ok_or("invalid payment script")?;
    let replay = again(&mut t.member, &t.state, &script, &batch.header)?;
    assert_eq!(replay.to_bytes(), batch.after.to_bytes());
    let orders = [bid, ask];
    let caps = caps_of(&orders);
    let fees = flow_audit(&pool, &t.state, &replay, &clear, &caps);
    assert_eq!(fees.crossed, [0, 0]);
    assert_eq!(batch.results.len(), 2);
    let spent = |nf: &Hash| replay.spent.iter().filter(|entry| entry.0 == *nf).count();
    assert_eq!(replay.spent.len(), t.state.spent.len() + 4);
    assert!(expired.1.nullifiers.iter().all(|nf| spent(nf) == 0));
    let expected: Vec<_> = orders.iter().flat_map(|o| o.1.nullifiers).collect();
    assert_eq!(expected.iter().collect::<BTreeSet<_>>().len(), 4);
    assert!(expected.iter().all(|nf| spent(nf) == 1));
    assert!(replay.spent.iter().skip(t.state.spent.len()).map(|x| x.0).eq(expected));

    // Both payout pairs precede the two changes in the tree. The escrow
    // and fee commitments of the spends must never become extra leaves.
    let leaves: Vec<_> = payment.notes.iter().flatten().copied().chain(orders.iter().map(|o| o.1.made[1])).collect();
    assert_eq!(leaves.iter().collect::<BTreeSet<_>>().len(), 6);
    let start = t.state.leaves.len();
    assert!(replay.leaves.iter().skip(start).copied().eq(leaves));
    assert_eq!(replay.records.pool.len(), 6);
    assert_eq!(replay.records.pool, batch.after.records.pool);
    for record in &replay.records.pool {
        let at = usize::try_from(record.leaf_index).unwrap();
        assert!(at >= start);
        assert_eq!(record.commitment_hex, hex::encode(replay.leaves.iter().nth(at).unwrap()));
    }

    // Read only the new publication through the actual recipients' wallets.
    t.state = replay;
    t.records = t.state.records.pool.clone();
    for (i, cap) in caps.iter().enumerate() {
        let paid = cap
            .mint(&clear, &amm::note_asset(NATIVE), &amm::note_asset(pool.shielded.asset))
            .unwrap();
        assert!(if i == 0 { paid.goods.amount > 0 } else { paid.money.amount > 0 });
        let result = batch.results[i].as_ref().unwrap();
        let mut received = Vec::new();
        for (field, asset, note) in [("money", NATIVE, paid.money), ("goods", pool.shielded.asset, paid.goods)] {
            let cm = note.commitment();
            assert_eq!(result[field], hex::encode(cm));
            assert_eq!(t.state.leaves.iter().skip(start).filter(|leaf| **leaf == cm).count(), 1);
            let opened = traders[i].notes(t, asset);
            assert!(opened.iter().any(|o| o.note == note));
            received.extend(opened.iter().map(|o| o.note.commitment()));
        }
        assert_eq!(received.len(), 3);
        assert!(received.contains(&orders[i].1.made[1]));
    }
    assert!(traders[2].notes(t, NATIVE).is_empty());
    assert!(traders[2].notes(t, pool.shielded.asset).is_empty());
    Ok((public, batch))
}
