// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare the inputs of the deferred clearing child. Nothing here admits
//! a batch, installs a key, or substitutes a native check for a closing proof.
//! The live path in book::Env::trades_here stays closed until that proof is registered.

use super::{MOST_ORDERS, decode_order, flow_terms, selected};
use crate::book::{DeskState, Env, PublicPart, recorded, vk_account};
use crate::wire::MempoolAction;
use panzk_zkvm::solana_squared::{
    flow_curve::FlowBatchShare, flow_share_proof::FlowShareProof,
    shielded_amm::{FlowBatch, FlowPaid, Hash, flow_clear::{self, OpeningInputs, Prepared}},
    shielded_note::scope, step::{short, wide},
};
use std::collections::BTreeSet;

/// The proof rows are supplied privately, in the order of the published
/// shares. Take the deal from the installed predecessor, never from an
/// order, the next roster, or a certificate for the outcome.
pub fn prepare(env: &Env, state: &DeskState, public: &PublicPart, proofs: &[FlowShareProof]) -> Result<Prepared, String> {
    if !env.proved || !env.claimless || !env.custody_room {
        return Err("deferred clearing requires a custody proof".into());
    }
    let active = env.custody_epoch().ok_or("no installed custody epoch")?;
    env.custody_flow_at(state.seq)?;
    let keys = active.keys();
    let installed = keys.checks.epoch_ref(active.number(), &keys.flow);
    prepare_at(env, state, public, proofs, active.number(), installed)
}

// Also used with the manifest's initial deal by the isolated input test.
// Keep the actual admission, proof and state checks common to both.
fn prepare_at(
    env: &Env, state: &DeskState, public: &PublicPart, proofs: &[FlowShareProof], epoch: u64, installed: Hash,
) -> Result<Prepared, String> {
    let pool = env.pool.as_ref().ok_or("no Flow pool")?;
    let notes = state.notes.as_deref().ok_or("no shielded account")?;
    let key = pool.flow_key.as_ref().ok_or("no Flow key")?;
    let checks = pool.flow_checks.as_ref().ok_or("no Flow proof keys")?;
    // Consensus slots may skip. Expiry and the spend child use the step
    // clock of the actual ledger immediately before the clearing leg.
    let slot = state.ledger.slot;
    if env.shares.epoch_of(state.seq) != epoch || state.place(env, public.slot).is_none()
        || pool.zero_leak_clearing || public.flow_clearing_hex.is_some()
        || public.flow_shares_hex.len() != proofs.len() || proofs.is_empty() || proofs.len() > key.num_seats()
        || public.flow_items.len() > MOST_ORDERS
    {
        return Err("wrong epoch, slot or shape of the deferred clearing".into());
    }
    let account = vk_account(&state.ledger, &pool.notes)?;
    if notes.key != pool.shielded || notes.scope() != scope(&env.inst, &pool.notes)
        || account.vk != wide(&short(&pool.shielded.digest())) || account.commitment != wide(&notes.commitment())
    {
        return Err("different notes account or predecessor".into());
    }
    let terms = flow_terms(pool);
    let actions = selected(public)?;
    let mut seen = BTreeSet::new();
    let mut waiting = Vec::with_capacity(actions.len());
    let mut orders = Vec::with_capacity(actions.len());
    for action in actions {
        let MempoolAction::FlowCurveOrder { keeper_cap_hex: None, venue_id_hex, payout, change, .. } = action else {
            return Err("a deferred order cannot publish an opening".into());
        };
        let (order, admission) = decode_order(action, terms.venue)?;
        let [escrow, back, _] = order.spend.made;
        if !venue_id_hex.eq_ignore_ascii_case(&hex::encode(terms.venue))
            || !payout.sized() || payout.sealed_hex.is_some() || !change.as_ref().is_some_and(|r| r.sized() && r.sealed_hex.is_none())
        {
            return Err("different venue or malformed order records".into());
        }
        recorded(Some(payout), &escrow)?;
        recorded(change.as_ref(), &back)?;
        if notes.pending().contains_key(&escrow) || order.until < slot
            || order.spend.nullifiers.iter().any(|n| !seen.insert(*n))
        {
            return Err("expired order, pending escrow or repeated input".into());
        }
        waiting.push(order);
        orders.push(admission);
    }
    if state.opened_notes.iter().flatten().any(|n| seen.contains(n)) {
        return Err(super::IN_A_SUM.into());
    }
    let raw = public.flow_paid_hex.as_ref().and_then(|v| v.strict()).ok_or("missing deferred clearing")?;
    let paid = FlowPaid::from_bytes(raw).ok_or("invalid deferred clearing")?;
    if paid.to_bytes() != raw { return Err("noncanonical deferred clearing".into()); }
    let shares = public.flow_shares_hex.iter().map(|r| {
        FlowBatchShare::from_bytes(r.strict().ok_or("missing share")?).map_err(|e| format!("invalid Flow share: {e:?}"))
    }).collect::<Result<Vec<_>, String>>()?;
    let input = OpeningInputs {
        seq: state.seq, epoch, installed, key, checks, terms, profile: env.profile(), orders: &orders, shares: &shares, proofs,
    };
    // Reconstruct the sum under the installed key and check every crowd-bound
    // recursive spend, admission, fee, signed share and associated slot proof.
    flow_clear::prepare(notes, FlowBatch { orders: Vec::new(), waiting, paid }, slot, input)
}

use panzk_zkvm::solana_squared::step::{Ledger, Transaction};
use panzk_zkvm::verifier_machine::Descriptor;

/// Match the exact transaction and both account openings at the place
/// of clearing. The order execution binds the spend chain. Collection
/// starts from the cleared account. Neither proves the aggregate.
pub fn witness(
    env: &Env, state: &DeskState, public: &PublicPart, proofs: &[FlowShareProof],
    tx: &Transaction, spend: &Descriptor, collection: &Descriptor,
) -> Result<flow_clear::Witness, String> {
    let prepared = prepare(env, state, public, proofs)?;
    let amm = &env.pool.as_ref().ok_or("missing Flow pool")?.amm;
    let pool = state.pool.as_ref().ok_or("missing Flow pool state")?;
    prepared.witness(&state.ledger, tx, amm, pool, spend, collection)
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::book::{Draft, Entry, PublicItem, assemble, leg, private_notes::funding::Funding};
    use crate::config::{decode_hex_exact, load_ed25519_signing_key};
    use panzk_zkvm::sem_vm::SemVmProgram;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::config::L1ExecutionKind;
    use crate::wire::ShieldedRecordWire;
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use panzk_zkvm::solana_squared::{
        Account, Deposit, NATIVE, flow_curve::{FlowOrderSpec, FlowSeatSecret, FlowSide, reconstruct_excess_demand, sum_flow_batch},
        flow_keeper::{FlowClear, FlowPayee}, shielded_amm::{self as amm, NoteRecord, Opening},
        shielded_note::FlowOrderCrowd, step::{Auth, Batch, account},
    };
    use std::sync::Arc;

    fn record(cm: Hash, r: &NoteRecord) -> ShieldedRecordWire {
        ShieldedRecordWire { commitment_hex: hex::encode(cm), leaf_index: 0,
            ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
    }

    #[test]
    fn prepared_owner_orders() {
        owner_orders(None);
    }

    /// A separate receiver reconstructs three signed credits and verifies
    /// each Step and Shield proof before letting its two notes enter the
    /// local test state. The test does not advance the L1 custody history.
    #[test]
    fn funded_owner_orders() {
        let book = Funding::test_book().unwrap();
        owner_orders(Some(&book));
    }

    // Both starting states must survive the identical producer restart,
    // order proof checks, clearing and owner payout checks.
    fn owner_orders(credit: Option<&SemVmProgram>) {
        let dir = tempfile::tempdir().unwrap();
        let pin = "bee83a163bc153e9e9c87fb33743453a32bb4f0709e3c4b7fa1c0ba325d97491";
        let made = generate_cluster_configs(&KeygenOptions {
            pool: true, custody: true, max_seqs: 8, first_epoch: Some(8), max_rounds: 1, ticket_bits: 0, tickets: 8, relays: Some(0),
            batch_circuit: Some(crate::config::decode_hex_exact("batch", pin).unwrap()),
            execution: L1ExecutionKind::in_room(format!("custody:{pin}")),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let env = Env::new(&made.manifest, None, &made.keys_dir).unwrap();
        let pool = env.pool.as_ref().unwrap();
        let terms = flow_terms(pool);
        let key = pool.flow_key.as_ref().unwrap();
        let checks = pool.flow_checks.as_ref().unwrap();
        let installed = checks.epoch_ref(0, key);
        let usd = pool.shielded.asset;
        let (state, owners) = if let Some(book) = credit {
            let mut producer = Env::new(&made.manifest, None, &dir.path().join("producer")).unwrap();
            producer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
            let mut receiver = Env::new(&made.manifest, None, &dir.path().join("receiver")).unwrap();
            assert!(receiver.faucet.is_none());
            let genesis = DeskState::genesis(&producer, &made.manifest).unwrap();
            let deposits = made.manifest.genesis_pool.as_ref().unwrap().deposits().unwrap().into_iter().map(|(key, amount)| {
                Entry { of: Deposit::value(amount, key), brings: vec![] }.to_bytes().into()
            }).collect();
            let bootstrap = PublicPart { slot: 1, deposits, prices: [1, 1, 1000], ..Default::default() };
            let mut state = assemble(&mut producer, &genesis, &bootstrap, &[], true).unwrap().after;
            let mut owners = Vec::new();
            for i in 1..=3u8 {
                let sk = [i; 32];
                let wallet = Wallet::from_seed(&[i + 10; 32], &pool5_pk_prf(&sk));
                let to = wallet.address(&wallet.index(&[1; 8]));
                let action = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(to.0) };
                let item = Draft::new(&mut producer, &state, &[]).unwrap()
                    .item(&producer, action, Some(hex::encode([20 + i; 32]))).unwrap();
                let funding = Funding::prepare(&mut producer, &state, &item).unwrap();
                let proof = funding.prove(&producer, book, [30 + i; 32]).unwrap();
                let restored = DeskState::from_bytes(&receiver, &state.to_bytes()).unwrap();
                let signed = serde_json::from_slice(&serde_json::to_vec(&item).unwrap()).unwrap();
                let read = Funding::prepare(&mut receiver, &restored, &signed).unwrap();
                let next = read.verified_after(&receiver, &restored, book, &proof).unwrap();
                let index = usize::from(i != 1);
                let row = &read.records()[index];
                let record = NoteRecord {
                    kem: Box::new(decode_hex_exact("kem", &row.ciphertext_hex).unwrap()),
                    body: decode_hex_exact("body", &row.body_hex).unwrap(),
                    cm: decode_hex_exact("cm", &row.commitment_hex).unwrap(),
                };
                let input = record.open(&wallet, &sk).unwrap();
                assert_eq!(input.note.amount, pool.pays[index]);
                assert_eq!(next.notes.as_ref().unwrap().find(&record.cm).map(u64::from), Some(row.leaf_index));
                assert!(record.open(&wallet, &[99; 32]).is_none());
                state = next;
                owners.push((wallet, sk, input));
            }
            assert_eq!(state.seq, 4);
            assert_eq!(state.notes.as_ref().unwrap().notes(), 6);
            state.ledger = Draft::new(&mut receiver, &state, &[]).unwrap().ledger().clone();
            (state, owners)
        } else {
            let mut state = DeskState::genesis(&env, &made.manifest).unwrap();
            let owners: Vec<_> = (1..=3u8).map(|i| {
                let sk = [i; 32];
                let wallet = Wallet::from_seed(&[i + 10; 32], &pool5_pk_prf(&sk));
                let to = wallet.address(&wallet.index(&[1; 8]));
                let asset = if i == 1 { NATIVE } else { usd };
                let (_, r) = amm::pay_to(&to, asset, pool.pays[usize::from(i != 1)], &[i + 20; 32]).unwrap();
                let note = r.open(&wallet, &sk).unwrap();
                (wallet, sk, note)
            }).collect();
            let notes = state.notes.as_ref().unwrap().shield(owners.iter().map(|o| o.2.note).collect(),
                0, Opening { exits: vec![], keys: vec![pool.notes] }, 0).unwrap().after;
            let funded = |vk: [u8; 50], commitment, amount: u64| {
                let mut a = account(&short(&vk), &commitment);
                let Account::Vk(v) = &mut a else { unreachable!() };
                v.port = vec![(NATIVE, 0), (usd, i128::from(amount))];
                a
            };
            let venue = state.pool.as_ref().unwrap();
            let genesis = Ledger::genesis(vec![
                (pool.notes, funded(pool.shielded.digest(), notes.commitment(), 2 * pool.pays[1])),
                (pool.pool, funded(pool.amm.digest(), venue.commitment(), venue.tokens)),
            ], &[]).unwrap();
            let mut b = Batch::new(env.inst, &genesis);
            b.deposit(pool.notes, pool.pays[0]).unwrap();
            b.deposit(pool.pool, venue.lamports).unwrap();
            state.ledger = b.ledger().clone();
            state.ledger.slot = 2;
            state.notes = Some(Arc::new(notes));
            (state, owners)
        };
        let venue = state.pool.as_ref().unwrap();
        let notes = state.notes.as_deref().unwrap();
        let mut public = PublicPart { slot: 31, ..Default::default() };
        let mut cts = vec![];
        let mut escrows = vec![];
        let mut openings = Vec::new();
        for (i, (wallet, _, owned)) in owners.iter().enumerate() {
            let spec = if i == 0 { FlowOrderSpec { side: FlowSide::Buy, lot_qty: 2, limit_tick: 85 } }
                else { FlowOrderSpec { side: FlowSide::Sell, lot_qty: 1, limit_tick: 46 } };
            let amount = terms.ladder.collateral(spec.side, spec.limit_tick).unwrap() * spec.lot_qty;
            let to = wallet.address(&wallet.index(&[2; 8]));
            let (paid, rec) = amm::pay_to(&to, if i == 0 { NATIVE } else { usd }, amount, &[40 + i as u8; 32]).unwrap();
            let receiver = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
            let fee = if i == 0 { 10_000 } else { 0 };
            let (change, change_record) = amm::pay_to(&wallet.address(&wallet.index(&[3; 8])),
                if i == 0 { NATIVE } else { usd }, owned.note.amount - amount - fee, &[70 + i as u8; 32]).unwrap();
            let (order, (ct, crowd, admission), cap) = flow_clear::fixture::order_with_records(
                notes, owned, key, terms, spec, FlowOrderCrowd::Private, 10, 50 + i as u8, receiver, change);
            let [escrow, back, _] = order.spend.made;
            let action = MempoolAction::FlowCurveOrder {
                venue_id_hex: hex::encode(terms.venue), until: order.until, spend_wire_hex: hex::encode(order.spend.to_bytes()),
                flow_ciphertext_wire_hex: hex::encode(ct.to_bytes()), flow_admit_hex: Some(hex::encode(admission.to_bytes())),
                payout: record(escrow, &rec), change: Some(record(back, &change_record)), keeper_cap_hex: None, crowd,
            };
            public.flow_items.push(i as u32);
            public.items.push(PublicItem { action, seed_hex: None, paid_hex: None });
            openings.push((i, cap, rec));
            cts.push(ct);
            escrows.push(escrow);
        }
        let sum = sum_flow_batch(&cts);
        let mut shares = vec![];
        let mut proofs = vec![];
        // The deal commits the full interval. The batch selects one
        // slot inside it, even after funding has advanced the sequence.
        assert!(checks.covers(state.seq));
        if credit.is_some() { assert!(state.seq > checks.first); }
        for i in [0, 1, 3] {
            let bytes = std::fs::read(made.keys_dir.join(format!("committee-{i}.flow.key"))).unwrap();
            let secret = FlowSeatSecret::from_bytes(&bytes).unwrap();
            let prover = secret.share_prover(checks.first, checks.slots).unwrap();
            assert!(prover.is_of(checks));
            let share = secret.partial_decrypt_in_slot(&prover, &sum, state.seq).unwrap();
            proofs.push(secret.prove_share(&prover, &sum, &share).unwrap());
            public.flow_shares_hex.push(share.to_bytes().into());
            shares.push(share);
        }
        let demand = reconstruct_excess_demand(key, &sum, state.seq, &shares).unwrap();
        let clear = FlowClear::clearings(&terms.ladder, &demand).into_iter()
            .find(|c| c.bought(&demand) == c.sold(&demand) && c.bought(&demand) == 512).unwrap();
        public.flow_paid_hex = Some(FlowPaid::waiting(clear, &demand, None, escrows.clone()).unwrap().to_bytes().into());
        let public = PublicPart::from_bytes(&public.to_bytes()).unwrap();
        let (active, proofs) = crate::core::NodeCore::reopen_owner(&made, &state, &public, &sum, &proofs).unwrap();
        let check = |part: &PublicPart| prepare_at(&env, &state, part, &proofs, 0, installed);
        // The actual entry point also needs an installed active epoch.
        assert!(prepare(&env, &state, &public, &proofs).is_err());
        assert!(super::super::admitted_flow(&env, &public).is_err(), "ordinary spend path took a recursive proof");
        let staged = check(&public).unwrap();
        assert_eq!(staged.made().moved, [-10000, 0]);
        assert_eq!(staged.made().after.pending().len(), 3);
        assert_eq!(staged.made().after.notes(), notes.notes() + 3);
        for cm in &escrows { assert_eq!(staged.made().after.pending().get(cm), Some(&clear)); }
        let mut wrong = installed;
        wrong[0] ^= 1;
        assert!(prepare_at(&env, &state, &public, &proofs, 0, wrong).is_err());
        assert!(prepare_at(&env, &state, &public, &proofs[..2], 0, installed).is_err());
        let mut changed = public.clone();
        changed.flow_items.pop();
        assert!(check(&changed).is_err());
        let mut changed = public.clone();
        changed.flow_items.swap(0, 1);
        assert!(check(&changed).is_err());
        let mut changed = public.clone();
        changed.flow_shares_hex.swap(0, 1);
        assert!(check(&changed).is_err());
        let mut changed = public.clone();
        let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut changed.items[0].action else { unreachable!() };
        *keeper_cap_hex = Some("00".into());
        assert!(check(&changed).is_err());
        let mut older = state.clone();
        older.notes = DeskState::genesis(&env, &made.manifest).unwrap().notes;
        assert!(prepare_at(&env, &older, &public, &proofs, 0, installed).is_err());

        // The three private orders balance without a pool payment. The only
        // movement is the sum of the buy fees. Bind it to the real step.
        let after = &staged.made().after;
        let tx = Transaction {
            salt: [state.seq, u64::from_le_bytes(*b"ssq-flow"), 0, 0],
            legs: vec![leg(pool.notes, after.commitment(), -10_000, (usd, 0), Auth::Claimed)],
            fee: 10_000, ..Default::default()
        };
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let desc = |name| panzk_zkvm::solana_squared::step::closing::descriptor(&dir, name).unwrap();
        let (small, settlement) = (desc("pool5"), desc("flow_self_settle"));
        let pack = |tx: &Transaction| staged.witness(&state.ledger, tx, &pool.amm, venue, &small, &settlement);
        let w = pack(&tx).unwrap();
        let live = super::witness(&active, &state, &public, &proofs, &tx, &small, &settlement).unwrap();
        assert_eq!(live.digest, w.digest);
        assert_eq!(live.arena, w.arena);
        assert_eq!(live.outs[8], state.ledger.slot);
        assert_ne!(live.outs[8], public.slot);
        assert!(super::witness(&active, &older, &public, &proofs, &tx, &small, &settlement).is_err());
        assert_eq!(w.digest, staged.digest());
        assert_eq!(w.before, notes.commitment());
        assert_eq!(w.after, after.commitment());
        assert_eq!(&w.outs[17..], &amm::words(&installed));
        let mut wrong_tx = tx.clone();
        wrong_tx.fee -= 1;
        assert!(pack(&wrong_tx).is_err());

        // Reconstruct a collection request from the owner's opening alone.
        // Only this wallet can read both records. No live authorization.
        let (_, cap, mut rec) = openings.remove(0);
        let payout = serde_json::json!({ "commitment": hex::encode(escrows[0]), "leafIndex": "0",
            "ciphertext": hex::encode(&rec.kem[..]), "body": hex::encode(rec.body), "sealed": null });
        let body = crate::flow_claim::settlement(pool, &notes.scope(), &cap, &payout, &clear, env.profile()).unwrap();
        assert_eq!(body["escrowCm"], hex::encode(escrows[0]));
        let action = crate::net::flow_self_settle_action(&serde_json::to_vec(&body).unwrap()).unwrap();
        let nonce = vk_account(&state.ledger, &pool.notes).unwrap().nonce.checked_add(1).unwrap();
        let payment = crate::book::checked_payment(&env, after, &action, nonce).unwrap();
        let key = flow_clear::OrderKey::new(&pool.shielded, &small, &settlement).unwrap();
        assert!(live.collection(&key, after, &state.ledger, payment.clone(), env.profile()).is_err());
        let mut batch = panzk_zkvm::solana_squared::step::Batch::new(env.inst, &state.ledger);
        batch.transaction(&tx).unwrap();
        batch.tick();
        let ledger = batch.ledger();
        let slot = ledger.slot;
        let (collection, paid) = live.collection(&key, after, ledger, payment.clone(), env.profile()).unwrap();
        let st = after.statement(ledger, &collection.digest(), &paid.after.commitment(), [0, 0]).unwrap();
        // Both executions must name the same actual successor. Keep the
        // ordinary receiver isolated from the recursive proof format.
        use panzk_zkvm::solana_squared::step::closing::{Place, flow_collect::{CollectBook, FlowCollectCandidate}};
        use panzk_zkvm::sem_vm::SemTileCounts;
        live.prior.check_accounts(state.ledger.root(), state.ledger.inbox, live.pool_data).unwrap();
        let order_book = flow_clear::OrderBook::load(&std::fs::read(dir.parent().unwrap().join("pool5_flow_orders.semstate")).unwrap()).unwrap();
        let order_run = live.execute_orders(order_book).unwrap();
        assert_eq!(order_run.statement.pre_root, notes.commitment());
        assert_eq!(order_run.statement.args, live.terms);
        assert_eq!(order_run.statement.settled_root, live.digest);
        assert!(order_run.statement.outs.is_empty());
        assert!(order_run.arena_words.starts_with(&live.arena));
        let collect_book = CollectBook::load(&std::fs::read(dir.parent().unwrap().join("pool5_flow_collect_leg.semstate")).unwrap()).unwrap();
        // At most two orders follow the buyer in this three-owner fixture.
        let prepare = |request: &amm::FlowSelfSettle| {
            FlowCollectCandidate::immediate(&live, after, ledger, request, &small, &settlement, 2)
        };
        assert!(prepare(&payment).is_err());
        let mb = crate::flow_claim::machine_settlement(pool, &notes.scope(), &cap, &payout, &clear).unwrap();
        for field in ["escrowCm", "moneyRecord", "goodsRecord"] { assert_eq!(mb[field], body[field]); }
        let machine = crate::net::flow_self_settle_action(&serde_json::to_vec(&mb).unwrap()).unwrap();
        assert!(crate::book::checked_payment(&env, after, &machine, nonce).is_err());
        assert!(crate::book::checked_machine_payment(&env, after, &action, nonce).is_err());
        let recursive = crate::book::checked_machine_payment(&env, after, &machine, nonce).unwrap();
        assert_eq!(recursive.salt, payment.salt);
        assert_eq!(recursive.notes, payment.notes);
        assert_eq!(recursive.amounts, payment.amounts);
        assert!(FlowCollectCandidate::immediate(&live, after, &state.ledger, &recursive, &small, &settlement, 2).is_err());
        assert!(FlowCollectCandidate::immediate(&live, notes, ledger, &recursive, &small, &settlement, 2).is_err());
        let candidate = prepare(&recursive).unwrap();
        assert_eq!(candidate.place, Place { tx: collection.digest(), nonce, slot, key: pool.notes, inst: env.inst });
        assert_eq!(candidate.moves, collection.legs[0].moves);
        let mut collected = Batch::new(env.inst, ledger);
        collected.transaction(&collection).unwrap();
        let [claim] = collected.claims() else { panic!("one collection, one claim") };
        assert_eq!(Place::of(&env.inst, claim), Some(candidate.place));
        let collect_run = candidate.execute(collect_book).unwrap();
        assert_eq!(collect_run.statement.pre_root, live.after);
        assert_eq!(collect_run.statement.args, live.terms);
        assert_eq!(collect_run.statement.settled_root, paid.after.commitment());
        assert_eq!(collect_run.statement.outs, candidate.expected_outs());
        assert_eq!(candidate.after.to_bytes(), paid.after.view().to_bytes());
        assert!(FlowCollectCandidate::immediate(&live, &paid.after, collected.ledger(), &recursive, &small, &settlement, 2).is_err());
        let mut wrong = recursive;
        wrong.notes.swap(0, 1);
        // Recording checks the Machine proof against its public note order.
        assert!(prepare(&wrong).is_err());
        eprintln!("three-owner order and collection counts {:?} {:?}", SemTileCounts::of(&order_run), SemTileCounts::of(&collect_run));
        let book = panzk_zkvm::solana_squared::fission::Book::default();
        let taken = after.verify_and_follow(&paid.leg, &st, &book, env.profile()).unwrap();
        assert_eq!(taken.notes(), after.notes() + 2);
        assert_eq!(taken.pending().len(), 2);
        assert!(!taken.pending().contains_key(&payment.escrow_cm));
        for cm in payment.notes { assert!(taken.find(&cm).is_some()); }
        assert!(crate::book::checked_payment(&env, &taken, &action, nonce + 1).is_err());
        assert!(taken.self_settled(payment, slot + 1).is_err());
        assert!(crate::book::checked_machine_payment(&env, &taken, &machine, nonce + 1).is_err());
        let pair = cap.mint(&clear, &terms.money, &terms.goods).unwrap();
        for (field, note) in [("moneyRecord", pair.money), ("goodsRecord", pair.goods)] {
            let row = &body[field];
            assert_eq!(row["commitment"], hex::encode(note.commitment()));
            let memo = hex::decode(row["sealed"].as_str().unwrap()).unwrap();
            rec.cm = note.commitment();
            let read = |i: usize| rec.open_payout(&owners[i].0, &owners[i].1, &memo, [NATIVE, usd]);
            let mine = read(0);
            assert_eq!(mine.len(), 1);
            assert_eq!(mine[0].note, note);
            assert!(read(1).is_empty());
        }
        assert_eq!(pair.goods.amount, 512 * clear.size);
        assert_eq!(pair.money.amount, cap.amount - 512 * clear.price);
        // The next owner starts from the buyer's actual successor.
        // Collect the sellers in reverse order, advancing the ledger each
        // time. Neither later transition can use the immediate-order API.
        if credit.is_some() {
            let mut current = taken;
            for (i, seller, mut record) in openings.into_iter().rev() {
                collected.tick();
                let prior = collected.ledger();
                let account = vk_account(prior, &pool.notes).unwrap();
                assert_eq!(account.commitment, wide(&current.commitment()));
                let payout = serde_json::json!({ "commitment": hex::encode(escrows[i]), "leafIndex": i.to_string(),
                    "ciphertext": hex::encode(&record.kem[..]), "body": hex::encode(record.body), "sealed": null });
                let body = crate::flow_claim::settlement(pool, &current.scope(), &seller, &payout, &clear, env.profile()).unwrap();
                let action = crate::net::flow_self_settle_action(&serde_json::to_vec(&body).unwrap()).unwrap();
                let payment = crate::book::checked_payment(&env, &current, &action, account.nonce).unwrap();
                assert_eq!(payment.escrow_cm, escrows[i]);
                assert!(live.collection(&key, &current, prior, payment.clone(), env.profile()).is_err());
                let made = current.self_settled(payment.clone(), prior.slot).unwrap();
                let tx = Transaction {
                    salt: payment.salt,
                    legs: vec![leg(pool.notes, made.after.commitment(), 0, (usd, 0), Auth::Claimed)],
                    ..Default::default()
                };
                let statement = current.statement(prior, &tx.digest(), &made.after.commitment(), [0, 0]).unwrap();
                let next = current.verify_and_follow(&made.leg, &statement, &book, env.profile()).unwrap();
                assert_eq!(next.notes(), current.notes() + 2);
                assert_eq!(next.pending().len(), current.pending().len() - 1);
                assert!(!next.pending().contains_key(&escrows[i]));
                record.cm = payment.notes[0];
                let read = |j: usize| record.open_payout(&owners[j].0, &owners[j].1, &payment.amounts[0], [NATIVE, usd]);
                let money = read(i);
                assert_eq!(money.len(), 1);
                assert_eq!(money[0].note.amount, 256 * clear.price);
                assert!(read(0).is_empty());
                collected.transaction(&tx).unwrap();
                assert_eq!(vk_account(collected.ledger(), &pool.notes).unwrap().commitment, wide(&next.commitment()));
                current = next;
            }
            assert!(current.pending().is_empty());
            assert_eq!(current.notes(), after.notes() + 6);
        }

        // The parity script runs the Lean reader on the first two executions.
        // Transfer only the synthetic test inputs, public paths and results.
        // Keep the independently supplied header after the variable paths.
        if let Some(reader) = std::env::var_os("OWNER_PAIR_REPLAY") {
            use std::io::{BufWriter, Write};
            use panzk_zkvm::solana_squared::fission;
            let capture = tempfile::tempdir().unwrap();
            let root = capture.path();
            let w = &live;
            let mut f = BufWriter::new(std::fs::File::create_new(root.join("orders.bin")).unwrap());
            f.write_all(&(w.arena.len() as u64).to_le_bytes()).unwrap();
            for xs in [w.arena.as_slice(), &w.before, &w.after, &w.terms, &w.digest, &w.outs, &w.pool_data,
                    &w.prior.rates, &w.prior.pool_before, &w.prior.pool_vk, &[w.prior.fee, w.prior.pool_nonce],
                    &demand.buy_demand_by_tick, &demand.sell_supply_by_tick] {
                for n in xs { f.write_all(&n.to_le_bytes()).unwrap(); }
            }
            f.write_all(fission::book().book_digest()).unwrap();
            f.write_all(&amm::bytes(&w.prior.ledger_root)).unwrap();
            f.write_all(&w.prior.inbox.to_le_bytes()).unwrap();
            for path in [&w.prior.account_opening, &w.prior.pool_opening] {
                f.write_all(&(path.len() as u64).to_le_bytes()).unwrap();
                f.write_all(path).unwrap();
            }
            for n in [w.prior.seq, w.prior.epoch, w.prior.asset].into_iter().chain(w.prior.ladder) {
                f.write_all(&n.to_le_bytes()).unwrap();
            }
            f.flush().unwrap();
            let mut c = BufWriter::new(std::fs::File::create_new(root.join("collect.bin")).unwrap());
            c.write_all(&(collect_run.arena_words.len() as u64).to_le_bytes()).unwrap();
            for xs in [collect_run.arena_words.as_slice(), &w.after, &w.terms, &collect_run.statement.settled_root,
                    &candidate.expected_outs()] {
                for n in xs { c.write_all(&n.to_le_bytes()).unwrap(); }
            }
            c.flush().unwrap();
            drop((f, c));
            let status = std::process::Command::new(reader).arg(root).status().expect("start flow-owner-replay");
            assert!(status.success(), "Lean rejected paired Flow replay ({status})");
        }
    }
}
