// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use dsig_realcrypto::pq_multikey_fmd::{
    FmdTag, MultiKeyFmdPublicKey, MultiKeyFmdSecret, SHIELDED_PAY_GAMMAS, note_flag_seed, payment_digest,
};
use panzk_zkvm::solana_squared::shielded_note::{exit_binding, exit_notes, renew_binding, renew_notes};
use solana_squared_node::note_history::{History, Told};
use solana_squared_node::tickets::given;
use solana_squared_node::wire::{PaidNote, ShieldedRecordWire};

pub(super) fn wallet(i: u8) -> Notes {
    let sk = [i; 32];
    Notes { sk, wallet: Wallet::from_seed(&[i ^ 0x80; 32], &pool5_pk_prf(&sk)) }
}

pub(super) fn wire(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0,
        ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
}

pub(super) fn shield(n: &Net, env: &PoolEnv, payer: &SigningKey, note: DrgPool5Note, rec: &NoteRecord, fee: u64) {
    let from = account_of(payer);
    let amount = note.amount;
    n.act(|slot| {
        let a = n.shown(&from);
        let tx = tx_of(&amm::shield_salt(&[note], a.nonce), &[], [from, env.notes].into_iter());
        let msg = n.leg(&tx, &from, &a, &vk_of(&VkDesc::Signer(addr(payer))), &COMMITMENT,
            Moves::lamports(-((amount + fee) as i64)), a.nonce, slot);
        MempoolAction::Shield { from, from_new_commitment: COMMITMENT, fee, records: vec![wire(rec)],
            notes: vec![PaidNote { asset: NATIVE, amount, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }],
            auth_hex: hex::encode(payer.sign(&wide(&msg)).to_bytes()), signer_pubkey_hex: Some(hex::encode(addr(payer))) }
    });
}

pub(super) fn checked(n: &Net, pool: &PoolEnv) -> Value {
    n.settled_root();
    let state = n.get("/state");
    let told: Told = serde_json::from_value(n.get("/light/notes")).unwrap();
    assert_eq!(told.seq, num(&state["batches"]));
    let a = n.shown(&pool.notes);
    let cm = step::narrow(&a.account.as_vk().unwrap().commitment).unwrap();
    let notes = History::of(&told).unwrap().account(pool, n.inst, &cm).unwrap();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for leaf in state["of"]["leaves"].as_array().unwrap() {
        tree.insert(unhex(leaf).try_into().unwrap()).unwrap();
    }
    assert_eq!(tree.root(), notes.note_root());
    state
}

// Send flags separately from the payment, before either note appears on
// the ledger. The node publishes the commitments and encrypted records.
fn hint(pool: &PoolEnv, epoch: u64, pk: &MultiKeyFmdPublicKey, note: &DrgPool5Note, r: &NoteRecord) -> Vec<u8> {
    let frame = [&r.cm[..], &r.kem[..], &r.body[..]].concat();
    let digest = payment_digest(&address_of(&pool.notes), epoch, &frame);
    FmdTag::flag_with_seed(pk, &digest, &note_flag_seed(&note.body_bytes())).to_bytes()
}

// The mirrors see only their own keys, the flags and the payment digests.
// The recipient reconstructs the flag seed only after opening a hit.
fn discover(pool: &PoolEnv, snapshot: [u8; 32], epoch: u64, recipient: &Notes,
            secret: &MultiKeyFmdSecret, flags: &[Vec<u8>], records: &[Value]) -> (u32, Owned) {
    let pk = secret.public_key();
    assert_eq!(records.len(), flags.len());
    let entries: Vec<_> = records.iter().zip(flags).map(|(r, flag)| {
        let frame = [unhex(&r["commitment"]), unhex(&r["ciphertext"]), unhex(&r["body"])].concat();
        (flag, payment_digest(&address_of(&pool.notes), epoch, &frame), r)
    }).collect();
    let replies: Vec<_> = secret.detection_keys().iter().map(|key|
        key.scan_epoch_bytes(snapshot, entries.iter().map(|(b, d, _)| (b.as_slice(), d)))).collect();
    assert_eq!(replies.len(), 4);
    assert!(secret.intersect_epoch(&snapshot, entries.len(), &replies[..3]).is_none());
    assert!(secret.intersect_epoch(&[0; 32], entries.len(), &replies).is_none());
    let hits = secret.intersect_epoch(&snapshot, entries.len(), &replies).unwrap();
    assert!(hits.contains(&1)); // A false positive is permitted by the filter.
    let mut found = vec![];
    for i in hits {
        let (bytes, digest, r) = &entries[i];
        let rec = NoteRecord { cm: unhex(&r["commitment"]).try_into().unwrap(),
            kem: Box::new(unhex(&r["ciphertext"]).try_into().unwrap()), body: unhex(&r["body"]).try_into().unwrap() };
        if let Some(o) = rec.open(&recipient.wallet, &recipient.sk) {
            let flag = FmdTag::from_bytes(bytes).unwrap();
            assert!(flag.verify_sender(&pk, digest, &note_flag_seed(&o.note.body_bytes())));
            assert!(!flag.verify_sender(&pk, digest, &[0; 32]));
            found.push((num(&r["leafIndex"]) as u32, o));
        }
    }
    assert_eq!(found.len(), 1);
    found.pop().unwrap()
}

#[test]
fn shield_split_discover_and_exit_to_native_sol() {
    let n = Net::up(L1ExecutionKind::in_room("open"));
    assert_eq!(n.status()["settled_by"], "proof");
    let env = PoolEnv::of(n.m()).unwrap().unwrap();
    let (alice, bob) = (wallet(14), wallet(15));
    let payer = user(51);
    let from = account_of(&payer);
    n.open_account(&payer);
    n.deposit(&address_of(&from), 200_000_000);
    let amount = 100_000_000;
    let fee = 5_000;
    let (note, rec) = amm::pay_to(&alice.payee(1), NATIVE, amount, &[11; 32]).unwrap();
    let start = n.shown(&env.notes).lamports;
    let epoch = env.shielded.epoch(n.still().1);
    let alice_keys = MultiKeyFmdSecret::from_seed(&[23; 32], &SHIELDED_PAY_GAMMAS).unwrap();
    let first = hint(&env, epoch, &alice_keys.public_key(), &note, &rec);
    shield(&n, &env, &payer, note, &rec, fee);
    assert_eq!(n.shown(&from).lamports, 200_000_000 - amount - fee);
    let (a, tree) = alice.find(&checked(&n, &env));
    assert_eq!(a.len(), 1);
    assert_eq!(a[0].1.note, note);
    let scope = amm::scope(&n.inst, &env.notes);
    let (to, kept) = amm::pay_to(&bob.payee(2), NATIVE, 40_000_000, &[12; 32]).unwrap();
    let bob_keys = MultiKeyFmdSecret::from_seed(&[22; 32], &SHIELDED_PAY_GAMMAS).unwrap();
    let second = hint(&env, epoch, &bob_keys.public_key(), &to, &kept);
    let (change, rest) = amm::pay_to(&alice.payee(3), NATIVE, 60_000_000, &[13; 32]).unwrap();
    let made = renew_notes(&a[0].1, to.amount, (to.owner_root, to.salt), (change.owner_root, change.salt)).unwrap();
    let split = Spending::new(scope, renew_binding(&scope), &a[0].1, a[0].0, &tree, made, 0).unwrap()
        .prove_for(n.m().bin_profile(), [14; 32], env.shielded.on_l1()).unwrap();
    let body = json!({"spend":hex::encode(split.to_bytes()),"kept":record(&kept),"rest":record(&rest)});
    assert_eq!(n.post("/renew", &body).unwrap()["commitment"], hex::encode(to.commitment()));
    let state = checked(&n, &env);
    assert_eq!(n.shown(&env.notes).lamports, start + amount);
    assert!(state["of"]["spent"].as_array().unwrap().contains(&json!(hex::encode(split.nullifiers[0]))));
    let mut tree = tree;
    for cm in made.map(|x| x.commitment()) { tree.insert(cm).unwrap(); }
    assert_eq!(state["of"]["leaves"].as_array().unwrap().len(), a[0].0 as usize + 4);
    assert_eq!(env.shielded.epoch(num(&state["slot"])), epoch);
    let (at, owned) = discover(&env, tree.root(), epoch, &bob, &bob_keys,
        &[first, second], state["of"]["records"].as_array().unwrap());
    assert_eq!(owned.note, to);
    assert_eq!(at, a[0].0 + 1);
    assert_eq!(state["of"]["leaves"][at as usize], hex::encode(to.commitment()));
    let (home, out) = (addr(&user(75)), 30_000_000);
    let (left, record_left) = amm::pay_to(&bob.payee(4), NATIVE, to.amount - out - fee, &[15; 32]).unwrap();
    let outputs = exit_notes(&owned, out + fee, (left.owner_root, left.salt)).unwrap();
    let spend = Spending::new(scope, exit_binding(&scope, &key_of(&home), out, fee), &owned, at, &tree, outputs, out + fee)
        .unwrap().prove_for(n.m().bin_profile(), [16; 32], env.shielded.on_l1()).unwrap();
    let request = |target: [u8; 32]| json!({"to":hex::encode(target),"lamports":out,"fee":fee,
        "spend":hex::encode(spend.to_bytes()),"change":record(&record_left)});
    let before = n.settled_root();
    let why = n.post("/exit", &request([19; 32])).unwrap_err();
    assert!(why.contains("the proof is not of this spend"), "{why}");
    assert_eq!(n.settled_root(), before);
    let balances = n.balances(&[home]);
    let receipt = n.post("/exit", &request(home)).unwrap();
    let state = checked(&n, &env);
    assert_eq!(num(&receipt["lamports"]), out);
    n.paid_out(num(&receipt["seq"]), &[(home, out)], &balances);
    assert_eq!(n.balances(&[home]), [balances[0] + out]);
    assert_eq!(n.shown(&env.notes).lamports, start + amount - out - fee);
    for cm in outputs.map(|x| x.commitment()) { tree.insert(cm).unwrap(); }
    let (final_notes, replayed) = bob.find(&state);
    assert!(final_notes.iter().any(|(_, o)| o.note == left));
    assert_eq!(tree.root(), replayed.root());
    let why = n.post("/exit", &request(home)).unwrap_err();
    assert!(why.contains("spent"), "{why}");
}

/// The ticket covers the payment that funds the buy. A flow ciphertext
/// itself has to be in the public inputs before the committee opens the
/// sum. It cannot be supplied by opening an envelope in that same round.
#[test]
fn leased_payment_funds_a_dark_flow_crossing() {
    use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, GRAINS};
    let n = Net::up(L1ExecutionKind::in_room("open"));
    assert_eq!(n.status()["settled_by"], "proof");
    let env = PoolEnv::of(n.m()).unwrap().unwrap();
    let network = n.get("/network");
    let flow = &network["flow"];
    let ladder = FlowLadder { base: num(&flow["base"]), step: num(&flow["step"]), size: num(&flow["size"]) };
    let give = ladder.collateral(FlowSide::Buy, 63).unwrap() * 10;
    let goods = ladder.collateral(FlowSide::Sell, 63).unwrap() * 10;
    let (source, trader) = (user(60), user(61));
    n.open_account(&source);
    n.open_account(&trader);
    let fund = give + 10_000_000;
    n.deposit(&address_of(&account_of(&source)), fund);
    let signer = user(62);
    let key = addr(&signer);
    let told = n.get(&format!("/ggm/ticket?owner={}", hex::encode(key)));
    let slab = n.m().ticket_slab.as_ref().unwrap().slab().unwrap();
    assert_eq!(network["tickets"], hex::encode(slab.digest()));
    let manifest = n.m().handoff().unwrap();
    assert!(given(&slab, &manifest, &told, &addr(&user(63))).is_err());
    let lease = given(&slab, &manifest, &told, &key).unwrap();
    let payment = n.transfer(n.salt(), &source, To::Account(&trader), fund, None, n.still().1);
    let plain = serde_json::to_vec(&payment).unwrap();
    let seal = |sk: &SigningKey| {
        let envelope = lease.seal(None, &plain, &[64; 32], |word| sk.sign(word).to_bytes()).unwrap();
        json!({"kind":"sealed_gg_envelope","envelope_wire_hex":hex::encode(envelope.to_bytes())})
    };
    let root = n.settled_root();
    let why = n.post("/submit", &seal(&user(63))).unwrap_err();
    assert!(why.contains("not signed by the key"), "{why}");
    assert_eq!(n.settled_root(), root);
    let body = seal(&signer);
    let opened = n.post("/submit", &body).unwrap();
    assert_eq!(opened["opened"], true);
    assert_eq!(num(&opened["ticket_j"]), u64::from(lease.ticket));
    n.still();
    assert_eq!(n.shown(&account_of(&source)).lamports, 0);
    let from = account_of(&trader);
    assert_eq!(n.shown(&from).lamports, fund);
    assert!(n.post("/submit", &body).unwrap_err().contains("was used"));

    // The record is a real one: its size is asked of every action, also in an
    // envelope, before the action is read.
    let (_, rec) = amm::pay_to(&wallet(66).payee(1), NATIVE, 1, &[66; 32]).unwrap();
    // Check dispatch before any inner spend validation. The sum was
    // already fixed, so even a correctly leased envelope cannot add a
    // FlowCurve action. No witness or keeper capability is needed here.
    let other = user(65);
    let ticket = n.get(&format!("/ggm/ticket?owner={}", hex::encode(addr(&other))));
    let next = given(&slab, &manifest, &ticket, &addr(&other)).unwrap();
    let nested = MempoolAction::FlowCurveOrder {
        venue_id_hex: hex::encode(amm::flow_venue(&env.shielded)), until: n.still().1 + 40,
        spend_wire_hex: String::new(), flow_ciphertext_wire_hex: String::new(), flow_admit_hex: None,
        payout: wire(&rec),
        change: None, keeper_cap_hex: None,
        crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private,
    };
    let envelope = next.seal(None, &serde_json::to_vec(&nested).unwrap(), &[66; 32], |word| other.sign(word).to_bytes()).unwrap();
    let why = n.post("/submit", &json!({"kind":"sealed_gg_envelope","envelope_wire_hex":hex::encode(envelope.to_bytes())})).unwrap_err();
    assert!(why.contains("an order of the flow curve in an envelope"), "{why}");
    n.still();
    assert_eq!(n.shown(&from).lamports, fund);

    let (buyer, seller) = (wallet(33), wallet(34));
    let (note, rec) = amm::pay_to(&buyer.payee(1), NATIVE, fund, &[35; 32]).unwrap();
    shield(&n, &env, &trader, note, &rec, 0);
    n.post("/faucet", &json!({"address":hex::encode(seller.payee(1).0)})).unwrap();
    let state = checked(&n, &env);
    let cash_before = n.shown(&env.notes);
    let (mine, tree) = buyer.find(&state);
    let sells = seller.find(&state).0.into_iter().find(|(_, o)| o.note.asset_id == amm::note_asset(env.amm.asset)).unwrap();
    let (buy, left, bought) = order_with_crowd(&n, &network, &buyer, &state, &mine[0], &tree, FlowSide::Buy, give, 63, [2,3], panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let (sell, rest, sold) = order_with_crowd(&n, &network, &seller, &state, &sells, &tree, FlowSide::Sell, goods, 63, [4,5], panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let mut wrong = buy.clone();
    wrong["until"] = json!((num(&buy["until"]) + 1).to_string());
    let why = n.post("/swap", &wrong).unwrap_err();
    assert!(why.contains("the proof is not of this spend"), "{why}");
    assert_eq!(n.post("/swap", &buy).unwrap()["waits"], true);
    n.post("/swap", &sell).unwrap();
    until("two admitted orders to clear", || (n.get("/state")["cleared"]["filled"] == 2).then_some(()));
    let cleared = n.get("/state");
    let scope = amm::scope(&n.inst, &env.notes);
    for (cap, action) in [(&bought, &buy), (&sold, &sell)] {
        let at = solana_squared_node::flow_claim::cleared_at(&cleared, &solana_squared_node::flow_claim::escrow_of(&env, cap));
        if env.shielded.on_l1() {
            assert_eq!(action["keeperCap"], hex::encode(cap.to_bytes()));
            assert!(at.is_none(), "the keeper already paid both owners");
        } else {
            assert!(action["keeperCap"].is_null());
            let body = solana_squared_node::flow_claim::settlement(&env, &scope, cap, &action["payout"], &at.expect("its escrow waits"), n.m().bin_profile()).unwrap();
            n.post("/flow-settle", &body).unwrap();
            n.post("/flow-settle", &body).unwrap_err();
        }
    }
    let state = checked(&n, &env);
    let summary = &cleared["cleared"]["flow"];
    let cash_after = n.shown(&env.notes);
    // The two limit orders cross exactly. Neither pool reserve moves.
    assert_eq!(num(&summary["crossedIn"]), 0);
    assert_eq!(num(&summary["crossedOut"]), 0);
    // The buyer pays for ten lots in both settlement modes.
    let fee = num(&summary["clearingFee"]);
    assert_eq!(fee, 10 * 5_000);
    assert_eq!(cash_after.holds(NATIVE) + i128::from(fee), cash_before.holds(NATIVE));
    assert_eq!(cash_after.holds(env.amm.asset), cash_before.holds(env.amm.asset));
    assert_eq!([num(&summary["orders"]), num(&summary["tick"]), num(&summary["unclaimed"])], [2, 63, 0]);
    let clear = FlowClear::new(&ladder, 63, GRAINS, GRAINS).unwrap();
    for (w, cap, change, amount, asset) in [(&buyer, &bought, left, goods, env.amm.asset), (&seller, &sold, rest, give, NATIVE)] {
        let mint = cap.mint(&clear, &amm::note_asset(NATIVE), &amm::note_asset(env.amm.asset)).unwrap();
        let payout = if asset == NATIVE { mint.money } else { mint.goods };
        assert_eq!(payout.amount, amount);
        let notes = w.find(&state).0;
        for expected in [change, payout] {
            assert!(notes.iter().any(|(_, o)| o.note == expected));
        }
    }
    // Only the exact public order can recover its original clearing.
    let mut public = buy;
    public.as_object_mut().unwrap().remove("keeperCap");
    assert_eq!(num(&n.post("/swap", &public).unwrap()["clearing_tick"]), 63);
    let why = n.post("/swap", &wrong).unwrap_err();
    assert!(why.contains("this order was in a sum that was opened") || why.contains("a note spent before"), "{why}");
}
