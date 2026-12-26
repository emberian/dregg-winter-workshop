// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof-settled (`settledBy == "proof"`) end-to-end journey: deposits, `DRGPOOL5` note shielding,
//! single-use GGM ticket envelope opening, quorum-sealed Hint-MLWE `FlowCurveOrder` clearing via
//! `Op::Flow`, proof generation, L1 vault settlement (`solana_squared_sbf.so` + `dsig_solana_sbf.so`),
//! and trader payout-note decryption and spending.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so DSIG_SOLANA_SBF_SO=dsig_solana_sbf.so \
//!         cargo test --profile measure -p solana-squared-node --test chaos_netsim proved_flow:: -- --nocapture

use dreggference_wire::pool5::{DrgPool5Note, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Op, Owned};
use panzk_zkvm::solana_squared::shielded_note::flow_ciphertext_digest;
use panzk_zkvm::solana_squared::slot_encrypt::{Setup, SingleUseTicketColumn, seal_single_use_ticket, verify_all_ticket_columns};
use panzk_zkvm::solana_squared::step::{Moves, tx_of, wide};
use solana_squared_node::config::{L1ExecutionKind, decode_hex_exact};
use solana_squared_node::wire::{PaidNote, ShieldedRecordWire};

use super::*;

fn wired(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire {
        commitment_hex: hex::encode(r.cm),
        leaf_index: 0,
        ciphertext_hex: hex::encode(&r.kem[..]),
        body_hex: hex::encode(r.body),
        sealed_hex: None,
    }
}

struct ProofTrader {
    sk: [u8; 32],
    wallet: Wallet,
    drawn: u8,
    notes: Vec<Owned>,
}

impl ProofTrader {
    fn new(i: u8) -> Self {
        let sk = [0x30 + i; 32];
        ProofTrader { sk, wallet: Wallet::from_seed(&[0x70 + i; 32], &pool5_pk_prf(&sk)), drawn: 0, notes: vec![] }
    }

    fn address(&mut self) -> Address {
        self.drawn += 1;
        self.wallet.address(&self.wallet.index(&[self.drawn; 8]))
    }

    fn scan(&mut self, s: &Sim) {
        let head = s.sequencer().unwrap().head().unwrap();
        let usd = s.sequencer().unwrap().env().pool.as_ref().unwrap().shielded.asset;
        for r in &head.records.pool {
            let of = NoteRecord {
                kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()),
                body: decode_hex_exact("", &r.body_hex).unwrap(),
                cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
            };
            let mine = match &r.sealed_hex {
                None => of.open(&self.wallet, &self.sk).into_iter().collect(),
                Some(h) => of.open_payout(&self.wallet, &self.sk, &hex::decode(h).unwrap(), [NATIVE, usd]),
            };
            for o in mine {
                if self.notes.iter().all(|n| n.note.commitment() != o.note.commitment()) {
                    self.notes.push(o);
                }
            }
        }
    }

    fn largest(&self, asset: u64) -> Owned {
        *self
            .notes
            .iter()
            .filter(|o| o.note.asset_id == amm::note_asset(asset))
            .max_by_key(|o| o.note.amount)
            .expect("a note of the requested asset")
    }

    fn flow_order(&mut self, s: &Sim, side: FlowSide, amount: u64, limit_tick: u8) -> (MempoolAction, KeeperFillCap) {
        let env = s.sequencer().unwrap().env();
        let pool = env.pool.as_ref().unwrap();
        assert!(pool.shielded.on_l1(), "proof-settled shielded account must have on_l1() == true");
        let (usd, venue_id) = (pool.shielded.asset, amm::flow_venue(&pool.shielded));
        let gives = if side == FlowSide::Sell { usd } else { NATIVE };
        let owned = self.largest(gives);
        let (to, back, m) = (self.address(), self.address(), self.drawn);
        let collateral_per_lot = pool.ladder.collateral(side, limit_tick).unwrap();
        let spec = FlowOrderSpec { side, lot_qty: amount / collateral_per_lot, limit_tick };
        let (paid, mut payout) = amm::pay_to(&to, gives, amount, &[m; 32]).unwrap();
        let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
        let cap = KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner: paid.owner_root, salt: [m ^ 0x33; 24], to: payee };
        let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(usd));
        payout.cm = escrow.commitment();
        let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount, &[m ^ 0x80; 32]).unwrap();
        let mut salt = change.salt;
        salt[0] ^= 1;
        let none = DrgPool5Note::standard(change.asset_id, 0, change.owner_root, salt);
        let key = pool.flow_key.as_ref().expect("proof-settled network has flow epoch key");
        let (ct, _) = encrypt_flow_limit_order(key, venue_id, spec, collateral_per_lot, escrow, payee, &[m ^ 0x55; 32]).unwrap();
        let until = s.slot() + 40;
        let notes = s.sequencer().unwrap().head().unwrap().notes.as_ref().unwrap();
        let spend = notes.escrow(&owned, [escrow, change, none], until, flow_ciphertext_digest(&ct.to_bytes()), env.profile(), [m; 32]).unwrap().spend;
        let action = MempoolAction::FlowCurveOrder {
            venue_id_hex: hex::encode(venue_id),
            until,
            spend_wire_hex: hex::encode(spend.to_bytes()),
            flow_ciphertext_wire_hex: hex::encode(ct.to_bytes()),
            payout: wired(&payout),
            change: Some(wired(&kept)),
            keeper_cap_hex: Some(hex::encode(cap.to_bytes())),
            flow_admit_hex: None,
            admission_hex: None,
        };
        (action, cap)
    }

    fn renew(&mut self, s: &Sim, owned: &Owned) -> MempoolAction {
        let (to, m, node) = (self.address(), self.drawn, s.sequencer().unwrap());
        let usd = node.env().pool.as_ref().unwrap().shielded.asset;
        let (notes, asset) = (node.head().unwrap().notes.as_ref().unwrap(), if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { usd });
        let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
        let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (note.owner_root, [m; 24]), [0; 4], s.slot(), node.env().profile(), [m; 32]);
        let Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
        MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
    }
}

fn single_use_envelope(s: &mut Sim, plain: &[u8]) -> (u32, MempoolAction) {
    let id = s.ask(SEQ, RpcRequest::GetTicket);
    s.until("ticket reply", 60_000, |s| s.replies.contains_key(&id));
    let v = s.replies[&id].clone().unwrap();
    let slab = s.c.manifest.ticket_slab.as_ref().expect("proof-settled network has ticket slab").slab().unwrap();
    let setup = Setup::new_single_use(slab.seed, slab.roots.len()).unwrap();
    let ticket = v["ticket"].as_u64().unwrap() as u32;
    let raw = |x: &Value| hex::decode(x.as_str().unwrap()).unwrap();
    let column = |c: &Value| SingleUseTicketColumn {
        member: c["member"].as_u64().unwrap() as usize,
        slab_id: slab.slab_id,
        ticket_j: ticket,
        u_bytes: raw(&c["key"]),
        path: raw(&c["path"]).as_chunks::<32>().0.to_vec(),
    };
    let columns: Vec<_> = v["columns"].as_array().unwrap().iter().map(column).collect();
    let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, ticket, slab.tickets, &slab.roots, &columns).unwrap();
    let (e, _) = seal_single_use_ticket(&setup, slab.epoch, slab.slab_id, ticket, slab.threshold as usize, &keys, None, plain, &[ticket as u8 + 1; 32]).unwrap();
    (ticket, MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None })
}

fn reply_of(s: &mut Sim, id: u64) -> Result<Value, String> {
    s.until("rpc reply", 180_000, |s| s.replies.contains_key(&id));
    s.replies[&id].clone()
}

/// Proof-settled (`settledBy == "proof"`) end-to-end journey:
/// 1. Boots a proof-settled `L1ZkProof` ("open") cluster with `shown_to_l1 == true` on LiteSVM (`solana_squared_sbf.so` + `dsig_solana_sbf.so`);
/// 2. Verifies `/status` reports `settled_by == "proof"` and `/network` reports `settledBy == "proof"` with live `flow` and `tickets`;
/// 3. Deposits funds on L1 and shields a `DRGPOOL5` note into the shielded account;
/// 4. Opens a single-use GGM ticket envelope and clears two quorum-sealed Hint-MLWE `FlowCurveOrder`s via `Op::Flow`;
/// 5. Proves the batch and settles it on the L1 vault (`l1_seq` advances past the cleared batch);
/// 6. Decrypts both traders' 2 payout notes and verifies their amounts match the exact `FlowClear` mint rule, then spends them on L1.
#[test]
fn proof_settled_flow_orders_and_single_use_ticket_settle_on_l1() {
    let c = cluster_with((4, 1), |o| {
        o.execution = L1ExecutionKind::in_room("open");
    }, |_| ());
    let net_json = c.manifest.cipherclerk_network_json().unwrap();
    assert_eq!(net_json["settledBy"], "proof");
    assert!(!net_json["flow"].is_null(), "proof-settled /network advertises flow");
    assert!(!net_json["tickets"].is_null(), "proof-settled /network advertises single-use tickets");
    assert_eq!(net_json["notes"], true);
    assert!(c.manifest.genesis_pool.as_ref().unwrap().shown_to_l1);

    let mut s = Sim::new(&c, 19, 0, None);
    assert_eq!(s.sequencer().unwrap().status()["settled_by"], "proof");
    s.until("initial deposits settle on proof-settled L1", 240_000, |s| s.open().is_some() && s.vault().seq >= 1);

    // Deposit additional lamports for Alice on L1 and wait until the proof-settled ledger absorbs them.
    let alice = user(0);
    let alice_key = key_of(&address(&alice));
    let before_inbox = s.l1.observe_vault().unwrap().deposits_total_count;
    s.l1.deposit(10 * SOL, &solana_key(&address(&alice)), None).unwrap();
    s.until("deposit absorbed into ledger", 240_000, |s| s.sequencer().unwrap().head().unwrap().ledger.inbox > before_inbox);

    // Shield a DRGPOOL5 note directly from Alice's deposited account for Buyer, and fund Seller via faucet.
    let (mut buyer, mut seller) = (ProofTrader::new(1), ProofTrader::new(2));
    let (notes_key, usd, inst) = {
        let env = s.sequencer().unwrap().env();
        let p = env.pool.as_ref().unwrap();
        (p.notes, p.shielded.asset, env.inst)
    };
    let shield_amount = 5 * SOL;
    let fee = 5_000u64;
    let (shielded_note, shield_rec) = amm::pay_to(&buyer.address(), NATIVE, shield_amount, &[0x44; 32]).unwrap();
    let nonce = s.account(&alice).nonce;
    let salt = amm::shield_salt(&[shielded_note], nonce);
    let tx = tx_of(&salt, &[], [alice_key, notes_key].into_iter());
    let slot = s.slot();
    let leg = Claim::Leg {
        tx,
        key: alice_key,
        commitment: PLAIN,
        moves: Moves::lamports(-((shield_amount + fee) as i64)),
        before: PLAIN,
        vk: vk_of(&VkDesc::Signer(address(&alice))),
        nonce,
        slot,
    };
    let shield_act = MempoolAction::Shield {
        from: alice_key,
        from_new_commitment: PLAIN,
        notes: vec![PaidNote {
            asset: NATIVE,
            amount: shielded_note.amount,
            owner_hex: hex::encode(shielded_note.owner_root),
            salt_hex: hex::encode(shielded_note.salt),
        }],
        records: vec![wired(&shield_rec)],
        fee,
        auth_hex: hex::encode(alice.sign(&wide(&leg.digest(&inst).unwrap())).to_bytes()),
        signer_pubkey_hex: Some(hex::encode(address(&alice))),
    };
    let shield_id = s.submit(shield_act);
    reply_of(&mut s, shield_id).unwrap();
    buyer.scan(&s);
    assert_eq!(buyer.largest(NATIVE).note.amount, shield_amount);

    let faucet_id = s.submit(MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(seller.address().0) });
    reply_of(&mut s, faucet_id).unwrap();
    seller.scan(&s);
    assert!(seller.largest(usd).note.amount >= 200_000_000);

    // Submit a quorum-sealed single-use GGM ticket envelope carrying a payment from Alice.
    let alice_nonce_before = s.account(&alice).nonce;
    let pay_json = serde_json::to_vec(&s.pay(&alice, recipient(0xA9), SOL, 0)).unwrap();
    let (ticket_j, ggm_env) = single_use_envelope(&mut s, &pay_json);
    let env_id = s.submit(ggm_env);
    assert_eq!(reply_of(&mut s, env_id).unwrap(), json!({ "opened": true, "ticket_j": ticket_j }));
    assert_eq!(s.account(&alice).nonce, alice_nonce_before + 1);

    // Submit two quorum-sealed Hint-MLWE FlowCurveOrders (with L1-proved Pool5Spend proofs).
    let (buy_act, buy_cap) = buyer.flow_order(&s, FlowSide::Buy, SOL, 80);
    let first_id = s.submit(buy_act);
    assert_eq!(reply_of(&mut s, first_id).unwrap()["waits"], true);
    assert!(s.audit.shares.is_empty(), "single order must never be opened alone");

    let (sell_act, sell_cap) = seller.flow_order(&s, FlowSide::Sell, 200_000_000, 50);
    let second_id = s.submit(sell_act);
    let sold = reply_of(&mut s, second_id).unwrap();
    assert!(sold["money"].is_string() && sold["goods"].is_string(), "{sold}");

    let cleared = s.sequencer().unwrap().head().unwrap().cleared.clone().expect("flow clearing recorded");
    assert_eq!((cleared.filled, cleared.flow_curve.as_ref().unwrap().order_count), (2, 2));
    assert!(cleared.flow_curve.as_ref().unwrap().matched_lots > 0);
    let clear = FlowClear {
        tick: sold["clearing_tick"].as_u64().unwrap() as u8,
        price: sold["price"].as_str().unwrap().parse().unwrap(),
        size: sold["size"].as_str().unwrap().parse().unwrap(),
        k_buy: sold["k_buy"].as_u64().unwrap(),
        k_sell: sold["k_sell"].as_u64().unwrap(),
    };

    // Wait for L1 vault settlement of the Op::Flow batch (and all prior batches) by trustless proofs!
    let cleared_seq = cleared.seq;
    s.until("Op::Flow batch settles on proof-settled L1 vault", 360_000, |s| s.vault().seq > cleared_seq);
    assert!(s.vault().seq > cleared_seq);
    assert!(!s.vault().frozen);
    assert_eq!(s.sequencer().unwrap().status()["settled_by"], "proof");

    // Verify both traders' 2 payout notes decrypt to the EXACT cleared amounts.
    let (money_id, goods_id) = (amm::note_asset(NATIVE), amm::note_asset(usd));
    let expected_buy = buy_cap.mint(&clear, &money_id, &goods_id).expect("expected buyer mint");
    let expected_sell = sell_cap.mint(&clear, &money_id, &goods_id).expect("expected seller mint");
    assert!(expected_buy.goods.amount > 0 && expected_sell.money.amount > 0);

    let had = [buyer.notes.len(), seller.notes.len()];
    buyer.scan(&s);
    seller.scan(&s);
    let new_buy = &buyer.notes[had[0]..];
    let new_sell = &seller.notes[had[1]..];
    fn find_cm<'a>(notes: &'a [Owned], cm: &[u8; 32]) -> &'a Owned {
        notes.iter().find(|o| o.note.commitment() == *cm).expect("decrypted payout note")
    }
    assert_eq!(find_cm(new_buy, &expected_buy.money.commitment()).note.amount, expected_buy.money.amount);
    assert_eq!(find_cm(new_buy, &expected_buy.goods.commitment()).note.amount, expected_buy.goods.amount);
    assert_eq!(find_cm(new_sell, &expected_sell.money.commitment()).note.amount, expected_sell.money.amount);
    assert_eq!(find_cm(new_sell, &expected_sell.goods.commitment()).note.amount, expected_sell.goods.amount);

    // Spend the newly received payout notes and settle that batch on L1 too.
    let bought_goods = *find_cm(new_buy, &expected_buy.goods.commitment());
    let sold_money = *find_cm(new_sell, &expected_sell.money.commitment());
    let spend_ids = [buyer.renew(&s, &bought_goods), seller.renew(&s, &sold_money)].map(|a| s.submit(a));
    for id in spend_ids {
        reply_of(&mut s, id).unwrap();
    }
    let last_seq = s.sequencer().unwrap().head().unwrap().seq;
    s.until("post-flow payout spends settle on proof-settled L1 vault", 360_000, |s| s.vault().seq >= last_seq);
    assert_eq!(s.sequencer().unwrap().status()["settled_by"], "proof");
    s.audit.honest_are_clean(&s.com, 0, c.manifest.ticket_bits);
    println!(
        "proof-settled L1 flow E2E GREEN: cleared batch {cleared_seq}, settled l1_seq={}, ticket_j={ticket_j}, buyer_goods={}, seller_sol={}",
        s.vault().seq,
        expected_buy.goods.amount,
        expected_sell.money.amount
    );
}
