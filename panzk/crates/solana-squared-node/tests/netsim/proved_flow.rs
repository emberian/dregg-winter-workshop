// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof-settled (`settledBy == "proof"`) end-to-end journey: deposits, `DRGPOOL5` note shielding,
//! single-use GGM ticket envelope opening, quorum-sealed Hint-MLWE `FlowCurveOrder` clearing via
//! `Op::Flow`, proof generation, L1 vault settlement (`solana_squared_sbf.so` + `dsig_solana_sbf.so`),
//! and trader payout-note decryption and spending.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so DSIG_SOLANA_SBF_SO=dsig_solana_sbf.so \
//!         cargo test --profile measure -p solana-squared-node --test chaos_netsim proved_flow:: -- --nocapture

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Op, Owned};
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
        self.flow_order_with(s, side, amount, limit_tick, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private)
    }

    fn flow_order_with(
        &mut self,
        s: &Sim,
        side: FlowSide,
        amount: u64,
        limit_tick: u8,
        crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd,
    ) -> (MempoolAction, KeeperFillCap) {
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
        let third = cap.third_output(&escrow, pool.shielded.on_l1()).unwrap();
        let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[m ^ 0x80; 32]).unwrap();
        let key = pool.flow_key.as_ref().expect("proof-settled network has flow epoch key");
        let (ct, admission) = solana_squared_node::demo_seed::admitted_order(pool, key, &cap, env.profile()).unwrap();
        let until = s.slot() + 40;
        let notes = s.sequencer().unwrap().head().unwrap().notes.as_ref().unwrap();
        let digest = panzk_zkvm::solana_squared::shielded_note::flow_order_digest(&ct, crowd);
        let spend = notes.escrow(&owned, [escrow, change, third], until, digest, env.profile(), [m; 32]).unwrap().spend;
        let action = MempoolAction::FlowCurveOrder {
            venue_id_hex: hex::encode(venue_id),
            until,
            spend_wire_hex: hex::encode(spend.to_bytes()),
            flow_ciphertext_wire_hex: hex::encode(ct),
            flow_admit_hex: Some(admission),
            payout: wired(&payout),
            change: Some(wired(&kept)),
            keeper_cap_hex: Some(hex::encode(cap.to_bytes())),
            admission_hex: None,
            crowd,
        };
        (action, cap)
    }

    fn renew(&mut self, s: &Sim, owned: &Owned) -> MempoolAction {
        let (to, m, node) = (self.address(), self.drawn, s.sequencer().unwrap());
        let usd = node.env().pool.as_ref().unwrap().shielded.asset;
        let (notes, asset) = (node.head().unwrap().notes.as_ref().unwrap(), if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { usd });
        let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
        let (none, rest) = amm::pay_to(&to, asset, 0, &[!m; 32]).unwrap();
        let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (none.owner_root, none.salt), [0; 4], s.slot(), node.env().profile(), [m; 32]);
        let Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
        MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), rest: wired(&rest), admission_hex: None }
    }
}

fn single_use_envelope(s: &mut Sim, plain: &[u8]) -> (u32, MempoolAction) {
    let id = s.ask(SEQ, super::trader::asks_ticket());
    s.until("ticket reply", 60_000, |s| s.replies.contains_key(&id));
    let v = s.replies[&id].clone().unwrap();
    super::trader::envelope(&s.c.manifest, &v, plain)
}

fn reply_of(s: &mut Sim, id: u64) -> Result<Value, String> {
    s.until("rpc reply", 180_000, |s| s.replies.contains_key(&id));
    s.replies[&id].clone()
}

/// Proof-settled (`settledBy == "proof"`) end-to-end journey:
/// 1. Boots a proof-settled `L1ZkProof` cluster in the room that `keygen` gives with `shown_to_l1 == true` on LiteSVM (`solana_squared_sbf.so` + `dsig_solana_sbf.so`);
/// 2. Verifies `/status` reports `settled_by == "proof"` and `/network` reports `settledBy == "proof"` with live `flow` and `tickets`;
/// 3. Deposits funds on L1 and shields a `DRGPOOL5` note into the shielded account;
/// 4. Opens a single-use GGM ticket envelope and clears two quorum-sealed Hint-MLWE `FlowCurveOrder`s via `Op::Flow`;
/// 5. Proves the batch and settles it on the L1 vault (`l1_seq` advances past the cleared batch);
/// 6. Decrypts both traders' 2 payout notes and verifies their amounts match the exact `FlowClear` mint rule, then spends them on L1.
#[test]
fn proof_settled_flow_orders_and_single_use_ticket_settle_on_l1() {
    let c = cluster_with((4, 1), |o| {
        o.execution = L1ExecutionKind::in_room(solana_squared_node::cli::ROOM);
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

    // Submit two quorum-sealed Hint-MLWE FlowCurveOrders (explicitly signed TradeNow for this 2-order batch).
    let (buy_act, buy_cap) = buyer.flow_order_with(&s, FlowSide::Buy, SOL, 80, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let first_id = s.submit(buy_act);
    assert_eq!(reply_of(&mut s, first_id).unwrap()["waits"], true);
    assert!(s.audit.shares.is_empty(), "single order must never be opened alone");

    let (sell_act, sell_cap) = seller.flow_order_with(&s, FlowSide::Sell, 200_000_000, 50, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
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

/// Multi-seat proof-settled (`L1ZkProof`) end-to-end test of zero-depth-leak clamped price-only
/// dark clearing over real `WireMsg::ZeroLeakClearingRound` / `WireMsg::ZeroLeakClearingReply`
/// committee traffic with offline dealer-split `0600` per-seat preprocessing stocks:
/// 1. Boots a 4-seat proof-settled cluster (`settledBy == "proof"`) with `zero_leak_clearing = true`
///    and verifies per-seat `committee-{0..4}.flow-zl.key` files exist with mode `0o600`;
/// 2. Two massive off-tick resting whales (`buy_whale` at tick 12, `sell_whale` at tick 118) submit
///    alongside crossing flow traders (`buyer` at tick 80, `seller` at tick 50);
/// 3. Committee runs the `(3, 4)` zero-leak MPC over the network: **ZERO** 256-tick `FlowBatchShare`
///    is ever emitted (`s.audit.shares.is_empty()`), and `FlowClearedSummary` contains **ZERO**
///    off-tick demand/supply arrays;
/// 4. The batch settles on the L1 proof vault (`l1_seq` advances past `cleared_seq`), crossing
///    traders decrypt exact filled `DRGPOOL5` payouts at `p*`, and both massive resting whales
///    decrypt 100% exact escrow refunds!
#[test]
fn zero_leak_clamped_dark_clearing_settles_with_massive_whales_on_l1() {
    let c = cluster_with(
        (4, 1),
        |o| {
            o.execution = L1ExecutionKind::in_room(solana_squared_node::cli::ROOM);
            o.zero_leak_clearing = true;
        },
        |_| (),
    );
    assert!(c.manifest.genesis_pool.as_ref().unwrap().zero_leak_clearing);
    for i in 0..4 {
        let p = c.made.keys_dir.join(format!("committee-{i}.flow-zl.key"));
        let meta = std::fs::metadata(&p).expect("per-seat zero-leak dealer stock exists");
        assert!(meta.len() > 32, "stock file populated for seat {i}");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert_eq!(meta.permissions().mode() & 0o777, 0o600, "seat {i} stock file must be 0600");
        }
    }

    let mut s = Sim::new(&c, 23, 0, None);
    s.until("initial deposits settle on proof-settled L1", 240_000, |s| s.open().is_some() && s.vault().seq >= 1);

    let (mut buyer, mut seller, mut buy_whale, mut sell_whale, mut buyer2, mut seller2) = (
        ProofTrader::new(11),
        ProofTrader::new(12),
        ProofTrader::new(13),
        ProofTrader::new(14),
        ProofTrader::new(15),
        ProofTrader::new(16),
    );
    let (usd, ladder) = {
        let env = s.sequencer().unwrap().env();
        let p = env.pool.as_ref().unwrap();
        (p.shielded.asset, p.ladder)
    };
    for t in [&mut buyer, &mut seller, &mut buy_whale, &mut sell_whale, &mut buyer2, &mut seller2] {
        let id = s.submit(MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) });
        reply_of(&mut s, id).unwrap();
        t.scan(&s);
    }
    let exact_amt = |side: FlowSide, tick: u8, target: u64| -> u64 {
        let col = ladder.collateral(side, tick).unwrap();
        (target / col).max(1) * col
    };

    // Submit all 4 orders into the same batch: crossing pair + two massive off-tick resting whales!
    let (buy_act, buy_cap) = buyer.flow_order(&s, FlowSide::Buy, exact_amt(FlowSide::Buy, 80, SOL / 2), 80);
    let (sell_act, sell_cap) = seller.flow_order(&s, FlowSide::Sell, exact_amt(FlowSide::Sell, 50, 100_000_000), 50);
    let (bw_act, bw_cap) = buy_whale.flow_order(&s, FlowSide::Buy, exact_amt(FlowSide::Buy, 12, 4 * SOL), 12);
    let (sw_act, sw_cap) = sell_whale.flow_order(&s, FlowSide::Sell, exact_amt(FlowSide::Sell, 118, 800_000_000), 118);

    let ids = [buy_act, sell_act, bw_act, sw_act].map(|a| s.submit(a));
    let replies: Vec<Value> = ids.into_iter().map(|id| reply_of(&mut s, id).unwrap()).collect();
    for r in &replies {
        assert!(r["money"].is_string() && r["goods"].is_string(), "{r}");
    }

    // ZERO 256-tick FlowBatchShares were EVER sent by ANY committee seat on the wire!
    assert!(s.audit.shares.is_empty(), "zero-leak mode must NEVER transmit raw 256-tick shares: {:?}", s.audit.shares);

    let cleared = s.sequencer().unwrap().head().unwrap().cleared.clone().expect("zero-leak batch cleared");
    let summary = cleared.flow_curve.as_ref().expect("flow summary present");
    assert_eq!((cleared.filled, summary.order_count), (4, 4));
    assert!(summary.matched_lots > 0);
    assert!(summary.buy_demand_by_tick.is_empty(), "published summary must have ZERO off-tick buy depth");
    assert!(summary.sell_supply_by_tick.is_empty(), "published summary must have ZERO off-tick sell depth");

    let clear = FlowClear {
        tick: replies[0]["clearing_tick"].as_u64().unwrap() as u8,
        price: replies[0]["price"].as_str().unwrap().parse().unwrap(),
        size: replies[0]["size"].as_str().unwrap().parse().unwrap(),
        k_buy: replies[0]["k_buy"].as_u64().unwrap(),
        k_sell: replies[0]["k_sell"].as_u64().unwrap(),
    };
    assert_eq!(clear.tick, summary.clearing_tick);
    assert!(clear.tick >= 50 && clear.tick <= 80, "clearing tick {}", clear.tick);

    // Wait for L1 proof-vault settlement!
    let cleared_seq = cleared.seq;
    s.until("zero-leak Op::Flow batch settles on proof-settled L1 vault", 360_000, |s| s.vault().seq > cleared_seq);
    assert!(s.vault().seq > cleared_seq);
    assert!(!s.vault().frozen);

    let (money_id, goods_id) = (amm::note_asset(NATIVE), amm::note_asset(usd));
    let find_cm = |notes: &[Owned], cm: &[u8; 32]| -> u64 {
        notes.iter().find(|o| o.note.commitment() == *cm).expect("decrypted payout note").note.amount
    };
    for (idx, (trader, cap)) in [(&mut buyer, &buy_cap), (&mut seller, &sell_cap), (&mut buy_whale, &bw_cap), (&mut sell_whale, &sw_cap)]
        .into_iter()
        .enumerate()
    {
        let before = trader.notes.len();
        trader.scan(&s);
        let added = &trader.notes[before..];
        let exp = cap.mint(&clear, &money_id, &goods_id).unwrap();
        assert_eq!(find_cm(added, &exp.money.commitment()), exp.money.amount, "trader {idx} money");
        assert_eq!(find_cm(added, &exp.goods.commitment()), exp.goods.amount, "trader {idx} goods");
        if idx == 2 {
            assert_eq!((exp.money.amount, exp.goods.amount), (cap.amount, 0), "buy whale gets 100% refund");
        } else if idx == 3 {
            assert_eq!((exp.money.amount, exp.goods.amount), (0, cap.amount), "sell whale gets 100% refund");
        } else {
            assert!(exp.goods.amount > 0 || exp.money.amount > 0);
        }
    }

    // Live threshold failover: seat 0 drops every `ZeroLeakClearingReply` after voting to lock!
    // The sequencer must detect the silent seat on `[0, 1, 2]`, rotate to `[1, 2, 3]` with fresh
    // dealer-split preprocessing stock, clear batch 2 with ZERO raw shares sent, and settle on L1!
    s.cuts.push(Box::new(|from, _, m| {
        from == PeerId::Committee(0) && matches!(m, WireMsg::ZeroLeakClearingReply { .. })
    }));
    let (buy2_act, _) = buyer2.flow_order_with(&s, FlowSide::Buy, exact_amt(FlowSide::Buy, 80, SOL / 4), 80, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let buy2_id = s.submit(buy2_act);
    assert_eq!(reply_of(&mut s, buy2_id).unwrap()["waits"], true, "single order must rest without opening alone");
    let (sell2_act, _) = seller2.flow_order_with(&s, FlowSide::Sell, exact_amt(FlowSide::Sell, 50, 50_000_000), 50, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let sell2_id = s.submit(sell2_act);
    let r2 = reply_of(&mut s, sell2_id).unwrap();
    assert!(r2["money"].is_string() && r2["goods"].is_string(), "{r2}");
    assert!(s.audit.shares.is_empty(), "failover zero-leak batch must also transmit ZERO raw shares");
    let cleared2 = s.sequencer().unwrap().head().unwrap().cleared.clone().expect("failover batch cleared");
    assert_eq!((cleared2.filled, cleared2.flow_curve.as_ref().unwrap().order_count), (2, 2));
    assert!(cleared2.seq > cleared_seq);
    assert!(cleared2.flow_curve.as_ref().unwrap().buy_demand_by_tick.is_empty());
    s.until("failover zero-leak batch settles on proof-settled L1 vault", 360_000, |s| s.vault().seq > cleared2.seq);
    assert!(s.vault().seq > cleared2.seq && !s.vault().frozen);
    s.cuts.clear();

    s.audit.honest_are_clean(&s.com, 0, c.manifest.ticket_bits);
    println!(
        "zero-leak proof-settled L1 flow E2E + failover GREEN: batch1={cleared_seq}, batch2={}, tick={}, matched_lots={}, raw_shares_sent=0, l1_seq={}",
        cleared2.seq, clear.tick, summary.matched_lots, s.vault().seq
    );
}

/// Kept scenarios with private orders, where L1 settles by proofs in the room of every network that `keygen` makes: each member makes each batch again, and what it writes is what is proved. A storm of
/// fifteen batches takes two minutes, nearly all of it the proofs.
#[test]
fn kept_storms_that_settle_by_proofs() {
    use super::scenario::{self, Family};
    scenario::drive::<super::storm::Storm>(Family::Committee, scenario::proved(Family::Committee, &[2, 1754876455661]));
}
