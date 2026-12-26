// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that nobody reads and envelopes that nobody opens before a quorum sealed the batch they are in: a sequencer and four members, each with its log, on L1's program.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test -p solana-squared-node --test chaos_netsim sealed:: -- --nocapture

use dreggference_wire::pool5::{DrgPool5Note, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
use panzk_zkvm::solana_squared::flow_keeper::{FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Op, Owned};
use panzk_zkvm::solana_squared::shielded_note::flow_ciphertext_digest;
use panzk_zkvm::solana_squared::slot_encrypt::{Setup, SingleUseTicketColumn, seal_single_use_ticket, verify_all_ticket_columns};
use solana_squared_node::book::{PublicItem, PublicPart, intent_of};
use solana_squared_node::config::decode_hex_exact;
use solana_squared_node::wire::ShieldedRecordWire;

use super::*;

fn wired(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
}

/// Somebody with private notes.
struct Trader {
    sk: [u8; 32],
    wallet: Wallet,
    drawn: u8,
    notes: Vec<Owned>,
}

impl Trader {
    fn new(i: u8) -> Self {
        let sk = [0x20 + i; 32];
        Trader { sk, wallet: Wallet::from_seed(&[0x60 + i; 32], &pool5_pk_prf(&sk)), drawn: 0, notes: vec![] }
    }

    fn address(&mut self) -> Address {
        self.drawn += 1;
        self.wallet.address(&self.wallet.index(&[self.drawn; 8]))
    }

    /// Find its notes among those of the last batch.
    fn look(&mut self, s: &Sim) {
        let (head, usd) = (s.sequencer().unwrap().head().unwrap(), s.usd());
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
        *self.notes.iter().filter(|o| o.note.asset_id == amm::note_asset(asset)).max_by_key(|o| o.note.amount).expect("a note")
    }

    /// An order of the flow curve that escrows `amount`, and what the keeper pays it by.
    fn offer(&mut self, s: &Sim, side: FlowSide, amount: u64, limit_tick: u8) -> (MempoolAction, KeeperFillCap) {
        let env = s.sequencer().unwrap().env();
        let pool = env.pool.as_ref().unwrap();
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
        // The wallet encrypts to the key that the manifest has.
        let key = pool.flow_key.as_ref().unwrap();
        let (ct, _) = encrypt_flow_limit_order(key, venue_id, spec, collateral_per_lot, escrow, payee, &[m ^ 0x55; 32]).unwrap();
        let until = s.slot() + 15;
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
            admission_hex: None,
        };
        (action, cap)
    }

    /// Spend all of `owned` to itself.
    fn renew(&mut self, s: &Sim, owned: &Owned) -> MempoolAction {
        let (to, m, node) = (self.address(), self.drawn, s.sequencer().unwrap());
        let (notes, asset) = (node.head().unwrap().notes.as_ref().unwrap(), if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { s.usd() });
        let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
        let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (note.owner_root, [m; 24]), [0; 4], s.slot(), node.env().profile(), [m; 32]);
        let Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
        MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
    }
}

impl Sim {
    fn usd(&self) -> u64 {
        self.sequencer().unwrap().env().pool.as_ref().unwrap().shielded.asset
    }

    fn told(&mut self, id: u64) -> Result<Value, String> {
        self.until("an answer", 60_000, |s| s.replies.contains_key(&id));
        self.replies[&id].clone()
    }

    /// Whether member `i` signs inputs that are bent so.
    fn seals(&mut self, i: u32, seq: u64, p: &PublicPart) -> bool {
        let of = |s: &Self| s.audit.sealed.iter().filter(|v| **v == (i, seq)).count();
        let before = of(self);
        self.feed(PeerId::Committee(i), NodeIn::Net { from: SEQ, msg: WireMsg::ProposeAnchor { seq, inputs_hex: hex::encode(p.inputs()) } });
        of(self) > before
    }

    /// Seal `plain` under a ticket, as a wallet does that pinned the slab of the manifest and trusts the sequencer for nothing.
    fn envelope(&mut self, plain: &[u8]) -> (u32, MempoolAction) {
        let id = self.ask(SEQ, RpcRequest::GetTicket);
        let v = self.told(id).unwrap();
        self.enclose(&v, plain)
    }

    /// The same under the ticket that the sequencer gave in its answer `v`.
    pub(super) fn enclose(&self, v: &Value, plain: &[u8]) -> (u32, MempoolAction) {
        let slab = self.c.manifest.ticket_slab.as_ref().unwrap().slab().unwrap();
        let setup = Setup::new_single_use(slab.seed, slab.roots.len()).unwrap();
        let ticket = v["ticket"].as_u64().unwrap() as u32;
        let raw = |x: &Value| hex::decode(x.as_str().unwrap()).unwrap();
        let column = |c: &Value| SingleUseTicketColumn {
            member: c["member"].as_u64().unwrap() as usize, slab_id: slab.slab_id, ticket_j: ticket, u_bytes: raw(&c["key"]), path: raw(&c["path"]).as_chunks::<32>().0.to_vec(),
        };
        let columns: Vec<_> = v["columns"].as_array().unwrap().iter().map(column).collect();
        let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, ticket, slab.tickets, &slab.roots, &columns).unwrap();
        let (e, _) = seal_single_use_ticket(&setup, slab.epoch, slab.slab_id, ticket, slab.threshold as usize, &keys, None, plain, &[ticket as u8 + 1; 32]).unwrap();
        (ticket, MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None })
    }
}

/// Two traders cross without anybody opening one order: a quorum seals the batch's inputs, each member gives its share of the sum that it made itself, and the keeper pays both in that batch with notes
/// that they spend after. An envelope is opened in the batch that a quorum sealed it in, and its ticket opens nothing more, though every node starts again from its log.
#[test]
fn orders_clear_by_their_sum_and_a_ticket_opens_once_across_a_restart() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 7, 0, None);
    let members = 0..4u32;
    s.until("a first batch", 30_000, |s| s.open().is_some());

    // The faucet pays both.
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller].map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }).map(|a| s.submit(a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    buyer.look(&s);
    seller.look(&s);

    // One order alone is opened by nobody: its sum would say what it is.
    let (buy, buy_cap) = buyer.offer(&s, FlowSide::Buy, SOL, 80);
    let first = s.submit(buy.clone());
    assert_eq!(s.told(first).unwrap()["waits"], true);
    assert!(s.audit.shares.is_empty());

    let (sell, sell_cap) = seller.offer(&s, FlowSide::Sell, 200_000_000, 50);
    let second = s.submit(sell.clone());
    let sold = s.told(second).unwrap();
    assert!(sold["money"].is_string(), "{sold}");
    let cleared = s.sequencer().unwrap().head().unwrap().cleared.clone().expect("a clearing");
    assert_eq!((cleared.filled, cleared.flow_curve.as_ref().unwrap().order_count), (2, 2));
    assert!(cleared.flow_curve.unwrap().matched_lots > 0);
    // More than two thirds gave a share, each one of that batch and no other, after a quorum had sealed it.
    let gave: BTreeSet<u32> = s.audit.shares.iter().map(|x| x.0).collect();
    assert!(gave.len() >= 3 && s.audit.shares.iter().all(|x| x.1 == cleared.seq), "{:?}", s.audit.shares);
    // A node here sees the time at its ticks alone, which are 50 ms apart. So this says that nothing was sent twice, and is no measurement.
    let took = s.sequencer().unwrap().status()["inputs"]["last_ms"].as_u64().unwrap();
    assert!(took < 150, "{took} ms");
    // What reads an order went to the keeper and to nobody else.
    for cap in [&buy_cap, &sell_cap] {
        assert!(!s.audit.words.iter().any(|w| w.contains(&hex::encode(cap.to_bytes()))));
    }

    // Each was paid two notes in that batch, and spends them as any other.
    let had = [buyer.notes.len(), seller.notes.len()];
    buyer.look(&s);
    seller.look(&s);
    assert!(buyer.notes.len() >= had[0] + 2 && seller.notes.len() >= had[1] + 2);
    let goods = *buyer.notes[had[0]..].iter().find(|o| o.note.asset_id == amm::note_asset(s.usd()) && o.note.amount > 0).expect("what it bought");
    let money = *seller.notes[had[1]..].iter().find(|o| o.note.asset_id == amm::note_asset(NATIVE) && o.note.amount > 0).expect("what it was paid");
    let spends = [buyer.renew(&s, &goods), seller.renew(&s, &money)].map(|a| s.submit(a));
    for id in spends {
        s.told(id).unwrap();
    }

    // A sequencer that wants to read an order asks for its sum with nothing, or for another sum that it is in too. No member signs either.
    let ahead = s.sequencer().unwrap().head().unwrap().seq + 3;
    let bare = |a: &MempoolAction| {
        let MempoolAction::FlowCurveOrder { mut keeper_cap_hex, .. } = a.clone() else { panic!("an order") };
        let _ = keeper_cap_hex.take();
        let mut a = a.clone();
        let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut a else { unreachable!() };
        *keeper_cap_hex = None;
        PublicItem::from(a)
    };
    let (other, _) = buyer.offer(&s, FlowSide::Buy, SOL, 70);
    let of = |items: Vec<PublicItem>, flow_items: Vec<u32>| PublicPart { slot: 1, items, flow_items, ..PublicPart::default() };
    for i in members.clone() {
        assert!(!s.seals(i, ahead, &of(vec![bare(&other)], vec![0])), "a sum of one");
        assert!(!s.seals(i, ahead, &of(vec![bare(&other), bare(&other)], vec![0, 1])), "one order twice");
        assert!(!s.seals(i, ahead, &of(vec![bare(&other), bare(&buy)], vec![0, 1])), "an order of an earlier sum");
    }
    assert!(intent_of(&buy).is_some());

    // Alice's payment is in an envelope, and everybody who sees it sees no more than that.
    let alice = user(0);
    let before = s.account(&alice);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    let (ticket, sealed) = s.envelope(&pay);
    let id = s.submit(sealed.clone());
    assert_eq!(s.told(id).unwrap(), json!({ "opened": true, "ticket_j": ticket }));
    assert_eq!(s.account(&alice).nonce, before.nonce + 1);
    let gave: BTreeSet<u32> = s.audit.tickets.iter().map(|x| x.0).collect();
    assert!(gave.len() >= 3);
    // One that holds nothing is opened too, and its sender is told.
    let (_, empty) = s.envelope(b"");
    let id = s.submit(empty);
    assert!(s.told(id).unwrap_err().contains("holds nothing"));

    // Every node goes down and comes back from its log.
    let all: Vec<PeerId> = members.clone().map(PeerId::Committee).chain([SEQ]).collect();
    for p in &all {
        s.down(*p, *p == PeerId::Committee(1));
    }
    all.iter().for_each(|p| s.up(*p));
    s.until("the sequencer is back", 60_000, |s| s.open().is_some());
    let given = s.audit.tickets.len();
    let id = s.submit(sealed.clone());
    assert!(s.told(id).unwrap_err().contains("was used"));
    let ahead = s.sequencer().unwrap().head().unwrap().seq + 3;
    for i in members.clone() {
        let again = PublicPart { slot: 1, items: vec![sealed.clone().into()], open_tickets: vec![ticket], ..PublicPart::default() };
        assert!(!s.seals(i, ahead, &again), "a ticket whose keys member {i} gave before");
        assert!(!s.seals(i, ahead, &of(vec![bare(&other), bare(&buy)], vec![0, 1])), "an order of a sum before the restart");
    }
    assert_eq!(s.audit.tickets.len(), given);
    // The sequencer gives nobody a ticket that somebody had, and the next envelope opens as the first did.
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA2), SOL, 0)).unwrap();
    let (next, sealed) = s.envelope(&pay);
    assert!(next > ticket);
    let id = s.submit(sealed);
    assert_eq!(s.told(id).unwrap()["opened"], true);
    assert_eq!(s.account(&alice).nonce, before.nonce + 2);

    let last = s.sequencer().unwrap().head().unwrap().seq;
    s.until("L1 has settled all of it", 120_000, |s| s.vault().seq >= last);
    println!("batch {} cleared two orders by their sum; {} shares, tickets {ticket} and {next}; {} ms", cleared.seq, s.audit.shares.len(), s.now);
}

/// A member that does not answer, and a sequencer that goes down when the members have sealed and before anybody has a batch: what was sent goes on without either.
#[test]
fn a_sequencer_that_dies_with_a_seal_goes_on_without_it() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 11, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    s.down(PeerId::Committee(3), false);
    let alice = user(0);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    s.up(PeerId::Committee(3));
    let (_, sealed) = s.envelope(&pay);
    s.down(PeerId::Committee(3), false);
    // Nothing that the members open arrives.
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::AnchorOpened { .. })));
    let seq = s.open().unwrap();
    s.submit(sealed.clone());
    s.until("the members have opened it", 20_000, |s| s.audit.tickets.len() >= 3);
    s.down(SEQ, true);
    s.cuts.clear();
    s.up(SEQ);
    // The keys are out, so nobody seals to that ticket any more: its sender is told, and is not kept waiting.
    let id = s.submit(sealed);
    assert!(s.told(id).unwrap_err().contains("was used"));
    // The batch of the number that was sealed is made all the same.
    let id = s.submit(s.pay(&alice, recipient(0xA3), SOL, 0));
    s.told(id).unwrap();
    assert!(s.receipt(id).unwrap().seq == seq);
    s.until("it settles", 120_000, |s| s.vault().seq > seq);
}
