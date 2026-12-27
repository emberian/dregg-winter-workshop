// SPDX-License-Identifier: AGPL-3.0-or-later
//! Somebody with private notes, and what a wallet makes of a node's answers: orders of the flow curve, renewals of notes, and envelopes under tickets that are used once.

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::flow_settle::{SelfTerms, prove_self_settle};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Op, Owned};
use panzk_zkvm::solana_squared::shielded_note::{FlowOrderCrowd, flow_order_digest, flow_self_settle_binding};
use serde_json::Value;
use solana_squared_node::config::{NetworkManifest, decode_hex_exact};
use solana_squared_node::core::NodeCore;
use solana_squared_node::tickets::given;
use solana_squared_node::wire::{MempoolAction, RpcRequest, ShieldedRecordWire};

/// The asset that the pool trades for lamports.
pub fn usd(n: &NodeCore) -> u64 {
    n.env().pool.as_ref().unwrap().shielded.asset
}

fn slot(n: &NodeCore) -> u64 {
    n.head().unwrap().ledger.slot + 1
}

/// The key that these tests ask for tickets under and sign their envelopes with. A wallet makes one for each ticket.
pub fn owner() -> SigningKey {
    SigningKey::from_bytes(&[0x0e; 32])
}

/// `GET /ggm/ticket` under that key.
pub fn asks_ticket() -> RpcRequest {
    RpcRequest::GetTicket { owner_hex: hex::encode(owner().verifying_key().to_bytes()) }
}

/// Seal `plain` under the ticket that a node answered with, as a wallet does that has the manifest and trusts the node for nothing: a slab after the manifest's is its members' by their
/// signatures, and the ticket is the asker's by the word of as many members as open an envelope. The envelope is signed with the key that the ticket was asked for under.
pub fn envelope(m: &NetworkManifest, told: &Value, plain: &[u8]) -> (u32, MempoolAction) {
    let key = owner();
    let given = given(&m.ticket_slab.as_ref().unwrap().slab().unwrap(), &m.handoff().unwrap(), told, &key.verifying_key().to_bytes()).unwrap();
    let e = given.seal(None, plain, &[given.ticket as u8 + 1; 32], |word| key.sign(word).to_bytes()).unwrap();
    (given.ticket, MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None })
}

fn wired(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
}

/// Whether the batch that clears an order pays it as well. Where Solana is not shown what private notes do, the escrow waits for its owner ([`settles`]).
pub fn pays_at_once(n: &NodeCore) -> bool {
    n.env().pool.as_ref().unwrap().shielded.on_l1()
}

/// Whether the owner of an order heard `told` for one that was cleared.
pub fn met(n: &NodeCore, told: &Value) -> bool {
    if pays_at_once(n) { told["money"].is_string() && told["goods"].is_string() } else { told["pendingSelfSettle"] == true }
}

/// What the owner of `order`, which `cap` opens, sends once a batch cleared it: the proof of its two notes at the clearing that the state has beside its escrow.
pub fn settles(n: &NodeCore, order: &MempoolAction, cap: &KeeperFillCap) -> MempoolAction {
    let MempoolAction::FlowCurveOrder { payout, .. } = order else { panic!("an order") };
    let env = n.env();
    let (key, notes) = (&env.pool.as_ref().unwrap().shielded, n.head().unwrap().notes.as_ref().unwrap());
    let (money, goods) = (amm::note_asset(NATIVE), amm::note_asset(key.asset));
    let clear = *notes.pending().get(&cap.escrow(&money, &goods).commitment()).expect("its escrow waits");
    let terms = SelfTerms { venue: amm::flow_venue(key), money, goods, clear };
    let (made, amounts, proof) = prove_self_settle(&terms, cap, &flow_self_settle_binding(&notes.scope()), env.profile(), [0x91; 32]).unwrap();
    let of = |i: usize| ShieldedRecordWire { commitment_hex: hex::encode(made[i + 1]), sealed_hex: Some(hex::encode(amounts[i])), ..payout.clone() };
    MempoolAction::FlowSelfSettle { escrow_cm_hex: hex::encode(made[0]), money_record: of(0), goods_record: of(1), proof_hex: hex::encode(proof.to_bytes()) }
}

/// Somebody with private notes.
pub struct Trader {
    sk: [u8; 32],
    wallet: Wallet,
    drawn: u8,
    pub notes: Vec<Owned>,
}

impl Trader {
    pub fn new(i: u8) -> Self {
        let sk = [0x20 + i; 32];
        Trader { sk, wallet: Wallet::from_seed(&[0x60 + i; 32], &pool5_pk_prf(&sk)), drawn: 0, notes: vec![] }
    }

    pub fn address(&mut self) -> Address {
        self.drawn += 1;
        self.wallet.address(&self.wallet.index(&[self.drawn; 8]))
    }

    /// Find its notes among `records`.
    pub fn look(&mut self, n: &NodeCore, records: &[ShieldedRecordWire]) {
        let usd = usd(n);
        for r in records {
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

    pub fn largest(&self, asset: u64) -> Owned {
        *self.notes.iter().filter(|o| o.note.asset_id == amm::note_asset(asset)).max_by_key(|o| o.note.amount).expect("a note")
    }

    /// An order of the flow curve that escrows `amount`, and what opens it. The action has that as well, as a wallet of before may send it: a node drops it unread.
    pub fn offer(&mut self, n: &NodeCore, side: FlowSide, amount: u64, limit_tick: u8) -> (MempoolAction, KeeperFillCap) {
        self.offer_with(n, side, amount, limit_tick, FlowOrderCrowd::Private)
    }

    pub fn offer_with(&mut self, n: &NodeCore, side: FlowSide, amount: u64, limit_tick: u8, crowd: FlowOrderCrowd) -> (MempoolAction, KeeperFillCap) {
        let owned = self.largest(if side == FlowSide::Sell { usd(n) } else { NATIVE });
        let (action, cap, _) = self.offer_of_with(n, side, &owned, amount, limit_tick, 15, crowd);
        (action, cap)
    }

    /// The same from the note `owned`, good for `lasts` slots, with the nullifiers that say when it is paid. Its owner trades now: with one order beside it, and not with two or more alone
    /// (`inputs::LEAST_PRIVATE_ORDERS`), so whoever judges by it that nothing waits for good needs a pair and no crowd.
    pub fn offer_of(&mut self, n: &NodeCore, side: FlowSide, owned: &Owned, amount: u64, limit_tick: u8, lasts: u64) -> (MempoolAction, KeeperFillCap, [[u8; 32]; 2]) {
        self.offer_of_with(n, side, owned, amount, limit_tick, lasts, FlowOrderCrowd::TradeNow)
    }

    pub fn offer_of_with(&mut self, n: &NodeCore, side: FlowSide, owned: &Owned, amount: u64, limit_tick: u8, lasts: u64, crowd: FlowOrderCrowd) -> (MempoolAction, KeeperFillCap, [[u8; 32]; 2]) {
        let env = n.env();
        let pool = env.pool.as_ref().unwrap();
        let (usd, venue_id) = (pool.shielded.asset, amm::flow_venue(&pool.shielded));
        let gives = if side == FlowSide::Sell { usd } else { NATIVE };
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
        // The wallet encrypts to the key that the manifest has.
        let key = pool.flow_key.as_ref().unwrap();
        let (ct, admission) = solana_squared_node::demo_seed::admitted_order(pool, key, &cap, env.profile()).unwrap();
        let until = slot(n) + lasts;
        let notes = n.head().unwrap().notes.as_ref().unwrap();
        let spend = notes.escrow(owned, [escrow, change, third], until, flow_order_digest(&ct, crowd), env.profile(), [m; 32]).unwrap().spend;
        let nullifiers = spend.nullifiers;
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
        (action, cap, nullifiers)
    }

    /// Spend all of `owned` to itself.
    pub fn renew(&mut self, node: &NodeCore, owned: &Owned) -> MempoolAction {
        let (to, m) = (self.address(), self.drawn);
        let (notes, asset) = (node.head().unwrap().notes.as_ref().unwrap(), if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { usd(node) });
        let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
        let (none, rest) = amm::pay_to(&to, asset, 0, &[!m; 32]).unwrap();
        let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (none.owner_root, none.salt), [0; 4], slot(node), node.env().profile(), [m; 32]);
        let Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
        MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), rest: wired(&rest), admission_hex: None }
    }
}
