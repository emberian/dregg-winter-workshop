// SPDX-License-Identifier: AGPL-3.0-or-later
//! Somebody with private notes, and what a wallet makes of a node's answers: orders of the flow curve, renewals of notes, and envelopes under tickets that are used once.

use dreggference_wire::pool5::{DrgPool5Note, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
use panzk_zkvm::solana_squared::flow_keeper::{FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Op, Owned};
use panzk_zkvm::solana_squared::shielded_note::flow_ciphertext_digest;
use panzk_zkvm::solana_squared::slot_encrypt::{Setup, SingleUseTicketColumn, seal_single_use_ticket, verify_all_ticket_columns};
use serde_json::Value;
use solana_squared_node::config::{NetworkManifest, decode_hex_exact};
use solana_squared_node::core::NodeCore;
use solana_squared_node::tickets::told_slab;
use solana_squared_node::wire::{MempoolAction, ShieldedRecordWire};

/// The asset that the pool trades for lamports.
pub fn usd(n: &NodeCore) -> u64 {
    n.env().pool.as_ref().unwrap().shielded.asset
}

fn slot(n: &NodeCore) -> u64 {
    n.head().unwrap().ledger.slot + 1
}

/// Seal `plain` under the ticket that a node answered with, as a wallet does that has the manifest and trusts the node for nothing: a slab after the manifest's is its members' by their signatures.
pub fn envelope(m: &NetworkManifest, told: &Value, plain: &[u8]) -> (u32, MempoolAction) {
    let slab = told_slab(&m.ticket_slab.as_ref().unwrap().slab().unwrap(), &m.handoff().unwrap(), told).unwrap();
    let setup = Setup::new_single_use(slab.seed, slab.roots.len()).unwrap();
    let ticket = told["ticket"].as_u64().unwrap() as u32;
    let raw = |x: &Value| hex::decode(x.as_str().unwrap()).unwrap();
    let column = |c: &Value| SingleUseTicketColumn {
        member: c["member"].as_u64().unwrap() as usize, slab_id: slab.slab_id, ticket_j: ticket, u_bytes: raw(&c["key"]), path: raw(&c["path"]).as_chunks::<32>().0.to_vec(),
    };
    let columns: Vec<_> = told["columns"].as_array().unwrap().iter().map(column).collect();
    let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, ticket, slab.tickets, &slab.roots, &columns).unwrap();
    let (e, _) = seal_single_use_ticket(&setup, slab.epoch, slab.slab_id, ticket, slab.threshold as usize, &keys, None, plain, &[ticket as u8 + 1; 32]).unwrap();
    (ticket, MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None })
}

fn wired(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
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

    /// An order of the flow curve that escrows `amount`, and what the keeper pays it by.
    pub fn offer(&mut self, n: &NodeCore, side: FlowSide, amount: u64, limit_tick: u8) -> (MempoolAction, KeeperFillCap) {
        let owned = self.largest(if side == FlowSide::Sell { usd(n) } else { NATIVE });
        let (action, cap, _) = self.offer_of(n, side, &owned, amount, limit_tick, 15);
        (action, cap)
    }

    /// The same from the note `owned`, good for `lasts` slots, with the nullifiers that say when it is paid.
    pub fn offer_of(&mut self, n: &NodeCore, side: FlowSide, owned: &Owned, amount: u64, limit_tick: u8, lasts: u64) -> (MempoolAction, KeeperFillCap, [[u8; 32]; 2]) {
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
        let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount, &[m ^ 0x80; 32]).unwrap();
        let mut salt = change.salt;
        salt[0] ^= 1;
        let none = DrgPool5Note::standard(change.asset_id, 0, change.owner_root, salt);
        // The wallet encrypts to the key that the manifest has.
        let key = pool.flow_key.as_ref().unwrap();
        let (ct, _) = encrypt_flow_limit_order(key, venue_id, spec, collateral_per_lot, escrow, payee, &[m ^ 0x55; 32]).unwrap();
        let until = slot(n) + lasts;
        let notes = n.head().unwrap().notes.as_ref().unwrap();
        let spend = notes.escrow(owned, [escrow, change, none], until, flow_ciphertext_digest(&ct.to_bytes()), env.profile(), [m; 32]).unwrap().spend;
        let nullifiers = spend.nullifiers;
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
        (action, cap, nullifiers)
    }

    /// Spend all of `owned` to itself.
    pub fn renew(&mut self, node: &NodeCore, owned: &Owned) -> MempoolAction {
        let (to, m) = (self.address(), self.drawn);
        let (notes, asset) = (node.head().unwrap().notes.as_ref().unwrap(), if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { usd(node) });
        let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
        let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (note.owner_root, [m; 24]), [0; 4], slot(node), node.env().profile(), [m; 32]);
        let Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
        MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
    }
}
