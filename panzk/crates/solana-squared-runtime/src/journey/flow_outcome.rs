// SPDX-License-Identifier: AGPL-3.0-or-later
//! Attribute only the notes of this attempt. A pool-wide summary can already
//! describe another batch. Even two paid orders need not have met each other.
use super::{FlowSide, KeeperFillCap, Owned, Value, amm, json, num, NATIVE};
use dreggference_wire::pool5::pool5_nullifier;
use panzk_zkvm::solana_squared::global_nullifiers::GlobalSync;

type Hash = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Disposition {
    Paid,
    Refunded,
    Renewed,
}

impl Disposition {
    fn label(self) -> &'static str {
        match self {
            Self::Paid => "paid",
            Self::Refunded => "refunded",
            Self::Renewed => "renewed",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Side {
    disposition: Disposition,
    seq: Option<u64>,
    tick: Option<u64>,
}

#[derive(Debug)]
pub(super) struct Report {
    pub buy: Side,
    pub sell: Side,
    /// Latest account opening checked after collection, never a clearing id.
    pub through: u64,
}

impl Report {
    pub fn outcome(&self) -> &'static str {
        match (self.buy.disposition == Disposition::Paid, self.sell.disposition == Disposition::Paid) {
            (true, true) => "both_paid",
            (true, false) => "buyer_paid",
            (false, true) => "seller_paid",
            (false, false) => "neither_paid",
        }
    }

    pub fn summary(&self) -> String {
        format!("private orders {}: buy {}, sell {}. L1 checked through batch {}",
            self.outcome(), self.buy.disposition.label(), self.sell.disposition.label(), self.through)
    }

    pub fn details(&self) -> Value {
        let side = |s: Side| json!({ "outcome": s.disposition.label(), "reply_seq": s.seq, "reply_tick": s.tick });
        json!({ "buy": side(self.buy), "sell": side(self.sell), "settled_through": self.through })
    }

    pub fn common_batch(&self) -> Option<u64> {
        let seq = self.buy.seq?;
        (self.outcome() == "both_paid" && self.sell.seq == Some(seq) && seq <= self.through && self.buy.tick == self.sell.tick)
            .then_some(seq)
    }

    pub fn common_tick(&self) -> Option<u64> {
        self.common_batch()?;
        self.buy.tick
    }
}

/// The root reconstructed from the wallet's snapshot must be a retained
/// anchor of the account that commits to the nullifier history. View::shown
/// prefixes the list with a 50-byte digest and a little-endian count.
pub(super) fn has_anchor(shown: &[u8], root: &Hash) -> bool {
    let Some((count, rest)) = shown.get(50..).and_then(|s| s.split_first_chunk::<2>()) else { return false };
    rest.get(..usize::from(u16::from_le_bytes(*count)) * 32)
        .is_some_and(|anchors| anchors.chunks_exact(32).any(|cm| cm == root))
}

pub(super) struct Returned {
    pub cm: Hash,
    pub nf: Hash,
    pub amount: u64,
}

pub(super) struct WalletCheck<'a> {
    pub notes: &'a [(u32, Owned)],
    pub scope: &'a Hash,
    pub sync: &'a GlobalSync,
    pub goods_asset: u64,
}

impl WalletCheck<'_> {
    fn require_spent(&self, nf: &Hash) -> Result<(), String> {
        if self.sync.has_history_for_key(nf) {
            return Err("the order or renewal did not spend its input".into());
        }
        Ok(())
    }

    fn require_owned(&self, matches: impl Fn(&Owned) -> bool) -> Result<&Owned, String> {
        let mut rows = self.notes.iter().filter(|(_, owned)| matches(owned));
        let (at, owned) = rows.next().ok_or("no matching note for this order")?;
        if rows.next().is_some() {
            return Err("ambiguous notes for this order".into());
        }
        let nf = pool5_nullifier(&owned.key, &owned.note.commitment(), u64::from(*at), self.scope);
        if !self.sync.has_history_for_key(&nf) {
            return Err("the returned note or payout has already been spent".into());
        }
        Ok(owned)
    }

    pub fn renewed(&self, input: &Returned, asset: u64) -> Result<Side, String> {
        self.require_spent(&input.nf)?;
        self.require_owned(|o| o.note.commitment() == input.cm && o.note.amount == input.amount && o.note.asset_id == amm::note_asset(asset))?;
        Ok(Side { disposition: Disposition::Renewed, seq: None, tick: None })
    }

    pub fn processed(&self, cap: &KeeperFillCap, change: &Hash, nf: &Hash, reply: &Value, settlement: Option<&Value>) -> Result<Side, String> {
        self.require_spent(nf)?;
        self.require_owned(|o| o.note.commitment() == *change)?;
        // The owner and salt were fixed before submission. When a reply went
        // missing these still identify both outputs, including a zero leg.
        let payout = |asset: u64, owner: Hash, name: &str, record: &str| -> Result<u64, String> {
            let want = if let Some(body) = settlement {
                Some(body[record]["commitment"].as_str().ok_or("owner settlement omitted a payout")?)
            } else if reply.is_null() {
                None
            } else {
                Some(reply[name].as_str().ok_or("order reply omitted a payout")?)
            };
            let owned = self.require_owned(|o| {
                o.note.owner_root == owner && o.note.salt == cap.to.salt && o.note.asset_id == amm::note_asset(asset)
                    && want.is_none_or(|cm| hex::encode(o.note.commitment()) == cm)
            })?;
            Ok(owned.note.amount)
        };
        let money = payout(NATIVE, cap.to.money_owner, "money", "moneyRecord")?;
        let goods = payout(self.goods_asset, cap.to.goods_owner, "goods", "goodsRecord")?;
        let (received, returned) = if cap.spec.side == FlowSide::Buy { (goods, money) } else { (money, goods) };
        let disposition = if received > 0 {
            Disposition::Paid
        } else if returned == cap.amount && returned > 0 {
            Disposition::Refunded
        } else {
            return Err("no payout and the offered collateral was not returned in full".into());
        };
        Ok(Side { disposition, seq: reply.get("seq").map(num).transpose()?, tick: reply.get("clearing_tick").map(num).transpose()? })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::{flow_curve::FlowOrderSpec, flow_keeper::FlowPayee, global_nullifiers::GlobalArchive};

    fn note(asset: u64, amount: u64, salt: u8) -> Owned {
        Owned { note: DrgPool5Note::standard(amm::note_asset(asset), amount, [2; 32], [salt; 24]), key: [7; 32], guard: [0; 32] }
    }

    fn history(spent: Vec<Hash>) -> GlobalSync {
        let mut tree = GlobalArchive::new();
        for nf in &spent { tree.insert(nf).unwrap(); }
        let mut sync = GlobalSync::starting(0);
        sync.absorb(&[spent], &tree.commitment()).unwrap();
        sync
    }

    fn cap(side: FlowSide) -> KeeperFillCap {
        KeeperFillCap {
            venue_id: [5; 32], spec: FlowOrderSpec { side, lot_qty: 1, limit_tick: 50 }, collateral_per_lot: 100,
            amount: 100, owner: [2; 32], salt: [1; 24],
            to: FlowPayee { money_owner: [2; 32], goods_owner: [2; 32], salt: [3; 24] },
        }
    }

    #[test]
    fn private_payout_belongs_to_this_attempt_even_after_a_lost_response() {
        let scope = [15; 32];
        let nf = [6; 32];
        let sell = cap(FlowSide::Sell);
        let change = note(2, 9, 4);
        let cm = change.note.commitment();
        let previous = note(NATIVE, 10, 1);
        let money = note(NATIVE, 0, 3);
        let goods = note(2, 100, 3);
        let sync = history(vec![nf]);
        let mut notes = [(0, previous), (1, money), (2, goods), (3, change)];
        let check = |rows: &[(u32, Owned)], reply: &Value| {
            WalletCheck { notes: rows, scope: &scope, sync: &sync, goods_asset: 2 }.processed(&sell, &cm, &nf, reply, None)
        };
        assert_eq!(check(&notes, &Value::Null).unwrap().disposition, Disposition::Refunded);
        assert!(check(&notes, &json!({ "money": hex::encode(previous.note.commitment()), "goods": hex::encode(goods.note.commitment()) })).is_err());
        notes[2].1.note.amount -= 1;
        assert!(check(&notes, &Value::Null).is_err());
        notes[1].1.note.amount = 7;
        assert_eq!(check(&notes, &Value::Null).unwrap().disposition, Disposition::Paid);
        assert!(check(&notes[..3], &Value::Null).is_err());
        notes[1].1.note.salt = [9; 24];
        assert!(check(&notes, &Value::Null).is_err());
    }

    #[test]
    fn a_renewal_needs_the_input_spent_and_the_exact_replacement_still_spendable() {
        let scope = [4; 32];
        let old = [9; 32];
        let returned = note(2, 40, 4);
        let input = Returned { cm: returned.note.commitment(), nf: old, amount: 40 };
        let spent_back = pool5_nullifier(&returned.key, &input.cm, 5, &scope);
        let check = |spent, asset| {
            WalletCheck { notes: &[(5, returned)], scope: &scope, sync: &history(spent), goods_asset: 2 }.renewed(&input, asset)
        };
        assert_eq!(check(vec![old], 2).unwrap().disposition, Disposition::Renewed);
        assert!(check(vec![], 2).is_err());
        assert!(check(vec![old], NATIVE).is_err());
        assert!(check(vec![old, spent_back], 2).is_err());
    }

    #[test]
    fn only_two_payouts_with_matching_receipts_name_a_common_clearing() {
        let paid = Side { disposition: Disposition::Paid, seq: Some(3), tick: Some(70) };
        let mut report = Report { buy: paid, sell: paid, through: 99 };
        assert_eq!(report.outcome(), "both_paid");
        assert_eq!(report.common_batch(), Some(3));
        assert_eq!(report.common_tick(), Some(70));
        report.buy.seq = Some(6);
        assert_eq!(report.common_batch(), None);
        assert_eq!(report.common_tick(), None);
        report.buy.seq = None;
        assert_eq!(report.common_batch(), None);
        report.buy.disposition = Disposition::Renewed;
        assert_eq!(report.outcome(), "seller_paid");
        assert_eq!(report.details()["buy"]["outcome"], "renewed");
        assert_eq!(report.details()["settled_through"], 99);
        report.buy = paid;
        report.sell.disposition = Disposition::Refunded;
        assert_eq!(report.outcome(), "buyer_paid");
        assert_eq!(report.common_batch(), None);
        assert!(report.summary().contains("sell refunded"));
        report.buy.disposition = Disposition::Renewed;
        assert_eq!(report.outcome(), "neither_paid");
    }

    #[test]
    fn a_wallet_root_must_be_in_the_retained_anchor_list() {
        let shown = [[7; 50].as_slice(), &2u16.to_le_bytes(), &[1; 32], &[2; 32], &[8; 66]].concat();
        assert!(has_anchor(&shown, &[1; 32]));
        assert!(has_anchor(&shown, &[2; 32]));
        assert!(!has_anchor(&shown, &[7; 32]));
        assert!(!has_anchor(&shown, &[8; 32]));
        assert!(!has_anchor(&shown[..90], &[1; 32]));
    }
}
