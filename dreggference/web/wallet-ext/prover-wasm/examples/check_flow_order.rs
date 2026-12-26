// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a keeper and three seats of the committee find in an order that a browser sent, with nothing of the wallet but the packet.
//!
//!   check_flow_order FILE...
//!
//! A file has a name and a value on each line, bytes in hex: `instance` (32 bytes), `account` (32), `venue`, `until`, `ciphertext`, `cap`, `flowAdmit`, `epochKey`, `base`, `step`,
//! `size`, `asset`, `spend` and `nullifier`. The market is that of `fixtures/flow.json`, whose key deal is made here again from its seed, so its seats can open the sum
//! of a batch: here a batch of this one order.
use std::collections::HashMap;

use dsig_binfield::BinZkProfile;
use solana2_prover::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, FlowAdmissionProof, verify_flow_admission};
use solana2_prover::flow_curve::{FLOW_TICKS, FlowKeyDeal, FlowOrderCiphertext, FlowSide, reconstruct_excess_demand, try_sum_flow_batch};
use solana2_prover::flow_keeper::{FlowLadder, KeeperFillCap};
use solana2_prover::shielded_note::{flow_order_binding, note_asset, scope};
use solana2_prover::shielded_spend::Spend;

/// The seed, seats, threshold and first batch of the market in `fixtures/flow.json` (`wallet-wasm/tests/wallet.rs`).
const DEAL: ([u8; 32], usize, usize, u64, usize) = ([0x33; 32], 4, 3, 0, 16);

fn un(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2) && s.is_ascii(), "not hex");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

fn main() {
    let deal = FlowKeyDeal::deal_seeded(DEAL.0, DEAL.1, DEAL.2, DEAL.3, DEAL.4).expect("the market's deal");
    for file in std::env::args().skip(1) {
        let text = std::fs::read_to_string(&file).expect("the packet");
        let of: HashMap<&str, &str> = text.lines().filter_map(|l| l.split_once(' ')).collect();
        let bytes = |k: &str| un(of[k]);
        let word = |k: &str| -> [u8; 32] { bytes(k).try_into().expect("32 bytes") };
        let number = |k: &str| -> u64 { of[k].parse().expect("a number") };
        let root = |b: [u8; 32]| -> [u64; 4] { std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())) };

        assert_eq!(bytes("epochKey"), deal.epoch_key.to_bytes(), "the order is encrypted under the pinned market's key");
        let (wire, spend_wire, until, venue) = (bytes("ciphertext"), bytes("spend"), number("until"), word("venue"));
        let at = scope(&root(word("instance")), &root(word("account")));
        let ct = FlowOrderCiphertext::from_bytes(&wire).expect("a ciphertext");
        let cap = KeeperFillCap::from_bytes(&bytes("cap")).expect("a capability");
        let spend = Spend::from_bytes(&spend_wire).expect("a spend");

        // The escrow: named by the ciphertext, made by the spend, opened by the capability, and enough for the order at any price up to its limit.
        let ladder = FlowLadder { base: number("base"), step: number("step"), size: number("size") };
        cap.funded(&ladder).expect("the escrow pays for the order");
        assert_eq!((ct.venue_id, cap.venue_id), (venue, venue));
        assert_eq!((ct.escrow_note_cm, spend.made[0]), (cap.escrow(&note_asset(0), &note_asset(number("asset"))).commitment(), ct.escrow_note_cm));
        assert_eq!(spend.nullifiers[0], word("nullifier"));

        // The proof, of this ciphertext in this market until this slot, and of no other.
        let (profile, holds) = (BinZkProfile::Everyday80, |s: &Spend, until: u64, wire: &[u8]| s.check(&at, 0, &flow_order_binding(&at, &venue, until, wire), BinZkProfile::Everyday80).is_ok());
        let began = std::time::Instant::now();
        spend.check(&at, 0, &flow_order_binding(&at, &venue, until, &wire), profile).expect("the spend's proof");
        let admit = FlowAdmissionProof::from_bytes(&bytes("flowAdmit")).expect("order admission");
        let statement = AdmitStatement { venue, ladder, money: note_asset(0), goods: note_asset(number("asset")), most: FLOW_ADMIT_MAX_LOTS };
        verify_flow_admission(&statement, &ct.escrow_note_cm, &deal.epoch_key, &ct, &admit, profile).expect("admitted ciphertext");
        assert_eq!(spend.made[2], admit.fee_cm, "the third spend output funds the admitted fee");
        let checked = began.elapsed();
        assert!(!holds(&spend, until + 1, &wire), "another expiry");
        let mut refused = 1;
        for i in [8, 40, 72, wire.len() / 2, wire.len() - 1] {
            let mut other = wire.clone();
            other[i] ^= 1;
            assert!(!holds(&spend, until, &other), "byte {i} of the ciphertext");
            refused += 1;
        }
        for k in 0..16 {
            let i = spend_wire.len() * k / 16 + 5;
            let mut other = spend_wire.clone();
            other[i] ^= 1;
            assert!(!Spend::from_bytes(&other).is_some_and(|s| holds(&s, until, &wire)), "byte {i} of the spend");
            refused += 1;
        }

        // Three of the four seats open the sum of the batch: the order's lots at every price that it takes, and none at the others.
        let batch = try_sum_flow_batch(venue, std::slice::from_ref(&ct)).expect("a batch");
        let sequence = DEAL.3;
        // Each file is its own epoch: a seat opens one sum a sequence.
        let seats = FlowKeyDeal::deal_seeded(DEAL.0, DEAL.1, DEAL.2, DEAL.3, DEAL.4).expect("the deal").seat_secrets;
        let shares: Vec<_> = seats[..DEAL.2].iter().map(|s| s.partial_decrypt(&batch, sequence).expect("a share")).collect();
        let opened = reconstruct_excess_demand(&deal.epoch_key, &batch, sequence, &shares).expect("the sum opens");
        let (spec, mut ticks) = (cap.spec, 0);
        for t in 0..FLOW_TICKS {
            let takes = match spec.side { FlowSide::Buy => t <= spec.limit_tick as usize, FlowSide::Sell => t >= spec.limit_tick as usize };
            let lots = if takes { spec.lot_qty } else { 0 };
            let want = match spec.side { FlowSide::Buy => (lots, 0), FlowSide::Sell => (0, lots) };
            assert_eq!((opened.buy_demand_by_tick[t], opened.sell_supply_by_tick[t]), want, "tick {t}");
            ticks += 1;
        }
        println!("{{\"side\":\"{:?}\",\"lots\":{},\"limitTick\":{},\"ticks\":{ticks},\"refused\":{refused},\"spendBytes\":{},\"ciphertextBytes\":{},\"checkMs\":{:.1}}}",
            spec.side, spec.lot_qty, spec.limit_tick, spend_wire.len(), wire.len(), checked.as_secs_f64() * 1e3);
    }
}
