// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state that members sign is over what the lock opened, as it is spelled. So they sign one form of it alone, and nothing that no
//! code reads: whoever opens a batch could else show each of them another state under one header, and no quorum would sign either.
use super::*;
use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::flow_settle::Terms as SettleTerms;
use panzk_zkvm::solana_squared::shielded_note::flow_settle_binding;

struct Cleared {
    _dir: tempfile::TempDir,
    t: Two,
    /// Before the batch, and the batch.
    before: DeskState,
    public: PublicPart,
    /// The orders as their owners sent them.
    sent: Vec<MempoolAction>,
}

/// Two orders at these ticks: the first buys five lots, the second sells four, which leaves a rest for the pool.
fn two_orders(ticks: [u64; 2], spelled: impl Fn(&mut MempoolAction)) -> Cleared {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &made.manifest;
    let mut t = Two::proof(m, dir.path());
    t.sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let pool = t.member.pool.clone().unwrap();
    assert!(pool.shielded.on_l1());
    t.batch(&[(pool.faucet, 1 << 46), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut who = [Trader::new(0), Trader::new(1)];
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    let (before, until) = (t.state.clone(), t.state.tip.slot + 3);
    let mut orders = vec![];
    for (i, (side, lots)) in [(FlowSide::Buy, 5), (FlowSide::Sell, 4)].into_iter().enumerate() {
        let amount = lots * pool.ladder.collateral(side, ticks[i] as u8).unwrap();
        let mut a = who[i].offer_with(&t, i == 1, amount, ticks[i], until, FlowOrderCrowd::TradeNow).0;
        spelled(&mut a);
        orders.push(a);
    }
    // `Two::batch` has the batch made by the member as well, and again from its script.
    t.batch(&[], orders.clone(), &[]);
    let public = t.last.take().unwrap();
    Cleared { _dir: dir, t, before, public, sent: orders }
}

impl Cleared {
    fn made(&mut self) -> Assembled {
        assemble(&mut self.t.member, &self.before, &self.public, &[], false).unwrap()
    }
}

fn spelled(s: String) -> HexBytes {
    serde_json::from_value(s.into()).unwrap()
}

#[test]
fn a_payment_has_one_form() {
    let mut f = two_orders([80, 50], |_| ());
    let good = f.public.flow_paid_hex.clone().expect("the orders are paid");
    crate::inputs::one_form(&f.public).unwrap();
    let a = f.made();
    a.pays_as_opened(&f.public).unwrap();
    assert!(a.flow_used);
    // Other spellings of it, and one with other crossings of the same difference, which a producer can prove.
    let raw = good.trimmed().unwrap().to_vec();
    // As a producer would prove it: seven grains more both ways.
    let mut padded = FlowPaid::from_bytes(&raw).unwrap();
    let pool = f.t.member.pool.clone().unwrap();
    let caps: Vec<KeeperFillCap> = f.sent.iter().map(|a| {
        let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(c), .. } = a else { panic!() };
        KeeperFillCap::from_bytes(&hex::decode(c).unwrap()).unwrap()
    }).collect();
    let [into, out] = padded.runs[0].0.map(|n| n + 7);
    let terms = SettleTerms { venue: address_of(&pool.pool), money: amm::note_asset(NATIVE), goods: amm::note_asset(pool.shielded.asset), clear: padded.clear, into, out };
    let bound = flow_settle_binding(&f.before.notes.as_ref().unwrap().scope());
    (padded.runs[0].0, padded.runs[0].1) = ([into, out], terms.prove_for(&caps, &bound, f.t.member.profile(), [5; 32], true).unwrap().1);
    let word = hex::encode(&raw);
    let others = [
        (padded.to_bytes().into(), "at once"),
        (spelled(format!(" {word}")), "not spelled"),
        (spelled(format!("{word} ")), "not spelled"),
        (spelled(word.to_uppercase()), "not spelled"),
    ];
    for (other, why) in others {
        f.public.flow_paid_hex = Some(other);
        let b = f.made();
        // It pays, and by the header it is the same batch.
        assert!(b.flow_used && !b.flow_owed && a.header == b.header, "{:?}", b.results);
        b.pays_as_opened(&f.public).unwrap();
        assert!(crate::inputs::one_form(&f.public).unwrap_err().contains(why));
    }
    // Envelopes are opened by the same rule, and shares are of a sum.
    f.public.flow_paid_hex = Some(good);
    f.public.opened_ggm_hex = vec![spelled("AB".into())];
    assert!(crate::inputs::one_form(&f.public).unwrap_err().contains("not spelled"));
    f.public.opened_ggm_hex = vec![spelled("ab".into())];
    crate::inputs::one_form(&f.public).unwrap();
    f.public.flow_items.clear();
    assert!(crate::inputs::one_form(&f.public).unwrap_err().contains("sums no orders"));
}

/// Orders that meet nobody, and orders that would meet and that the pool does not pay for: the sum is open and nobody is paid.
#[test]
fn a_payment_that_nothing_reads_is_signed_by_nobody() {
    for small in [false, true] {
        let mut f = two_orders(if small { [80, 50] } else { [20, 100] }, |_| ());
        assert!(!f.public.flow_items.is_empty());
        if small {
            let pool = f.before.pool.as_mut().unwrap();
            (pool.lamports, pool.tokens) = (1, 1);
        }
        f.public.flow_paid_hex = None;
        let plain = f.made();
        plain.pays_as_opened(&f.public).unwrap();
        for junk in [vec![1], vec![0; 64]] {
            f.public.flow_paid_hex = Some(junk.into());
            crate::inputs::one_form(&f.public).unwrap();
            let other = f.made();
            assert_eq!(plain.header, other.header);
            assert!(!other.flow_used && other.pays_as_opened(&f.public).unwrap_err().contains("pays nobody"));
        }
    }
}

/// An order that was paid while it was spelled in capitals is of the ledger's history: it is taken, paid and made again as it was.
/// One with a space never could be paid, and is not admitted.
#[test]
fn old_spellings_of_paid_orders_are_made_again() {
    let mut f = two_orders([80, 50], |a| {
        let MempoolAction::FlowCurveOrder { spend_wire_hex, flow_ciphertext_wire_hex, .. } = a else { panic!() };
        *spend_wire_hex = spend_wire_hex.to_uppercase();
        *flow_ciphertext_wire_hex = flow_ciphertext_wire_hex.to_uppercase();
    });
    assert!(f.public.flow_paid_hex.is_some());
    let a = f.made();
    a.pays_as_opened(&f.public).unwrap();
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    let order: PublicItem = f.sent[0].clone().into();
    let spaces: [fn(&mut String); 2] = [|s| s.push(' '), |s| s.insert(0, ' ')];
    for how in spaces {
        for at in 0..2 {
            let mut item = order.clone();
            let MempoolAction::FlowCurveOrder { spend_wire_hex, flow_ciphertext_wire_hex, .. } = &mut item.action else { panic!() };
            how([spend_wire_hex, flow_ciphertext_wire_hex][at]);
            let mut draft = Draft::new(&mut f.t.sequencer, &f.before, &[]).unwrap();
            // A space in front moves the escrow that the spend names, so its keeper's opening is of another order.
            let why = draft.offer(&mut f.t.sequencer, item).unwrap_err();
            assert!(why.contains(["spend_wire_hex", "flow_ciphertext_wire_hex"][at]) || at == 0 && why.contains("of another order"), "{why}");
        }
    }
    let mut draft = Draft::new(&mut f.t.sequencer, &f.before, &[]).unwrap();
    draft.offer(&mut f.t.sequencer, order).unwrap();
}
