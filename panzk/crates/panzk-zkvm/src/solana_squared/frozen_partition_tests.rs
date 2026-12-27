// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::solana_squared::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
use crate::solana_squared::partition_market::{Basis, Market as Claims, MarketKey, Move, Outcome};
use crate::solana_squared::shielded_note::receive;
use dreggference_wire::pool5::pool5_pk_prf;
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Wallet;

fn split() -> (Claims, [Owned; 2]) {
    let feed = Feed::Solana { chain: [5; 32], address: [6; 32], offset: 0 };
    let rule = Rule::Path(Path { feed, read: Read::Whole(Bits::word(0)), window: Window { start: 1, every: 1, count: 1 }, stat: Stat::Last });
    let k = MarketKey {
        basis: Basis::Waterfall { unit: 50, owed: vec![300] }, q: 100, rule, opens: 1, deadline: 10, epoch_slots: 3, hall: None,
    };
    let m = Claims::new(k, &INST, &NOTES, 0);
    let owner = |i: usize| {
        let sk = [i as u8 + 23; 32];
        (sk, Wallet::from_seed(&[i as u8 + 88; 32], &pool5_pk_prf(&sk)))
    };
    let s = m.splitting(40_000, |i| { let w = owner(i).1; w.address(&w.index(&[i as u8; 8])) }, &[8; 32]).unwrap();
    let notes = std::array::from_fn(|i| { let (sk, w) = owner(i); receive(&w, &sk, &s.records)[0].1 });
    let proof = Box::new(s.prove(BinZkProfile::Everyday80, [7; 32]).unwrap());
    let action = Move::Split { sets: 40_000, notes: s.records, proof, nonce: 1, opening: Opening { exits: vec![], keys: vec![NOTES] }, with: vec![] };
    (m.leg(action, 4).unwrap().after, notes)
}

fn snapshot(m: &Claims) -> (Hash, Vec<u8>) {
    let rec = [NOTES, short(&m.key.digest()), [5, 3, 0, 0], ZERO, short(&m.state.commitment()), [1, 4_000_000, 0, 0]];
    let accounts = lone(digit(&place(&NOTES), 0), chain_from(ZERO, &rec));
    let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
    let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
    (bytes(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]])), blocks.iter().flat_map(|w| w.to_le_bytes()).collect())
}

#[test]
fn partition_note_trace_and_recovery() {
    let (mut m, notes) = split();
    let (state, _) = snapshot(&m);
    for outcome in [None, Some(Outcome::Failure), Some(Outcome::Valid(200))] {
        m.state.outcome = outcome;
        let restored = Claims::from_bytes(m.key.clone(), &INST, &NOTES, &m.to_bytes()).unwrap();
        assert_eq!(m.state.commitment(), restored.state.commitment());
        let mut paid = [0; 2];
        for (i, o) in notes.iter().enumerate() {
            let (leg, amount, nf) = restored.frozen_claim(o).unwrap();
            assert_eq!(usize::from(leg), i);
            paid[i] = amount;
            let (path, root) = restored.opening(&o.note.commitment()).unwrap();
            let scope = restored.scope();
            let bind = hash32(b"solana-squared.frozen-claim/v1", &[&scope, &[8; 32], &state, &BOB, &amount.to_le_bytes()]);
            let (public, trace) = note_trace(o, i as u32, &path, &root, &scope, &nf, &bind);
            let checked = circuit(&NOTE);
            let w = kept(&NOTE, &trace);
            assert!(checked.lean_check(&public, &w));
            for at in [0, 4, 8, 12, 16, 17] {
                let mut other = public.clone();
                other[at] ^= 1;
                assert!(!checked.lean_check(&other, &w), "changed public word {at}");
            }
        }
        assert_eq!(paid, if outcome == Some(Outcome::Valid(200)) { [3_000_000, 1_000_000] } else { [2_000_000; 2] });
    }
}
