// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::solana_squared::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
use crate::solana_squared::partition_market::{Basis, ClaimExit, Market as Claims, MarketKey, Move, Outcome};
use crate::solana_squared::shielded_note::receive;
use dreggference_wire::pool5::pool5_pk_prf;
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Wallet;
use dsig_solana_wire::escape_item::{COUNT_SEED, SHARE_SEED};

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

/// Use the emitted programs including the slab verifier. Try another recipient
/// before consuming the proof, then replay after payout, for each holder.
#[test]
fn partition_holders_leave_once() {
    let (unresolved, holders) = split();
    let pins = Pins { instance: INST, verifier: VERIFIER.to_bytes(), tier: 1 };
    for resolved in [false, true] {
        let m = if resolved { unresolved.leg(Move::Resolve { number: 200, shown: vec![] }, 8).unwrap().after } else { unresolved.clone() };
        let (state, record) = snapshot(&m);
        let mut c = Chain::new(&state, &pins);
        let (vault, me) = (c.vault.to_bytes(), c.me());
        let vk = c.seal(1, note_key());
        let count = Address::find_program_address(&[COUNT_SEED, &vault, &state, &bytes(&NOTES)], &PROGRAM).0;
        let mut total = 0;
        for (i, owner) in holders.iter().enumerate() {
            let to = [BOB, EVE][i];
            let x = m.escape_claim(owner, &to, &vault, &state, &record, 1, [12 + i as u8; 32]).unwrap();
            let id = x.item.item.id();
            let amount = x.item.amount;
            assert_eq!(amount, if resolved { [3_000_000, 1_000_000][i] } else { 2_000_000 });
            let share = Address::find_program_address(&[SHARE_SEED, &vault, &state, &id], &PROGRAM).0;
            let stage = c.check(vk, note_key(), &x.item.proof);
            let begin = |c: &mut Chain, x: &ClaimExit, change: Option<usize>| {
                c.salt += 1;
                let run = c.run_at(c.salt);
                let mut data = x.data(c.salt, &vault, &state, 3, &pins, &[&[0][..], &x.opening].concat());
                if let Some(at) = change { data[at] ^= 1; }
                c.send(PROGRAM, vec![signer(me), rw(run), ro(Address::default())], &data)?;
                for piece in &x.items {
                    c.send(PROGRAM, vec![signer(me), rw(run)], &[&[ITEMS, 0][..], piece].concat())?;
                }
                Ok::<_, Option<u32>>(run)
            };
            let certify = |c: &mut Chain, run, stage| c.send(PROGRAM,
                vec![signer(me), rw(run), ro(VERIFIER), rw(stage), ro(c.vault), ro(Address::default()), rw(share), rw(count)], &[CERTIFY]);
            assert_eq!(begin(&mut c, &x, Some(250)), Err(Some(1368)), "another payout");
            assert!(begin(&mut c, &x, Some(42)).is_err(), "another settled root");
            for (at, code) in [(218, 1254), (10, 1350)] {
                let other = begin(&mut c, &x, Some(at)).unwrap();
                assert_eq!(certify(&mut c, other, stage), Err(Some(code)));
                c.close(other).unwrap();
            }
            assert!(c.data(&share).is_empty());
            let run = begin(&mut c, &x, None).unwrap();
            certify(&mut c, run, stage).unwrap();
            let expected = x.item.statement(&vault, &state).to_verified_receipt(&pins.circuit_id(), stage.as_array(), &x.item.proof.statements_root, me.as_array());
            assert_eq!(&c.data(&run)[..v::VERIFIED_RECEIPT_V3_MIN_LEN], &expected);
            total += amount;
            assert_eq!(&c.data(&count)[8..16], &total.to_le_bytes());
            // Lose one receipt before presenting it to the vault. A new proof
            // stage can replace it without using up the second holder's room.
            let run = if i == 0 && resolved {
                c.close(run).unwrap();
                let stage = c.check(vk, note_key(), &x.item.proof);
                let again = begin(&mut c, &x, None).unwrap();
                certify(&mut c, again, stage).unwrap();
                assert_eq!(&c.data(&count)[8..16], &total.to_le_bytes());
                again
            } else { run };
            c.svm.warp_to_slot(100 + WIND + 1 + i as u64);
            let before = c.lamports(&to);
            assert!(c.escape(run, &id, &[0xD4; 32]).is_err());
            c.escape(run, &id, &to).unwrap();
            assert!(c.escape(run, &id, &to).is_err());
            assert_eq!(c.lamports(&to) - before, amount);
            c.close(run).unwrap();
        }
        assert_eq!(total, 4_000_000);
    }
}
