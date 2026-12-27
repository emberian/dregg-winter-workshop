// SPDX-License-Identifier: AGPL-3.0-or-later
//! The market key and state are opened on the emitted program. Full proofs and
//! actual payments are in panzk-zkvm's frozen_partition_tests.
use super::*;
use item::partition::{Claim, opening};

fn price(kind: u8, terms: &[u64], q: u64, outcome: [u64; 2], leg: u8, price: u64) {
    let spend = [6; 50];
    let splits = [[7; 50]; 4];
    let key = [&[kind][..], &le(&[terms.len() as u64]), &le(terms), &le(&[q, 1, 5, 3]), &[8; 16]].concat();
    let view = [9; 32];
    let numbers: [u8; 24] = le(&[1, outcome[0], outcome[1]]).try_into().unwrap();
    let hall = [11; 57];
    let vk = short(digest50_framed(b"solana-squared.vk.partition/v4", &[&spend, splits.as_flattened(), &key]));
    let cm = short(digest50_framed(b"solana-squared.partition/v2", &[&view, &numbers, &hall]));
    let mut n = Net::frozen(&[keyed(vk, 5, cm)]);
    let shown = opening(&n.opened[0], &view, &numbers, &spend, &splits, &key, &hall);
    let me = n.payer.pubkey();
    let mut run = |amount, change: Option<usize>| {
        n.salt += 1;
        let at = Address::find_program_address(&[b"SSQESRUN", me.as_ref(), &n.salt.to_le_bytes()], &PROGRAM).0;
        let mut payload = shown.clone();
        if let Some(i) = change { payload[i] ^= 1; }
        let claim = Claim { leg, vault: n.vault.as_array(), state: &n.root, inbox: INBOX, pins: &pins(), to: TO.as_array(),
            lamports: amount, nullifier: &[5; 32], anchor: &[3; 32], units: 3 };
        let data = claim.data(n.salt, &[&[0][..], &payload].concat());
        n.send(vec![], PROGRAM, vec![signer(me), rw(at), ro(SYSTEM)], data, &[])?;
        let opened = n.data(&at);
        assert_eq!(&opened[456..464], &amount.to_le_bytes());
        assert_eq!(&opened[328..360], &view);
        assert_eq!(&opened[544..576], &[5; 32]);
        assert_eq!(opened[615], 1);
        Ok::<_, Option<u32>>(())
    };
    run(3 * price, None).unwrap_or_else(|e| panic!("basis {kind} leg {leg} price {price}: {e:?}"));
    assert_eq!(run(3 * price + 1, None), Err(Some(1368)));
    assert_eq!(run(3 * price, Some(shown.len() - 1)), Err(Some(1365)));
    assert_eq!(run(3 * price, Some(shown.len() - hall.len() - key.len())), Err(Some(1364)));
}

#[test]
fn partition_basis_uses_the_committed_outcome_and_key() {
    // Threshold ties, partial tranches, ceil division and both ways a price can be missing.
    price(0, &[10, 20], 101, [1, 10], 1, 101);
    price(1, &[12, 70], 101, [1, 45], 1, 33);
    price(2, &[50, 300], 100, [1, 201], 0, 75);
    price(2, &[50, 300], 100, [1, 200], 1, 25);
    price(4, &[], 101, [1, 0], 0, 101);
    price(4, &[], 101, [0, 0], 0, 50);
    price(4, &[], 101, [2, 0], 1, 51);
    // Highest leg and the larger knot buffer in the emitted escape program.
    let knots = [1u64, 1, 0].into_iter().chain(0..=63).chain([63]).collect::<Vec<_>>();
    price(5, &knots, 101, [1, 63], 63, 101);
    price(0, &(1..=63).collect::<Vec<_>>(), 101, [2, 0], 63, 2);
    // The middle quadratic bump has 3/4 of the mass, also with a >64-bit denominator.
    price(3, &[4, 10, 2], 1000, [1, 25], 3, 750);
    price(3, &[4, 10_000_000_000, 2], 1000, [1, 25_000_000_000], 3, 750);
    // Clamped linear knots: round down to step 5, then use the last span at the upper end.
    price(5, &[5, 1, 0, 0, 10, 20, 20], 101, [1, 7], 1, 51);
    price(5, &[5, 1, 0, 0, 10, 20, 20], 101, [1, 20], 2, 101);
}
