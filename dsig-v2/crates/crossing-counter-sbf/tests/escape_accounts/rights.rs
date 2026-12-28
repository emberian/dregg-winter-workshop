// SPDX-License-Identifier: AGPL-3.0-or-later
//! A signer takes a cover, with all three counts and a real custody receipt.
use super::*;
use dsig_solana_wire::escape_item::rights::{self, Request};
use dsig_solana_wire::ledger_run::home_of;
use dsig_solana_wire::places::element;
use dsig_solana_wire::wind_out::rights::{COVER, Quote, cell_vk};

fn inline(bytes: &[u8]) -> Vec<u8> {
    [&[0][..], bytes].concat()
}

#[test]
fn a_cover_pays_the_holder_once() {
    let cover = [41; 4];
    let issuer = short(digest50_framed(b"solana-squared.vk.bearer-cover/v1", &[]));
    let init = short(digest50_framed(b"solana-squared.polytope-escrow/v1", &[&wide(&cover), &HELD.to_le_bytes()]));
    let home = home_of(&issuer, None, &init, 0);
    let right = cell_vk(&home, 0);
    let tag = [5, 1, 0, 0];
    let word = |owner: Dg, n| {
        let [first, b, c, d] = owner;
        [home_of(&right, None, &[0, b, c, d], first), right, tag, ZERO, [n, b, c, d], ZERO]
    };
    let records = [
        [home, issuer, tag, ZERO, chain_from(ZERO, &[init, [1, 0, 0, 0]]), [1, HELD, 0, 0]],
        word(home, u64::MAX),
        [KEY, vk("solana-squared.vk.signer/v1", &[]), tag, ZERO, ZERO, ZERO],
        word(KEY, 1),
    ];
    let at = digit(&place(&right), 0);
    let (path, reg) = among(&[(at, element(&right))], at);
    let mut n = Net::at_state(registered_state(&records, reg));
    let issuer = [le(&[0, 1]), n.opened[0].clone(), n.opened[1].clone(), le(&[1]), le(path.as_flattened()), vec![COVER], le(&cover), le(&[HELD])].concat();
    let state = wide(&dg(&n.root));
    let q = Quote::read(&state, INBOX, &issuer).unwrap();
    assert_eq!(q.lamports, HELD);
    let (first, valuation) = rights::split(&n.root, INBOX, &issuer).unwrap();
    let (me, vault, root, p) = (n.payer.pubkey(), n.vault, n.root, pins());
    let find = |seeds: &[&[u8]]| Address::find_program_address(seeds, &PROGRAM).0;
    let id = rights::cell_id(&H, &right, &KEY);
    let share = find(&[item::SHARE_SEED, vault.as_ref(), &root, &id]);
    let counts = rights::counts(&H, &q, &KEY).map(|k| find(&[item::COUNT_SEED, vault.as_ref(), &root, &k]));
    let held = inline(&[&n.opened[2][..], &n.opened[3]].concat());
    let ask = Request { vault: vault.as_array(), root: &root, inbox: INBOX, pins: &p, to: TO.as_array(), lamports: HELD };
    for seq in 1..=3 {
        let run = find(&[ACCOUNT_SEED, me.as_ref(), &rights::run_salt(seq)]);
        let mut issue = ask.issue(seq, &inline(first));
        let accounts = vec![signer(me), rw(run), ro(SYSTEM), ro(SYSTEM)];
        if seq == 1 {
            issue[42] ^= 1;
            assert_eq!(n.send(vec![], PROGRAM, accounts.clone(), issue.clone(), &[]), Err(Some(341)));
            issue[42] ^= 1;
        }
        println!("open issuer: {}", n.send(vec![], PROGRAM, accounts, issue, &[]).unwrap());
        let price = |n: &mut Net, val: &[u8]| n.send(vec![], PROGRAM, vec![signer(me), rw(run), ro(SYSTEM)], rights::price(&inline(val)), &[]);
        let mut bad = valuation.to_vec();
        bad[8] ^= 1;
        assert_eq!(price(&mut n, &bad), Err(Some(1608)));
        println!("price: {}", price(&mut n, valuation).unwrap());
        let by = holder();
        let redeem = |n: &mut Net, by: &Keypair, data| {
            let mut a = vec![signer(me), rw(run), ro(SYSTEM), ro(SYSTEM), AccountMeta::new_readonly(by.pubkey(), true), ro(vault), rw(share)];
            a.extend(counts.map(rw));
            n.send(vec![], PROGRAM, a, data, &[by])
        };
        let data = ask.redeem(&id, None, &held);
        for off in [10, 42, 250, 282] {
            let mut other = data.clone();
            other[off] ^= 1;
            assert_eq!(redeem(&mut n, &by, other), Err(Some(1630)), "header {off}");
        }
        assert_eq!(redeem(&mut n, &Keypair::new_from_array([42; 32]), data.clone()), Err(Some(1632)));
        println!("receipt: {}", redeem(&mut n, &by, data).unwrap());
        for (key, expected) in counts.iter().zip([1, 1, HELD]) {
            assert_eq!(&n.data(key)[8..], &expected.to_le_bytes());
        }
        // Lose the first receipt, recover the same one, then try once more after payment.
        match seq {
            1 => (),
            2 => n.pays(run, &id, &TO, HELD),
            _ => assert_eq!(n.escape(run, &id, &TO), Err(Some(22))),
        }
        n.close(run);
    }
}
