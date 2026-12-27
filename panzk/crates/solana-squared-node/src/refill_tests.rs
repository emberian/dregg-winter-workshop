// SPDX-License-Identifier: AGPL-3.0-or-later
//! What is paid when money is short, and that no more is paid than a day may take, on a LiteSVM.

use super::*;
use crate::bill::Bill;
use crate::l1::tests::{net, opened};
use crate::l1::L1Adapter as _;

const SOL: u64 = 1_000_000_000;

fn one(has: u64, daily: u64) -> Settler {
    Settler { name: String::new(), to: Pubkey::new_from_array([1; 32]), has, lent: 3 * SOL, fees: 2 * daily, daily }
}

#[test]
fn short_money_first_makes_the_most_of_them_work() {
    // Work begins at 3.25 SOL for each, and a full purse has 5.
    let all = [one(5 * SOL, SOL), one(SOL, SOL), one(3 * SOL, SOL), one(4 * SOL, SOL)];
    let quarter = SOL / 4;
    // Enough for all: each is full.
    assert_eq!(plan(&all, 100 * SOL), [0, 4 * SOL, 2 * SOL, SOL]);
    // For one that has stopped: the one that lacks least. The other would get a part of the rent, which settles nothing.
    assert_eq!(plan(&all, quarter + FEE), [0, 0, quarter, 0]);
    assert_eq!(plan(&all, quarter + FEE - 1), [0, 0, 0, quarter - 1], "nobody can be made to work, so one that works goes on longer");
    // What is left goes to those who work, the shortest first, and never to the one that does not.
    assert_eq!(plan(&all, 2 * SOL + FEE), [0, 0, 2 * SOL, 0]);
    assert_eq!(plan(&all, 2 * SOL + quarter + 2 * FEE), [0, 0, 2 * SOL, quarter]);
    // Both work, and nothing is left.
    assert_eq!(plan(&all, 2 * SOL + 2 * quarter + 2 * FEE), [0, 2 * SOL + quarter, quarter, 0]);
    assert_eq!(plan(&all, 0), [0; 4]);
    // Not worth a transaction.
    assert_eq!(plan(&[one(5 * SOL - LEAST + 1, SOL)], SOL), [0]);
    for can in (0..20 * SOL).step_by(77_777_777) {
        let p = plan(&all, can);
        assert!(p.iter().map(|&n| if n > 0 { n + FEE } else { 0 }).sum::<u64>() <= can);
        assert!(p.iter().zip(&all).all(|(n, s)| s.has + n <= s.full()));
    }
}

#[test]
fn the_days_limit_goes_by_whole_lines() {
    let dir = tempfile::tempdir().unwrap();
    let f = dir.path().join("refilled.txt");
    let at = now();
    let a = Pubkey::new_from_array([7; 32]);
    std::fs::write(&f, format!("{} paid 50 {a}\n{} paid 7 {a}\n{} paid 5 {a}\n{} back 5 {a}\n{} told\n{at} paid 9", at - DAY, at - DAY + 9, at - 5, at - 4, at - 3)).unwrap();
    let l = Ledger::open(&f, at).unwrap();
    assert_eq!((l.left(10), l.left(3), l.told), (3, 0, Some(at - 3)), "older than a day, taken back, and never made");
    assert!(Ledger::open(&f, at).err().unwrap().contains("another refill"));
    drop(l);
    let mut l = Ledger::open(&f, at).unwrap();
    l.line(format_args!("paid 2 {a}")).unwrap();
    drop(l);
    assert_eq!(Ledger::open(&f, at).unwrap().left(10), 1);
    std::fs::write(&f, "garbage\n").unwrap();
    assert!(Ledger::open(&f, at).err().unwrap().contains("line 1"));
}

#[test]
fn it_fills_what_bootstrap_filled_and_stops_at_the_limit() {
    let n = net();
    let l = opened(&n);
    let dir = n.dir();
    let tmp = tempfile::tempdir().unwrap();
    let m = &NetworkManifest::load(dir.join("network.toml")).unwrap();
    let funder = Keypair::new();
    let key = tmp.path().join("funder.json");
    std::fs::write(&key, serde_json::to_vec(&funder.to_bytes().to_vec()).unwrap()).unwrap();
    let told = tmp.path().join("told");
    let o = |a_day: u64| Options {
        dir: dir.clone(), funder_key: key.clone(), most_lamports_a_day: a_day, leave_lamports: SOL, producer_hours: 18, ledger: Some(tmp.path().join("ledger")),
        tell: Some(format!("cat >> {}", told.display())), execute: true,
    };
    let does = |o: &Options| {
        let mut said = String::new();
        let r = refill(&l.rpc, m, o, &mut |line| said += &(line + "\n"));
        (said, r)
    };
    let look = || settlers(&l.rpc, m, &dir, 18).unwrap();
    // The number it brings them to is the bill's.
    let bill = Bill::for_hours(&l, m, &dir, None, 0, 0, 18).unwrap();
    for s in look() {
        let of = bill.purses.iter().find(|p| p.to == s.to).unwrap();
        let parts: u64 = of.parts.iter().filter(|p| p.what.contains("fees") || p.what == "lent to Solana while it settles a batch").map(|p| p.lamports).sum();
        assert_eq!(parts, s.full(), "{}", s.name);
    }
    let purse = |k: &str| look().into_iter().find(|s| s.name == k).unwrap();
    let has = |k: &Pubkey| l.balance(&k.to_bytes()).unwrap();
    // The test's own opening made every key rich. The prover has nothing.
    let k = load_solana_keypair(dir.join("keys/prover-0.key")).unwrap();
    let elsewhere = Pubkey::new_from_array([0x5E; 32]);
    let drain = || l.send(&[transfer(&k.pubkey(), &elsewhere, has(&k.pubkey()) - 5_000)], &[&k], UNITS).unwrap();
    drain();
    let prover = purse("prover 0");
    assert_eq!(prover.has, 0);
    let lacks = prover.full();

    // The funder is empty: nobody is paid, and somebody is told once.
    let e = does(&o(100 * SOL)).1.unwrap_err();
    assert!(e.contains("the funder is short") && e.contains(&funder.pubkey().to_string()), "{e}");
    does(&o(100 * SOL)).1.unwrap_err();
    let text = std::fs::read_to_string(&told).unwrap();
    assert_eq!(text.matches("is in trouble").count(), 1, "{text}");
    // The first line is what a phone shows, and names no address.
    assert!(!text.lines().next().unwrap().contains(&funder.pubkey().to_string()));

    // The day's limit is less than the prover lacks to work: it is left as it is.
    l.airdrop(&funder.pubkey().to_bytes(), 200 * SOL).unwrap();
    let e = does(&o(SOL)).1.unwrap_err();
    assert!(e.contains("today's limit") && e.contains("raise it, or pay by hand"), "{e}");
    assert_eq!(purse("prover 0").has, 0);

    // Whoever only looks pays nothing.
    let (said, r) = does(&Options { execute: false, ..o(100 * SOL) });
    assert!(r.is_ok() && said.contains("Nothing was paid") && purse("prover 0").has == 0, "{said}");

    let before = has(&funder.pubkey());
    let (said, r) = does(&o(100 * SOL));
    r.unwrap_or_else(|e| panic!("{e}\n{said}"));
    assert!(look().iter().all(|s| s.has + LEAST > s.full()), "{said}");
    assert!(purse("prover 0").has >= lacks);
    let paid = before - has(&funder.pubkey());
    let (said, r) = does(&o(100 * SOL));
    assert!(r.is_ok() && has(&funder.pubkey()) == before - paid, "a full purse gets nothing: {said}");

    // It is emptied again on the same day, and gets what the limit leaves.
    drain();
    let most = Ledger::open(&tmp.path().join("ledger"), now()).unwrap().paid as u64;
    assert!(most >= paid);
    let e = does(&o(most)).1.unwrap_err();
    assert!(e.contains("today's limit") && !e.contains("raise it") && purse("prover 0").has == 0, "{e}");
    does(&o(most + lacks + FEE)).1.unwrap();
    assert_eq!(purse("prover 0").has, lacks);

    // Whoever may replace the vault's program is on no machine that runs, and pays nobody from here.
    let loader = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
    let program = m.program_id().unwrap();
    let code = Pubkey::find_program_address(&[&program], &loader).0;
    let mut held = l.account(&code).unwrap().expect("the vault's program can be replaced here").data;
    held[12] = 1;
    held[13..45].copy_from_slice(funder.pubkey().as_ref());
    l.rpc.put(&code.to_bytes(), loader.as_array(), held).unwrap();
    drain();
    let before = has(&funder.pubkey());
    let e = does(&o(1_000 * SOL)).1.unwrap_err();
    assert!(e.contains("may replace the network's program") && has(&funder.pubkey()) == before && purse("prover 0").has == 0, "{e}");
}
