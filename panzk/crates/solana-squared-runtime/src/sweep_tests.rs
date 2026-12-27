// SPDX-License-Identifier: AGPL-3.0-or-later
//! Purses emptied on a LiteSVM, whose vault is the network's own.

use super::*;
use crate::l1::tests::{net, opened};
use crate::l1::{InMemoryLiteSvmL1, LiteSvmRpcServer};

const TO: Pubkey = Pubkey::new_from_array([0x5E; 32]);

fn options(dir: &Path) -> Options {
    Options { dir: dir.into(), to: TO, execute: true, although_the_vault_owes: false, although_nodes_answer: false, rpc_url: None }
}

fn has(l: &InMemoryLiteSvmL1, k: &Pubkey) -> u64 {
    l.account(k).unwrap().map_or(0, |a| a.lamports)
}

/// What it says, and how it ends.
fn does(l: &InMemoryLiteSvmL1, o: &Options, up: &[&String]) -> (String, Result<(), String>) {
    let mut said = String::new();
    let r = sweep(l, o, up, &mut |line| said += &(line + "\n"));
    (said, r)
}

#[test]
fn it_empties_every_purse_and_says_each_signature() {
    let n = net();
    let l = opened(&n);
    let dir = n.dir();
    let mine: Vec<Pubkey> = keys_in(&dir.join("keys")).unwrap().0.iter().map(|k| k.1.pubkey()).collect();
    let key = |f: &str| load_solana_keypair(dir.join("keys").join(f)).unwrap().pubkey();
    l.airdrop(&key("prover-0.key").to_bytes(), 890_880).unwrap();
    l.airdrop(&key("faucet.key").to_bytes(), 1_250_000_001).unwrap();
    std::fs::write(dir.join("keys/user-somebody.key"), "?").unwrap();
    let before: Vec<u64> = mine.iter().map(|k| has(&l, k)).collect();
    // The accounts at the programs' addresses and at the token's are not for their keys to move.
    let not_theirs = ["program.key", "trampoline.key", "dregg-mint.key"].map(key);
    let (stay, full): (Vec<_>, Vec<_>) = mine.iter().zip(&before).filter(|b| *b.1 != 0).partition(|b| not_theirs.contains(b.0));
    assert!(stay.len() == not_theirs.len() && full.len() >= 5, "{stay:?} {full:?}");

    // Whoever only looks changes nothing.
    let (said, r) = does(&l, &Options { execute: false, ..options(&dir) }, &[]);
    r.unwrap();
    assert!(said.contains("nothing was sent") && said.contains("1249995001 would go") && said.contains("user-somebody.key"), "{said}");
    assert_eq!((mine.iter().map(|k| has(&l, k)).collect::<Vec<_>>(), has(&l, &TO)), (before.clone(), 0));

    let (said, r) = does(&l, &options(&dir), &[]);
    r.unwrap_or_else(|e| panic!("{e}\n{said}"));
    assert_eq!(said.lines().filter(|s| s.starts_with("sent ")).count(), full.len(), "{said}");
    assert!(said.lines().filter(|s| s.starts_with("sent ")).all(|s| bs58::decode(s.rsplit(' ').next().unwrap()).into_vec().unwrap().len() == 64), "{said}");
    assert!(full.iter().all(|b| l.account(b.0).unwrap().is_none_or(|a| a.lamports == 0)), "something stayed: {said}");
    assert!(stay.iter().all(|b| has(&l, b.0) == *b.1));
    assert_eq!(has(&l, &TO), full.iter().map(|b| b.1 - FEE).sum::<u64>());
    let (said, r) = does(&l, &options(&dir), &[]);
    assert!(r.is_ok() && !said.contains("sent "), "{said}");
}

#[test]
fn it_refuses_while_the_purses_are_needed() {
    let n = net();
    let l = opened(&n);
    let dir = n.dir();
    let payer = load_solana_keypair(dir.join("keys/payer.key")).unwrap().pubkey();
    let refused = |o: &Options, up: &[&String], why: &str| {
        let before = has(&l, &payer);
        let (said, r) = does(&l, o, up);
        let e = r.expect_err(&said);
        assert!(e.contains(why), "{why:?} is not in {e:?}");
        assert_eq!((has(&l, &payer), has(&l, &TO)), (before, 0), "{why}");
    };
    // The wrong places for it: a key of the network's, a program, the vault, and one that is not there yet for a purse that cannot make it.
    refused(&Options { to: payer, ..options(&dir) }, &[], "the network's own key payer.key");
    refused(&Options { to: load_solana_keypair(dir.join("keys/program.key")).unwrap().pubkey(), ..options(&dir) }, &[], "the network's own key program.key");
    refused(&Options { to: l.vault(), ..options(&dir) }, &[], "a program or a program's account");
    let node = "http://127.0.0.1:18901".to_string();
    refused(&options(&dir), &[&node], "something answers at http://127.0.0.1:18901");

    l.deposit(3_000_000, &panzk_zkvm::solana_squared::step::wide(&panzk_zkvm::solana_squared::step::claims::key_of(&[7; 32])), None).unwrap();
    refused(&options(&dir), &[], "holds 3000000 lamports beyond its rent and has 1 entries");
    refused(&Options { although_the_vault_owes: true, ..options(&dir) }, &[&node], "something answers");
    refused(&Options { although_nodes_answer: true, ..options(&dir) }, &[&node], "--although-the-vault-owes");
    // Whoever looks hears of both.
    let (said, r) = does(&l, &Options { execute: false, ..options(&dir) }, &[&node]);
    assert!(r.is_ok() && said.matches("--execute would refuse").count() == 2, "{said}");

    let vault = has(&l, &l.vault());
    let (said, r) = does(&l, &Options { although_the_vault_owes: true, although_nodes_answer: true, ..options(&dir) }, &[&node]);
    r.unwrap_or_else(|e| panic!("{e}\n{said}"));
    assert_eq!((has(&l, &payer), has(&l, &l.vault())), (0, vault), "the vault keeps what it owes");
}

/// The command over Solana's JSON-RPC, with a node's address at which something answers and then nothing does.
#[test]
fn the_command_asks_the_nodes_and_solana() {
    let n = net();
    let l = opened(&n);
    let dir = n.dir();
    let server = LiteSvmRpcServer::spawn(&l, "127.0.0.1:0").unwrap();
    let o = Options { rpc_url: Some(server.url.clone()), ..options(&dir) };
    // The RPC server stands for a node: it answers `/health`.
    let at = server.url.trim_start_matches("http://");
    std::fs::write(dir.join("prover-9.toml"), format!("role = \"prover\"\nbind_addr = \"{at}\"\n")).unwrap();
    let e = run(&o).unwrap_err();
    assert!(e.contains(&format!("something answers at {}", server.url)), "{e}");
    assert_eq!(has(&l, &TO), 0);
    // A front's address is no node's.
    std::fs::write(dir.join("prover-9.toml"), format!("bind_addr = \"{at}\"\n")).unwrap();
    run(&o).unwrap();
    assert!(has(&l, &TO) > 0);
}
