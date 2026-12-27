// SPDX-License-Identifier: AGPL-3.0-or-later
//! One node is away and the site is not: four producers and a light client behind a front that knows them all, while somebody pays. In one test the first producer is killed with a payment in its hands, in
//! the other the light client is, and each comes back. Every look is answered, no answer shows less than one before, nobody is told that a payment was refused which ran, and each payment runs once.
//!
//! Beside it stands a front that knows the light client alone: while that one is away it answers nothing.

use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};

use solana_squared_node::core::MAY_HAVE_RUN;

use super::*;

const PAID: u64 = 1_000_000;

struct Front {
    process: Child,
    url: String,
}

impl Drop for Front {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

impl Front {
    fn of(node: &str, others: &[String], dir: &Path) -> Front {
        std::fs::create_dir_all(dir.join("web")).unwrap();
        std::fs::write(dir.join("web/index.html"), "<!doctype html>").unwrap();
        let at = format!("127.0.0.1:{}", free_ports());
        let says = format!("bind_addr = {at:?}\nweb_root = {:?}\nnode = {node:?}\nothers = {others:?}\n[limits]\nlooks = 100000\nactions = 100000\nall_actions = 100000\n", dir.join("web"));
        std::fs::write(dir.join("front.toml"), says).unwrap();
        let process = Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(["front", "--config"]).arg(dir.join("front.toml")).stdout(Stdio::null()).spawn().unwrap();
        let f = Front { process, url: format!("http://{at}/node") };
        until("the front", || ureq::get(&format!("{}/health", f.url)).call().ok().map(drop));
        f
    }
}

/// Somebody who looks at the state all the while: each answer has to be one, soon, and of no fewer batches than the last.
fn watches(url: &str, stop: &AtomicBool) -> (u64, Duration) {
    let (mut most, mut longest, mut looks) = (0, Duration::ZERO, 0);
    while !stop.load(Ordering::Relaxed) {
        let begun = Instant::now();
        let v = ask("GET", &format!("{url}/state"), None).unwrap_or_else(|e| panic!("a look after {looks} others, which showed {most} batches: {e}"));
        let has = num(&v["batches"]);
        assert!(has >= most, "{has} batches, and somebody was shown {most}");
        (most, longest, looks) = (has, longest.max(begun.elapsed()), looks + 1);
        std::thread::sleep(Duration::from_millis(100));
    }
    (looks, longest)
}

/// Somebody who pays `PAID` with each payment, by its number, at a nonce of its own: signed as often as it takes, and done when the account shows it.
struct Payer<'a> {
    n: &'a Net,
    front: &'a Front,
    /// A front that knows the light client alone.
    alone: &'a Front,
    alice: &'a SigningKey,
    bob: &'a SigningKey,
    first: u64,
    begun: Instant,
}

impl Payer<'_> {
    fn has(&self, k: &SigningKey) -> Value {
        ask("GET", &format!("{}/light/account/{}", self.n.gateway, hex_of(&account_of(k))), None).unwrap()
    }

    /// A signature of an ordinary key is good in one slot. Whoever signs again does so at the nonce of the first: of all of them one runs.
    fn signed(&self, number: u64) -> Value {
        let slot = num(&ask("GET", &format!("{}/next", self.n.gateway), None).unwrap()["slot"]);
        serde_json::to_value(self.n.transfer([number, 0xf07, 0, 0], self.alice, To::Account(self.bob), PAID, Some(self.first + number), slot)).unwrap()
    }

    fn pays(&self, number: u64) {
        let (from, mut heard) = (Instant::now(), String::new());
        until("a payment", || {
            if num(&self.has(self.alice)["nonce"]) > self.first + number {
                return Some(());
            }
            // Certified is later than answered: until then a copy that comes after the one that ran is refused.
            if let Err(e) = self.n.post("/submit", &self.signed(number)) {
                assert!(!e.contains("no node behind"), "{e}");
                if e != heard {
                    println!("  payment {number}: {e}");
                    heard = e;
                }
            }
            std::thread::sleep(Duration::from_millis(500));
            None
        });
        println!("{:.1?}: payment {number}, after {:.1?}", self.begun.elapsed(), from.elapsed());
    }
}

/// Four producers and the rest, with both fronts and an account that has something. `breaks` has a node away and says how many payments were made, while somebody looks at the state.
fn while_somebody_looks(breaks: impl Fn(&Payer) -> u64) {
    let dir = tempfile::Builder::new().prefix("solana-squared-net-").tempdir().unwrap();
    let done = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
        .args(["localnet", "up", "--profile", "samasika", "--provers", "1", "--no-agent", "--base-port", &super::block(32_000, 8, 96, &["127.0.0.1"]).to_string()])
        .arg("--dir")
        .arg(dir.path())
        .arg("--program")
        .arg(vault_program())
        .output()
        .unwrap();
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
    let (mut n, mine) = (Net::of(LocalnetHandle::open(dir.path()).unwrap(), dir), tempfile::tempdir().unwrap());
    let producers: Vec<String> = n.m().producers.as_ref().unwrap().list.iter().map(|p| p.endpoint.trim_end_matches('/').to_string()).collect();
    assert_eq!((producers.len(), &producers[0]), (4, &n.sequencer));
    let (alone, front) = (Front::of(&n.gateway, &[], &mine.path().join("alone")), Front::of(&n.gateway, &producers, &mine.path().join("all")));
    // From here on everybody here is a visitor.
    n.gateway = front.url.clone();

    let (alice, bob) = (user(1), user(2));
    let has = |k: &SigningKey| ask("GET", &format!("{}/light/account/{}", n.gateway, hex_of(&account_of(k))), None).unwrap();
    for k in [&alice, &bob] {
        let create = MempoolAction::CreateAccount { vk: vk_of(&VkDesc::Signer(addr(k))), commitment: COMMITMENT, number: 0, signer_pubkey_hex: Some(hex::encode(addr(k))) };
        let create = serde_json::to_value(create).unwrap();
        until("an account", || {
            if has(k).is_null() {
                let _ = n.post("/submit", &create);
                std::thread::sleep(Duration::from_millis(500));
            }
            (!has(k).is_null()).then_some(())
        });
    }
    n.l1.deposit(50_000_000, &solana_key(&address_of(&account_of(&alice))), None).unwrap();
    until("the deposit", || (num(&has(&alice)["lamports"]) == 50_000_000).then_some(()));
    let p = Payer { n: &n, front: &front, alone: &alone, alice: &alice, bob: &bob, first: num(&has(&alice)["nonce"]), begun: Instant::now() };
    // It stops when this ends, also by a failure.
    struct Ends<'a>(&'a AtomicBool);
    impl Drop for Ends<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }
    let stop = AtomicBool::new(false);
    let made = std::thread::scope(|s| {
        let looks = s.spawn(|| watches(&front.url, &stop));
        let made = {
            let _ends = Ends(&stop);
            breaks(&p)
        };
        let (looks, longest) = looks.join().unwrap();
        println!("{looks} looks, and the longest took {longest:.1?}");
        assert!(longest < Duration::from_secs(10), "somebody waited {longest:.1?} to see the state");
        made
    });
    let (a, b) = (has(&alice), has(&bob));
    assert_eq!((num(&a["nonce"]), num(&b["lamports"]), num(&a["lamports"])), (p.first + made, made * PAID, 50_000_000 - made * PAID), "each payment ran once");
}

#[test]
fn the_first_producer_is_away_and_the_site_is_not() {
    while_somebody_looks(|p| {
        let (body, url) = (p.signed(0), format!("{}/submit", p.front.url));
        std::thread::scope(|s| {
            let sent = s.spawn(move || (Instant::now(), ask("POST", &url, Some(&body))));
            std::thread::sleep(Duration::from_millis(150));
            p.n.of.kill("sequencer").unwrap();
            let (at, answer) = sent.join().unwrap();
            println!("the first producer is away, and the payment that it had was answered after {:.1?}: {answer:?}", at.elapsed());
            assert!(answer.as_ref().is_ok_and(|r| r["seq"].is_u64()) || answer.as_ref().is_err_and(|e| e.starts_with(MAY_HAVE_RUN)), "{answer:?}");
        });
        p.pays(0);
        p.pays(1);
        // It has its port again, and reads its log.
        p.n.of.start("sequencer").unwrap();
        p.pays(2);
        3
    });
}

#[test]
fn the_light_client_is_away_and_the_site_is_not() {
    while_somebody_looks(|p| {
        let shows = |f: &Front| http("GET", &format!("{}/state", f.url), &[], None).0;
        p.pays(0);
        assert_eq!([shows(p.alone), shows(p.front)], [200, 200]);
        p.n.of.kill("light-client").unwrap();
        // An answer is good for a second.
        until("a front that knows no other to have nothing to show", || (shows(p.alone) == 502).then_some(()));
        assert_eq!(shows(p.front), 200);
        p.pays(1);
        // What a wallet looks for its payment in.
        let last = num(&ask("GET", &format!("{}/state", p.front.url), None).unwrap()["batches"]) - 1;
        let b = ask("GET", &format!("{}/light/batch/{last}", p.front.url), None).unwrap();
        assert!(num(&b["seq"]) == last && !unhex(&b["cert_hex"]).is_empty() && !unhex(&b["data_hex"]).is_empty());
        let vault = until("the vault, as a producer shows it", || ask("GET", &format!("{}/v1/oblivious/l1-snapshot", p.front.url), None).ok());
        assert!(num(&vault["settled"]) > 0);
        assert_eq!(shows(p.alone), 502);
        p.n.of.start("light-client").unwrap();
        p.pays(2);
        until("the light client", || (shows(p.alone) == 200).then_some(()));
        3
    });
}
