// SPDX-License-Identifier: AGPL-3.0-or-later
//! A seat of the committee goes to somebody who has a machine and a key of their own, and nothing of the operator's: neither its token nor a way to its nodes but the network's front.

use std::process::{Child, Command, Stdio};

use super::*;

/// A process of the binary, killed when this is dropped. What it says goes to `log`.
struct Process(Child, PathBuf);

impl Process {
    fn run(args: &[&str], log: PathBuf) -> Process {
        let file = std::fs::File::create(&log).unwrap();
        Process(Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).stdout(file.try_clone().unwrap()).stderr(Stdio::from(file)).spawn().unwrap(), log)
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
        if std::thread::panicking() {
            eprintln!("--- {}\n{}", self.1.display(), std::fs::read_to_string(&self.1).unwrap_or_default());
        }
    }
}

/// A command that ends: what it says.
fn says(args: &[&str]) -> Result<String, String> {
    let o = Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).output().unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    if o.status.success() { Ok(text(&o.stdout)) } else { Err(text(&o.stderr)) }
}

fn free() -> String {
    std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().to_string()
}

/// Epochs of four batches. The network begins with one that sets its directory of names up. In the first epoch, the holder of seat 2 gives it away; from the third on it is the other's. Then the old holder's process and another member's are gone, so that nothing
/// is locked, certified or handed over without the new one. Everybody who began with the manifest's committee follows.
#[test]
fn a_seat_goes_to_somebody_outside() {
    let n = Net::with(|o| (o.pool, o.first_epoch, o.max_seqs, o.ticket_bits) = (false, Some(4), 4, 0));
    let theirs = tempfile::tempdir().unwrap();
    let at = |f: &str| theirs.path().join(f).to_string_lossy().into_owned();
    std::fs::create_dir(at("web")).unwrap();
    std::fs::write(at("web/index.html"), "<!doctype html>").unwrap();
    let (front, home) = (free(), free());
    std::fs::write(at("front.toml"), format!("bind_addr = {front:?}\nweb_root = {:?}\nnode = {:?}\nsequencer = {:?}\n", at("web"), n.gateway, n.sequencer)).unwrap();
    let _front = Process::run(&["front", "--config", &at("front.toml")], theirs.path().join("front.log"));
    let url = format!("http://{front}/node");
    until("the front to answer", || ureq::get(&format!("{url}/status")).call().is_ok().then_some(()));

    let alice = user(60);
    n.open_account(&alice);
    let (to, mut paid) = (address_of(&account_of(&alice)), 0);
    let mut settle = |what: &str| {
        let seq = n.still().0;
        n.deposit(&to, 1_000_000);
        paid += 1_000_000;
        println!("  batch {seq} settled in epoch {}: {what}", n.see().roster.to_handoff().unwrap().epoch);
        // As a light client sees it that has the first committee's entry alone.
        assert_eq!(n.shown(&account_of(&alice)).lamports, paid);
        seq
    };
    assert_eq!(settle("the first members"), 2);

    // Its key is made where it stays, and a word goes to who has the seat.
    let dir = at("member");
    let word = says(&["seat", "key", "--manifest", &url, "--dir", &dir, "--endpoint", &format!("http://{home}")]).unwrap();
    let word = word.split_whitespace().last().unwrap();
    assert!(says(&["seat", "take", "--manifest", &url, "--dir", &dir]).unwrap_err().contains("nobody has given"));
    // Who has no seat gives none.
    let own = format!("{dir}/member.key");
    assert!(says(&["seat", "give", "--manifest", &url, "--key-file", &own, "--to", word]).unwrap_err().contains("has no seat"));
    let holder = n.of.dir.join("keys/committee-2.ed25519.key");
    let given = says(&["seat", "give", "--manifest", &url, "--key-file", &holder.to_string_lossy(), "--to", word]).unwrap();
    assert!(given.contains("from epoch 2 on"), "{given}");
    assert_eq!(n.still().0, 4, "a batch of its own brought it, the last of the first epoch");

    says(&["seat", "take", "--manifest", &url, "--dir", &dir, "--bind-addr", &home]).unwrap();
    let config = format!("{dir}/member.toml");
    let token = RoleConfig::load(n.of.dir.join("sequencer.toml")).unwrap().auth_token.unwrap();
    let text = std::fs::read_to_string(&config).unwrap() + &std::fs::read_to_string(format!("{dir}/network.toml")).unwrap();
    assert!(!text.contains(&token) && !text.contains(n.sequencer.trim_start_matches("http://")), "nothing of the operator's is there but what everybody sees");
    let _member = Process::run(&["node", "--config", &config], theirs.path().join("member.log"));
    let status = || ask("GET", &format!("http://{home}/status"), None).ok();
    until("the new member's node to answer", || ureq::get(&format!("http://{home}/health")).call().is_ok().then_some(()));
    until("the new member to have its keys for the third epoch", || {
        let s = status()?;
        (s["state_seq"] == 4 && s["keys_of_epochs"] == json!([2]) && s["has_its_seat"] == false).then_some(())
    });
    // Strangers are answered what is everybody's, and told to nobody else.
    let peer = |msg: WireMsg| http("POST", &format!("http://{home}/peer"), &[("Content-Type", "application/json")], Some(json!({ "from": PeerId::Sequencer, "msg": msg }).to_string().as_bytes())).0;
    assert_eq!((peer(WireMsg::SampleDa { seq: 1, include_full_data: true }), peer(WireMsg::Handoffs { steps_hex: "00000000".into() })), (200, 401));
    assert_eq!(http("GET", &format!("http://{home}/state"), &[], None).0, 404);
    let (status_of_peer, _) = http("POST", &format!("{url}/peer"), &[("Content-Type", "application/json")], Some(json!({ "from": PeerId::Committee(2), "msg": WireMsg::FetchHandoffs { from: 1 } }).to_string().as_bytes()));
    assert!(status_of_peer == 401 || status_of_peer == 404, "{status_of_peer}");

    assert_eq!([settle("the epoch between"), settle(""), settle(""), settle("its last")], [4, 5, 6, 7]);
    until("the hand-over to a roster with the new member", || (n.see().roster.to_handoff().unwrap().epoch == 2).then_some(()));
    ["committee-2", "committee-0"].iter().for_each(|p| n.of.kill(p).unwrap());
    assert_eq!([settle("two of the operator's and the new member"), settle("")], [8, 9]);
    let held = n.see().roster.to_handoff().unwrap();
    assert!(n.m().is_with(&held) && held.members_root != n.m().handoff().unwrap().members_root);
    let s = status().unwrap();
    assert!(s["has_its_seat"] == true && num(&s["headers_signed"]) >= 2, "{s}");

    // It signs the next hand-over too: without it there is no quorum.
    assert_eq!([settle(""), settle("the last of the third epoch")], [10, 11]);
    until("the hand-over by the new member's signature", || (n.see().roster.to_handoff().unwrap().epoch == 3).then_some(()));
    assert_eq!(settle("the fourth epoch"), 12);
}
