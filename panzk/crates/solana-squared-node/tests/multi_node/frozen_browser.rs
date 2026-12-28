// SPDX-License-Identifier: AGPL-3.0-or-later
//! The browser controls the wallet. Its parent funds it on L1, watches
//! settlement, stops the network and measures both sides of the bridge.
use std::io::{BufRead, BufReader};
use std::process::{Child, Command, Stdio};

use dsig_solana_wire::crossing::RESERVE_SEED;
use solana_squared_node::config::BridgedMint;

use super::follow::Follower;
use super::*;

#[path = "frozen_mint.rs"]
mod mint;

struct Service(Child);
impl Drop for Service {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

fn crossing(n: &Net, ata: Pubkey, reserve: Pubkey, owner: Pubkey, away: bool) {
    let a = n.l1.rpc.accounts(&[ata, reserve]).unwrap();
    let units = |a: &[u8]| u64::from_le_bytes(a[64..72].try_into().unwrap());
    let user = &a[0].as_ref().unwrap().data;
    assert_eq!(&user[32..64], &if away { n.vault() } else { owner.to_bytes() });
    let balances = (units(user), a[1].as_ref().map_or(0, |a| units(&a.data)));
    assert_eq!(balances, if away { (0, 13_000_000) } else { (13_000_000, 0) });
    println!("SPL units (wallet, reserve) = {balances:?}");
}

fn journey(page: &Path, light: bool) {
    let key = user(209);
    let n = Net::with(|o| {
        o.two_gear = true;
        o.producers = vec![30, 25, 20, 15, 10];
        o.slot_len = 1;
        o.seats = 16;
        o.provers = 1;
        o.max_seqs = 32;
        o.ticket_bits = 0;
        o.tickets = 0;
        o.relays = Some(0);
        o.execution = L1ExecutionKind::in_room("open");
        o.pool = true;
        o.credentials = true;
        // A direct vault takes the whole token account. Without a Solana
        // program it returns every account, even for a registered mint.
        // As in Counting::made, the counter opts in to this vault's crossing protocol.
        let elf = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"))
            .expect("scripts/emit-all panzk/crossing-counter-sbf");
        o.program_id = Some([97; 32]);
        o.programs = vec![ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
        o.bridged_mints = vec![BridgedMint::of(&addr(&key), 6)];
    });
    let processes = &n.of.processes;
    assert_eq!(processes.iter().filter(|p| p.name == "sequencer" || p.name.starts_with("producer-")).count(), 5);
    assert!(processes.iter().filter(|p| p.name.starts_with("committee-")).count() >= 4);
    assert!(n.m().custody.is_none());
    let faucet = &processes.iter().find(|p| p.name == "credential-faucet").unwrap().url;
    let dir = tempfile::tempdir().unwrap();
    let f = Follower::of(&[&n.gateway], dir.path());
    let to = Pubkey::new_from_array(addr(&user(210)));
    let start = n.still().0;
    {
        let mint_only = NetworkManifest { programs: Vec::new(), ..n.m().clone() };
        assert!(mint_only.solana_chain().unwrap().is_none(), "registering a mint alone cannot admit its account");
        let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
        let chain = n.m().solana_chain().unwrap().expect("SPL account arrivals require a Solana chain");
        assert_eq!(network["solana"], hex::encode(chain.digest()));
        assert!(network["programs"].as_array().is_some_and(|programs| !programs.is_empty()));
    }
    let port = free_ports();
    let config = dir.path().join("front.toml");
    std::fs::write(&config, format!(r#"
bind_addr = "127.0.0.1:{port}"
web_root = {:?}
node = {:?}
faucet = {faucet:?}
follower = {:?}
sequencer = {:?}
limits = {{ looks = 3000, actions = 200, all_actions = 300, faucet = 80, sockets = 60 }}
"#, page.join("dist"), n.gateway, f.url, n.sequencer)).unwrap();
    let _front = Service(Command::new(env!("CARGO_BIN_EXE_solana-squared"))
        .args(["front", "--config"]).arg(&config).stdout(Stdio::null()).spawn().unwrap());
    let site = format!("http://localhost:{port}");
    until("the web front", || ureq::get(&format!("{site}/node/health")).call().ok().map(drop));
    let mut child = Service(Command::new("node").current_dir(page).arg("scripts/frozen-network.mjs")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap());
    let mut lines = BufReader::new(child.0.stdout.take().unwrap()).lines();
    let mut receive = |name: &str| -> Value {
        for line in lines.by_ref() {
            let line = line.unwrap();
            if let Some(msg) = line.strip_prefix("control ") {
                let v: Value = serde_json::from_str(msg).unwrap();
                assert_eq!(v["event"], name);
                return v;
            }
            println!("{line}");
        }
        panic!("Chromium driver ended before {name}");
    };
    let mut send = |msg: Value| writeln!(child.0.stdin.as_mut().unwrap(), "{msg}").unwrap();
    send(json!({"gateway": n.gateway, "url": site, "follower": f.url, "rpc": n.m().l1_rpc_url,
        "to": to.to_string(), "light": light}));
    let who = Pubkey::try_from(text(&receive("fund")["address"])).unwrap();
    let ata = mint::fund(&n, &key, who);
    let reserve = n.pda(&[RESERVE_SEED, &n.vault(), &addr(&key)]);
    send(json!({"ata": ata.to_string()}));
    let done = receive("settle");
    let seq = n.still().0;
    assert!(seq > start);
    f.has(seq);
    until("the follower to have the last note", || (f.get("/status").ok()?["notes_seq"] == seq).then_some(()));
    let s = n.see();
    assert!(!s.frozen && s.seq == seq);
    crossing(&n, ata, reserve, who, true);
    let expected = 1_000_000_000 + 2_000_000_000u64 - 2 * 5_000;
    assert_eq!(num(&done["lamports"]), expected);
    let before = n.l1.balance(&to.to_bytes()).unwrap();
    send(json!({"seq": seq}));
    let saved = receive("saved");
    let mut bytes = Vec::new();
    ureq::get(&format!("{}/exit.ssq", f.url)).call().unwrap().into_reader().read_to_end(&mut bytes).unwrap();
    use sha2::{Digest as _, Sha256};
    assert_eq!(text(&saved["sha256"]), hex::encode(Sha256::digest(&bytes)));
    assert_eq!(n.see().seq, seq);
    println!("Browser has the follower's {} bytes at settled seq {seq}, SHA-256 {}", bytes.len(), saved["sha256"]);
    let survivor = if light { Some(f) } else { drop(f); None };
    for p in processes.iter().filter(|p| p.name != "l1-server") {
        n.of.kill(&p.name).unwrap();
    }
    for p in n.of.status().unwrap() {
        assert_eq!(p.alive, p.name == "l1-server", "{}", p.name);
    }
    n.l1.warp_slots_rpc(2 * (s.lease_slots + s.wind_slots + 1)).unwrap();
    n.pays("wind-out", &[]);
    let frozen = n.see();
    assert!(frozen.frozen && frozen.seq == seq && frozen.state == s.state);
    if let Some(f) = &survivor {
        until("the surviving light client to observe the freeze", || (f.get("/status").ok()?["vault"]["frozen"] == true).then_some(()));
        until("the final file", || (std::fs::read(dir.path().join("exit.ssq")).ok()? == bytes).then_some(()));
    }
    send(json!({"frozen": seq}));
    receive("paid");
    assert!(child.0.wait().unwrap().success());
    assert_eq!(n.l1.balance(&to.to_bytes()).unwrap() - before, expected);
    crossing(&n, ata, reserve, who, false);
    println!("L1 received {expected} lamports and 13000000 SPL units, surviving light client = {light}");
}

#[test]
#[ignore = "scripts/browser-gate.sh builds the page and provides Chromium"]
fn passkey_leaves_the_proved_network() {
    let page = PathBuf::from(std::env::var_os("FROZEN_WEB").expect("FROZEN_WEB"));
    for light in [false, true] {
        journey(&page, light);
    }
}
