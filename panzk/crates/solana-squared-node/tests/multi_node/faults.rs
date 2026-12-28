// SPDX-License-Identifier: AGPL-3.0-or-later
//! What goes wrong in production, done to the processes of a network: the sequencer is killed at each transaction of a settlement, a committee loses
//! members until it cannot go on, and somebody hands in batches, data and promises that are not what they say.

use std::collections::BTreeSet;
use std::process::Command;
use std::sync::mpsc::{Receiver, Sender, channel};

use solana_squared_node::core::{execute_prover_job, strip_message};
use solana_squared_node::wire::{ProverJob, ProverOutput};

use super::*;

// --- A wire to L1 that can be cut ---

/// What becomes of a transaction.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Fault {
    /// L1 never has it, and whoever sent it hears nothing.
    Unsent,
    /// L1 carries it out, and whoever sent it hears nothing.
    Unanswered,
}

#[derive(Default)]
pub(super) struct Plan {
    /// Transactions until the one that is cut, how, and who is told.
    cut: Option<(u32, Fault, Sender<()>)>,
    /// Every transaction is cut from now on.
    pub(super) dead: bool,
    /// The answer to each transaction is lost the first time.
    lossy: bool,
    /// The bodies of transactions that came by.
    seen: BTreeSet<Vec<u8>>,
}

/// L1 as one node sees it. The node's connection hangs at a cut until the node is gone.
pub(super) struct Wire {
    url: String,
    plan: Arc<Mutex<Plan>>,
}

impl Wire {
    fn to(l1: &str) -> Wire {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let w = Wire { url: format!("http://{}", listener.local_addr().unwrap()), plan: Arc::default() };
        let (l1, plan) = (l1.to_string(), w.plan.clone());
        std::thread::spawn(move || {
            for s in listener.incoming().flatten() {
                let (l1, plan) = (l1.clone(), plan.clone());
                std::thread::spawn(move || drop(Self::carry(s, &l1, &plan)));
            }
        });
        w
    }

    /// One request and its answer.
    fn carry(mut s: TcpStream, l1: &str, plan: &Mutex<Plan>) -> std::io::Result<()> {
        let mut got = Vec::new();
        let mut some = [0; 1 << 14];
        let (from, len) = loop {
            let n = s.read(&mut some)?;
            if n == 0 {
                return Ok(());
            }
            got.extend_from_slice(&some[..n]);
            if let Some(end) = got.windows(4).position(|w| w == b"\r\n\r\n") {
                let head = String::from_utf8_lossy(&got[..end]).to_ascii_lowercase();
                let len = head.lines().find_map(|l| l.strip_prefix("content-length:")).map_or(0, |n| n.trim().parse::<usize>().unwrap());
                break (end + 4, len);
            }
        };
        while got.len() < from + len {
            let n = s.read(&mut some)?;
            if n == 0 {
                return Ok(());
            }
            got.extend_from_slice(&some[..n]);
        }
        let body = &got[from..from + len];
        let call: Value = serde_json::from_slice(body).unwrap_or(Value::Null);
        let (mut fault, mut tell, mut lost) = (None, None, false);
        if call["method"] == "sendTransaction" {
            let mut p = plan.lock().unwrap();
            let first = p.seen.insert(call["params"].to_string().into_bytes());
            lost = p.lossy && first;
            if p.dead {
                fault = Some(Fault::Unsent);
            } else if let Some((left, how, who)) = p.cut.take() {
                if left == 1 {
                    (fault, tell) = (Some(how), Some(who));
                    // Nothing more of this node gets through.
                    p.dead = true;
                } else {
                    p.cut = Some((left - 1, how, who));
                }
            }
        }
        if fault != Some(Fault::Unsent) {
            let r = ureq::post(l1).set("Content-Type", "application/json").send_bytes(body);
            let mut answer = Vec::new();
            match r {
                Ok(r) => drop(r.into_reader().read_to_end(&mut answer)?),
                // As if L1 were not there.
                Err(_) => return Ok(()),
            }
            if lost {
                return Ok(());
            }
            if fault.is_none() {
                write!(s, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", answer.len())?;
                return s.write_all(&answer);
            }
        }
        if let Some(t) = tell {
            let _ = t.send(());
        }
        while s.read(&mut some).is_ok_and(|n| n > 0) {}
        Ok(())
    }

    /// Cut the `nth` transaction from now. The other end hears of it when it is cut.
    fn cut(&self, nth: u32, how: Fault) -> Receiver<()> {
        let (tell, told) = channel();
        self.plan.lock().unwrap().cut = Some((nth, how, tell));
        told
    }

    pub(super) fn change(&self, f: impl FnOnce(&mut Plan)) {
        f(&mut self.plan.lock().unwrap());
    }

    /// The sequencer of a new network sees L1 through this.
    pub(super) fn before_the_sequencer(made: &GeneratedCluster) -> Wire {
        let w = Wire::to(&made.manifest.l1_rpc_url);
        let by_wire = made.network.with_file_name("network-by-wire.toml");
        NetworkManifest { l1_rpc_url: w.url.clone(), ..made.manifest.clone() }.save(&by_wire).unwrap();
        let c = RoleConfig::load(&made.sequencer).unwrap();
        RoleConfig { network_manifest: by_wire, ..c }.save(&made.sequencer).unwrap();
        w
    }
}

// --- The operator's program ---

impl Net {
    /// `solana-squared <args>`: whether it succeeded, and all that it said.
    pub(super) fn tool(&self, args: &[&str]) -> (bool, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }

    /// One of its calls on L1 for this network, paid by the network's payer.
    #[track_caller]
    pub(super) fn pays(&self, command: &str, more: &[&str]) -> String {
        let (manifest, key) = (self.file("network.toml"), self.file("keys/payer.key"));
        let (ok, said) = self.tool(&[&[command, "--manifest", &manifest, "--payer-key", &key], more].concat());
        assert!(ok, "{command} {more:?}: {said}");
        println!("  {command}: {}", said.trim().replace('\n', "\n    "));
        said
    }

    pub(super) fn file(&self, name: &str) -> String {
        self.of.dir.join(name).to_string_lossy().into_owned()
    }

    fn node(&self, url: &str, path: &str) -> Result<Value, String> {
        ask("GET", &format!("{}{path}", url.trim_end_matches('/')), None)
    }
}

// --- 1. The sequencer is killed in the middle of a settlement ---

/// The L1 server keeps running the original executable. On a failed restart compare it with
/// the path we tried to run, and ask for the open file flags while a writer may still be there.
#[cfg(target_os = "linux")]
fn restart_diagnostics(n: &Net) {
    use std::os::unix::fs::MetadataExt;

    let Some(p) = n.of.processes.iter().find(|p| p.name == "sequencer") else { return };
    let id = |path: &Path| std::fs::metadata(path).map(|m| (m.dev(), m.ino()));
    let current = id(&p.binary);
    let original = n.of.pid("l1-server").map(|pid| id(Path::new(&format!("/proc/{pid}/exe"))));
    eprintln!("restart (device, inode): {} {current:?}, running L1 server {original:?}", p.binary.display());
    if let Err(e) = Command::new("lsof").args(["-nPl", "+fg", "--"]).arg(&p.binary).status() {
        eprintln!("lsof: {e}");
    }
}

/// Kill the sequencer at every transaction of a proof check, both before submission and after L1 has taken it.
/// On restart the batch must settle exactly once and at most one account's rent can remain tied up.
#[test]
fn a_sequencer_killed_at_each_transaction_ends_its_settlement() {
    let mut wire = None;
    let n = Net::made(|o| { o.execution = L1ExecutionKind::in_room("open"); o.pool = false; }, |made| wire = Some(Wire::before_the_sequencer(made)));
    let wire = wire.unwrap();
    let (alice, payer) = (user(60), addr(&n.key("payer.key")));
    let check = Pubkey::create_with_seed(&Pubkey::new_from_array(payer), &hex::encode(&n.vault()[..16]), &Pubkey::new_from_array(n.m().program_id().unwrap())).unwrap();
    n.open_account(&alice);
    n.still();
    // Nothing of a settlement is left to do at L1.
    let rests = || {
        let s = n.status();
        (s["l1"]["doing"].is_null() && s["vault"]["seq"] == n.see().seq && s["unsettled"] == 0).then_some(())
    };
    until("the sequencer to rest", rests);
    let held = || n.l1.balance(&check.to_bytes()).unwrap();
    let purse = || n.l1.balance(&payer).unwrap() + held();

    // What one deposit costs whoever pays, when nothing happens.
    let mut total = 1_000_000;
    let was = purse();
    n.deposit(&addr(&alice), total);
    until("the sequencer to rest", rests);
    let calm = was - purse() - total;
    let rent = held();
    assert!(calm < rent, "{calm} lamports of fees, and the check account's rent is {rent}");

    let (begun, bond) = (n.see(), n.see().bonded);
    let (purse_before, paid_before) = (purse(), total);
    let (mut cuts, mut batches) = (0u64, 0u64);
    for how in [Fault::Unanswered, Fault::Unsent] {
        for nth in 1.. {
            let before = n.see();
            let prior = held();
            let funds = n.l1.balance(&payer).unwrap() + prior;
            let told = wire.cut(nth, how);
            n.l1.deposit(1_000 + u64::from(nth), &solana_key(&addr(&alice)), None).unwrap();
            total += 1_000 + u64::from(nth);
            batches += 1;
            let hit = until("the cut, or the end of the settlement", || {
                let done = || (n.see().seq > before.seq && rests().is_some()).then_some(false);
                told.try_recv().ok().map(|()| true).or_else(done)
            });
            if !hit {
                wire.change(|p| p.cut = None);
                assert!(nth > 3, "a settlement of {} transactions has nothing to cut", nth - 1);
                println!("{how:?}: the sequencer was killed at each of the {} transactions of a settlement", nth - 1);
                break;
            }
            cuts += 1;
            n.of.kill("sequencer").unwrap();
            let settled = n.see().seq > before.seq;
            wire.change(|p| p.dead = false);
            if let Err(e) = n.of.start("sequencer") {
                #[cfg(target_os = "linux")]
                restart_diagnostics(&n);
                panic!("batch {} after {how:?} transaction {nth}: restarting the sequencer: {e}", before.seq);
            }
            n.still();
            until("the sequencer to rest", rests);
            let after = n.see();
            assert_eq!(after.seq, before.seq + 1, "{how:?} {nth}: one batch");
            assert_eq!(after.vault_lamports, before.vault_lamports + 1_000 + u64::from(nth));
            // When SETTLE landed before the crash, Tidy may already have refunded the check.
            // Charge only the deposit and transaction fees, whether the next proof reuses it or reopens it.
            let escrow = if let Some(account) = n.l1.rpc.accounts(&[check]).unwrap().pop().flatten() {
                assert_eq!(account.owner, n.m().program_id().unwrap());
                let bytes = account.data.len();
                assert!(account.lamports >= n.l1.rpc.rent_exempt_minimum(bytes).unwrap());
                if account.lamports != prior {
                    // A reopened check funds the current proof plus one growth step after rounding.
                    use dsig_solana_wire::wire::MAX_RESIZE_STEP;
                    let paid = bytes.next_multiple_of(MAX_RESIZE_STEP) + MAX_RESIZE_STEP;
                    assert_eq!(account.lamports, n.l1.rpc.rent_exempt_minimum(paid).unwrap(), "{how:?} {nth}: rent for {bytes} bytes");
                }
                account.lamports
            } else {
                assert!(settled, "{how:?} {nth}: the restarted check was not retained");
                0
            };
            let returned = n.l1.balance(&payer).unwrap() + escrow;
            let fees = funds.checked_sub(returned + 1_000 + u64::from(nth)).expect("no credit from a restart");
            assert!(fees <= calm + rent / 4, "{how:?} {nth}: {fees} in fees, {escrow} still held");
            assert_eq!(n.shown(&key_of(&addr(&alice))).lamports, total);
        }
    }
    // A network that loses every answer once, and a sequencer that is not killed.
    wire.change(|p| p.lossy = true);
    n.deposit(&addr(&alice), 7_000);
    (total, batches) = (total + 7_000, batches + 1);
    until("the sequencer to rest", rests);
    wire.change(|p| p.lossy = false);

    let end = n.see();
    assert_eq!((end.seq, end.bonded, end.convicted), (begun.seq + batches, bond, false));
    let cost = purse_before - purse() - (total - paid_before);
    assert!(cost <= batches * calm + cuts * (rent / 4), "{cost} lamports for {batches} batches of {calm} and {cuts} cuts");
    assert_eq!(n.node(&n.tower, "/status").unwrap()["equivocation"], false, "it promised no batch twice");
    let v = &n.status()["vault"];
    assert_eq!((&v["solvent"], &v["held_lamports"], &v["owed_lamports"]), (&json!(true), &json!(total.to_string()), &json!(total.to_string())));
    println!("{cuts} kills: {batches} batches for {cost} lamports of fees, where one is {calm}");
}

// --- 2. A committee that shrinks ---

/// `localnet up --on-cluster` on a network of which some nodes have ended starts those, and the others run on as they are. On one whose vault nobody has opened it starts nothing.
#[test]
fn what_has_ended_starts_again_beside_what_runs() {
    let n = Net::up(L1ExecutionKind::in_room("open"));
    assert_eq!(n.status()["settled_by"], "proof");
    let alice = user(60);
    n.open_account(&alice);
    n.still();
    let nodes: Vec<String> = n.of.processes.iter().map(|p| p.name.clone()).filter(|p| p != "l1-server").collect();
    let pids = || nodes.iter().map(|p| (p.clone(), n.of.pid(p))).collect::<std::collections::BTreeMap<_, _>>();
    let (before, ended) = (pids(), ["sequencer", "committee-1", "light-client"]);
    ended.iter().for_each(|p| n.of.kill(p).unwrap());
    let on_cluster = |dir: &Path| localnet_up(&LocalnetOptions { on_cluster: true, binary: Some(env!("CARGO_BIN_EXE_solana-squared").into()), ..LocalnetOptions::new(dir) });
    on_cluster(&n.of.dir).unwrap();
    ended.iter().for_each(|p| n.of.is("up", p));
    for (name, pid) in pids() {
        assert_eq!(pid != before[&name], ended.contains(&name.as_str()), "{name}: {:?}, then {pid:?}", before[&name]);
    }
    n.deposit(&addr(&alice), 1_000_000);
    assert_eq!(n.shown(&key_of(&addr(&alice))).lamports, 1_000_000);

    let other = tempfile::tempdir().unwrap();
    generate_cluster_configs(&KeygenOptions { base_port: free_ports(), l1_rpc_url: Some(n.m().l1_rpc_url.clone()), ..KeygenOptions::new(other.path()) }).unwrap();
    let why = on_cluster(other.path()).err().expect("nobody opened its vault");
    assert!(why.contains("there is no vault") && !other.path().join("pids").exists(), "{why}");
}

/// Four members of whom three sign. Without one the network goes on; without two it stops, and goes on when one is back. Then two are gone for good, with the
/// provers and with the sequencer, whose last batch is certified and never reached L1. The vault ends in the state before that batch, and everything goes
/// home by the operator's program and one light client, which was restarted when nobody was left to tell it anything.
#[test]
fn a_committee_that_shrinks_stops_and_its_users_leave_only_with_registered_evidence() {
    let mut wire = None;
    let c = Counting::made(false, |made| wire = Some(Wire::before_the_sequencer(made)));
    let (n, wire, hers) = (&c.n, wire.unwrap(), c.hers);
    let counter = Keypair::new_from_array([0xC1; 32]);
    let (k, bob) = (counter.pubkey(), user(61));
    let his_account = account_of(&bob);
    c.make(&counter);
    n.open_account(&bob);
    n.deposit(&address_of(&his_account), 4_000_000);
    n.deposit(&hers, 100_000);
    c.leave(k);
    n.still();

    n.of.kill("committee-3").unwrap();
    let one = c.message(0, &[c.count(k, 1)]);
    n.act(|_| c.send(&one, &c.alice));
    assert_eq!(n.held(&k.to_bytes()).1, c.counted(4));
    println!("three of four members settle");

    n.of.kill("committee-2").unwrap();
    let before = n.see();
    n.l1.deposit(2_000_000, &wide(&his_account), None).unwrap();
    std::thread::sleep(Duration::from_secs(6));
    let stopped = n.see();
    assert_eq!((stopped.seq, &stopped.state, stopped.inbox), (before.seq, &before.state, before.inbox), "two members settle nothing");
    assert_eq!((stopped.bonded, stopped.frozen), (before.bonded, false));
    assert_eq!(n.shown(&his_account).lamports, 4_000_000, "and what was certified is still shown");
    let (ok, said) = n.tool(&["status", "--manifest", &n.file("network.toml")]);
    assert!(!ok && said.contains("2 of 7 nodes are not ready"), "{said}");
    n.of.start("committee-2").unwrap();
    n.still();
    assert_eq!(n.shown(&his_account).lamports, 6_000_000);
    println!("two stop, and go on when a third is back");

    // The next batch is certified, and L1 never has it.
    let (seq, _) = n.still();
    wire.change(|p| p.dead = true);
    let two = c.message(1, &[c.count(k, 2)]);
    n.post("/submit", &serde_json::to_value(c.send(&two, &c.alice)).unwrap()).unwrap();
    until("the batch to be certified", || (n.node(&n.gateway, "/status").unwrap()["certified_seq"] == seq).then_some(()));
    assert_eq!(n.held(&k.to_bytes()).1, c.counted(6));
    for p in ["sequencer", "committee-2", "prover-0", "prover-1"] {
        n.of.kill(p).unwrap();
    }
    let s = n.see();
    assert_eq!(s.seq, seq);
    let index = s.deposits_total_count;
    n.l1.deposit(1_500_000, &wide(&his_account), Some(addr(&user(68)))).unwrap();
    assert!(!n.tool(&["wind-out", "--manifest", &n.file("network.toml"), "--payer-key", &n.file("keys/payer.key")]).0, "not before its time");
    // Whoever is left and starts again has what was published before.
    for p in ["light-client", "committee-0"] {
        n.of.kill(p).unwrap();
        n.of.start(p).unwrap();
    }
    assert_eq!(n.served(0, seq - 1).header.post_state[..], s.state[..]);
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots + 1).unwrap();
    until("the watchtower to freeze the vault", || n.see().frozen.then_some(()));
    let v = until("the light client to see it", || n.node(&n.gateway, "/status").ok().filter(|v| v["vault"]["frozen"] == true));
    assert_eq!((&v["certified_seq"], &v["shows_settled"], &v["vault"]["solvent"]), (&json!(seq), &json!(true), &json!(true)));
    n.node(&n.gateway, "/ready").unwrap();
    // The counter is shown as L1 ended with it, without the batch that did not settle.
    let shown = n.node(&n.gateway, &format!("/light/account/{}", hex_of(&key_of(&k.to_bytes())))).unwrap();
    assert_eq!(unhex(&shown["data_hex"]), c.counted(4));

    n.pays("escape", &["--address", &k.to_string()]);
    c.fetch(k);
    c.is_there(k, 4);
    let (home, named) = (addr(&user(70)), addr(&user(68)));
    [home, named].iter().for_each(|k| n.l1.airdrop_rpc(k, RENT).unwrap());
    let key = tempfile::tempdir().unwrap();
    let holds = |k: &SigningKey| {
        let path = key.path().join("key");
        solana_squared_node::config::write_secret_0600(&path, &k.to_bytes()).unwrap();
        path.to_string_lossy().into_owned()
    };
    let (was, bobs, to) = (n.balances(&[home, named]), Pubkey::new_from_array(address_of(&his_account)).to_string(), Pubkey::new_from_array(home).to_string());
    let network = [n.file("network.toml"), n.file("keys/payer.key")];
    let thief = holds(&user(200));
    let (ok, _) = n.tool(&["escape", "--manifest", &network[0], "--payer-key", &network[1], "--address", &bobs, "--to", &to, "--signer-key", &thief]);
    assert!(!ok, "by another's key");
    let his = holds(&bob);
    n.pays("escape", &["--address", &bobs, "--to", &to, "--signer-key", &his]);
    let said = n.pays("reclaim", &[]);
    assert!(said.contains(&format!("entry {index}: 1500000 lamports")), "{said}");
    let now = n.balances(&[home, named]);
    assert_eq!((now[0] - was[0], now[1] - was[1]), (6_000_000, 1_500_000));
    let left = n.shown_as(&hers);
    // Her own address signs: from the ledger nobody can tell it from one where nobody can.
    let address = Pubkey::new_from_array(hers).to_string();
    let (ok, said) = n.tool(&["escape", "--manifest", &network[0], "--payer-key", &network[1], "--address", &address, "--to", &address]);
    assert!(!ok && said.contains("--signer-key"), "{said}");
    n.pays("escape", &["--address", &address, "--signer-key", &holds(&c.alice)]);
    let end = n.see();
    assert!(end.vault_lamports - end.rent_exempt_minimum <= 100_000 - left, "the fees of messages, and nothing of anybody's");
}

impl Net {
    /// The lamports of an account as the gateway says, after there is nobody to serve the batch it is checked against.
    fn shown_as(&self, k: &[u8; 32]) -> u64 {
        num(&self.node(&self.gateway, &format!("/light/account/{}", hex_of(&key_of(k)))).unwrap()["lamports"])
    }
}

// --- 3. Batches, data and promises that are not what they say ---

/// Nobody honest pays for what somebody else makes up: a prover's bent proof is refused and the batch settles by a good one; bent data convicts nobody, unless the operator signed it;
/// a promise of the operator's that contradicts another costs the operator its bond, and the committee goes on settling without it.
#[test]
fn what_is_bent_is_refused_and_only_who_signed_it_pays() {
    let n = Net::with(|o| o.pool = false);
    let (alice, home) = (user(60), addr(&user(70)));
    n.open_account(&alice);
    n.l1.airdrop_rpc(&home, RENT).unwrap();
    let begun = n.see();
    let peer = |url: &str, from: PeerId, msg: &WireMsg| -> Result<Vec<WireMsg>, String> {
        let headers = [("Content-Type", "application/json"), ("Authorization", &n.bearer[..])];
        let body = json!({ "from": from, "msg": msg }).to_string();
        let (status, r) = http("POST", &format!("{}/peer", url.trim_end_matches('/')), &headers, Some(body.as_bytes()));
        let v: Value = serde_json::from_reader(r.into_reader()).unwrap();
        if status == 200 { Ok(serde_json::from_value(v["ok"].clone()).unwrap()) } else { Err(text(&v["error"]).to_string()) }
    };

    // The provers are gone, and somebody else asks for the work.
    ["prover-0", "prover-1"].iter().for_each(|p| n.of.kill(p).unwrap());
    n.l1.deposit(9_000_000, &wide(&account_of(&alice)), None).unwrap();
    let me = PeerId::Prover(7);
    let job = until("a job", || match &peer(&n.sequencer, me, &WireMsg::PollProverJob { prover_id: 7, within: None }).unwrap()[..] {
        [WireMsg::ProverJobAssigned { job: Some(j) }] => Some(j.clone()),
        _ => None,
    });
    let good = execute_prover_job(&job, n.m().bin_profile(), 7, false).unwrap();
    let (ProverOutput::OffchainStepBatch { job_id, seq, settled_wire_hex, .. }, ProverJob::OffchainStepBatch { .. }) = (&good, &job) else { panic!("a batch's proof") };
    for at in [40, settled_wire_hex.len() / 2, settled_wire_hex.len() - 9] {
        let mut bent = settled_wire_hex.clone().into_bytes();
        bent[at] = if bent[at] == b'0' { b'1' } else { b'0' };
        let output = ProverOutput::OffchainStepBatch { job_id: *job_id, prover_id: 7, seq: *seq, settled_wire_hex: String::from_utf8(bent).unwrap() };
        let why = peer(&n.sequencer, me, &WireMsg::SubmitProverOutput { output }).unwrap_err();
        println!("  a proof bent at digit {at}: {}", &why[..why.len().min(120)]);
    }
    assert_eq!(n.see().seq, *seq, "nothing settled by those");
    ["prover-0", "prover-1"].iter().for_each(|p| n.of.start(p).unwrap());
    n.still();
    assert_eq!(n.shown(&account_of(&alice)).lamports, 9_000_000);

    // The operator's program: what a batch pays is claimed by whoever asks for it.
    let (salt, was) = (n.salt(), n.balances(&[home]));
    let paying = n.act(|slot| n.transfer(salt, &alice, To::Above(home), 2_000_000, None, slot));
    n.pays("claim", &["--seq", &paying.to_string()]);
    assert_eq!(n.balances(&[home])[0], was[0] + 2_000_000);
    assert!(n.pays("claim", &["--seq", &paying.to_string()]).contains("0 of them are still to be claimed"));

    // The published batch, with other data.
    let ask_for = WireMsg::SampleDa { seq: paying, include_full_data: true };
    let strip = until("a member to serve the batch", || match &peer(&n.m().members[1].endpoint, PeerId::LightClient(9), &ask_for).unwrap()[..] {
        [m @ WireMsg::PublishDaStrip { .. }] => Some(m.clone()),
        _ => None,
    });
    let s = n.served(1, paying);
    let mut bent = s.data.clone();
    bent[s.data.len() / 2] ^= 1;
    let with = |data: &[u8], signature: Option<[u8; 64]>| {
        let mut m = strip.clone();
        let WireMsg::PublishDaStrip { data_hex, operator_sig_hex, .. } = &mut m else { unreachable!() };
        *data_hex = data.to_vec().into();
        if let Some(s) = signature {
            *operator_sig_hex = hex::encode(s);
        }
        m
    };
    let alarms = Events::of(&n.tower);
    let state = n.node(&n.gateway, "/state").unwrap();
    let (operator, stranger) = (n.key("operator.key"), user(200));
    let signed = |k: &SigningKey| k.sign(&strip_message(&s.header, &bent, &s.availability)).to_bytes();
    let alarmed = || alarms.seen.lock().unwrap().iter().filter(|e| matches!(e, WsEvent::WatchtowerAlert { .. })).count();
    for m in [with(&bent, None), with(&bent, Some(signed(&stranger)))] {
        peer(&n.tower, PeerId::Client(1), &m).unwrap();
    }
    std::thread::sleep(Duration::from_millis(500));
    assert_eq!(alarmed(), 0, "it is not the operator's word");
    let by_operator = with(&bent, Some(signed(&operator)));
    peer(&n.tower, PeerId::Client(1), &by_operator).unwrap();
    alarms.find("the watchtower to say so", |e| matches!(e, WsEvent::WatchtowerAlert { kind, .. } if kind == "zoda_strip").then_some(()));
    // Whoever did not listen then finds it afterwards.
    let said = n.node(&n.tower, "/status").unwrap()["alarms"].clone();
    assert!(said["counts"]["zoda_strip"].as_u64() >= Some(1) && said["last"].as_array().unwrap().iter().any(|a| a["kind"] == "zoda_strip"), "{said}");
    assert_eq!(n.node(&n.gateway, "/state").unwrap(), state);
    let now = n.see();
    assert_eq!((now.bonded, now.convicted, now.dregg_supply), (begun.bonded, false, begun.dregg_supply), "nobody has paid for any of it");

    // Every node says how it stands.
    let (ok, said) = n.tool(&["status", "--manifest", &n.file("network.toml")]);
    assert!(ok, "{said}");
    println!("{said}");
    // The other processes are L1, and what reads the network or pays out beside it.
    let nodes: Vec<_> = n.of.processes.iter().filter(|p| p.args[0] == "node").collect();
    assert!(nodes.len() > n.m().members.len());
    for p in nodes {
        let (status, r) = http("GET", &format!("{}/metrics", p.url), &[], None);
        let m = r.into_string().unwrap();
        let is = |name: &str| m.lines().any(|l| l.starts_with(&format!("solana_squared_{name}{{")) && l.ends_with(" 1"));
        // Provers and the watchtower do not know the ledger, so they do not say what the vault owes.
        let knows = ["sequencer", "committee", "light-client"].iter().any(|r| p.name.starts_with(r));
        assert!(status == 200 && is("ready") && is("vault_solvent") == knows, "{}: {m}", p.name);
        let (ok, said) = n.tool(&["check", "--config", &n.file(&format!("{}.toml", p.name))]);
        assert!(ok, "{}: {said}", p.name);
    }
    let (ok, said) = n.tool(&["wal", "--dir", &n.file("wal/committee-1")]);
    assert!(ok && said.contains("signature") && said.contains("vote"), "{said}");

    // The operator promises another batch at a number it promised before.
    let promise = |digest: [u8; 32]| {
        let p = Preconf { instance: n.vault(), slot: now.tip().unwrap().slot + 5, seq: now.seq + 5, digest };
        let m = json!({ "instance_hex": hex::encode(p.instance), "slot": p.slot, "seq": p.seq, "digest_hex": hex::encode(digest), "signature_hex": hex::encode(operator.sign(&p.to_bytes()).to_bytes()) });
        ask("POST", &format!("{}/watchtower/preconf", n.tower), Some(&m)).unwrap()
    };
    n.of.say(Word::Conviction);
    promise([1; 32]);
    promise([2; 32]);
    until("the operator to be slashed", || (n.see().bonded == 0).then_some(()));
    let (salt, was) = (n.salt(), n.balances(&[home]));
    let seq = n.act(|slot| n.transfer(salt, &alice, To::Above(home), 1_000_000, None, slot));
    n.paid_out(seq, &[(home, 1_000_000)], &was);
    assert!(n.see().convicted && !n.see().frozen);
    println!("the operator has lost its bond, and batch {seq} settled without it");
}
