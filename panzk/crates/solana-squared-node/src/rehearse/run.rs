// SPDX-License-Identifier: AGPL-3.0-or-later
//! A rehearsal from its first process to its last: the network of a plan is made, people use it for as long as is asked, the checker of [`crate::watch`] stands over it, and meanwhile nodes are killed,
//! machines stop and Solana moves away, as the seed says ([`faults`]). Then the network is taken down, whatever happened.
//!
//! The faults are those of the test that Mina called its holy grail: a node that was away comes back soon and catches up, or late, or with nothing on its disk, and whoever makes the batches is
//! away for a while; payments go on through all of it.

use std::net::{Ipv4Addr, SocketAddr, TcpListener};
use std::process::Child;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::Mutex;

use serde_json::{Value, json};

use super::*;
use super::amid::Part;
use crate::core::KEPT;

pub(super) mod door;
mod end;
pub(super) mod memory;
pub(super) mod still;
pub(super) mod turn;

#[derive(Clone, Copy, Debug, clap::Args)]
pub struct RunArgs {
    /// Which faults there are, and when: the same number gives the same ones. Without it one is drawn, and printed.
    #[arg(long)]
    seed: Option<u64>,
    /// How long the network is used.
    #[arg(long, default_value_t = 20)]
    minutes: u64,
    /// How many people use it at a time. Each opens two accounts, pays in, pays on and takes lamports out, and then the next one comes.
    #[arg(long, default_value_t = 4)]
    people: u32,
    /// Nothing is broken on purpose.
    #[arg(long)]
    calm: bool,
    /// It goes on past its minutes until every fault of the seed has been there. How many are is then no matter of how busy the machines were.
    #[arg(long)]
    every_fault: bool,
    /// Then the operator is gone for good: the slots pass, a stranger freezes the vault, and everybody leaves with what `follower-0` kept.
    #[arg(long)]
    to_the_end: bool,
    /// Beside the faults of the seed, one node each is killed in the middle of a batch: whoever settles, when all but the settlement itself is with Solana; a member that has voted; a prover that has proved.
    #[arg(long)]
    amid: bool,
    /// People bring no private orders. What such a run says is of everything else, and its result names what they left out.
    #[arg(long)]
    no_private_orders: bool,
    /// The slots of Solana within which whatever is owed has to come, where the vault's own lease and window are longer. It is this rehearsal's bound, and no rule of the protocol.
    #[arg(long, default_value_t = 1_500)]
    within: u64,
}

// --- What is broken, and when ---

/// SplitMix64: the faults are to be the same for a seed in every build.
#[derive(Clone, Debug)]
pub(super) struct Dice(pub u64);

impl Dice {
    pub fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) % n.max(1)
    }

    fn between(&mut self, a: u64, b: u64) -> u64 {
        a + self.below(b - a + 1)
    }

    fn of<'a, T>(&mut self, all: &'a [T]) -> &'a T {
        &all[self.below(all.len() as u64) as usize]
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum Fault {
    /// Killed, and started again so many seconds later.
    Away { node: String, seconds: u64 },
    /// Killed, and started again when the others are so many batches past it.
    Behind { node: String, batches: u64 },
    /// Killed, and started again with nothing on its disk.
    Blank { node: String },
    /// Killed when it has handed out this of a batch that is not settled, and started again so many seconds later.
    Amid { part: Part, seconds: u64 },
    /// Every node of the machine stands still, as one does that is cut off.
    Cut { machine: String, seconds: u64 },
    /// Every request to Solana takes so much longer.
    Far { ms: u64, seconds: u64 },
}

/// Whether a node may begin again from nothing. A member and whoever makes batches have signed, and without their logs they could sign otherwise.
fn may_forget(node: &str) -> bool {
    node == "light-client" || node == "watchtower" || node.starts_with("follower-")
}

/// The faults of a seed, each with the seconds of quiet before it, for as many minutes as `minutes` if each takes what it says.
pub(super) fn faults(p: &Plan, seed: u64, minutes: u64) -> Vec<(u64, Fault)> {
    let mut d = Dice(seed);
    let nodes: Vec<&String> = p.machines.iter().flat_map(|m| &m.runs).filter(|r| !beside_them(r) || r.starts_with(FOLLOWER)).collect();
    let forget: Vec<&String> = nodes.iter().copied().filter(|n| may_forget(n)).collect();
    // What a cut machine runs is told apart from what this command needs to go on: Solana, and the way in.
    let cut: Vec<&Machine> = p.machines.iter().filter(|m| m.name != p.solana.machine && !m.runs.iter().any(|r| r == "front")).collect();
    let makers: Vec<&String> = nodes.iter().copied().filter(|n| *n == "sequencer" || n.starts_with("producer-")).collect();
    let members: Vec<&String> = nodes.iter().copied().filter(|n| n.starts_with("committee-")).collect();
    #[derive(Clone, Copy, PartialEq)]
    enum Kind { Away, Behind, Long, Blank, Cut, Far, Maker }
    let can = |k: &Kind| match k {
        Kind::Long => !members.is_empty(),
        Kind::Blank => !forget.is_empty(),
        Kind::Cut => !cut.is_empty(),
        _ => true,
    };
    // They are dealt and not drawn one by one: whatever the seed, all kinds come before one comes more often than here.
    let deck: Vec<Kind> = [Kind::Away, Kind::Away, Kind::Behind, Kind::Long, Kind::Blank, Kind::Cut, Kind::Far, Kind::Maker].into_iter().filter(can).collect();
    let (mut all, mut at, mut dealt, each) = (vec![], 0, vec![], a_batch_takes(p));
    while at < minutes * 60 {
        if dealt.is_empty() {
            dealt = deck.clone();
        }
        let kind = dealt.swap_remove(d.below(dealt.len() as u64) as usize);
        let (quiet, node) = (d.between(10, 40), d.of(&nodes).to_string());
        let (fault, takes) = match kind {
            Kind::Away => { let seconds = d.between(0, 5); (Fault::Away { node, seconds }, seconds) }
            Kind::Behind => { let batches = d.between(3, 20); (Fault::Behind { node, batches }, each * batches) }
            // Longer than the others keep what it lacks: it has to begin from a state of theirs.
            Kind::Long => { let batches = KEPT as u64 + d.between(2, 10); (Fault::Behind { node: d.of(&members).to_string(), batches }, each * batches) }
            Kind::Blank => (Fault::Blank { node: d.of(&forget).to_string() }, 5),
            Kind::Cut => { let seconds = d.between(10, 60); (Fault::Cut { machine: d.of(&cut).name.clone(), seconds }, seconds) }
            Kind::Far => { let seconds = d.between(30, 90); (Fault::Far { ms: d.between(100, 600), seconds }, seconds) }
            Kind::Maker => { let seconds = d.between(5, 60); (Fault::Away { node: d.of(&makers).to_string(), seconds }, seconds) }
        };
        at += quiet + takes + 5;
        all.push((quiet, fault));
    }
    all
}

/// `all` with a node killed in the middle of a batch before the first fault, and after the one that follows, and after the next. They are not dealt with the others, so a seed has the faults it had.
pub(super) fn with_amid(all: Vec<(u64, Fault)>, seed: u64) -> Vec<(u64, Fault)> {
    let mut d = Dice(seed ^ 0xa31d);
    let mut parts = [Part::Settlement, Part::Vote, Part::Proof].into_iter().map(|part| (d.between(10, 40), Fault::Amid { part, seconds: d.between(1, 20) })).collect::<Vec<_>>().into_iter();
    let mut mixed: Vec<_> = all.into_iter().flat_map(|f| parts.next().into_iter().chain([f]).collect::<Vec<_>>()).collect();
    mixed.extend(parts);
    mixed
}

/// Who hands `part` out.
fn hands_out(part: Part, node: &str) -> bool {
    match part {
        Part::Settlement => node == "sequencer" || node.starts_with("producer-"),
        Part::Vote => node.starts_with("committee-"),
        Part::Proof => node.starts_with("prover-"),
    }
}

// --- The network while it runs ---

/// How long a node that was started again may take until it can do its work.
const BACK_WITHIN: Duration = Duration::from_secs(180);
/// Seconds from a batch to the next, about. Among many producers one slot of the ledger in forty has a block.
fn a_batch_takes(p: &Plan) -> u64 {
    if p.producers.is_empty() { 5 } else { 16 * p.slot_len.unwrap_or(1) }
}

pub(super) struct Running<'a> {
    pub p: &'a Plan,
    pub net: Net,
    /// What the checker is told.
    control: PathBuf,
    /// Everything that went wrong, with where to read of it.
    pub wrong: Mutex<Vec<String>>,
    /// Who the checker was told is down.
    down: Mutex<BTreeSet<String>>,
}

/// What those who signed `twice` had when the network `began`, if L1 has the stakes of all others and no more `now`.
pub(super) fn lost(mut began: BTreeMap<[u8; 32], u64>, now: &BTreeMap<[u8; 32], u64>, twice: &BTreeSet<[u8; 32]>) -> Result<Vec<u64>, String> {
    let had = twice.iter().map(|k| began.remove(k).ok_or("a liar who never had a stake")).collect::<Result<Vec<_>, _>>()?;
    if *now == began { Ok(had) } else { Err(format!("L1 has the stakes {now:?}, and those of the honest are {began:?}; who signed twice: {twice:?}")) }
}

impl Running<'_> {
    fn tell(&self, line: &str) -> Result<(), String> {
        let mut down = self.down.lock().unwrap_or_else(|e| e.into_inner());
        match line.split_once(' ') {
            Some(("down", n)) => drop(down.insert(n.into())),
            Some(("up", n)) => drop(down.remove(n)),
            _ => {}
        }
        let mut f = fs::OpenOptions::new().create(true).append(true).open(&self.control).map_err(|e| format!("{}: {e}", self.control.display()))?;
        f.write_all(format!("{} {line}\n", now().as_millis()).as_bytes()).map_err(|e| format!("{}: {e}", self.control.display()))
    }

    fn fails(&self, what: String) {
        eprintln!("!! {what}");
        self.wrong.lock().unwrap_or_else(|e| e.into_inner()).push(what);
    }

    fn url(&self, node: &str) -> Result<&str, String> {
        self.net.urls.get(node).map(String::as_str).ok_or_else(|| format!("no node {node}"))
    }

    /// `run <what>` of a process on its machine.
    fn control(&self, node: &str, what: &str) -> Result<(), String> {
        let m = self.p.on(node).ok_or_else(|| format!("{node} is on no machine"))?;
        m.sh(&format!("'{}/{node}/run' {what}", self.p.root(m))).map(|_| ())
    }

    /// Wait until `node` can do its work again, and say so: how long it took.
    fn back(&self, node: &str) -> Result<f64, String> {
        let (t, url) = (Instant::now(), format!("{}/ready", self.url(node)?));
        until(&format!("{node} ready again"), BACK_WITHIN, || get(&url).map(|_| ()))?;
        self.tell(&format!("up {node}"))?;
        Ok((t.elapsed().as_secs_f64() * 10.0).round() / 10.0)
    }

    /// Batches that Solana has settled, as anybody says who is up.
    pub fn settled(&self) -> Result<u64, String> {
        let mut last = String::from("nobody was asked");
        for n in ["light-client", "watchtower", "committee-0", "sequencer"] {
            match self.url(n).and_then(|u| get(&format!("{u}/status"))) {
                Ok(v) => match v["vault"]["seq"].as_u64() {
                    Some(n) => return Ok(n),
                    None => last = format!("{n} has not seen the vault"),
                },
                Err(e) => last = e,
            }
        }
        Err(last)
    }

    /// Kill one that has handed out `part` of a batch which L1 has not settled then: who it was, and the batch. A batch may be settled in the moment between, by the node itself or by another; then the
    /// node starts again and the next one is waited for, and `said` has each try.
    fn amid(&self, part: Part, said: &mut Value) -> Result<(String, u64), String> {
        let within = 3 * a_batch_takes(self.p);
        let mut tries = vec![];
        for _ in 0..12 {
            for m in &self.p.machines {
                let nodes: Vec<&str> = m.runs.iter().map(String::as_str).filter(|n| hands_out(part, n)).collect();
                if nodes.is_empty() {
                    continue;
                }
                let (root, binary) = (self.p.root(m), this_program()?);
                let word = clap::ValueEnum::to_possible_value(&part).ok_or("a part without a name")?;
                let text = m.sh(&format!("'{root}/{}/bin/{binary}' rehearse amid --root '{root}' --part {} --within-s {within} {}", nodes[0], word.get_name(), nodes.join(" ")))?;
                let Some((node, line)) = serde_json::from_str::<Option<(String, String)>>(text.trim()).map_err(|e| format!("{text}: {e}"))? else { continue };
                self.tell(&format!("down {node}"))?;
                let (batch, settled) = (part.batch(&line).ok_or("a line of no batch")?, self.settled()?);
                tries.push(json!({ "node": node, "said": line, "batch": batch, "settled_then": settled }));
                said["amid"] = json!(tries);
                if settled <= batch {
                    return Ok((node, batch));
                }
                self.control(&node, "start")?;
                self.back(&node)?;
            }
        }
        Err(format!("nobody was met in the middle of a batch that L1 had not settled: {tries:?}"))
    }

    /// Whoever signed two statements of one number has lost its stake, and nobody else has lost any, of what the network began with. A liar may lose its own before anybody uses the network.
    fn liars_lost(&self) -> Result<Value, String> {
        use crate::l1::L1Adapter as _;
        let twice = self.p.liars.iter().flat_map(|l| &l.nodes).filter(|(_, lie)| *lie == TWICE).map(|(node, _)| {
            let name = if node == "sequencer" { "operator".into() } else { node.clone() };
            Ok(crate::config::load_ed25519_signing_key(self.p.out().join(format!("net/keys/{name}.key")))?.verifying_key().to_bytes())
        }).collect::<Result<BTreeSet<_>, String>>()?;
        if twice.is_empty() {
            return Ok(Value::Null);
        }
        let m = crate::config::NetworkManifest::load(&self.net.manifest)?;
        let began = m.producers.iter().flat_map(|p| &p.list).map(|p| Ok((crate::config::decode_hex_exact::<32>("a producer's key", &p.ed25519_pubkey_hex)?, p.stake))).collect::<Result<BTreeMap<_, _>, String>>()?;
        let now = crate::l1::SolanaRpcL1Client::from_manifest(&m, None, None)?.observe_vault()?.stakers.into_iter().map(|s| (s.key, s.bonded)).collect();
        lost(began, &now, &twice).map(|had| json!({ "signed_twice": twice.len(), "lost": had }))
    }

    /// Whoever voted for two batches in a round, or gave what does not open one, was named for that by one that makes batches, and nobody else was. A member that is said to lie so and is not named
    /// may never have done it.
    fn members_named(&self) -> Result<(), String> {
        let mut said = String::new();
        for m in &self.p.machines {
            said += &m.sh(&alarms(&self.p.root(m)))?;
            said.push('\n');
        }
        let wrong: Vec<String> = [(VOTES, &["committee_double_vote"][..]), ("bends", &["committee_bad_release", "committee_bad_opening"])].into_iter().filter_map(|(lie, kinds)| {
            let who = self.p.liars.iter().flat_map(|l| &l.nodes).filter(|(_, of)| *of == lie);
            let liars: BTreeSet<u32> = who.filter_map(|(n, _)| n.strip_prefix("committee-")?.parse().ok()).collect();
            let named = named(&said, kinds);
            (named != liars).then(|| format!("members with the lie `{lie}`: {liars:?}; named for it by {}: {named:?}", kinds.join(" or ")))
        }).collect();
        if wrong.is_empty() { Ok(()) } else { Err(wrong.join("; ")) }
    }

    /// Do it, and undo it: what there is to say of it.
    fn breaks(&self, f: &Fault) -> Result<Value, String> {
        let begun = self.settled().ok();
        let mut said = json!({ "fault": f, "at_batch": begun });
        match f {
            Fault::Away { node, seconds } => {
                self.tell(&format!("down {node}"))?;
                self.control(node, "kill")?;
                std::thread::sleep(Duration::from_secs(*seconds));
                self.control(node, "start")?;
                said["ready_after_s"] = json!(self.back(node)?);
            }
            Fault::Amid { part, seconds } => {
                let (node, batch) = self.amid(*part, &mut said)?;
                std::thread::sleep(Duration::from_secs(*seconds));
                self.control(&node, "start")?;
                said["ready_after_s"] = json!(self.back(&node)?);
                let t = Instant::now();
                until(&format!("batch {batch} settled, of which {node} had handed something out"), Duration::from_secs(20 * a_batch_takes(self.p)), || {
                    if self.settled()? > batch { Ok(()) } else { Err("it is not".into()) }
                })?;
                said["settled_after_s"] = json!(t.elapsed().as_secs());
            }
            Fault::Behind { node, batches } => {
                self.tell(&format!("down {node}"))?;
                self.control(node, "kill")?;
                let (t, from) = (Instant::now(), begun.unwrap_or(0));
                // Without the sequencer, or a member too many, there are no batches to wait for.
                let _ = until("the others further", Duration::from_secs(2 * a_batch_takes(self.p) * batches), || if self.settled()? >= from + batches { Ok(()) } else { Err("not yet".into()) });
                said["away_s"] = json!(t.elapsed().as_secs());
                said["behind_by"] = json!(self.settled().unwrap_or(from).saturating_sub(from));
                self.control(node, "start")?;
                said["ready_after_s"] = json!(self.back(node)?);
            }
            Fault::Blank { node } => {
                self.tell(&format!("down {node}"))?;
                self.control(node, "kill")?;
                let m = self.p.on(node).ok_or("a node that is on no machine")?;
                m.sh(&format!("cd '{}/{node}'; rm -rf wal data; mkdir -m 700 wal", self.p.root(m)))?;
                self.control(node, "start")?;
                said["ready_after_s"] = json!(self.back(node)?);
            }
            Fault::Cut { machine, seconds } => {
                let m = self.p.machine(machine)?;
                let all: Vec<&String> = m.runs.iter().filter(|r| self.net.urls.contains_key(*r)).collect();
                all.iter().try_for_each(|n| self.tell(&format!("down {n}")))?;
                let each = |what: &str| m.sh(&format!("cd '{}'; for n in {}; do ./$n/run {what}; done", self.p.root(m), all.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" ")));
                let paused = each("pause");
                std::thread::sleep(Duration::from_secs(*seconds));
                each("resume")?;
                paused?;
                said["ready_after_s"] = json!(all.iter().map(|n| Ok((n.to_string(), self.back(n)?))).collect::<Result<BTreeMap<_, _>, String>>()?);
            }
            Fault::Far { ms, seconds } => {
                let m = self.p.machine(&self.p.solana.machine)?;
                let set = |ms: u64| m.sh(&format!("echo {ms} > '{0}/far/ms.new'; mv '{0}/far/ms.new' '{0}/far/ms'", self.p.root(m)));
                set(*ms)?;
                std::thread::sleep(Duration::from_secs(*seconds));
                set(0)?;
            }
        }
        Ok(said)
    }
}

fn get(url: &str) -> Result<Value, String> {
    match ureq::get(url).timeout(Duration::from_secs(12)).call() {
        Ok(r) => r.into_json::<Value>().map(|mut v| v.get_mut("ok").map(Value::take).unwrap_or(v)).map_err(|e| format!("{url}: {e}")),
        Err(ureq::Error::Status(s, r)) => Err(format!("{url}: {s} {}", r.into_string().unwrap_or_default().trim())),
        Err(e) => Err(e.to_string()),
    }
}

/// How long a machine may leave a call unanswered before it counts as away, in seconds.
const MACHINE_ANSWERS: u64 = 3;

/// Whether the machine at `addr` answers on `port`, if only that nothing is there.
pub(super) fn answers(addr: std::net::IpAddr, port: u16) -> bool {
    match std::net::TcpStream::connect_timeout(&SocketAddr::new(addr, port), Duration::from_secs(MACHINE_ANSWERS)) {
        Ok(_) => true,
        Err(e) => e.kind() == std::io::ErrorKind::ConnectionRefused,
    }
}

/// The port that `m` is called on once a second. Its `ssh` takes many calls that ask for nothing as an attack, and then drops those that this command needs; so that one is only for a machine that lets
/// no call through to a port where nobody listens.
fn called_on(m: &Machine) -> u16 {
    const NOBODYS: u16 = 9;
    if answers(m.addr, NOBODYS) { NOBODYS } else { 22 }
}

/// When a machine did not answer at all, until `done`. No node of it can then, whatever it does, so the checker is told that they are cut off, as in [`Fault::Cut`], and that they are back when each can do
/// its work again. What they owe afterwards they owe as before.
fn machines_away(r: &Running<'_>, done: &AtomicBool) -> Vec<Value> {
    let (mut away, mut since) = (vec![], BTreeMap::new());
    let ports: BTreeMap<&str, u16> = r.p.machines.iter().filter(|m| !m.is_here()).map(|m| (m.name.as_str(), called_on(m))).collect();
    let told = |e: Result<(), String>| e.unwrap_or_else(|e| r.fails(format!("a machine that did not answer: {e}")));
    while !done.load(Ordering::SeqCst) {
        // This command would not run either on a machine of its own that does not answer.
        for m in r.p.machines.iter().filter(|m| !m.is_here()) {
            // One that a fault has down is that fault's to bring back.
            let nodes = || m.runs.iter().filter(|n| r.net.urls.contains_key(*n) && !r.down.lock().unwrap_or_else(|e| e.into_inner()).contains(*n)).cloned().collect::<Vec<String>>();
            let there = answers(m.addr, ports[m.name.as_str()]);
            match (there, since.contains_key(&m.name)) {
                (false, false) => {
                    let cut = nodes();
                    cut.iter().for_each(|n| told(r.tell(&format!("down {n}"))));
                    since.insert(&m.name, (now().as_secs() - MACHINE_ANSWERS, cut));
                }
                (true, true) => {
                    let (from, cut) = since.remove(&m.name).unwrap_or_default();
                    away.push(json!({ "machine": m.name, "from": from, "seconds": now().as_secs() - from }));
                    cut.iter().for_each(|n| told(r.back(n).map(drop)));
                }
                _ => {}
            }
        }
        std::thread::sleep(Duration::from_secs(1));
    }
    away.extend(since.into_iter().map(|(m, (from, _))| json!({ "machine": m, "from": from, "seconds": now().as_secs() - from })));
    away
}

// --- People ---

/// Lamports that each line of people pays its deposits and fees with.
const PURSE: u64 = 1_000_000_000_000;

#[derive(Default)]
struct Been {
    good: Vec<f64>,
    failed: u32,
    /// What each who went the whole way did, and in which batches.
    each: Vec<Value>,
    /// Who came when no more were to come, to be there for those who were still on the way.
    company: u32,
}

/// Somebody who counts and is on the way, for as long as this is there.
struct OnTheWay<'a>(&'a AtomicU32);

impl<'a> OnTheWay<'a> {
    fn of(going: &'a AtomicU32) -> Self {
        going.fetch_add(1, Ordering::SeqCst);
        OnTheWay(going)
    }
}

impl Drop for OnTheWay<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

/// The alarms about members in the logs of those in `root` who make batches. A machine may have none of them, and a log no alarm; one that cannot be read is an error.
pub(super) fn alarms(root: &str) -> String {
    format!("cd '{root}'; for f in sequencer/log producer-*/log; do if [ -f \"$f\" ]; then {{ grep -a 'ALARM committee_' \"$f\" || [ $? = 1 ]; }} | cut -c1-200; fi; done | sort -u")
}

/// The members that these lines of logs name in an alarm of one of `kinds`.
pub(super) fn named(said: &str, kinds: &[&str]) -> BTreeSet<u32> {
    let of = |l: &str| {
        let (kind, detail) = l.split_once("ALARM ")?.1.split_once(": ")?;
        kinds.contains(&kind).then(|| detail.split_once("member ")?.1.split(' ').next()?.parse().ok())?
    };
    said.lines().filter_map(of).collect()
}

/// What a journey said last, which is what it did. A step that it left out without being told to is one that this network does not give people, and nobody else would say so.
pub(super) fn did(log: &str, orders: bool) -> Result<Value, String> {
    let v: Value = log.lines().last().and_then(|l| serde_json::from_str(l).ok()).ok_or("the journey did not say what it did")?;
    let out = v["left_out"].as_array().ok_or("the journey did not say what it left out")?;
    match out.iter().filter(|s| orders || *s != crate::journey::ORDERS).map(|s| s.to_string()).collect::<Vec<_>>() {
        o if o.is_empty() => Ok(v),
        o => Err(format!("went the way without {}: the network has not what it takes", o.join(", "))),
    }
}

/// One person after another goes the whole way by the front, until `done`. A private order is met by another's, so whoever is still on the way then is not left alone: others come, who do not count, and go
/// when the last of those has gone (`going`). Each has keys, and an address on the internet as the front sees it, of their own.
#[allow(clippy::too_many_arguments)]
fn line(r: &Running<'_>, n: u32, orders: bool, front: &str, dir: &Path, payer: &Path, done: &AtomicBool, going: &AtomicU32, been: &Mutex<Been>) -> Result<(), String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    for i in 0u32.. {
        let company = done.load(Ordering::SeqCst);
        if company && going.load(Ordering::SeqCst) == 0 {
            break;
        }
        let counted = (!company).then(|| OnTheWay::of(going));
        let from = Ipv4Addr::new(10, n as u8, (i >> 8) as u8, i as u8);
        let l = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
        let door = door::Door::open(l, front, from)?;
        let at = dir.join(format!("{n}-{i}"));
        fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        let log = fs::File::create(at.join("log")).map_err(|e| format!("{}: {e}", at.display()))?;
        let too = log.try_clone().map_err(|e| e.to_string())?;
        let t = Instant::now();
        let mut journey = Command::new(&me)
            .args(["journey", "--patience-s", "600", "--manifest", &format!("http://{}/node", door.at), "--dir", &at.to_string_lossy(), "--payer-key", &payer.to_string_lossy()])
            .args((!orders).then_some("--no-private-orders"))
            .stdin(Stdio::null()).stdout(log).stderr(too).spawn().map_err(|e| format!("journey: {e}"))?;
        let went = loop {
            if let Some(s) = journey.try_wait().map_err(|e| format!("journey: {e}"))? {
                break s;
            }
            if company && going.load(Ordering::SeqCst) == 0 {
                let _ = journey.kill();
            }
            std::thread::sleep(Duration::from_millis(100));
        };
        drop((door, counted));
        if company {
            been.lock().unwrap_or_else(|e| e.into_inner()).company += 1;
            std::thread::sleep(Duration::from_secs(10).saturating_sub(t.elapsed()).min(Duration::from_secs(2)));
            continue;
        }
        let text = fs::read_to_string(at.join("log")).unwrap_or_default();
        let went = if went.success() { did(&text, orders) } else { Err(text.lines().last().unwrap_or("said nothing").to_string()) };
        let mut b = been.lock().unwrap_or_else(|e| e.into_inner());
        match went {
            Ok(mut v) => {
                b.good.push(t.elapsed().as_secs_f64());
                v["person"] = json!(format!("{n}-{i}"));
                b.each.push(v);
                drop(b);
                let _ = fs::remove_file(at.join("log"));
            }
            Err(why) => {
                b.failed += 1;
                drop(b);
                r.fails(format!("person {n}-{i}: {why} ({})", at.join("log").display()));
                // Nobody comes sooner behind one who was turned away at the door.
                std::thread::sleep(Duration::from_secs(10).saturating_sub(t.elapsed()));
            }
        }
    }
    Ok(())
}

// --- The whole ---

/// The checker. It goes on when a statement breaks, so that what comes of that is seen too, and fails at the end.
struct Watcher {
    process: Child,
    report: PathBuf,
    log: PathBuf,
}

impl Watcher {
    fn start(net: &Net, within: u64, control: &Path, results: &Path) -> Result<Self, String> {
        let (report, log) = (results.join("watch.json"), results.join("watch.log"));
        let out = fs::File::create(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let too = out.try_clone().map_err(|e| e.to_string())?;
        let mut c = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
        c.args(["watch", "--manifest"]).arg(&net.manifest).arg("--control").arg(control).arg("--report").arg(&report).args(["--go-on", "--within", &within.to_string()]);
        for (n, u) in &net.urls {
            c.args(["--node", &format!("{n}={u}")]);
        }
        let process = c.stdin(Stdio::null()).stdout(out).stderr(too).spawn().map_err(|e| format!("watch: {e}"))?;
        Ok(Watcher { process, report, log })
    }

    fn ended(&mut self) -> bool {
        !matches!(self.process.try_wait(), Ok(None))
    }

    fn verdict(mut self) -> Result<(), String> {
        let begun = Instant::now();
        while !self.ended() {
            if begun.elapsed() > Duration::from_secs(60) {
                let _ = self.process.kill();
                let _ = self.process.wait();
                return Err(format!("the checker does not end ({})", self.log.display()));
            }
            std::thread::sleep(Duration::from_millis(200));
        }
        if self.process.wait().map_err(|e| e.to_string())?.success() { Ok(()) } else { Err(format!("the checker says that a statement broke: {}", self.report.display())) }
    }
}

/// The seed of a run, which is printed so that the run can be had again.
fn seed(a: &RunArgs) -> Result<u64, String> {
    let seed = match a.seed {
        Some(s) => s,
        None => u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes")) >> 32,
    };
    println!("seed      {seed}");
    Ok(seed)
}

pub fn use_it(p: &Plan, a: &RunArgs) -> Result<(), String> {
    used(p, a, seed(a)?, Net::of(p).map_err(|e| format!("no network of this plan is up: {e}"))?)
}

pub fn run(p: &Plan, a: &RunArgs) -> Result<(), String> {
    let seed = seed(a)?;
    let ran = up(p).and_then(|net| used(p, a, seed, net));
    let gone = down(p);
    match (ran, gone) {
        (Ok(()), gone) => gone,
        (Err(e), Ok(())) => Err(e),
        (Err(e), Err(f)) => Err(format!("{e}\n{f}")),
    }
}

/// The network from the moment it is ready until nobody uses it any more.
fn used(p: &Plan, a: &RunArgs, seed: u64, net: Net) -> Result<(), String> {
    let mut steps = Steps::of(p)?;
    // One network may be used more than once, and each time has results of its own.
    for n in 1.. {
        let dir = steps.dir.join(format!("use-{n}"));
        if !dir.exists() {
            fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            steps.dir = dir;
            break;
        }
    }
    let front = p.on("front").map(|m| SocketAddr::new(m.addr, p.port(FRONT)).to_string()).ok_or("people come by the front, and the plan has none")?;
    let control = steps.dir.join("watch.control");
    let mut watcher = Watcher::start(&net, a.within, &control, &steps.dir)?;
    let r = Running { p, net, control, wrong: Mutex::default(), down: Mutex::default() };
    let plan = if a.calm { vec![] } else { faults(p, seed, a.minutes) };
    let plan = if a.amid { with_amid(plan, seed) } else { plan };
    let text = serde_json::to_string_pretty(&plan).map_err(|e| e.to_string())?;
    fs::write(steps.dir.join("faults.json"), text).map_err(|e| e.to_string())?;

    let people = steps.dir.join("people");
    let purses = steps.step("a purse for each line of people", || {
        let keys = p.out().join("solana-keys");
        (0..a.people).map(|n| {
            let path = keys.join(format!("person-{n}.json"));
            let to = solana_key(&path)?;
            crate::bootstrap::pay(&r.net.manifest, &keys.join("deployer.json"), &to, PURSE)?;
            Ok(path)
        }).collect::<Result<Vec<_>, String>>()
    })?;
    if p.liars.iter().flat_map(|l| l.nodes.values()).any(|l| l == TWICE) {
        r.tell("expect conviction")?;
    }
    let (first, done, been) = (r.settled()?, AtomicBool::new(false), Mutex::new(Been::default()));
    let (mut happened, mut away, mut held, mut stood) = (vec![], vec![], memory::Held::default(), None);
    let steps_dir = steps.dir.clone();
    let went: Result<(), String> = steps.step(&format!("{} minutes of use, {} people at a time, seed {seed}", a.minutes, a.people), || {
        let (all_gone, going) = (AtomicBool::new(false), AtomicU32::new(0));
        std::thread::scope(|s| {
            let lines: Vec<_> = purses.iter().enumerate().map(|(n, payer)| {
                let (r, front, people, done, going, been) = (&r, &front, &people, &done, &going, &been);
                s.spawn(move || {
                    if let Err(e) = line(r, n as u32, !a.no_private_orders, front, people, payer, done, going, been) {
                        r.fails(format!("line {n} of people: {e}"));
                    }
                })
            }).collect();
            let machines = s.spawn(|| machines_away(&r, &all_gone));
            let memory = s.spawn(|| memory::watch(&r, &steps_dir.join("memory.tsv"), &all_gone));
            // One that makes batches alone makes none while nobody wants anything.
            let still = (!p.producers.is_empty()).then(|| s.spawn(|| still::watch(&r, &all_gone)));
            let begun = Instant::now();
            let over = || begun.elapsed() > Duration::from_secs(60 * a.minutes);
            let mut next = plan.iter().peekable();
            while !over() || a.every_fault && next.peek().is_some() {
                if watcher.ended() {
                    r.fails("the checker ended before the network did".into());
                    break;
                }
                let Some((quiet, f)) = next.next() else { std::thread::sleep(Duration::from_secs(1)); continue };
                std::thread::sleep(Duration::from_secs(*quiet));
                match r.breaks(f) {
                    Ok(v) => {
                        println!("   {v}");
                        happened.push(v);
                    }
                    Err(e) => {
                        r.fails(format!("after {f:?}: {e}"));
                        break;
                    }
                }
            }
            done.store(true, Ordering::SeqCst);
            // Whoever is on the way goes it to the end, and the checker looks on for as long.
            lines.into_iter().for_each(|l| drop(l.join()));
            all_gone.store(true, Ordering::SeqCst);
            away = machines.join().unwrap_or_default();
            held = memory.join().unwrap_or_default();
            stood = still.and_then(|s| s.join().ok());
        });
        Ok(())
    });
    went?;
    let last = r.settled();
    let liars = r.liars_lost().map_err(|e| r.fails(e)).ok();
    if let Err(e) = r.members_named() {
        r.fails(e);
    }
    let end = if a.to_the_end { steps.step("the end of the network", || r.ends(&people)).map_err(|e| r.fails(e)).ok() } else { None };
    let (_, stopped) = (r.tell("stop"), watcher.verdict());
    if let Err(e) = stopped {
        r.fails(e);
    }
    let b = been.into_inner().unwrap_or_else(|e| e.into_inner());
    let mut took = b.good.clone();
    took.sort_by(f64::total_cmp);
    let wrong = r.wrong.into_inner().unwrap_or_else(|e| e.into_inner());
    let batches = last.as_ref().map(|l| l.saturating_sub(first)).ok();
    let summary = json!({
        "build": crate::BUILD, "plan": p.name, "seed": seed, "minutes": a.minutes, "batches": batches,
        "people": { "good": b.good.len(), "failed": b.failed, "median_s": took.get(took.len() / 2).map(|t| t.round()), "longest_s": took.last().map(|t| t.round()), "each": b.each, "company": b.company },
        "kind": p.kind, "settled_by": p.settled_by, "producers": p.producers, "private_orders": !a.no_private_orders,
        "liars": p.liars.as_ref().map(|l| &l.nodes), "liars_lost": liars,
        "faults": happened, "machines_away": away, "memory": held.said(), "node_mb": p.node_mb, "stood_still": stood.map(|s| s.said()), "end": end, "wrong": wrong,
    });
    fs::write(steps.dir.join("result.json"), serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())? + "\n").map_err(|e| e.to_string())?;
    println!("{batches:?} batches, {} people went their whole way and {} did not, {} faults", b.good.len(), b.failed, happened.len());
    away.iter().for_each(|a| println!("a machine did not answer, which is no node's doing: {a}"));
    println!("result    {}", steps.dir.join("result.json").display());
    if wrong.is_empty() { Ok(()) } else { Err(format!("{} things went wrong:\n{}", wrong.len(), wrong.join("\n"))) }
}
