// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared rehearse`: a network over several machines, on a validator of its own, up and down by one command.
//!
//! A [`Plan`] says which machines there are and what runs on each. `up` looks at the machines, starts a validator on one of them, deploys the vault's programs, makes the network's keys, opens its
//! vault and starts its nodes, by the same steps that a public network is made by: [`crate::cli::generate_cluster_configs`], [`crate::bootstrap`] and the script of [`crate::deploy`]. `down` stops
//! all of it and leaves nothing.
//!
//! **What is where.** All that a machine has of a rehearsal is under one directory, `<dir>/<name>`, with a file in it that says whose it is ([`MARK`]), and a directory in that for each process
//! ([`crate::deploy::Control`]). So `down` needs the plan and nothing that `up` might not have written: it stops each process by the number in its directory, looks whether one is left that nobody
//! has a number of, and removes the directory. It works after an `up` that failed half-way, and twice.
//!
//! The machine that the command runs on needs `ssh` and `rsync` to every machine of the plan, its own among them. It keeps the keys while the network is there, and the results.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use clap::Subcommand;
use ed25519_dalek::SigningKey;
use serde::{Deserialize, Serialize};
use solana_address::Address as Pubkey;

use crate::cli::{KeygenOptions, fresh_secret, generate_cluster_configs};
use crate::config::{ClusterManifest, L1ExecutionKind, RoleConfig, RoleKind};
use crate::deploy::{Control, HERE, Processes, Start, emit_deployment, plain};

pub(crate) mod amid;
mod far;
mod run;

#[derive(Debug, Subcommand)]
pub enum RehearseCmd {
    /// Run two independent custody books and one certified arbiter in this process.
    AtomicVaults,
    /// Make the network of a plan and wait until each of its nodes can do its work and every machine reaches it.
    Up {
        #[arg(long)]
        plan: PathBuf,
    },
    /// Make the network of a plan, have people use it while things break as a seed says and `watch` stands over it, and take it down.
    Run {
        #[arg(long)]
        plan: PathBuf,
        #[command(flatten)]
        how: run::RunArgs,
    },
    /// The same with a network that `up` made, which stays afterwards.
    Use {
        #[arg(long)]
        plan: PathBuf,
        #[command(flatten)]
        how: run::RunArgs,
    },
    /// Stop every process of a plan's network on every machine, keep the logs, and remove all else. Also after an `up` that failed, and as often as you like.
    Down {
        #[arg(long)]
        plan: PathBuf,
    },
    /// Between two uses of a network of producers: Solana goes on past the turn of the stakes' epoch, some nine days later, and the network has to go on in the new one.
    Turn {
        #[arg(long)]
        plan: PathBuf,
        #[command(flatten)]
        how: run::turn::TurnArgs,
    },
    /// Pass requests to Solana on, each so many milliseconds later as the file `ms` says at the time.
    #[command(hide = true)]
    Far {
        #[arg(long)]
        bind_addr: String,
        #[arg(long)]
        to: String,
        #[arg(long)]
        ms: PathBuf,
    },
    /// Kill the first of these nodes of this machine that says that it is in the middle of a batch, and say which it was.
    #[command(hide = true)]
    Amid {
        #[arg(long)]
        root: PathBuf,
        #[arg(long)]
        part: amid::Part,
        #[arg(long)]
        within_s: u64,
        nodes: Vec<String>,
    },
}

pub fn run(cmd: RehearseCmd) -> Result<(), String> {
    match cmd {
        RehearseCmd::AtomicVaults => {
            println!("{}", crate::layers::proof_vaults::run()?);
            Ok(())
        }
        RehearseCmd::Up { plan } => {
            let p = Plan::load(&plan)?;
            up(&p).map(|_| ()).map_err(|e| format!("{e}\n`solana-squared rehearse down --plan {}` stops what was started, keeps the logs and removes the rest", plan.display()))
        }
        RehearseCmd::Run { plan, how } => run::run(&Plan::load(&plan)?, &how),
        RehearseCmd::Use { plan, how } => run::use_it(&Plan::load(&plan)?, &how),
        RehearseCmd::Down { plan } => down(&Plan::load(&plan)?),
        RehearseCmd::Turn { plan, how } => run::turn::turn(&Plan::load(&plan)?, &how),
        RehearseCmd::Far { bind_addr, to, ms } => far::run(&bind_addr, &to, &ms),
        RehearseCmd::Amid { root, part, within_s, nodes } => {
            println!("{}", serde_json::json!(amid::kill(&root, &nodes, part, Duration::from_secs(within_s))?));
            Ok(())
        }
    }
}

// --- The plan ---

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    /// One sequencer makes every batch and a committee certifies it.
    #[default]
    OneSequencer,
    /// The committee are producers with stakes, and each makes the blocks of the slots it wins.
    Samasika,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SettledBy {
    /// L1 checks a proof of each batch.
    #[default]
    Proof,
}

/// `rehearsal.toml`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Plan {
    pub name: String,
    #[serde(default)]
    pub kind: Kind,
    #[serde(default)]
    pub settled_by: SettledBy,
    /// Fund the demo books at creation. Configure their directory and check settlement before reporting ready.
    #[serde(default)]
    pub rich: bool,
    /// The longest that any process of it runs, whatever happens to this command.
    pub hours: u32,
    /// The nodes have the ports from here on, as `keygen` gives them, and what is beside them those from 200 later on.
    pub base_port: u16,
    /// Stakes, one for each producer of a network that has them.
    #[serde(default)]
    pub producers: Vec<u64>,
    /// Members of a committee that may be corrupt (default: as many as a third allows).
    #[serde(default)]
    pub fault_bound: Option<u32>,
    #[serde(default = "lease_slots")]
    pub lease_slots: u64,
    #[serde(default = "wind_slots")]
    pub wind_slots: u64,
    #[serde(default = "first_epoch")]
    pub first_epoch: u64,
    #[serde(default = "max_seqs")]
    pub max_seqs: u64,
    /// Slots of Solana in one of the ledger's. Among many producers one of these in forty has a block, so there it is one unless the plan says otherwise: a block every 16 seconds.
    #[serde(default)]
    pub slot_len: Option<u64>,
    /// Producers have the private lottery alone, with its empty blocks, as `keygen --lottery-only` makes them (default: they make batches on demand, as every new network's do).
    #[serde(default)]
    pub lottery_only: bool,
    /// Tickets of a slab, a power of two (default: as `keygen` has it). The members make the next slab when three quarters of one are given, which a rehearsal comes to with few.
    #[serde(default)]
    pub tickets: Option<u32>,
    /// Megabytes that a node other than a prover may have for itself while the network is used. More is a failure (default: it is written down, and nothing is said of it).
    #[serde(default)]
    pub node_mb: Option<u64>,
    #[serde(default)]
    pub gather_ms: Option<u64>,
    /// How long a round of the members may take, at every node (default: as `keygen` has it).
    #[serde(default)]
    pub round_timeout_ms: Option<u64>,
    /// What the sequencer settles for nothing (default: as on a public network, 50 batches and then one in four minutes, and whoever comes then waits).
    #[serde(default)]
    pub purse: Option<crate::purse::PurseToml>,
    /// What the front takes of one address and of all, by the names that its `[limits]` have (default: as on a public network, where all together may act sixty times a minute).
    #[serde(default)]
    pub front_limits: toml::Table,
    /// Where the network's keys are while it is there, and the results stay (default: beside the plan, under its name).
    #[serde(default)]
    pub out: Option<PathBuf>,
    /// The built web app that the front serves.
    #[serde(default)]
    pub page: Option<PathBuf>,
    /// Members and producers that do not follow the protocol.
    #[serde(default)]
    pub liars: Option<Liars>,
    pub solana: Solana,
    #[serde(rename = "machine")]
    pub machines: Vec<Machine>,
}

fn lease_slots() -> u64 {
    9_000
}
fn wind_slots() -> u64 {
    9_000
}
fn first_epoch() -> u64 {
    64
}
fn max_seqs() -> u64 {
    1_024
}

/// Who lies, with a program of its own: everybody else runs the program that this command is.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Liars {
    /// `solana-squared` built with the feature `liars`, which no release has.
    pub program: PathBuf,
    /// The lie of each: `silent`, `bends` or `two-votes` of a member, `two-statements` of a producer.
    pub nodes: BTreeMap<String, String>,
}

/// The lie by which a staker loses its stake.
pub(crate) const TWICE: &str = "two-statements";
/// The lie for which whoever makes batches names a member.
pub(crate) const VOTES: &str = "two-votes";

/// The validator, and the programs that are deployed to it. Without `tools` it is `l1-server`, the embedded L1 of a localnet, whose slots pass when they are told to.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Solana {
    /// The machine it runs on, by its name in the plan.
    pub machine: String,
    /// The directory there with `solana-test-validator` and `solana`.
    #[serde(default)]
    pub tools: Option<PathBuf>,
    /// A file with the features that it is to lack, one on each line, as a cluster lacks them.
    #[serde(default)]
    pub features_off: Option<PathBuf>,
    /// The vault program (default: the one that Lean writes, if it is enough for the network).
    #[serde(default)]
    pub vault: Option<PathBuf>,
    /// `dsig_solana_sbf.so`, by whose word private notes leave a frozen vault.
    pub verifier: PathBuf,
    /// Deploy the seven-instruction vault beside the verifier of the two named circuits.
    #[serde(default)]
    pub custody: bool,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Machine {
    pub name: String,
    /// `<user>@<host>`, as `ssh` on this machine takes it. Without it, it is this machine.
    #[serde(default = "here")]
    pub ssh: String,
    /// Its address on a network that the machines have to themselves. Everything listens there: the nodes' token goes over it as it is.
    pub addr: std::net::IpAddr,
    /// An absolute directory that is there. The rehearsal makes one in it.
    pub dir: String,
    /// What each process is started under, as `env SWARM_MEM_MAX={gb}G swarm-build`.
    #[serde(default)]
    pub under: Option<String>,
    /// Threads of each node on it.
    #[serde(default)]
    pub threads: Option<usize>,
    /// Nothing is started with less than this free.
    #[serde(default = "disk_gb")]
    pub disk_gb: u64,
    /// `sequencer`, `producer-1`, `committee-0..3`, `prover-0`, `watchtower`, `light-client`, and beside the nodes `front`, `faucet`, `explorer`; `follower-0` and `outside-prover-0` are strangers, who have the front's address and nothing else.
    pub runs: Vec<String>,
}

fn disk_gb() -> u64 {
    40
}
fn here() -> String {
    format!("me@{HERE}")
}

/// Whether `what` runs beside the nodes that `keygen` makes: what strangers use, and strangers who go by the front alone.
fn beside_them(what: &str) -> bool {
    ["faucet", "explorer", "front"].contains(&what) || what.starts_with(FOLLOWER) || what.starts_with(OUTSIDE)
}
const FOLLOWER: &str = "follower-";
const OUTSIDE: &str = "outside-prover-";

/// Ports after [`Plan::base_port`] of what is no node.
const SOLANA: u16 = 200;
const AIRDROP: u16 = 201;
const GOSSIP: u16 = 202;
const FAR: u16 = 203;
const FRONT: u16 = 204;
const FAUCET: u16 = 205;
const EXPLORER: u16 = 206;
const DYNAMIC: u16 = 210;
const DYNAMIC_LAST: u16 = 245;
const FOLLOWERS: u16 = 246;
const LAST: u16 = FOLLOWERS + MOST_FOLLOWERS - 1;
const MOST_FOLLOWERS: u16 = 20;

/// The names of `word`, which may end in a range: `committee-0..3` is four.
fn names(word: &str) -> Result<Vec<String>, String> {
    let Some((first, last)) = word.split_once("..") else { return Ok(vec![word.into()]) };
    let bad = || format!("{word:?}: a range is written `committee-0..3`");
    let (role, first) = first.rsplit_once('-').ok_or_else(bad)?;
    let (a, b) = (first.parse::<u32>().map_err(|_| bad())?, last.parse::<u32>().map_err(|_| bad())?);
    if a > b { Err(bad()) } else { Ok((a..=b).map(|i| format!("{role}-{i}")).collect()) }
}

impl Plan {
    pub fn load(path: &Path) -> Result<Self, String> {
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut p: Plan = toml::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
        let beside = fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display()))?.parent().ok_or("the plan is in no directory")?.to_path_buf();
        let at = |f: &mut PathBuf| *f = beside.join(&*f);
        p.out = Some(beside.join(p.out.as_deref().unwrap_or(Path::new(&p.name))));
        at(&mut p.solana.verifier);
        [&mut p.page, &mut p.solana.vault, &mut p.solana.features_off].into_iter().flatten().for_each(at);
        if let Some(l) = &mut p.liars {
            at(&mut l.program);
        }
        for m in &mut p.machines {
            m.dir = m.dir.trim_end_matches('/').into();
            m.runs = m.runs.iter().map(|w| names(w)).collect::<Result<Vec<_>, _>>()?.concat();
        }
        p.check().map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(p)
    }

    /// Every word of it that a shell sees means itself there.
    fn check(&self) -> Result<(), String> {
        plain("name", &self.name, "._-")?;
        if self.name.starts_with('.') {
            return Err("name begins with a dot".into());
        }
        if self.hours == 0 || self.base_port < 1024 || self.base_port > u16::MAX - LAST {
            return Err("hours is at least 1, and base_port leaves room for the ports of a network".into());
        }
        self.front_limits.clone().try_into::<crate::front::Limits>().map_err(|e| format!("front_limits: {e}"))?;
        let mut of: BTreeMap<&str, &str> = BTreeMap::new();
        for m in &self.machines {
            plain("a machine's name", &m.name, "._-")?;
            plain("ssh", &m.ssh, "@._-:")?;
            plain("dir", &m.dir, "/._-")?;
            if !m.ssh.contains('@') || !m.dir.starts_with('/') || m.dir.len() < 2 || m.dir.split('/').any(|p| p == "..") {
                return Err(format!("machine {}: ssh is `<user>@<host>`, and dir an absolute directory", m.name));
            }
            for r in &m.runs {
                plain("runs", r, "-")?;
                if let Some(other) = of.insert(r, &m.name) {
                    return Err(format!("{r} runs twice: on {other} and on {}", m.name));
                }
            }
        }
        let distinct: BTreeSet<_> = self.machines.iter().map(|m| &m.name).collect();
        let hosts: BTreeSet<_> = self.machines.iter().map(|m| (&m.ssh, &m.dir)).collect();
        if distinct.len() != self.machines.len() || hosts.len() != self.machines.len() {
            return Err("two machines of one name, or one directory twice".into());
        }
        let chain = self.machine(&self.solana.machine)?;
        if self.rich && self.on("front").is_none() {
            return Err("a rich rehearsal needs a front for its gateway checks".into());
        }
        match &self.solana.tools {
            Some(t) => plain("solana.tools", &t.to_string_lossy(), "/._-")?,
            None if !chain.is_here() || (!self.solana.custody && self.solana.vault.is_none()) || self.solana.features_off.is_some() => {
                return Err("without solana.tools the L1 is this program's own: it runs on this machine, has every feature, and vault names its program".into());
            }
            None => {}
        }
        for r in self.machines.iter().flat_map(|m| &m.runs).filter(|r| r.starts_with(FOLLOWER) || r.starts_with(OUTSIDE)) {
            if self.on("front").is_none() {
                return Err(format!("{r} is a stranger and comes by the front, which runs nowhere"));
            }
            if r.strip_prefix(FOLLOWER).is_some_and(|i| i.parse::<u16>().ok().is_none_or(|i| i >= MOST_FOLLOWERS)) {
                return Err(format!("{r}: followers are numbered from 0, and there are at most {MOST_FOLLOWERS}"));
            }
        }
        if let Some(l) = &self.liars {
            for (node, lie) in &l.nodes {
                let can = match lie.as_str() {
                    "silent" | "bends" | VOTES => node.starts_with("committee-"),
                    TWICE => node == "sequencer" || node.starts_with("producer-"),
                    _ => false,
                };
                if !can || self.on(node).is_none() {
                    return Err(format!("liars: {node} = {lie:?}: `silent`, `bends` and `{VOTES}` are a member's, `{TWICE}` a producer's, and the node runs on a machine"));
                }
            }
            let (members, wrong) = (self.of("committee-"), l.nodes.keys().filter(|n| n.starts_with("committee-")).count() as u32);
            if wrong > self.fault_bound.unwrap_or(members.saturating_sub(1) / 3) {
                return Err(format!("liars: {wrong} members of {members} are more than the protocol bears"));
            }
        }
        if (self.kind == Kind::Samasika) == self.producers.is_empty() {
            return Err("producers has the stakes of a network of kind samasika, and of no other".into());
        }
        if self.of("prover-") == 0 {
            return Err("nobody proves, and L1 takes nothing but proofs".into());
        }
        Ok(())
    }

    fn machine(&self, name: &str) -> Result<&Machine, String> {
        self.machines.iter().find(|m| m.name == name).ok_or_else(|| format!("no machine {name:?} in the plan"))
    }

    /// The machine on which `what` runs.
    fn on(&self, what: &str) -> Option<&Machine> {
        self.machines.iter().find(|m| m.runs.iter().any(|r| r == what))
    }

    /// How many are called `role` and a number.
    fn of(&self, role: &str) -> u32 {
        self.machines.iter().flat_map(|m| &m.runs).filter(|r| r.starts_with(role)).count() as u32
    }

    fn out(&self) -> &Path {
        self.out.as_deref().expect("`load` says where")
    }

    /// The network as strangers reach it.
    fn front_url(&self) -> Result<String, String> {
        let m = self.on("front").ok_or("the plan has no front")?;
        Ok(format!("http://{}/node", std::net::SocketAddr::new(m.addr, self.port(FRONT))))
    }

    /// Where `what` listens on `m`, if it is a follower.
    fn follower(&self, m: &Machine, what: &str) -> Option<std::net::SocketAddr> {
        let i = what.strip_prefix(FOLLOWER)?.parse::<u16>().ok()?;
        Some(std::net::SocketAddr::new(m.addr, self.port(FOLLOWERS + i)))
    }

    fn port(&self, after: u16) -> u16 {
        self.base_port + after
    }

    /// Where the directory of the rehearsal is on `m`.
    fn root(&self, m: &Machine) -> String {
        format!("{}/{}", m.dir, self.name)
    }

    fn processes(&self) -> Processes {
        let host = |m: &Machine| m.ssh.split_once('@').map_or(String::new(), |s| s.1.to_string());
        Processes { hours: self.hours, under: self.machines.iter().filter_map(|m| Some((host(m), m.under.clone()?))).collect() }
    }

    fn keygen(&self, net: &Path, at: &Programs) -> Result<KeygenOptions, String> {
        let members = if self.producers.is_empty() { self.of("committee-") } else { self.producers.len() as u32 };
        let made = KeygenOptions::new(net);
        let slot_len = self.slot_len.unwrap_or(if self.producers.is_empty() { made.slot_len } else { 1 });
        Ok(KeygenOptions {
            name: self.name.clone(),
            committee_size: members,
            fault_bound: self.fault_bound.unwrap_or(members.saturating_sub(1) / 3),
            provers: self.of("prover-"),
            ticket_bits: 0,
            tickets: self.tickets.unwrap_or(made.tickets),
            base_port: self.base_port,
            l1_rpc_url: Some(self.solana_url()?),
            execution: L1ExecutionKind::in_room(crate::cli::ROOM),
            max_seqs: self.max_seqs,
            first_epoch: self.producers.is_empty().then_some(self.first_epoch.min(self.max_seqs)),
            custody: self.solana.custody,
            agent_lamports: if self.rich { crate::agent::DESK_LAMPORTS } else { 0 },
            program_id: Some(at.vault),
            exit_verifier: Some(at.verifier),
            slot_len,
            two_gear: !self.producers.is_empty() && !self.lottery_only,
            lease_slots: self.lease_slots,
            // A lease may be longer than an epoch, for a turn of one, and the time that a stake stays bound may not.
            unbond_slots: self.lease_slots.min(crate::cli::most_unbond(slot_len)),
            wind_slots: self.wind_slots,
            producers: self.producers.clone(),
            slot_orders: self.kind == Kind::Samasika,
            public_url: self.on("front").is_some().then(|| self.front_url()).transpose()?,
            // Whoever has both relays sees who asks what, and `deploy` wants a machine for each.
            relays: Some(0),
            ..made
        })
    }

    /// Solana as the nodes and the people reach it.
    fn solana_url(&self) -> Result<String, String> {
        Ok(format!("http://{}", std::net::SocketAddr::new(self.machine(&self.solana.machine)?.addr, self.port(FAR))))
    }
}

// --- Machines ---

/// `script` so that a shell reads all of it before it does any of it, and nothing in it reads the rest.
fn read_whole(script: &str) -> String {
    format!("rehearse() {{\nset -euo pipefail\n{script}\n}}\nrehearse < /dev/null\n")
}

const SSH: [&str; 8] = ["-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=3"];
/// The file in a rehearsal's directory with the rehearsal's name.
const MARK: &str = ".rehearsal";

impl Machine {
    fn is_here(&self) -> bool {
        self.ssh.ends_with(&format!("@{HERE}"))
    }

    /// What `script` prints there. It is read whole before it runs, and no process has it in its command line.
    fn bytes(&self, script: &str) -> Result<Vec<u8>, String> {
        let said = |what: String| format!("{}: {what}", self.name);
        let mut c = if self.is_here() { Command::new("bash") } else { Command::new("ssh") };
        if self.is_here() { c.arg("-s") } else { c.args(SSH).args([&self.ssh, "bash -s"]) };
        let mut c = c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| said(format!("ssh: {e}")))?;
        let sent = c.stdin.take().expect("it was asked for").write_all(read_whole(script).as_bytes());
        let o = c.wait_with_output().map_err(|e| said(format!("ssh: {e}")))?;
        sent.map_err(|e| said(format!("ssh: {e}")))?;
        if o.status.success() { Ok(o.stdout) } else { Err(said(format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)).trim().into())) }
    }

    fn sh(&self, script: &str) -> Result<String, String> {
        self.bytes(script).map(|b| String::from_utf8_lossy(&b).trim().into())
    }

    /// Copy files or directories of this machine into the directory `to` there.
    fn put(&self, from: &[&Path], to: &str) -> Result<(), String> {
        self.sh(&format!("umask 077; mkdir -p '{to}'"))?;
        let to = if self.is_here() { format!("{to}/") } else { format!("{}:{to}/", self.ssh) };
        let o = Command::new("rsync").args(["-r", "--checksum", "--perms", "-e", &format!("ssh {}", SSH.join(" "))]).args(from).arg(to).output().map_err(|e| format!("rsync: {e}"))?;
        if o.status.success() { Ok(()) } else { Err(format!("{}: rsync: {}", self.name, String::from_utf8_lossy(&o.stderr).trim())) }
    }

    /// Write `c`'s script into its directory and start it.
    fn start(&self, c: &Control<'_>) -> Result<(), String> {
        let end = "a line that no script of ours has";
        self.sh(&format!("umask 077; mkdir -p '{0}'; cat > '{0}/run' <<'{end}'\n{1}{end}\nchmod 700 '{0}/run'; '{0}/run' start", c.dir, c.script())).map(|_| ())
    }
}

/// `f` of all the machines at once.
fn each<T: Send>(p: &Plan, f: impl Fn(&Machine) -> Result<T, String> + Sync) -> Vec<Result<T, String>> {
    std::thread::scope(|s| {
        let work: Vec<_> = p.machines.iter().map(|m| s.spawn(|| f(m))).collect();
        work.into_iter().map(|w| w.join().unwrap_or_else(|_| Err("a thread of this command panicked".into()))).collect()
    })
}

/// All of `all`, or everything that went wrong.
fn whole<T>(all: Vec<Result<T, String>>) -> Result<Vec<T>, String> {
    let (good, bad): (Vec<_>, Vec<_>) = all.into_iter().partition(Result::is_ok);
    if bad.is_empty() { Ok(good.into_iter().flatten().collect()) } else { Err(bad.into_iter().filter_map(Result::err).collect::<Vec<_>>().join("\n")) }
}

fn now() -> Duration {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default()
}

/// What a machine was like before anything was started on it.
#[derive(Clone, Debug, Serialize)]
struct Look {
    machine: String,
    disk_free_gb: u64,
    memory_free_gb: u64,
    load: String,
    cores: u32,
    /// How far its clock is from this machine's, and how well that is known.
    clock_ms: i64,
    clock_within_ms: u64,
}

/// The peers refuse what is signed a minute from their clocks ([`crate::peers`]), and slots and deadlines go by them too.
const CLOCKS_APART_MS: i64 = 2_000;

fn look(p: &Plan, m: &Machine) -> Result<Look, String> {
    let root = p.root(m);
    // A connection first, so that the clock is asked over one that is as quick as the next.
    m.sh("true")?;
    let before = now();
    let theirs = m.sh("date +%s%3N")?;
    let after = now();
    let middle = (before + after).as_millis() as i64 / 2;
    let clock_ms = theirs.parse::<i64>().map_err(|_| format!("{}: its clock says {theirs:?}", m.name))? - middle;
    let clock_within_ms = (after - before).as_millis() as u64 / 2;
    if clock_ms.abs() > CLOCKS_APART_MS + clock_within_ms as i64 {
        return Err(format!("{}: its clock is {clock_ms} ms from this machine's", m.name));
    }
    let ports = format!("{}..{}", p.base_port, p.port(LAST));
    let said = m.sh(&format!(
        r#"for w in setsid timeout rsync curl ps ss; do command -v $w > /dev/null || {{ echo "it has no $w" >&2; exit 1; }}; done
[ "$(uname -sm)" = "{os}" ] || {{ echo "it is $(uname -sm), and this program is for {os}" >&2; exit 1; }}
[ -d '{dir}' ] || {{ echo "there is no directory {dir}" >&2; exit 1; }}
[ ! -e '{root}' ] || {{ echo "{root} is there already: take that rehearsal down first" >&2; exit 1; }}
taken=$(ss -Hltn | awk '{{n=split($4,a,":"); if (a[n]>={from} && a[n]<={to}) print a[n]}}' | sort -un | tr '\n' ' ')
[ -z "$taken" ] || {{ echo "of the ports {ports} others have $taken" >&2; exit 1; }}
arc=$(awk '$1=="size"{{print $3}}' /proc/spl/kstat/zfs/arcstats 2> /dev/null || echo 0)
echo "$(df -Pk '{dir}' | awk 'NR==2{{print int($4/1048576)}}') $(awk -v arc="${{arc:-0}}" '/^MemAvailable/{{print int(($2*1024+arc)/1073741824)}}' /proc/meminfo) $(nproc) $(cut -d' ' -f1 /proc/loadavg)""#,
        os = os(),
        dir = m.dir,
        from = p.base_port,
        to = p.port(LAST),
    ))?;
    let words: Vec<&str> = said.split_whitespace().collect();
    let number = |i: usize| words.get(i).and_then(|w| w.parse::<u64>().ok()).ok_or_else(|| format!("{}: it says {said:?} of itself", m.name));
    let l = Look { machine: m.name.clone(), disk_free_gb: number(0)?, memory_free_gb: number(1)?, cores: number(2)? as u32, load: words.get(3).unwrap_or(&"").to_string(), clock_ms, clock_within_ms };
    if l.disk_free_gb < m.disk_gb {
        return Err(format!("{}: {} GB free, and nothing is written there under {}", m.name, l.disk_free_gb, m.disk_gb));
    }
    Ok(l)
}

/// `uname -sm` where this program runs.
fn os() -> String {
    let system = if cfg!(target_os = "linux") { "Linux" } else { std::env::consts::OS };
    format!("{system} {}", std::env::consts::ARCH)
}

// --- What is kept ---

/// The steps of a run and how long each took, on the screen and in `steps.jsonl` of its results.
struct Steps {
    dir: PathBuf,
    begun: Instant,
}

impl Steps {
    /// The results of the run that is there, or of a new one.
    fn of(p: &Plan) -> Result<Self, String> {
        let (out, last) = (p.out(), p.out().join("run"));
        let dir = match fs::read_to_string(&last) {
            Ok(d) => PathBuf::from(d.trim()),
            Err(_) => {
                let dir = out.join("results").join(now().as_secs().to_string());
                fs::create_dir_all(&dir).and_then(|()| fs::write(&last, format!("{}\n", dir.display()))).map_err(|e| format!("{}: {e}", dir.display()))?;
                dir
            }
        };
        Ok(Steps { dir, begun: Instant::now() })
    }

    fn keep(&self, v: &serde_json::Value) -> Result<(), String> {
        let path = self.dir.join("steps.jsonl");
        let mut f = fs::OpenOptions::new().create(true).append(true).open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        writeln!(f, "{v}").map_err(|e| format!("{}: {e}", path.display()))
    }

    fn step<T>(&self, what: &str, f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
        println!("== {what}");
        let t = Instant::now();
        let r = f();
        let took = t.elapsed().as_secs_f64();
        self.keep(&serde_json::json!({ "at": now().as_secs(), "step": what, "seconds": (took * 10.0).round() / 10.0, "error": r.as_ref().err() }))?;
        println!("   {} after {took:.1} s", if r.is_ok() { "done" } else { "FAILED" });
        r.map_err(|e| format!("{what}: {e}"))
    }
}

// --- Up ---

/// Where the programs are on L1.
struct Programs {
    vault: [u8; 32],
    verifier: [u8; 32],
}

/// A new key in `path`, as the Solana CLI writes one: its address.
fn solana_key(path: &Path) -> Result<[u8; 32], String> {
    let k = SigningKey::from_bytes(&fresh_secret()?);
    crate::config::write_private(path, serde_json::to_string(&k.to_keypair_bytes().to_vec()).map_err(|e| e.to_string())?.as_bytes())?;
    Ok(k.verifying_key().to_bytes())
}

/// The keys of the addresses of the programs beside a proof vault, as the CLI of a validator reads them.
fn program_keys(m: &crate::config::NetworkManifest, net: &Path, keys: &Path) -> Result<(), String> {
    crate::vault_program::circuits_named(m)?;
    for b in crate::vault_program::beside(m)? {
        let k = crate::config::load_ed25519_signing_key(net.join("keys").join(b.key))
            .map_err(|e| format!("{e}. A rehearsal deploys programs of its own: unset the variable that names the address of {}", b.so))?;
        if k.verifying_key().to_bytes() != b.id {
            return Err(format!("{} differs from network.toml", b.key));
        }
        let bytes = serde_json::to_vec(&k.to_keypair_bytes().to_vec()).map_err(|e| e.to_string())?;
        crate::config::write_private(&keys.join(format!("{}.json", b.name())), &bytes)?;
    }
    Ok(())
}

fn until(what: &str, within: Duration, mut f: impl FnMut() -> Result<(), String>) -> Result<(), String> {
    let begun = Instant::now();
    loop {
        match f() {
            Ok(()) => return Ok(()),
            Err(e) if begun.elapsed() > within => return Err(format!("{what} not within {} s: {e}", within.as_secs())),
            Err(_) => std::thread::sleep(Duration::from_millis(500)),
        }
    }
}

const PAYER_LAMPORTS: u64 = 100_000_000_000;
const FAUCET_LAMPORTS: u64 = 1_000_000_000_000;
/// What the deployer has on an L1 of this program's own, as the mint of a validator's has more than anybody takes.
const OWN_LAMPORTS: u64 = 100_000_000_000_000_000;

/// A network that is up: what its nodes and strangers go by, and where each node is.
struct Net {
    manifest: PathBuf,
    urls: BTreeMap<String, String>,
}

/// The processors that this thread may run on, and with it all that it starts, as Linux says it.
fn processors() -> String {
    let said = fs::read_to_string("/proc/thread-self/status").unwrap_or_default();
    said.lines().find_map(|l| l.strip_prefix("Cpus_allowed_list:")).unwrap_or_default().trim().to_string()
}

/// The processors of each process in `root`, one line for each of those that it is: its directory's name, and what each of its threads may run on.
fn on_processors(root: &str) -> String {
    format!(
        "cd '{root}' || exit 1; for f in */pid; do n=${{f%/pid}}; g=$(cat \"$f\"); for p in $(ps -eo pid=,pgid= | awk -v g=\"$g\" '$2 == g {{ print $1 }}'); do \
         echo \"$n $(cat /proc/$p/task/*/status 2> /dev/null | awk '/^Cpus_allowed_list:/ {{ print $2 }}' | sort -u | tr '\\n' ' ')\"; done; done"
    )
}

/// Who has fewer than `least` processors by those lines, all threads of a process together: a prover pins some of its own.
fn starved(said: &str, least: usize) -> Vec<String> {
    let few = |l: &str| {
        let (name, lists) = l.split_once(' ')?;
        let mut all = BTreeSet::new();
        for part in lists.split([' ', ',']).filter(|x| !x.is_empty()) {
            let (a, b) = part.split_once('-').unwrap_or((part, part));
            all.extend(a.parse::<usize>().ok()?..=b.parse().ok()?);
        }
        // One that ended meanwhile says nothing.
        (!all.is_empty() && all.len() < least).then(|| format!("{name} has {} of {least} processors ({})", all.len(), lists.trim()))
    };
    said.lines().filter_map(few).collect::<BTreeSet<_>>().into_iter().collect()
}

fn up(p: &Plan) -> Result<Net, String> {
    let (out, begun_on) = (p.out(), processors());
    let (net, keys) = (out.join("net"), out.join("solana-keys"));
    if net.exists() || keys.exists() || out.join("run").exists() {
        return Err(format!("{} has a rehearsal that was not taken down", out.display()));
    }
    // Before anything is there of it.
    let looks = whole(each(p, |m| look(p, m)))?;
    fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let steps = Steps::of(p)?;
    steps.keep(&serde_json::json!({ "build": crate::BUILD, "plan": p.name, "machines": looks }))?;
    for l in &looks {
        println!("{:<12} {} GB of disk and {} of memory free, load {} on {} cores, clock {:+} ms (to {})", l.machine, l.disk_free_gb, l.memory_free_gb, l.load, l.cores, l.clock_ms, l.clock_within_ms);
    }

    let me = std::env::current_exe().map_err(|e| format!("this program's path: {e}"))?;
    let chain = p.machine(&p.solana.machine)?;
    steps.step("a directory and this program on each machine", || {
        whole(each(p, |m| {
            let root = p.root(m);
            m.sh(&format!("umask 077; mkdir '{root}'; echo '{}' > '{root}/{MARK}'", p.name))?;
            let beside = m.name == chain.name || m.runs.iter().any(|r| beside_them(r));
            if beside { m.put(&[&me], &format!("{root}/bin")) } else { Ok(()) }
        }))
    })?;
    let binary = me.file_name().and_then(|n| n.to_str()).ok_or("this program has no name")?;

    let (deployer, vault, verifier) = (keys.join("deployer.json"), keys.join("vault.json"), keys.join("verifier.json"));
    let mint = Pubkey::new_from_array(solana_key(&deployer)?);
    let programs = Programs { vault: solana_key(&vault)?, verifier: solana_key(&verifier)? };
    let made = steps.step("the network's keys", || {
        let o = p.keygen(&net, &programs)?;
        if p.rich { crate::cli::generate_network(&o, true) } else { generate_cluster_configs(&o) }
    })?;
    program_keys(&made.manifest, &net, &keys)?;
    let rollout = out.join("rollout");
    // What is started from here on inherits them.
    if processors() != begun_on {
        return Err(format!("this command began on the processors {begun_on} and is on {} after the keys: the network would be there too", processors()));
    }
    let nodes = steps.step("what each machine is sent", || {
        let m = cluster(p, &made.cluster)?;
        emit_deployment(&m, &rollout, Start::Processes(&p.processes()))?;
        Ok(m.nodes)
    })?;
    let (so, check) = (net.join("vault.so"), net.join("verifier.so"));
    steps.step("the vault's programs", || {
        for (named, what) in [(p.solana.vault.as_ref(), "vault"), (Some(&p.solana.verifier), "verifier")] {
            let Some(f) = named else { continue };
            let bytes = fs::read(f).map_err(|e| format!("{}: {e}", f.display()))?;
            if let Some(e) = crate::vault_program::of_other_sources(&bytes) {
                return Err(format!("{what} = {}: it {e}", f.display()));
            }
        }
        fs::write(&so, crate::vault_program::of(&made.manifest, p.solana.vault.as_deref())?).map_err(|e| format!("{}: {e}", so.display()))?;
        fs::copy(&p.solana.verifier, &check).map_err(|e| format!("{}: {e}", p.solana.verifier.display()))?;
        if p.solana.custody {
            let deployed = rollout.join("artifacts");
            if fs::read(&so).map_err(|e| e.to_string())? != crate::vault_program::LEAN {
                return Err("solana.custody requires this build's vault_node.so".into());
            }
            for b in crate::vault_program::beside(&made.manifest)? {
                fs::copy(deployed.join(b.so), net.join(b.so)).map_err(|e| format!("{}: {e}", b.so))?;
            }
        }
        Ok(())
    })?;
    if let Some(tools) = &p.solana.tools {
        steps.step(&format!("a validator on {}", chain.name), || start_solana(p, chain, binary, &mint, None))?;
        steps.step("deploy the programs", || {
            let at = format!("{}/solana", p.root(chain));
            let mut names = vec!["vault", "verifier"];
            names.extend(crate::vault_program::beside(&made.manifest)?.iter().map(|b| b.name()));
            let mut files = vec![deployer.clone()];
            for name in &names {
                files.push(keys.join(format!("{name}.json")));
                files.push(net.join(format!("{name}.so")));
            }
            chain.put(&files.iter().map(PathBuf::as_path).collect::<Vec<_>>(), &at)?;
            chain.sh(&format!(
                "cd '{at}'; for w in {}; do '{}/solana' -u http://127.0.0.1:{} -k deployer.json program deploy --program-id $w.json --upgrade-authority deployer.json $w.so; done",
                names.join(" "), tools.display(), p.port(SOLANA)
            ))
        })?;
    }
    steps.step("the vault", || {
        if p.solana.tools.is_some() {
            return crate::bootstrap::bootstrap(&net, &deployer, None, false, PAYER_LAMPORTS, FAUCET_LAMPORTS);
        }
        start_own(p, chain, binary, &net)?;
        let l1 = crate::l1::SolanaRpcL1Client::from_manifest(&made.manifest, None, None)?;
        let faucet = crate::config::load_ed25519_signing_key(made.keys_dir.join("faucet.key"))?.verifying_key().to_bytes();
        l1.airdrop_rpc(&faucet, FAUCET_LAMPORTS)?;
        l1.airdrop_rpc(&mint.to_bytes(), OWN_LAMPORTS)
    })?;

    // The script takes one node after another so that a committee that runs keeps its quorum. This one does not run yet, and no machine waits for the other's.
    if let Some(l) = &p.liars {
        let o = Command::new(&l.program).arg("--version").output().map_err(|e| format!("{}: {e}", l.program.display()))?;
        if !String::from_utf8_lossy(&o.stdout).contains(crate::LIAR) {
            return Err(format!("{}: it is not built with the feature `liars`, and would follow the protocol", l.program.display()));
        }
        // A node's environment is read from this file when it starts, whichever way it is started.
        for (node, lie) in &l.nodes {
            let m = p.on(node).ok_or("a liar that is on no machine")?;
            m.sh(&format!("umask 077; mkdir -p '{0}/{node}/etc'; echo 'SSQ_LIES={lie}' > '{0}/{node}/etc/node.env'", p.root(m)))?;
        }
    }
    let lies = |n: &str| p.liars.as_ref().is_some_and(|l| l.nodes.contains_key(n));
    steps.step("the nodes, on every machine at once", || {
        whole(each(p, |m| {
          for (program, liars) in [(Some(&me), false), (p.liars.as_ref().map(|l| &l.program), true)] {
            let Some(program) = program else { continue };
            let own: Vec<&str> = nodes.iter().map(|n| n.unit_name.as_str()).filter(|n| m.runs.iter().any(|r| r == n) && lies(n) == liars).collect();
            if own.is_empty() {
                continue;
            }
            let log = steps.dir.join(format!("rollout-{}{}.log", m.name, if liars { "-liars" } else { "" }));
            let to = fs::File::create(&log).map_err(|e| format!("{}: {e}", log.display()))?;
            let too = to.try_clone().map_err(|e| e.to_string())?;
            let mut c = Command::new("bash");
            c.arg(rollout.join("rollout.sh")).args(own).env("KEYS_DIR", &made.keys_dir).env("BINARY", program).stdin(Stdio::null()).stdout(to).stderr(too);
            // What this command was given for its own requests is not the nodes'.
            c.env_remove(crate::l1::RPC_URL).env_remove(crate::l1::PROVIDER_KEY_FILE);
            if c.status().map_err(|e| format!("rollout.sh: {e}"))?.success() {
                continue;
            }
            let text = fs::read_to_string(&log).unwrap_or_default();
            let lines: Vec<&str> = text.lines().collect();
            return Err(format!("{}\n({})", lines[lines.len().saturating_sub(20)..].join("\n"), log.display()));
          }
          Ok(())
        }))
    })?;
    if p.machines.iter().flat_map(|m| &m.runs).any(|r| beside_them(r)) {
        steps.step("what strangers use, and strangers", || beside(p, &rollout.join("network.toml"), &made.keys_dir, binary, &nodes))?;
    }
    steps.step("every machine reaches every node", || {
        let urls: String = nodes.iter().map(|n| format!(" '{}={}/ready'", n.unit_name, n.public_url)).collect();
        whole(each(p, |m| {
            m.sh(&format!(
                r#"bad=''; for w in{urls}; do ok=''; for i in $(seq 30); do said=$(curl -sS --max-time 12 "${{w#*=}}" -w ' %{{http_code}}' 2>&1) || true; [ "${{said##* }}" = 200 ] && {{ ok=1; break; }}; sleep 1; done; [ "$ok" ] || bad="$bad
${{w%%=*}}: $said"; done; [ -z "$bad" ] || {{ echo "not reached or not ready:$bad" >&2; exit 1; }}"#
            ))
        }))
    })?;
    steps.step("every process has the processors of the plan", || {
        whole(each(p, |m| {
            let cores = looks.iter().find(|l| l.machine == m.name).map_or(1, |l| l.cores as usize);
            let few = starved(&m.sh(&on_processors(&p.root(m)))?, m.threads.map_or(cores, |t| t.min(cores)));
            if few.is_empty() { Ok(()) } else { Err(few.join("; ")) }
        }))
    })?;
    if p.rich {
        let cohort = steps.step("the funded books and the directory on L1", || crate::demo_seed::cohort::seed(&out, 600))?;
        steps.keep(&serde_json::json!({ "cohort": cohort }))?;
        println!("cohort    {cohort}");
    }
    let took = steps.begun.elapsed().as_secs_f64();
    steps.keep(&serde_json::json!({ "up_seconds": took.round(), "nodes": nodes.len(), "vault": made.manifest.vault_address_hex }))?;
    println!("{} nodes on {} machines are ready, {took:.0} s after the first look", nodes.len(), p.machines.len());
    println!("manifest  {}", rollout.join("network.toml").display());
    println!("nodes     {}", rollout.join("cluster-inventory.json").display());
    if let Some(m) = p.on("front") {
        println!("front     http://{}/", std::net::SocketAddr::new(m.addr, p.port(FRONT)));
    }
    println!("results   {}", steps.dir.display());
    Net::of(p)
}

impl Net {
    /// The network that `up` made of the plan.
    fn of(p: &Plan) -> Result<Net, String> {
        let (manifest, cluster) = (p.out().join("rollout/network.toml"), ClusterManifest::load(p.out().join("net/cluster.toml"))?);
        let followers = p.machines.iter().flat_map(|m| m.runs.iter().filter_map(move |r| Some((r.clone(), format!("http://{}", p.follower(m, r)?)))));
        Ok(Net { manifest, urls: cluster.nodes.into_iter().map(|n| (n.unit_name, n.public_url)).chain(followers).collect() })
    }
}

/// What this program is called, here and in the `bin` of each machine.
fn this_program() -> Result<String, String> {
    let me = std::env::current_exe().map_err(|e| format!("this program's path: {e}"))?;
    Ok(me.file_name().and_then(|n| n.to_str()).ok_or("this program has no name")?.to_string())
}

/// The validator, which this machine alone reaches, and before it what every node asks, on the network that the machines share. With `warp` it goes on from its ledger in that slot.
fn start_solana(p: &Plan, chain: &Machine, binary: &str, mint: &Pubkey, warp: Option<u64>) -> Result<(), String> {
    let (root, tools) = (p.root(chain), p.solana.tools.as_ref().ok_or("the plan has no validator")?.display().to_string());
    let dir = format!("{root}/solana");
    let mut off = String::new();
    if let Some(f) = &p.solana.features_off {
        let text = fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        for w in text.split_whitespace() {
            plain("features_off", w, "")?;
            off += &format!(" --deactivate-feature {w}");
        }
    }
    let warp = warp.map_or(String::new(), |s| format!(" --warp-slot {s}"));
    let command = format!(
        "{tools}/solana-test-validator --quiet --ledger {dir}/ledger --mint {mint} --bind-address 127.0.0.1 --rpc-port {} --faucet-port {} --gossip-port {} --dynamic-port-range {}-{} --limit-ledger-size 1000000{off}{warp}",
        p.port(SOLANA), p.port(AIRDROP), p.port(GOSSIP), p.port(DYNAMIC), p.port(DYNAMIC_LAST),
    );
    chain.start(&beside_it(p, chain, &dir, 16, vec![], command))?;
    until("a slot of the validator's", Duration::from_secs(120), || chain.sh(&format!("'{tools}/solana' -u http://127.0.0.1:{} slot", p.port(SOLANA))).map(|_| ()))
        .map_err(|e| format!("{e}\n{}", chain.sh(&format!("tail -n 20 '{dir}/log'")).unwrap_or_default()))?;
    before_solana(p, chain, binary)
}

/// The L1 of this program's own, with the vault opened by the keys that are on this machine. It is there when it answers.
fn start_own(p: &Plan, chain: &Machine, binary: &str, net: &Path) -> Result<(), String> {
    let root = p.root(chain);
    let (dir, own) = (format!("{root}/solana"), format!("127.0.0.1:{}", p.port(SOLANA)));
    // A process is known by its directory, which its command names.
    let mut files = vec![net.join("vault.so"), net.join("verifier.so")];
    let mut env = vec![format!("DSIG_SOLANA_SBF_SO={dir}/verifier.so")];
    for b in crate::vault_program::beside(&crate::config::NetworkManifest::load(net.join("network.toml"))?)? {
        files.push(net.join(b.so));
        env.push(format!("{}={dir}/{}", b.var, b.so));
    }
    chain.put(&files.iter().map(PathBuf::as_path).collect::<Vec<_>>(), &dir)?;
    let net = net.display();
    let command = format!("{root}/bin/{binary} l1-server --bind-addr {own} --program {dir}/vault.so --manifest {net}/network.toml --bootstrap-keys-dir {net}/keys");
    chain.start(&beside_it(p, chain, &dir, 16, env, command))?;
    until("the embedded L1", Duration::from_secs(300), || {
        // One that has ended says why, and nobody waits for it.
        let runs = chain.sh(&format!("'{dir}/run' state"))? == "runs";
        if !runs || std::net::TcpStream::connect(&own).is_ok() { Ok(()) } else { Err("it does not listen".into()) }
    })?;
    if chain.sh(&format!("'{dir}/run' state"))? != "runs" {
        return Err(format!("the embedded L1 ended:\n{}", chain.sh(&format!("tail -n 20 '{dir}/log'")).unwrap_or_default()));
    }
    before_solana(p, chain, binary)
}

/// A process of `chain`'s that is no node, with `gb` of memory at the most.
fn beside_it<'a>(p: &Plan, chain: &Machine, dir: &'a str, gb: u32, env: Vec<String>, command: String) -> Control<'a> {
    Control { dir, hours: p.hours, under: chain.under.as_ref().map(|u| u.replace("{gb}", &gb.to_string())).unwrap_or_default(), env, command }
}

/// What every node asks in place of the L1 itself: a rehearsal moves it away.
fn before_solana(p: &Plan, chain: &Machine, binary: &str) -> Result<(), String> {
    let root = p.root(chain);
    let far = format!("{root}/far");
    chain.sh(&format!("umask 077; mkdir -p '{far}'; [ -f '{far}/ms' ] || echo 0 > '{far}/ms'"))?;
    let bind = std::net::SocketAddr::new(chain.addr, p.port(FAR));
    chain.start(&beside_it(p, chain, &far, 1, vec![], format!("{root}/bin/{binary} rehearse far --bind-addr {bind} --to 127.0.0.1:{} --ms {far}/ms", p.port(SOLANA))))?;
    let url = p.solana_url()?;
    whole(each(p, |m| {
        until("an answer of Solana's", Duration::from_secs(20), || m.sh(&format!("curl -sSf --max-time 5 '{url}' -H 'Content-Type: application/json' -d '{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getSlot\"}}' | grep -q result")).map(|_| ()))
            .map_err(|e| format!("from {}: {e}", m.name))
    }))
    .map(|_| ())
}

/// `keygen`'s cluster, which is all on one machine, as the plan has it, and each node's own settings with it.
fn cluster(p: &Plan, made: &Path) -> Result<ClusterManifest, String> {
    let mut c = ClusterManifest::load(made)?;
    let placed: BTreeSet<&String> = p.machines.iter().flat_map(|m| &m.runs).filter(|r| !beside_them(r)).collect();
    let made_of: BTreeSet<&String> = c.nodes.iter().map(|n| &n.unit_name).collect();
    if placed != made_of {
        let differ = |a: &BTreeSet<&String>, b: &BTreeSet<&String>| a.difference(b).map(|s| s.as_str()).collect::<Vec<_>>().join(" ");
        return Err(format!("the plan's nodes are not the network's. No machine runs [{}]; the network has no [{}]", differ(&made_of, &placed), differ(&placed, &made_of)));
    }
    c.cluster_name = p.name.clone();
    c.l1_rpc_url = p.solana_url()?;
    c.binary_path = std::env::current_exe().map_err(|e| format!("this program's path: {e}"))?;
    for n in &mut c.nodes {
        let m = p.on(&n.unit_name).ok_or("a node that is on no machine")?;
        let port = n.bind_addr.parse::<std::net::SocketAddr>().map_err(|e| format!("{}: {e}", n.unit_name))?.port();
        let (user, host) = m.ssh.split_once('@').ok_or("ssh is <user>@<host>")?;
        (n.ssh_user, n.ssh_host) = (user.into(), host.into());
        n.bind_addr = std::net::SocketAddr::new(m.addr, port).to_string();
        n.public_url = format!("http://{}", n.bind_addr);
        n.remote_dir = format!("{}/{}", p.root(m), n.unit_name);
        let path = c.network_manifest.with_file_name(format!("{}.toml", n.unit_name));
        let mut config = RoleConfig::load(&path)?;
        config.threads = m.threads.or(config.threads);
        config.gather_ms = p.gather_ms.unwrap_or(config.gather_ms);
        config.round_timeout_ms = p.round_timeout_ms.unwrap_or(config.round_timeout_ms);
        config.purse = config.purse.map(|own| p.purse.unwrap_or(own));
        config.save(&path)?;
    }
    c.save(made)?;
    Ok(c)
}

/// The faucet, the explorer and the front, each on the machine that the plan has it on.
fn beside(p: &Plan, network: &Path, keys: &Path, binary: &str, nodes: &[crate::config::ClusterNodeSpec]) -> Result<(), String> {
    let at = |what: &str, port: u16| p.on(what).map(|m| std::net::SocketAddr::new(m.addr, p.port(port)));
    let url = |role: RoleKind| nodes.iter().find(|n| n.role == role).map(|n| n.public_url.clone()).ok_or("a network without such a node");
    let start = |m: &Machine, what: &str, addr: std::net::SocketAddr, args: String| -> Result<(), String> {
        let root = p.root(m);
        let host = m.ssh.split_once('@').map_or("", |s| s.1);
        m.start(&Control { dir: &format!("{root}/{what}"), hours: p.hours, under: p.processes().under(host, 2), env: vec![], command: format!("{root}/bin/{binary} {args}") })?;
        until(&format!("an answer of the {what}'s"), Duration::from_secs(60), || m.sh(&format!("curl -s --max-time 5 'http://{addr}/' > /dev/null && [ \"$('{root}/{what}/run' state)\" = runs ]")).map(|_| ()))
            .map_err(|e| format!("{e}\n{}", m.sh(&format!("tail -n 20 '{root}/{what}/log'")).unwrap_or_default()))
    };
    if let (Some(m), Some(addr)) = (p.on("faucet"), at("faucet", FAUCET)) {
        let dir = format!("{}/faucet", p.root(m));
        m.put(&[network, &keys.join("faucet.key")], &dir)?;
        start(m, "faucet", addr, format!("faucet --network {dir}/network.toml --key-file {dir}/faucet.key --ledger {dir}/paid.txt --bind-addr {addr} --daily 100000"))?;
    }
    if let (Some(m), Some(addr)) = (p.on("explorer"), at("explorer", EXPLORER)) {
        let dir = format!("{}/explorer", p.root(m));
        m.put(&[network], &dir)?;
        start(m, "explorer", addr, format!("explorer --network {dir}/network.toml --data {dir}/data --bind-addr {addr}"))?;
    }
    if let (Some(m), Some(addr)) = (p.on("front"), at("front", FRONT)) {
        let dir = format!("{}/front", p.root(m));
        match &p.page {
            Some(page) => m.put(&[&page.join("")], &format!("{dir}/web"))?,
            None => drop(m.sh(&format!("umask 077; mkdir -p '{dir}/web'; echo 'no page was built for this network' > '{dir}/web/index.html'"))?),
        }
        let mut c = format!("bind_addr = \"{addr}\"\nweb_root = \"{dir}/web\"\nnode = \"{}\"\nsequencer = \"{}\"\n", url(RoleKind::LightClient)?, url(RoleKind::Sequencer)?);
        // Every producer is asked in the light client's place while that is away.
        c += &format!("others = {:?}\n", nodes.iter().filter(|n| n.role == RoleKind::Sequencer).map(|n| &n.public_url).collect::<Vec<_>>());
        // The machines of a rehearsal say who asks, as the proxy before a public front does.
        c += &format!("behind = [{}]\n", p.machines.iter().map(|m| format!("\"{}\"", m.addr)).collect::<Vec<_>>().join(", "));
        for (what, port) in [("faucet", FAUCET), ("explorer", EXPLORER)] {
            c += &at(what, port).map_or(String::new(), |a| format!("{what} = \"http://{a}\"\n"));
        }
        c += &format!("[limits]\n{}", toml::to_string(&p.front_limits).map_err(|e| format!("front_limits: {e}"))?);
        m.sh(&format!("umask 077; cat > '{dir}/front.toml' <<'T'\n{c}T"))?;
        start(m, "front", addr, format!("front --config {dir}/front.toml"))?;
    }
    for (m, what) in p.machines.iter().flat_map(|m| m.runs.iter().map(move |r| (m, r))) {
        if let Some(addr) = p.follower(m, what) {
            start(m, what, addr, format!("follow --url {} --dir {}/{what}/data --bind-addr {addr}", p.front_url()?, p.root(m)))?;
        } else if what.starts_with(OUTSIDE) {
            let (root, host) = (p.root(m), m.ssh.split_once('@').map_or("", |s| s.1));
            let threads = m.threads.map_or(String::new(), |t| format!(" --threads {t}"));
            // A release has these beside the binary (`scripts/release-node`); the network does not show them.
            m.put(&[&network.with_file_name("artifacts")], &format!("{root}/{what}"))?;
            let command = format!("{root}/bin/{binary} prove --sequencer {} --key-file {root}/{what}/key{threads}", p.front_url()?);
            m.start(&Control { dir: &format!("{root}/{what}"), hours: p.hours, under: p.processes().under(host, crate::deploy::gigabytes(RoleKind::Prover)), env: vec![format!("{}={root}/{what}/artifacts/rooms", crate::core::ROOMS_DIR)], command })?;
        }
    }
    Ok(())
}

// --- Down ---

fn down(p: &Plan) -> Result<(), String> {
    let out = p.out();
    fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let steps = Steps::of(p)?;
    // A machine that does not answer keeps nothing on the others.
    let stopped = steps.step("stopping every process, and its log", || whole(each(p, |m| stop(p, m, &steps.dir))));
    let removed = steps.step("removing what the machines had", || whole(each(p, |m| m.sh(&removal(p, m)))));
    if let Err(e) = [stopped.map(|_| ()), removed.map(|_| ())].into_iter().collect::<Result<(), _>>() {
        return Err(format!("{e}\nsomething is left: run it again when that is mended"));
    }
    for d in ["net", "solana-keys", "rollout"].map(|d| out.join(d)).into_iter().filter(|d| d.exists()) {
        fs::remove_dir_all(&d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    let took = steps.begun.elapsed().as_secs_f64();
    steps.keep(&serde_json::json!({ "down_seconds": took.round() }))?;
    fs::remove_file(out.join("run")).map_err(|e| format!("{}: {e}", out.join("run").display()))?;
    println!("nothing of {} is left on {} machines, after {took:.0} s. The results are in {}", p.name, p.machines.len(), steps.dir.display());
    Ok(())
}

/// How the scripts of [`down`] begin: `$d` is the rehearsal's directory, and where there is none they end.
fn found(p: &Plan, m: &Machine) -> String {
    format!(
        "d='{}'; [ -e \"$d\" ] || return 0\n[ \"$(cat \"$d/{MARK}\" 2> /dev/null)\" = '{}' ] || {{ echo \"$d is not this rehearsal's, and was left alone\" >&2; return 1; }}\n",
        p.root(m),
        p.name
    )
}

/// The newest of a process's log that is kept.
const LOG_BYTES: u64 = 20_000_000;

fn stop(p: &Plan, m: &Machine, results: &Path) -> Result<(), String> {
    let ended = m.sh(&(found(p, m) + "bad=0; for r in \"$d\"/*/run; do [ ! -x \"$r\" ] || \"$r\" stop || bad=1; done; return $bad"));
    let logs = m.bytes(&(found(p, m) + &format!(
        "cd \"$d\"; for l in */log; do [ -f \"$l\" ] || continue; tail -c {LOG_BYTES} \"$l\" > \"${{l%/log}}.kept-log\"; done; ls *.kept-log > /dev/null 2>&1 || return 0; tar czf - *.kept-log"
    )))?;
    if !logs.is_empty() {
        let path = results.join(format!("logs-{}.tar.gz", m.name));
        fs::write(&path, logs).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    ended.map(|_| ())
}

/// Nothing is removed from under a process that still runs: one whose number nobody has is named, and stopped by whoever reads this.
fn removal(p: &Plan, m: &Machine) -> String {
    found(p, m) + "all=$(ps -ww -eo pid=,args=); left=$(grep -F -- \"$d/\" <<< \"$all\" || true)\n[ -z \"$left\" ] || { echo \"still running, and nothing was removed:\" >&2; echo \"$left\" >&2; return 1; }\nrm -rf -- \"$d\""
}

#[cfg(test)]
#[path = "rehearse/tests.rs"]
mod tests;
