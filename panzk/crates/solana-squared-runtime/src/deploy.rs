// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared deploy-systemd`: a network's `systemd` user units, and a script that takes them to its hosts by ssh and rsync. [`crate::rehearse`] has the same script start plain
//! processes that end by themselves ([`Start::Processes`]).
//!
//! Everything a rollout needs beside the binary and the keys is written to one directory, and nothing leaves this machine until
//! somebody runs its `rollout.sh`. Each host gets the secret keys of its own nodes and of no other.
//!
//! What a node needs on its host is what [`Remote`] says, and the unit, the configuration and the script are all made from that: a directory that the node writes to ([`RoleConfig::writes`])
//! is one that the unit lets it write to, and a file that it reads is one that the script sends.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};

use panzk_zkvm::solana_squared::step::{closed::custody_span::SPAN_BOOK, closing, fold, l1::Programs};
use serde_json::json;

use crate::config::{ClusterManifest, ClusterNodeSpec, L1ExecutionKind, NetworkManifest, RelayHost, RelayHosts, RoleConfig, RoleKind, for_the_owner};

/// What a new network pays a prover outside it for the proof by which a batch settles alone: a hundredth and a half of what the settlement costs.
const PROVER_LAMPORTS: u64 = 10_000;

/// The files under `keys/` that a node of a role holds, as `solana-squared keygen` names them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RoleKeys {
    /// Its own Ed25519 key.
    pub secret: Option<String>,
    /// What pays for its L1 transactions.
    pub payer: Option<String>,
    /// A committee member's 32-byte schedule secret.
    pub master: Option<String>,
    /// Its secret of the one-time keys that sign settlements for a custody vault. What they signed is beside it.
    pub step: Option<String>,
    /// Beside the secret key: the faucet's, which every producer has on a network that has one, and a member's share of the flow key.
    pub beside: Option<String>,
}

impl RoleKeys {
    pub(crate) fn of(role: RoleKind, index: u32) -> Self {
        let named = |s: String| Some(s);
        let none = RoleKeys { secret: None, payer: None, master: None, step: None, beside: None };
        match role {
            // A producer beside the first pays for its transactions itself. It has the faucet's key too, so that newcomers have private notes while the first is away.
            RoleKind::Sequencer if index > 0 => {
                RoleKeys { secret: named(format!("producer-{index}.key")), payer: named(format!("producer-{index}.key")), beside: named("faucet.key".into()), ..none }
            }
            RoleKind::Sequencer => {
                RoleKeys { secret: named("operator.key".into()), payer: named("payer.key".into()), beside: named("faucet.key,house.key".into()), ..none }
            }
            RoleKind::Committee => RoleKeys {
                secret: named(format!("committee-{index}.ed25519.key")),
                master: named(format!("committee-{index}.master.key")),
                step: named(format!("committee-{index}.step.key")),
                beside: named(format!("committee-{index}.flow.key")),
                ..none
            },
            RoleKind::Prover => RoleKeys { secret: named(format!("prover-{index}.key")), payer: named(format!("prover-{index}.key")), ..none },
            RoleKind::Watchtower => RoleKeys { secret: named("finder.key".into()), payer: named("finder.key".into()), ..none },
            RoleKind::LightClient => none,
        }
    }
}

/// The configuration of a node of `role` whose files are under `keys`, `wal_dir` and `network_manifest`.
pub(crate) fn role_config(role: RoleKind, index: u32, bind_addr: String, keys: &Path, wal_dir: PathBuf, network_manifest: PathBuf, gpu: bool) -> RoleConfig {
    let files = RoleKeys::of(role, index);
    let at = |f: Option<String>| f.map(|f| keys.join(f));
    RoleConfig {
        secret_key_file: at(files.secret),
        payer_key_file: at(files.payer),
        member_index: (role == RoleKind::Committee).then_some(index),
        member_master_seed_file: at(files.master),
        flow_secret_file: at(files.beside).filter(|f| role == RoleKind::Committee && f.is_file()),
        step_key_file: at(files.step).filter(|f| f.is_file()),
        prover_id: (role == RoleKind::Prover).then_some(index),
        producer_index: (role == RoleKind::Sequencer).then_some(index),
        gpu,
        prover_lamports: PROVER_LAMPORTS,
        ..RoleConfig::bare(role, &bind_addr, wal_dir, network_manifest)
    }
}

/// How the hosts run what they are sent.
#[derive(Clone, Copy, Debug)]
pub enum Start<'a> {
    /// `systemd` user units, which come back after a reboot.
    Systemd,
    /// Process groups that end by themselves, for a network that is not to stay ([`Control`]).
    Processes(&'a Processes),
}

#[derive(Clone, Debug, Default)]
pub struct Processes {
    /// The longest that one runs.
    pub hours: u32,
    /// What a process is started under on a host, by its `ssh_host`: a limit of memory. `{gb}` in it is the gigabytes that the node is given.
    pub under: BTreeMap<String, String>,
}

impl Processes {
    pub fn under(&self, ssh_host: &str, gb: u32) -> String {
        self.under.get(ssh_host).map(|u| u.replace("{gb}", &gb.to_string())).unwrap_or_default()
    }
}

/// Gigabytes that a node may take: a prover that folds takes 8.5 (docs/guide/operating.md, "What machine it takes"), and any other about one.
pub fn gigabytes(role: RoleKind) -> u32 {
    if role == RoleKind::Prover { 12 } else { 4 }
}

/// A process of a rehearsal on its host: everything of it is in one directory, and `run` there starts and stops it.
pub struct Control<'a> {
    pub dir: &'a str,
    pub hours: u32,
    /// As [`Processes::under`] gives it.
    pub under: String,
    /// `NAME=value`, in words that mean themselves in a shell.
    pub env: Vec<String>,
    /// The command, whose words a shell has read already.
    pub command: String,
}

/// The process leads a group of its own, whose number is in `pid`, and nothing is stopped but the group of that number while its leader's command line is of this directory.
const CONTROL: &str = r#"#!/usr/bin/env bash
# Written by `solana-squared rehearse`. run start|stop|kill|pause|resume|state
cd '@DIR@' || exit 1
ours() { p=$(cat pid 2> /dev/null) && [ "${p:-0}" -gt 1 ] && ps -ww -o args= -p "$p" | grep -qF -- '@DIR@/'; }
gone() { local i; for i in $(seq "$1"); do kill -0 -- "-$p" 2> /dev/null || return 0; sleep 0.1; done; return 1; }
case "${1:-}" in
  start)
    ours && exit 0
    if [ -f etc/node.env ]; then set -a; . ./etc/node.env; set +a; fi
    @ENV@nohup setsid timeout -k 30 @HOURS@h @UNDER@@COMMAND@ >> log 2>&1 < /dev/null &
    echo $! > pid ;;
  stop)
    if ours; then kill -TERM -- "-$p"; kill -CONT -- "-$p"; gone 300 || { kill -KILL -- "-$p"; gone 100; } || { echo "the group $p in @DIR@ does not end" >&2; exit 1; }; fi
    rm -f pid ;;
  kill) if ours; then kill -KILL -- "-$p"; gone 100 || exit 1; fi; rm -f pid ;;
  pause) ours && kill -STOP -- "-$p" ;;
  resume) ours && kill -CONT -- "-$p" ;;
  state) if ours; then echo runs; else echo down; fi ;;
  *) sed -n 2p "$0"; exit 2 ;;
esac
"#;

impl Control<'_> {
    pub fn script(&self) -> String {
        let env: String = self.env.iter().map(|e| format!("{e} ")).collect();
        let under = if self.under.is_empty() { String::new() } else { format!("{} ", self.under) };
        CONTROL.replace("@HOURS@", &self.hours.to_string()).replace("@ENV@", &env).replace("@UNDER@", &under).replace("@COMMAND@", &self.command).replace("@DIR@", self.dir)
    }
}

/// A node on its host: where its files are there, and its configuration.
struct Remote {
    dir: String,
    config: RoleConfig,
    /// Keys it cannot start without, by their paths in `dir`.
    keys: BTreeSet<String>,
    /// Keys it uses if they are there.
    optional: BTreeSet<String>,
    /// The seed of a member's first epoch. The member erases it when the epoch is over, so a host whose node has run is not sent it again. After it the member's secret of one-time keys with the
    /// record of what they signed, on a custody network: the record that is here is of nothing, and over the host's own it would have a key sign twice.
    first: Vec<String>,
    /// What it writes to, by path.
    writes: Vec<String>,
}

/// Keys that a node only reads, and beside them what else it reads.
const READ: &str = "etc/keys";
/// Keys that a node writes to: a seed that it erases, or a key beside which it keeps what that key signed.
const OWN: &str = "own";

impl Remote {
    /// The node `n` with the settings that `was`, its configuration beside the manifest, has.
    fn of(n: &ClusterNodeSpec, was: Option<RoleConfig>, network: &NetworkManifest) -> Result<Self, String> {
        let dir = n.remote_dir.trim_end_matches('/').to_string();
        let (at, files) = (PathBuf::from(&dir), RoleKeys::of(n.role, n.index()));
        // A producer keeps what its key signed beside the key.
        let key_dir = if n.role == RoleKind::Sequencer && network.producers.is_some() { OWN } else { READ };
        let secret = files.secret.as_ref().map(|f| format!("{key_dir}/{f}"));
        let payer = files.payer.as_ref().map(|f| if files.payer == files.secret { format!("{key_dir}/{f}") } else { format!("{READ}/{f}") });
        let step = files.step.as_ref().filter(|_| network.members.iter().any(|m| !m.step_key_hex.is_empty())).map(|f| format!("{OWN}/{f}"));
        let master = files.master.as_ref().map(|f| format!("{OWN}/{f}"));
        let place = |f: &Option<String>| f.as_ref().map(|f| at.join(f));
        let mut keys: BTreeSet<String> = [&secret, &payer].into_iter().flatten().cloned().collect();
        let made = role_config(n.role, n.index(), n.bind_addr.clone(), &at.join(READ), at.join("wal"), at.join("etc/network.toml"), n.gpu);
        let mut config = match was {
            None => made.on_l1(&network.l1_rpc_url),
            Some(was) => {
                if was.role != n.role || was.member_index != made.member_index || was.prover_id != made.prover_id || was.producer_index != made.producer_index {
                    return Err(format!("node {}: its configuration beside the manifest is another node's", n.unit_name));
                }
                if was.credentials.is_some() {
                    return Err(format!("node {}: an issuer of credentials is of the machine it is on, and is not taken to a host", n.unit_name));
                }
                RoleConfig {
                    bind_addr: made.bind_addr, wal_dir: made.wal_dir, network_manifest: made.network_manifest, gpu: made.gpu, ..was
                }
                .on_l1(&network.l1_rpc_url)
            }
        };
        (config.secret_key_file, config.payer_key_file, config.member_master_seed_file) = (place(&secret), place(&payer), place(&master));
        config.step_key_file = place(&step);
        let seeds = master.iter().flat_map(|f| first_epoch_files(network, n.index(), f));
        let tibe_key = (n.role == RoleKind::Committee && network.tibe_master_pk.is_some()).then(|| format!("{OWN}/tibe-seat-{}.key", n.index()));
        let first = seeds.chain(tibe_key).chain(step.into_iter().flat_map(|f| [f.clone(), format!("{f}.signed")])).collect();
        // A network without such a key has no file of it.
        config.flow_secret_file = files.beside.as_ref().filter(|_| n.role == RoleKind::Committee && network.genesis_pool.as_ref().is_some_and(|p| p.flow_epoch_key_hex.is_some())).map(|f| at.join(READ).join(f));
        config.certs_dir = Some(at.join("etc/artifacts"));
        if let Some(f) = &mut config.onion_key_file {
            let name = f.file_name().and_then(|f| f.to_str()).ok_or_else(|| format!("node {}: onion_key_file names no file", n.unit_name))?.to_string();
            plain("onion_key_file's name", &name, "._-")?;
            keys.insert(format!("{READ}/{name}"));
            *f = at.join(READ).join(name);
        }
        if config.directory_setup.is_some() {
            keys.insert(format!("{READ}/{}", crate::cli::DIRECTORY_SETUP));
            config.directory_setup = Some(at.join(READ).join(crate::cli::DIRECTORY_SETUP));
        }
        // A share of the directory's key answers nobody on another machine yet, and stays where the keys were made.
        config.directory_dir = None;
        let writes = config.writes(network).iter().map(|d| d.to_string_lossy().into_owned()).collect();
        let optional = files.beside.iter().flat_map(|b| b.split(',')).map(|f| format!("{key_dir}/{f}")).collect();
        Ok(Remote { dir, config, keys, optional, first, writes })
    }
}

/// A member's seed of the first epoch, and what `keygen` made beside it for this network. A member without one of these does its part of the first epoch without what that file opens.
fn first_epoch_files(network: &NetworkManifest, member: u32, master: &str) -> Vec<String> {
    let has = [
        ("rounds", network.round_keys_hex.is_some()),
        ("slots", network.slot_keys.as_ref().is_some_and(|k| k.separate_seed)),
        (crate::beacon::FILE, network.agent_beacon.as_ref().is_some_and(|b| b.holders.iter().any(|h| h.contains(&member)))),
        ("windows", network.forced_windows.is_some()),
    ];
    std::iter::once(master.to_string()).chain(has.into_iter().filter(|h| h.1).map(|h| format!("{master}.{}", h.0))).collect()
}

impl ClusterNodeSpec {
    fn index(&self) -> u32 {
        match self.role {
            RoleKind::Committee => self.member_index.unwrap_or(0),
            RoleKind::Prover => self.prover_id.unwrap_or(0),
            RoleKind::Sequencer => self.producer_index.unwrap_or(0),
            _ => 0,
        }
    }
}

/// A word that means itself in a shell, a unit file and a path: letters, digits and `extra`, not beginning with a dash.
pub fn plain(what: &str, s: &str, extra: &str) -> Result<(), String> {
    let ok = !s.is_empty() && !s.starts_with('-') && s.chars().all(|c| c.is_ascii_alphanumeric() || extra.contains(c));
    if ok { Ok(()) } else { Err(format!("{what} {s:?}: only letters, digits and {extra:?} are allowed there")) }
}

fn quoted(s: &str) -> String {
    format!("'{}'", s.replace('\'', r"'\''"))
}

/// What a deployment's cluster must have: a sound committee, all of it assigned, one sequencer, and nodes out of each other's way.
pub(crate) fn validate(m: &ClusterManifest, network: &NetworkManifest) -> Result<(), String> {
    let roster = network.handoff()?;
    if !roster.numbers_sound() || roster.quorum.saturating_sub(roster.fault_bound) <= roster.fault_bound {
        return Err(format!(
            "a committee of {} with {} corrupt and quorum {} is unsound: more than the corrupt members must open an order, within a quorum's honest ones",
            roster.committee_size, roster.fault_bound, roster.quorum
        ));
    }
    if m.fault_bound != roster.fault_bound {
        return Err(format!("the cluster is planned for {} corrupt members and the network's committee for {}", m.fault_bound, roster.fault_bound));
    }
    if network.members.len() != roster.committee_size as usize {
        return Err(format!("the network names {} members of a committee of {}", network.members.len(), roster.committee_size));
    }
    plain("cluster_name", &m.cluster_name, "._-")?;
    let (mut names, mut dirs, mut members, mut provers) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let mut producers = BTreeSet::new();
    let mut ports: BTreeMap<(&str, u16), Vec<SocketAddr>> = BTreeMap::new();
    for n in &m.nodes {
        let of = |what: &str| format!("node {}: {what}", n.unit_name);
        plain("unit_name", &n.unit_name, "._-")?;
        plain(&of("ssh_host"), &n.ssh_host, "._-:")?;
        plain(&of("ssh_user"), &n.ssh_user, "._-")?;
        plain(&of("remote_dir"), &n.remote_dir, "/._-")?;
        if !url_ok(&n.public_url) {
            return Err(of("public_url is not a plain http(s) URL"));
        }
        if !n.remote_dir.starts_with('/') || n.remote_dir.trim_end_matches('/').is_empty() || n.remote_dir.split('/').any(|p| p == "..") {
            return Err(of("remote_dir must be an absolute directory"));
        }
        let addr: SocketAddr = n.bind_addr.parse().map_err(|_| of("bind_addr is not `<ip>:<port>`"))?;
        if !names.insert(&n.unit_name) {
            return Err(of("the name is used twice"));
        }
        if !dirs.insert((&n.ssh_host, n.remote_dir.trim_end_matches('/'))) {
            return Err(of("another node on its host has its remote_dir, and two nodes cannot share a write-ahead log"));
        }
        let same_port = ports.entry((&n.ssh_host, addr.port())).or_default();
        if same_port.iter().any(|a| a.ip() == addr.ip() || a.ip().is_unspecified() || addr.ip().is_unspecified()) {
            return Err(of(&format!("another node on {} binds {}", n.ssh_host, n.bind_addr)));
        }
        same_port.push(addr);
        match n.role {
            RoleKind::Committee => {
                let i = n.member_index.ok_or_else(|| of("a committee node needs a member_index"))?;
                if i >= roster.committee_size {
                    return Err(of(&format!("member {i} of a committee of {}", roster.committee_size)));
                }
                if !members.insert(i) {
                    return Err(of(&format!("member {i} runs twice, and would sign against itself")));
                }
            }
            RoleKind::Prover => {
                let i = n.prover_id.ok_or_else(|| of("a prover node needs a prover_id"))?;
                if !provers.insert(i) {
                    return Err(of(&format!("prover {i} runs twice")));
                }
            }
            RoleKind::Sequencer => {
                let i = n.producer_index.unwrap_or(0);
                if i as usize >= network.producers.as_ref().map_or(1, |p| p.list.len()) {
                    return Err(of(&format!("the network has no producer {i}")));
                }
                if !producers.insert(i) {
                    return Err("two sequencers of one operator's key would promise against each other".into());
                }
            }
            _ => {}
        }
    }
    let missing: Vec<u32> = (0..roster.committee_size).filter(|i| !members.contains(i)).collect();
    if !missing.is_empty() {
        return Err(format!("no host runs committee members {missing:?}"));
    }
    // Of many producers any may run elsewhere. The one sequencer has to run.
    if producers.is_empty() { Err("no host runs the sequencer".into()) } else { Ok(()) }
}

/// The machines of the two relays, of which none is the other's or has a node: whoever has both ends sees who asks and what node is asked.
fn validate_relays(m: &ClusterManifest, r: &RelayHosts) -> Result<(), String> {
    for (h, other) in [(&r.first, &r.second), (&r.second, &r.first)] {
        let of = |what: &str| format!("relay {}: {what}", h.unit_name);
        plain("a relay's unit_name", &h.unit_name, "._-")?;
        plain(&of("ssh_host"), &h.ssh_host, "._-:")?;
        plain(&of("ssh_user"), &h.ssh_user, "._-")?;
        plain(&of("remote_dir"), &h.remote_dir, "/._-")?;
        plain(&of("addr"), &h.addr, "._-:[]")?;
        let _: SocketAddr = h.bind_addr.parse().map_err(|_| of("bind_addr is not `<ip>:<port>`"))?;
        if !h.remote_dir.starts_with('/') || h.remote_dir.trim_end_matches('/').is_empty() || h.remote_dir.split('/').any(|p| p == "..") {
            return Err(of("remote_dir must be an absolute directory"));
        }
        if m.nodes.iter().any(|n| n.unit_name == h.unit_name) || other.unit_name == h.unit_name {
            return Err(of("the name is used twice"));
        }
        if other.ssh_host == h.ssh_host || m.nodes.iter().any(|n| matches!(n.role, RoleKind::LightClient | RoleKind::Sequencer) && n.ssh_host == h.ssh_host) {
            return Err(of(&format!("{} has the other relay too, or the node: whoever runs it sees who asks what. Give each relay a machine of another operator, or take `relays` out of the cluster's file", h.ssh_host)));
        }
    }
    let _: SocketAddr = r.door_bind_addr.parse().map_err(|_| "relays: door_bind_addr is not `<ip>:<port>`")?;
    plain("relays: door_addr", &r.door_addr, "._-:[]")
}

fn url_ok(url: &str) -> bool {
    let rest = url.strip_prefix("http://").or_else(|| url.strip_prefix("https://"));
    rest.is_some_and(|r| !r.is_empty() && r.chars().all(|c| c.is_ascii_alphanumeric() || "._-:/[]".contains(c)))
}

fn unit(m: &ClusterManifest, n: &ClusterNodeSpec, r: &Remote, binary: &str, takes_subcommand: bool) -> String {
    let dir = &r.dir;
    let writes = r.writes.join(" ");
    let node = if takes_subcommand { " node" } else { "" };
    let gpu = if n.gpu { " --gpu" } else { "" };
    format!(
        "[Unit]
Description=SolanaSquared {role} ({cluster}/{name})
Wants=network-online.target
After=network-online.target
StartLimitIntervalSec=0

[Service]
Type=exec
ExecStart={dir}/bin/{binary}{node} --config {dir}/etc/{name}.toml{gpu}
WorkingDirectory={dir}
Environment={rooms}={dir}/etc/artifacts/rooms
Environment={provider}={dir}/{READ}/{PROVIDER_KEY}
EnvironmentFile=-{dir}/etc/node.env
Restart=always
RestartSec=2
TimeoutStopSec=30
LimitNOFILE=65536
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
ProtectSystem=strict
ReadWritePaths={writes}

[Install]
WantedBy=default.target
",
        rooms = crate::core::ROOMS_DIR,
        provider = crate::l1::PROVIDER_KEY_FILE,
        role = n.role.as_str(),
        cluster = m.cluster_name,
        name = n.unit_name,
    )
}

/// The same node as a process that ends by itself.
fn process(p: &Processes, n: &ClusterNodeSpec, r: &Remote, binary: &str, takes_subcommand: bool) -> String {
    let dir = &r.dir;
    let node = if takes_subcommand { " node" } else { "" };
    let gpu = if n.gpu { " --gpu" } else { "" };
    let env = vec![format!("{}={dir}/etc/artifacts/rooms", crate::core::ROOMS_DIR), format!("{}={dir}/{READ}/{PROVIDER_KEY}", crate::l1::PROVIDER_KEY_FILE)];
    let command = format!("{dir}/bin/{binary}{node} --config {dir}/etc/{}.toml{gpu}", n.unit_name);
    Control { dir, hours: p.hours, under: p.under(&n.ssh_host, gigabytes(n.role)), env, command }.script()
}

/// A relay has its key, passes streams on to `next` alone, and writes nothing.
fn relay_unit(m: &ClusterManifest, h: &RelayHost, key: &str, binary: &str, next: &str, from: Option<&str>) -> String {
    let (dir, from) = (h.remote_dir.trim_end_matches('/'), from.map(|k| format!(" --ingress-key {k}")).unwrap_or_default());
    format!(
        "[Unit]
Description=SolanaSquared relay ({cluster}/{name})
Wants=network-online.target
After=network-online.target
StartLimitIntervalSec=0

[Service]
Type=exec
ExecStart={dir}/bin/{binary} onion-relay --key-file {dir}/{READ}/{key} --bind-addr {bind} --next {next}{from}
WorkingDirectory={dir}
Restart=always
RestartSec=2
LimitNOFILE=65536
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
ProtectSystem=strict

[Install]
WantedBy=default.target
",
        cluster = m.cluster_name,
        name = h.unit_name,
        bind = h.bind_addr,
    )
}

/// Where a node answers on its own host.
fn local_url(n: &ClusterNodeSpec) -> Result<String, String> {
    let mut addr: SocketAddr = n.bind_addr.parse().map_err(|_| format!("node {}: bind_addr", n.unit_name))?;
    if addr.ip().is_unspecified() {
        addr.set_ip(if addr.is_ipv6() { std::net::Ipv6Addr::LOCALHOST.into() } else { std::net::Ipv4Addr::LOCALHOST.into() });
    }
    Ok(format!("http://{addr}"))
}

/// The key of a provider of Solana's RPC, as a host has it.
const PROVIDER_KEY: &str = "provider.key";

/// Both receipt provers read their own circuit from the same installation.
fn custody_stem(room: &str) -> Option<&'static str> {
    match room {
        "custody" => Some("last_proof"),
        "custody-span" => Some("last_proof_span"),
        _ => None,
    }
}

/// What this program reads at run time out of the checkout it was built in, and where that goes in a directory of its own: the statements, and the verifier of `room`, with what roots are made with.
pub(crate) fn read_at_run_time(room: Option<&str>, roots: bool) -> Result<Vec<(PathBuf, PathBuf)>, String> {
    let mut files: Vec<(PathBuf, PathBuf)> = crate::book::STATEMENTS.iter().map(|f| (crate::book::statements_dir().join(f), f.into())).collect();
    let rooms = crate::core::rooms_dir();
    let of = |name: &str| Programs::files(name).into_iter().map(|f| (rooms.join(&f), Path::new("rooms").join(f)));
    let custody = room.and_then(custody_stem);
    if let Some(stem) = custody {
        files.extend(crate::core::custody_files(stem)?);
    } else if let Some(name) = room {
        files.extend(of(name));
    }
    if roots {
        files.extend(of(fold::ROOT));
        files.push((rooms.join(fold::ROOT).join(fold::KEY_FILE), Path::new("rooms").join(fold::ROOT).join(fold::KEY_FILE)));
        files.extend(of(closing::root::ROOT));
        files.push((rooms.join(closing::root::ROOT).join(fold::KEY_FILE), Path::new("rooms").join(closing::root::ROOT).join(fold::KEY_FILE)));
        let book = Path::new(closing::root::ROOT_BOOK);
        files.push((rooms.parent().ok_or("no directory of the programs")?.join(book), book.into()));
    }
    if roots || custody.is_some() {
        let beside = rooms.parent().ok_or("no directory of the programs")?;
        if room == Some("custody-span") {
            files.push((beside.join(SPAN_BOOK), SPAN_BOOK.into()));
        }
        // The directory and Studio also load descriptors from this set on a custody network without roots.
        files.extend(fold::files().into_iter().chain(fold::beside(beside)).map(|f| (beside.join(&f), f)));
    }
    Ok(files)
}

/// The files with which this program makes networks and runs their nodes where its checkout is not: `solana-squared` there, with [`crate::core::ROOMS_DIR`] naming `rooms` in `out`, reads nothing else.
pub fn write_artifacts(room: &str, out: &Path) -> Result<Vec<PathBuf>, String> {
    let mut written = vec![];
    for (from, to) in read_at_run_time(Some(room), true)? {
        copy(&from, out.join(to), &mut written)?;
    }
    // The standalone archive carries the matching verifier too. A rollout already installs it via vault_program::beside.
    if let Some(stem) = custody_stem(room) {
        let name = format!("{stem}.so");
        let path = out.join("rooms/custody").join(&name);
        let source = crate::core::custody_dir().join(name);
        let verifier = crate::vault_program::last_proof_of(Some(&source))?.ok_or("missing custody verifier")?;
        fs::write(&path, verifier).map_err(|e| format!("{}: {e}", path.display()))?;
        written.push(path);
    }
    Ok(written)
}

/// Copy into `out` what a node reads at run time out of the checkout it was built in: the statements about floors, verifiers and contracts, and the verifier of the
/// vault's room where L1 checks proofs.
fn artifacts(network: &NetworkManifest, out: &Path, written: &mut Vec<PathBuf>) -> Result<(), String> {
    let L1ExecutionKind::L1ZkProof { room, root, .. } = &network.execution;
    let mut files = read_at_run_time(Some(crate::l1::room_name(room)), root.is_some())?;
    if network.custody.is_some() {
        let mut programs = vec![("vault_node.so", crate::vault_program::of(network, None)?.into_owned())];
        for b in crate::vault_program::beside(network)? {
            programs.push((b.so, b.load()?));
        }
        let dir = out.join("artifacts");
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for (name, bytes) in programs {
            let at = dir.join(name);
            fs::write(&at, bytes).map_err(|e| format!("{}: {e}", at.display()))?;
            written.push(at);
        }
    } else {
        let trampoline = crate::vault_program::default_trampoline_path();
        if trampoline.exists() {
            files.push((trampoline, "trampoline.so".into()));
        }
    }
    for (from, to) in files {
        copy(&from, out.join("artifacts").join(to), written)?;
    }
    Ok(())
}

fn copy(from: &Path, to: PathBuf, written: &mut Vec<PathBuf>) -> Result<(), String> {
    if let Some(parent) = to.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    fs::copy(from, &to).map_err(|e| format!("{}: {e} (scripts/emit-all writes the generated ones)", from.display()))?;
    written.push(to);
    Ok(())
}

/// The word by which operator-internal nodes know each other, which all of `nodes` have.
/// Multi-host seats marked `outside = true` authenticate `/peer` strictly via Ed25519 seat signatures
/// ([`crate::peers::sign`]) and require zero shared bearer token.
fn one_token(m: &ClusterManifest, nodes: &mut [Remote]) -> Result<(), String> {
    let all: BTreeSet<&String> = nodes.iter().filter_map(|r| r.config.auth_token.as_ref()).collect();
    let token = match all.len() {
        0 if nodes.iter().all(|r| r.config.outside) => return Ok(()),
        0 if m.nodes.iter().any(|n| n.ssh_host != m.nodes[0].ssh_host) => {
            return Err("nodes on more than one host and no auth_token: without one whoever reaches a node speaks for its peers. Set the same in every node's file beside network.toml, or mark independent Ed25519 seats outside = true".into());
        }
        0 => return Ok(()),
        1 => all.into_iter().next().cloned(),
        _ => return Err("the nodes' files have different auth_tokens, and would not hear each other".into()),
    };
    nodes.iter_mut().for_each(|r| r.config.auth_token = token.clone());
    Ok(())
}

const ROLLOUT: &str = r#"#!/usr/bin/env bash
# Rolls the cluster out over ssh and rsync, one node at a time, and waits for each to be ready (/ready) before it goes to the next, so
# that a committee keeps its quorum. Running it again changes nothing but what differs. Written by `solana-squared deploy-systemd`.
#
#   BINARY=<path>    the binary for the hosts (default: the cluster manifest's)
#   KEYS_DIR=<dir>   the `keys` directory of `solana-squared keygen`. Each node is sent its own keys from it. Without it the keys
#                    must be on the hosts already. A committee member's seed (committee-<i>.master.key) is sent to a host on which
#                    the node has never run, and never again: the member erases it when its first epoch ends.
#   SOLANA_SQUARED_L1_RPC_URL=<url>, HELIUS_API_KEY_FILE=<file>
#                    the RPC that the nodes ask in place of the manifest's, and the file with the provider's key. Both go to the
#                    hosts, and a host keeps those it has when they are not set here.
#   ./rollout.sh [unit-name ...]   only these nodes
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BINARY="${BINARY:-@BINARY@}"
KEYS_DIR="${KEYS_DIR:-}"
SSH_OPTS=(-o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes)
RSH="ssh ${SSH_OPTS[*]}"
@HERE@only=("$@")

[ -f "$BINARY" ] || { echo "no binary at $BINARY (set BINARY)" >&2; exit 1; }

wanted() {
  [ "${#only[@]}" -eq 0 ] && return 0
  local n
  for n in "${only[@]}"; do [ "$n" = "$1" ] && return 0; done
  return 1
}

# Copy the key at $3 of the node's directory $2 on $1 there.
send_key() {
  local from="$KEYS_DIR/${3##*/}"
  if [ -n "$KEYS_DIR" ] && [ -f "$from" ]; then rsync -e "$RSH" --checksum "$from" "$1:$2/$3"; fi
}

# What a node of the same host was sent in this run is copied there, and does not cross the network again: beside <target> <directory of a node's>
sent_to=""
beside() {
  local rest="${sent_to##* $1=}"
  case "$sent_to" in *" $1="*) echo "--copy-dest=${rest%% *}/$2" ;; esac
}

# has <target> <remote dir> <unit> <path of a key>
has() {
  ssh "${SSH_OPTS[@]}" "$1" "test -f '$2/$4'" \
    || { echo "$3 has no ${4##*/}: set KEYS_DIR, or put it at $2/$4 on $1" >&2; return 1; }
}

# deploy <unit> <target> <remote dir> <url of /ready> <keys, comma separated> <keys that may be absent> <the seed of a first epoch, and what else goes only to a host that never ran>
deploy() {
  local name="$1" target="$2" dir="$3" ready="$4" needed="$5" optional="$6" seed="$7" unit="@UNIT@" key sent=""
  wanted "$name" || return 0
  echo "== $name on $target"
  ssh "${SSH_OPTS[@]}" "$target" "umask 077 && mkdir -p '$dir/bin' '$dir/@READ@' '$dir/@OWN@' '$dir/wal'@UNITS_DIR@"
  rsync -e "$RSH" --checksum $(beside "$target" bin) "$BINARY" "$target:$dir/bin/@BINARY_NAME@"
  rsync -r -e "$RSH" --checksum $(beside "$target" etc) "$here/network.toml" "$here/artifacts" "$target:$dir/etc/"
  rsync -e "$RSH" --checksum "$here/configs/$name.toml" "$target:$dir/etc/"
  if [ -d "$here/slot-keys" ]; then rsync -r -e "$RSH" --checksum $(beside "$target" etc) "$here/slot-keys" "$target:$dir/etc/"; fi
  sent_to="$sent_to $target=$dir "
  if [ -n "${SOLANA_SQUARED_L1_RPC_URL:-}" ]; then
    printf 'SOLANA_SQUARED_L1_RPC_URL="%s"\n' "$SOLANA_SQUARED_L1_RPC_URL" | ssh "${SSH_OPTS[@]}" "$target" "umask 077 && cat > '$dir/etc/node.env'"
  fi
  if [ -n "${HELIUS_API_KEY_FILE:-}" ]; then rsync -e "$RSH" --checksum "$HELIUS_API_KEY_FILE" "$target:$dir/@READ@/@PROVIDER_KEY@"; fi
  for key in ${needed//,/ } ${optional//,/ }; do send_key "$target" "$dir" "$key"; done
  for key in ${needed//,/ }; do has "$target" "$dir" "$name" "$key" || return 1; done
  # A node that has run has a log. Its seed is there, or it has erased it and must not get it back.
  if [ -n "$seed" ] && ssh "${SSH_OPTS[@]}" "$target" "test -z \"\$(ls -A '$dir/wal')\""; then
    for key in ${seed//,/ }; do
      send_key "$target" "$dir" "$key"
      has "$target" "$dir" "$name" "$key" || return 1
    done
    sent="${seed%%,*}"
  fi
  rsync -e "$RSH" --checksum "$here/units/$unit" "$target:@UNIT_TO@"
  # The directories are the user's alone, so nobody reads a file before this.
  ssh "${SSH_OPTS[@]}" "$target" "chmod 755 '$dir/bin/@BINARY_NAME@' && chmod 600 '$dir'/etc/*.toml && find '$dir/@READ@' '$dir/@OWN@' -type f -exec chmod 600 {} +"
  @RESTART@
  ssh "${SSH_OPTS[@]}" "$target" "for i in \$(seq 1 60); do curl -fsS --max-time 12 '$ready' >/dev/null 2>&1 && exit 0; sleep 1; done; curl -sS --max-time 12 '$ready'; echo; @LOG@; exit 1" \
    || { echo "$name is not ready: $ready" >&2; return 1; }
  echo "   $name is ready"
  if [ -n "$sent" ] && [ -n "$KEYS_DIR" ]; then
    echo "   its seed ${sent##*/} is on its host. The member erases it when its first epoch ends, and then no copy may be left: delete $KEYS_DIR/${sent##*/} and every backup of it"
  fi
}

"#;

/// The host of a rehearsal's machine that is the one the command runs on: nothing goes through `ssh` to it.
pub const HERE: &str = "here";

/// The same commands for [`HERE`], and those of the system for all others.
const ROLLOUT_HERE: &str = r#"ssh() {
  local all=("$@")
  while [ "$1" = -o ]; do shift 2; done
  case "$1" in *@here) shift; bash -c "$*" ;; *) command ssh "${all[@]}" ;; esac
}
rsync() {
  local all=() w
  for w in "$@"; do all+=("${w#*@here:}"); done
  command rsync "${all[@]}"
}
"#;

/// The part of the script for a cluster that has relays.
const ROLLOUT_RELAYS: &str = r#"# deploy_relay <unit> <target> <remote dir> <its key>
deploy_relay() {
  local name="$1" target="$2" dir="$3" key="$4" unit="solana-squared-$1.service"
  wanted "$name" || return 0
  echo "== $name on $target"
  ssh "${SSH_OPTS[@]}" "$target" "umask 077 && mkdir -p '$dir/bin' '$dir/@READ@' ~/.config/systemd/user"
  rsync -e "$RSH" --checksum "$BINARY" "$target:$dir/bin/@BINARY_NAME@"
  send_key "$target" "$dir" "$key"
  has "$target" "$dir" "$name" "$key" || return 1
  rsync -e "$RSH" --checksum "$here/units/$unit" "$target:.config/systemd/user/"
  ssh "${SSH_OPTS[@]}" "$target" "chmod 755 '$dir/bin/@BINARY_NAME@' && chmod 600 '$dir/$key'"
  ssh "${SSH_OPTS[@]}" "$target" "loginctl enable-linger && systemctl --user daemon-reload && systemctl --user enable '$unit' && systemctl --user restart '$unit'"
  ssh "${SSH_OPTS[@]}" "$target" "sleep 2; systemctl --user is-active --quiet '$unit' || { journalctl --user -u '$unit' -n 40 --no-pager; exit 1; }" \
    || { echo "$name does not run" >&2; return 1; }
  echo "   $name runs"
}

"#;

fn write(path: PathBuf, text: &str, written: &mut Vec<PathBuf>) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    written.push(path);
    Ok(())
}

/// Check `manifest`, and write its units, configurations and `rollout.sh` into `out_dir`: the files written.
pub fn emit_systemd_deployment(manifest: &ClusterManifest, out_dir: &Path) -> Result<Vec<PathBuf>, String> {
    emit_deployment(manifest, out_dir, Start::Systemd)
}

/// The same, with nodes that are started as `start` says.
pub fn emit_deployment(manifest: &ClusterManifest, out_dir: &Path, start: Start<'_>) -> Result<Vec<PathBuf>, String> {
    if matches!(start, Start::Processes(_)) && manifest.relays.is_some() {
        return Err("relays are deployed as units alone".into());
    }
    let mut network = NetworkManifest::load(&manifest.network_manifest)?;
    validate(manifest, &network)?;
    // The nodes' settings are in their files beside the manifest, where `keygen` wrote them.
    let settings = |n: &ClusterNodeSpec| {
        let path = manifest.network_manifest.with_file_name(format!("{}.toml", n.unit_name));
        path.exists().then(|| RoleConfig::load(&path)).transpose()
    };
    let binary = manifest.binary_path.file_name().and_then(|n| n.to_str()).ok_or("binary_path names no file")?;
    plain("binary_path's file name", binary, "._-")?;
    // The one-role daemon takes its configuration at once; the cluster manager has it under `node`.
    let takes_subcommand = binary != "solana-squared-node";

    // The nodes find each other where this cluster puts them.
    network.l1_rpc_url = manifest.l1_rpc_url.clone();
    network.watchtower_urls.clear();
    for n in &manifest.nodes {
        let url = n.public_url.trim_end_matches('/').to_string();
        match n.role {
            RoleKind::Sequencer => {
                let i = n.producer_index.unwrap_or(0);
                if let Some(p) = network.producers.as_mut().and_then(|p| p.list.get_mut(i as usize)) {
                    p.endpoint = url.clone();
                }
                if i == 0 {
                    network.sequencer_url = url;
                }
            }
            RoleKind::LightClient => network.light_client_url = url,
            RoleKind::Watchtower => network.watchtower_urls.push(url),
            RoleKind::Committee => {
                let member = network.members.iter_mut().find(|m| Some(m.index) == n.member_index);
                member.ok_or_else(|| format!("node {}: the network has no such member", n.unit_name))?.endpoint = url;
            }
            RoleKind::Prover => {}
        }
    }

    for (what, here, there) in [("explorer_url", &manifest.explorer_url, &mut network.explorer_url), ("layers_url", &manifest.layers_url, &mut network.layers_url)] {
        let Some(url) = here else { continue };
        if !url_ok(url) {
            return Err(format!("{what} is not a plain http(s) URL"));
        }
        *there = Some(url.trim_end_matches('/').into());
    }

    // Their keys are vouched for by seats, and where they are is this file's to say.
    match (&mut network.relays, &manifest.relays) {
        (Some(p), Some(hosts)) => {
            if !takes_subcommand {
                return Err("the relays are run by the whole `solana-squared`: name it as binary_path".into());
            }
            validate_relays(manifest, hosts)?;
            (p.first.addr, p.second.addr, p.door.addr) = (hosts.first.addr.clone(), hosts.second.addr.clone(), hosts.door_addr.clone());
            crate::onion::OnionRoute::of(&network)?;
        }
        (None, Some(_)) => return Err("the cluster has relays that no seat of the network vouches for".into()),
        _ => network.relays = None,
    }

    let mut nodes = manifest.nodes.iter().map(|n| Remote::of(n, settings(n)?, &network)).collect::<Result<Vec<_>, _>>()?;
    for r in nodes.iter_mut().filter(|r| r.config.role == RoleKind::LightClient) {
        match &manifest.relays {
            Some(h) if r.config.onion_key_file.is_some() => r.config.onion_bind_addr = Some(h.door_bind_addr.clone()),
            Some(_) => return Err("the light client has no onion_key_file, and nobody could open what the relays bring".into()),
            None => {}
        }
    }
    one_token(manifest, &mut nodes)?;

    let mut written = Vec::new();
    let roster = network.handoff()?;
    write(out_dir.join("network.toml"), &toml::to_string_pretty(&network).map_err(|e| e.to_string())?, &mut written)?;
    artifacts(&network, out_dir, &mut written)?;
    if let Some(k) = &network.slot_keys {
        let dir = manifest.network_manifest.with_file_name("slot-keys");
        for i in 0..k.members.len() {
            copy(&crate::slots::file(&dir, i), crate::slots::file(&out_dir.join("slot-keys"), i), &mut written)?;
        }
    }
    // In a default inside double quotes, so only what a shell reads there is escaped.
    let escaped = |c: char| "\\\"$`}".contains(c).then_some('\\').into_iter().chain([c]);
    let default: String = manifest.binary_path.to_string_lossy().chars().flat_map(escaped).collect();
    let how = match start {
        Start::Systemd => [
            ("@UNIT@", "solana-squared-$1.service"),
            ("@UNIT_TO@", ".config/systemd/user/"),
            ("@UNITS_DIR@", " ~/.config/systemd/user"),
            ("@HERE@", ""),
            // Without lingering a user's services stop when the user logs out.
            ("@RESTART@", r#"ssh "${SSH_OPTS[@]}" "$target" "loginctl enable-linger && systemctl --user daemon-reload && systemctl --user enable '$unit' && systemctl --user restart '$unit'""#),
            ("@LOG@", "journalctl --user -u '$unit' -n 40 --no-pager"),
        ],
        Start::Processes(_) => [
            ("@UNIT@", "$1.run"),
            ("@UNIT_TO@", "$dir/run"),
            ("@UNITS_DIR@", ""),
            ("@HERE@", ROLLOUT_HERE),
            ("@RESTART@", r#"ssh "${SSH_OPTS[@]}" "$target" "chmod 700 '$dir/run' && '$dir/run' stop && '$dir/run' start""#),
            ("@LOG@", "tail -n 40 '$dir/log'"),
        ],
    };
    let whole = [ROLLOUT, if manifest.relays.is_some() { ROLLOUT_RELAYS } else { "" }].concat();
    let script = how.into_iter().fold(whole, |s, (from, to)| s.replace(from, to));
    let mut rollout = script.replace("@BINARY_NAME@", binary).replace("@BINARY@", &default).replace("@READ@", READ).replace("@OWN@", OWN).replace("@PROVIDER_KEY@", PROVIDER_KEY);
    let mut inventory = Vec::new();
    for (n, r) in manifest.nodes.iter().zip(&nodes) {
        let config = out_dir.join(format!("configs/{}.toml", n.unit_name));
        write(config.clone(), &toml::to_string_pretty(&r.config).map_err(|e| e.to_string())?, &mut written)?;
        for_the_owner(&config)?;
        let (unit_file, text) = match start {
            Start::Systemd => (format!("solana-squared-{}.service", n.unit_name), unit(manifest, n, r, binary, takes_subcommand)),
            Start::Processes(p) => (format!("{}.run", n.unit_name), process(p, n, r, binary, takes_subcommand)),
        };
        write(out_dir.join("units").join(&unit_file), &text, &mut written)?;
        let list = |k: &BTreeSet<String>| k.iter().cloned().collect::<Vec<_>>().join(",");
        let local = local_url(n)?;
        let args = [
            n.unit_name.clone(),
            format!("{}@{}", n.ssh_user, n.ssh_host),
            r.dir.clone(),
            format!("{local}/ready"),
            list(&r.keys),
            list(&r.optional),
            r.first.join(","),
        ];
        writeln!(rollout, "deploy {}", args.map(|a| quoted(&a)).join(" ")).expect("a string takes text");
        inventory.push(json!({
            "unit": unit_file, "name": n.unit_name, "role": n.role.as_str(), "member_index": n.member_index, "prover_id": n.prover_id, "gpu": n.gpu,
            "ssh": format!("{}@{}", n.ssh_user, n.ssh_host), "remote_dir": n.remote_dir, "bind_addr": n.bind_addr, "public_url": n.public_url, "ready": format!("{local}/ready"), "metrics": format!("{local}/metrics"),
        }));
    }
    if let (Some(h), Some(p)) = (&manifest.relays, &network.relays) {
        for (host, key, next, from) in [(&h.second, crate::cli::SECOND_RELAY, &h.door_addr, Some(p.first.key_hex.as_str())), (&h.first, crate::cli::FIRST_RELAY, &h.second.addr, None)] {
            write(out_dir.join(format!("units/solana-squared-{}.service", host.unit_name)), &relay_unit(manifest, host, key, binary, next, from), &mut written)?;
            let args = [host.unit_name.clone(), format!("{}@{}", host.ssh_user, host.ssh_host), host.remote_dir.trim_end_matches('/').into(), format!("{READ}/{key}")];
            writeln!(rollout, "deploy_relay {}", args.map(|a| quoted(&a)).join(" ")).expect("a string takes text");
        }
    }
    let summary = json!({
        "cluster": manifest.cluster_name,
        "network": network.name,
        "l1_rpc_url": manifest.l1_rpc_url,
        "vault": network.vault_address_hex,
        "committee": {
            "size": roster.committee_size, "fault_bound": roster.fault_bound, "quorum": roster.quorum,
            "open_threshold": roster.quorum - roster.fault_bound, "epoch": roster.epoch,
        },
        "nodes": inventory,
    });
    let text = serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?;
    write(out_dir.join("cluster-inventory.json"), &(text + "\n"), &mut written)?;
    let script = out_dir.join("rollout.sh");
    write(script.clone(), &rollout, &mut written)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).map_err(|e| format!("{}: {e}", script.display()))?;
    }
    Ok(written)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};

    fn cluster(dir: &Path) -> ClusterManifest {
        cluster_of(dir, |o| o)
    }

    fn cluster_of(dir: &Path, o: impl FnOnce(KeygenOptions) -> KeygenOptions) -> ClusterManifest {
        let made = generate_cluster_configs(&o(KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.join("net")) })).unwrap();
        let mut m = ClusterManifest::load(&made.cluster).unwrap();
        m.binary_path = "build/solana-squared".into();
        m.l1_rpc_url = "https://l1.example:8899".into();
        for (i, n) in m.nodes.iter_mut().enumerate() {
            n.ssh_host = format!("host{i}.example");
            n.public_url = format!("http://host{i}.example:7000");
            n.bind_addr = "0.0.0.0:7000".into();
        }
        m.nodes.iter_mut().find(|n| n.prover_id == Some(1)).unwrap().gpu = true;
        let r = m.relays.as_mut().unwrap();
        for (h, name) in [(&mut r.first, "one"), (&mut r.second, "two")] {
            (h.ssh_host, h.addr, h.bind_addr) = (format!("{name}.example"), format!("{name}.example:7101"), "0.0.0.0:7101".into());
        }
        (r.door_bind_addr, r.door_addr) = ("0.0.0.0:7103".into(), "node.example:7103".into());
        m
    }

    /// What is written for a machine without a checkout is all that networks and nodes are made with there.
    #[test]
    fn a_machine_without_the_checkout_has_what_is_read() {
        let dir = tempfile::tempdir().unwrap();
        write_artifacts("open", dir.path()).unwrap();
        let rooms = dir.path().join("rooms");
        panzk_zkvm::solana_squared::self_upgrade::interface(dir.path()).unwrap();
        for name in ["open", fold::ROOT] {
            Programs::read(&rooms, name).unwrap();
        }
        assert!(rooms.join(fold::ROOT).join(fold::KEY_FILE).exists() && fold::files().iter().all(|f| dir.path().join(f).exists()));
        assert_eq!(fold::Keys::read(&dir.path().join("verifier")).unwrap().digest(), crate::core::tree_keys().unwrap().digest(), "the machine is of the same tree");
        crate::book::ProvenContractEnv::load_strict(dir.path()).unwrap();
        assert!(write_artifacts("no-such-room", dir.path()).is_err());
    }

    #[test]
    fn custody_exports_the_plan_of_its_rows_and_the_directory_descriptors() {
        for (name, stem) in [("custody", "last_proof"), ("custody-span", "last_proof_span")] {
            let dir = tempfile::tempdir().unwrap();
            let written = write_artifacts(name, dir.path()).unwrap();
            let room = dir.path().join("rooms/custody");
            let verifier = room.join(format!("{stem}.so"));
            assert!(written.contains(&verifier));
            let elf = fs::read(verifier).unwrap();
            assert_eq!(elf, fs::read(crate::core::custody_dir().join(format!("{stem}.so"))).unwrap());
            let rows = fs::read(room.join(format!("{stem}.rows"))).unwrap();
            let k = dsig_lastproof::circuit::Circuit::read(&rows).unwrap().k;
            let plan = fs::read_to_string(room.join(format!("wired-{k}.plan"))).unwrap();
            assert_eq!(dsig_lastproof::prover::Plan::read(&plan).unwrap().k, k);
            let pin = fs::read_to_string(room.join(format!("{stem}.name"))).unwrap();
            let pin = crate::config::decode_hex_exact::<32>(name, pin.trim()).unwrap();
            assert_eq!(dir.path().join(SPAN_BOOK).is_file(), name == "custody-span");
            // Open the exported book and registry through the node's own span reader.
            let prover = if name == "custody-span" {
                let span = crate::l1::CustodySpanProver::read(dir.path(), &room, [1; 32]).unwrap();
                assert_eq!(span.keys.digest(), crate::core::tree_keys().unwrap().digest());
                span.last
            } else {
                crate::l1::last_proof::LastProver::new(&plan, &rows, [1; 32]).unwrap()
            };
            assert_eq!(prover.circuit_name(), pin);
            let cap = prover.commitment();
            assert!(elf.windows(cap.len()).any(|w| w == cap), "{stem}.so lacks its circuit commitment");
            assert!(!room.join("verifier.vops").exists());
            // A rollout omits root keys here, but still needs the directory to construct genesis.
            let deployment = read_at_run_time(Some(name), false).unwrap();
            assert!(deployment.iter().any(|(_, p)| p == Path::new("verifier/directory_edit_child/verifier.desc")));
            assert_eq!(deployment.iter().any(|(_, p)| p == Path::new(SPAN_BOOK)), name == "custody-span");
            assert!(deployment.iter().all(|(_, p)| written.contains(&dir.path().join(p))));
        }
    }

    /// Where everything is emitted already nobody sees that a job is not named. A fresh checkout emits what `scripts/emit-all --run` says for a node, and sends that.
    #[test]
    fn a_fresh_build_of_a_node_writes_every_shape_that_it_sends() {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        // Each of these can export the deployment without building either of the other binaries.
        let programs = Path::new("panzk/crates/panzk-zkvm/artifacts/sem_vm");
        let mut needed: Vec<_> = fold::files().into_iter().map(|f| programs.join(f)).collect();
        needed.push(programs.join(SPAN_BOOK));
        let last = Path::new("dsig-v2/crates/dsig-lastproof/artifacts");
        for stem in ["last_proof", "last_proof_span"] {
            let files = crate::core::custody_files(stem).unwrap();
            needed.extend(files.into_iter().map(|(_, path)| last.join(path.file_name().unwrap())));
            needed.push(last.join(format!("{stem}.so")));
        }
        for package in ["solana-squared-node", "solana-squared-runtime", "solana-squared-rehearsal"] {
            let said = std::process::Command::new("scripts/emit-all").args(["--run", package, "--outputs"]).current_dir(&repo).output().unwrap();
            assert!(said.status.success(), "{package}: {}", String::from_utf8_lossy(&said.stderr));
            let said = String::from_utf8(said.stdout).unwrap();
            let written: std::collections::BTreeSet<&Path> = said.lines().map(Path::new).collect();
            let missing: Vec<_> = needed.iter().filter(|f| !written.contains(f.as_path())).collect();
            assert!(missing.is_empty(), "no job of package.metadata.artifacts of {package} writes {missing:?}");
        }
    }

    #[test]
    fn a_cluster_becomes_units_configs_and_a_script_that_parses() {
        let dir = tempfile::tempdir().unwrap();
        let (mut m, out) = (cluster(dir.path()), dir.path().join("out"));
        m.explorer_url = Some("http://host9.example:7300/".into());
        let written = emit_systemd_deployment(&m, &out).unwrap();
        let network = NetworkManifest::load(out.join("network.toml")).unwrap();
        assert_eq!((network.explorer_url.as_deref(), network.layers_url), (Some("http://host9.example:7300"), None));
        let L1ExecutionKind::L1ZkProof { room, root, .. } = &network.execution;
        let expected_artifacts = read_at_run_time(Some(crate::l1::room_name(room)), root.is_some()).unwrap();
        let trampoline = crate::vault_program::default_trampoline_path();
        let deployed = out.join("artifacts/trampoline.so");
        let relays = usize::from(network.relays.is_some()) * 2;
        let slot_files = network.slot_keys.as_ref().map_or(0, |k| k.members.len());
        assert_eq!(
            written.len(),
            2 * m.nodes.len() + relays + slot_files + 3 + expected_artifacts.len() + usize::from(trampoline.exists())
        );
        for (_, rel) in &expected_artifacts {
            assert!(out.join("artifacts").join(rel).is_file(), "missing emitted artifact {}", rel.display());
        }
        assert!(network.tibe_master_pk.is_some(), "default proof-settled cluster should enable lattice TIBE");
        assert_eq!(deployed.exists(), trampoline.exists());
        if trampoline.exists() {
            assert_eq!(fs::read(deployed).unwrap(), fs::read(trampoline).unwrap());
        }
        // Strangers learn of the two relays, and each knows where to send what it gets and no more.
        let route = crate::onion::OnionRoute::of(&NetworkManifest::load(out.join("network.toml")).unwrap().for_strangers()).unwrap();
        assert_eq!((&*route.ingress_addr, &*route.egress_addr, &*route.node_addr), ("one.example:7101", "two.example:7101", "node.example:7103"));
        let of = |name: &str| fs::read_to_string(out.join(format!("units/solana-squared-{name}.service"))).unwrap();
        assert!(of("relay-first").contains("relay-first.key --bind-addr 0.0.0.0:7101 --next two.example:7101\n"));
        assert!(of("relay-second").contains(&format!("--next node.example:7103 --ingress-key {}\n", route.ingress_key_hex)));
        assert_eq!(RoleConfig::load(out.join("configs/light-client.toml")).unwrap().onion_bind_addr.unwrap(), "0.0.0.0:7103");
        // The statements a node checks certificates against read from what is sent.
        let sent = out.join("artifacts");
        panzk_zkvm::solana_squared::self_upgrade::interface(&sent).unwrap();
        panzk_zkvm::solana_squared::agile::Statements::read(&sent).unwrap();
        panzk_zkvm::solana_squared::bounty::Ratchets::read(&sent).unwrap();
        let network = NetworkManifest::load(out.join("network.toml")).unwrap();
        assert_eq!(network.l1_rpc_url, m.l1_rpc_url);
        let m_token = RoleConfig::load(m.network_manifest.with_file_name("sequencer.toml")).unwrap().auth_token;
        for n in &m.nodes {
            let unit = fs::read_to_string(out.join(format!("units/solana-squared-{}.service", n.unit_name))).unwrap();
            for line in [
                "Restart=always", "RestartSec=2", "LimitNOFILE=65536", "UMask=0077", "NoNewPrivileges=true", "PrivateTmp=true", "ProtectSystem=strict",
                &format!("ExecStart={0}/bin/solana-squared node --config {0}/etc/{1}.toml{2}", n.remote_dir, n.unit_name, if n.gpu { " --gpu" } else { "" }),
            ] {
                assert!(unit.lines().any(|l| l == line), "{line} in\n{unit}");
            }
            let c = RoleConfig::load(out.join(format!("configs/{}.toml", n.unit_name))).unwrap();
            is_let_write(&unit, &c, &network);
            assert!(c.auth_token.as_ref().is_some_and(|t| t.len() == 64) && c.auth_token == m_token);
            assert_eq!((c.role, c.member_index, c.prover_id, c.gpu), (n.role, n.member_index, n.prover_id, n.gpu));
            assert_eq!(c.network_manifest, Path::new(&n.remote_dir).join("etc/network.toml"));
            assert_eq!(c.wal_dir, Path::new(&n.remote_dir).join("wal"));
            match n.role {
                RoleKind::Committee => assert_eq!(network.members[n.member_index.unwrap() as usize].endpoint, n.public_url),
                RoleKind::Sequencer => assert_eq!(network.sequencer_url, n.public_url),
                RoleKind::LightClient => assert_eq!(network.light_client_url, n.public_url),
                RoleKind::Watchtower => assert_eq!(network.watchtower_urls, [n.public_url.clone()]),
                RoleKind::Prover => {}
            }
        }
        let inventory: serde_json::Value = serde_json::from_str(&fs::read_to_string(out.join("cluster-inventory.json")).unwrap()).unwrap();
        assert_eq!((&inventory["committee"]["size"], &inventory["committee"]["quorum"]), (&json!(4), &json!(3)));
        assert_eq!(inventory["nodes"].as_array().unwrap().len(), m.nodes.len());

        let script = out.join("rollout.sh");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert_eq!(fs::metadata(&script).unwrap().permissions().mode() & 0o777, 0o755);
        }
        assert!(std::process::Command::new("bash").arg("-n").arg(&script).status().unwrap().success());
        // A member's host is sent that member's keys (including its TIBE seat key when enabled) and no other.
        let text = fs::read_to_string(&script).unwrap();
        let member = text.lines().find(|l| l.starts_with("deploy 'committee-2'")).unwrap();
        let mut expected_first = vec!["own/committee-2.master.key", "own/committee-2.master.key.rounds"];
        if network.agent_beacon.as_ref().is_some_and(|b| b.holders.iter().any(|h| h.contains(&2))) {
            expected_first.push("own/committee-2.master.key.beacon");
        }
        if network.tibe_master_pk.is_some() {
            expected_first.push("own/tibe-seat-2.key");
        }
        assert!(
            member.ends_with(&format!("'etc/keys/committee-2.ed25519.key' 'etc/keys/committee-2.flow.key' '{}'", expected_first.join(","))),
            "{member}"
        );
    }

    /// Where the vault names the keys that sealed entries of its queue are sealed to, each member's host gets the secret of its own, without which it opens none in the first epoch.
    #[test]
    fn a_member_is_sent_the_secret_of_its_forced_windows() {
        let dir = tempfile::tempdir().unwrap();
        let mut network = NetworkManifest::load(&cluster_of(dir.path(), |o| o).network_manifest).unwrap();
        let sent = |n: &NetworkManifest| first_epoch_files(n, 2, "own/committee-2.master.key");
        let windows = crate::forced_windows::first_secret(Path::new("own/committee-2.master.key")).to_str().unwrap().to_string();
        network.forced_windows = None;
        assert!(!sent(&network).contains(&windows));
        network.forced_windows = Some(crate::forced_windows::FirstWindows { first_slab: 0, roots_hex: vec![] });
        assert!(sent(&network).contains(&windows), "{:?}", sent(&network));
    }

    /// A unit lets its node write wherever the node says that it writes ([`RoleConfig::writes`]).
    fn is_let_write(unit: &str, c: &RoleConfig, network: &NetworkManifest) {
        let open: Vec<&Path> = unit.lines().find_map(|l| l.strip_prefix("ReadWritePaths=")).unwrap().split(' ').map(Path::new).collect();
        for d in c.writes(network) {
            assert!(open.iter().any(|o| d.starts_with(o)), "the {} writes to {}, and may to {open:?}", c.role.as_str(), d.display());
        }
        // What it erases or keeps a record beside, with the names those have in the node.
        let kept = [c.member_master_seed_file.clone(), c.secret_key_file.clone().filter(|_| c.role == RoleKind::Sequencer && network.producers.is_some())];
        for f in kept.into_iter().flatten() {
            assert!(open.iter().any(|o| f.starts_with(o)), "{} is changed by its node", f.display());
        }
    }

    /// Hosts that are directories here: `ssh` runs its command on this machine, `rsync` copies, and `systemctl` and the rest say that all is well.
    #[cfg(unix)]
    struct Hosts {
        dir: tempfile::TempDir,
        m: ClusterManifest,
    }

    #[cfg(unix)]
    impl Hosts {
        fn new(o: impl FnOnce(KeygenOptions) -> KeygenOptions) -> Self {
            use std::os::unix::fs::PermissionsExt as _;
            let dir = tempfile::tempdir().unwrap();
            let mut m = cluster_of(dir.path(), o);
            for n in &mut m.nodes {
                n.remote_dir = dir.path().join("hosts").join(&n.unit_name).to_str().unwrap().into();
            }
            for r in m.relays.iter_mut().flat_map(|r| [&mut r.first, &mut r.second]) {
                r.remote_dir = dir.path().join("hosts").join(&r.unit_name).to_str().unwrap().into();
            }
            let h = Hosts { dir, m };
            emit_systemd_deployment(&h.m, &h.path("out")).unwrap();
            fs::create_dir_all(h.path("bin")).unwrap();
            fs::create_dir_all(h.path("home")).unwrap();
            fs::write(h.path("a binary"), "x").unwrap();
            let log = h.path("calls");
            let stub = |name: &str, body: &str| {
                let p = h.path("bin").join(name);
                fs::write(&p, format!("#!/usr/bin/env bash\necho \"{name} $*\" >> '{}'\n{body}\n", log.display())).unwrap();
                fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
            };
            stub("ssh", "while [ \"$1\" = -o ]; do shift 2; done\nshift\nexec bash -c \"$*\"");
            stub("rsync", "from=()\nwhile [ $# -gt 1 ]; do case $1 in -e) shift 2;; -*) shift;; *) from+=(\"$1\"); shift;; esac; done\nto=${1#*:}\ncase $to in /*) ;; *) to=\"$HOME/$to\";; esac\nexec cp -R \"${from[@]}\" \"$to\"");
            for name in ["systemctl", "loginctl", "curl"] {
                stub(name, "");
            }
            h
        }

        fn path(&self, p: &str) -> PathBuf {
            self.dir.path().join(p)
        }

        /// The files of the node `name` under its directory.
        fn at(&self, name: &str) -> PathBuf {
            self.path("hosts").join(name)
        }

        /// Run the script for the node `only`: whether it went through, and every call it made.
        fn rollout(&self, keys: bool, only: &str) -> (bool, String) {
            fs::write(self.path("calls"), "").unwrap();
            let path = format!("{}:{}", self.path("bin").display(), std::env::var("PATH").unwrap());
            let mut c = std::process::Command::new("bash");
            c.arg(self.path("out/rollout.sh")).arg(only).env("PATH", path).env("HOME", self.path("home")).env("BINARY", self.path("a binary"));
            c.env_remove("KEYS_DIR").env_remove(crate::l1::PROVIDER_KEY_FILE).env(crate::l1::RPC_URL, "https://rpc.example/x");
            if keys {
                c.env("KEYS_DIR", self.path("net/keys"));
            }
            let o = c.output().unwrap();
            (o.status.success(), fs::read_to_string(self.path("calls")).unwrap() + &String::from_utf8_lossy(&o.stderr))
        }

        /// The configuration of the node `name`, as its host has it.
        fn config(&self, name: &str) -> RoleConfig {
            RoleConfig::load(self.at(name).join(format!("etc/{name}.toml"))).unwrap()
        }
    }

    /// Every node is sent its own files and no other's; what its configuration names is there; and a key that is nowhere stops the rollout before the node is started.
    #[cfg(unix)]
    #[test]
    fn the_script_sends_each_node_its_own_keys() {
        let h = Hosts::new(|o| o);
        let (ok, calls) = h.rollout(false, "committee-1");
        assert!(!ok && !calls.contains("systemctl") && calls.contains("has no committee-1.ed25519.key"), "{calls}");
        let (ok, calls) = h.rollout(true, "committee-1");
        assert!(ok && calls.contains("systemctl --user restart solana-squared-committee-1.service"), "{calls}");
        assert!(!calls.contains("committee-0") && !calls.contains("operator.key"), "{calls}");
        for n in &h.m.nodes {
            assert!(h.rollout(true, &n.unit_name).0);
            let c = h.config(&n.unit_name);
            for f in [&c.secret_key_file, &c.payer_key_file, &c.member_master_seed_file, &c.certs_dir].into_iter().flatten() {
                assert!(f.exists(), "{}", f.display());
            }
            c.can_write(&NetworkManifest::load(&c.network_manifest).unwrap()).unwrap();
        }
        assert_eq!(fs::read_to_string(h.at("sequencer").join("etc/node.env")).unwrap(), "SOLANA_SQUARED_L1_RPC_URL=\"https://rpc.example/x\"\n");
        // A relay is sent its own key, and nothing of the network's nodes.
        let (ok, calls) = h.rollout(true, "relay-second");
        assert!(ok && calls.contains("systemctl --user restart solana-squared-relay-second.service") && !calls.contains("relay-first") && !calls.contains("network.toml"), "{calls}");
        assert!(h.at("relay-second").join("etc/keys/relay-second.key").exists());
    }

    /// A member erases its seed when its first epoch ends. No later rollout puts it back, whoever still has a copy, and none asks for it.
    #[cfg(unix)]
    #[test]
    fn an_erased_seed_does_not_come_back() {
        let h = Hosts::new(|o| o);
        assert!(h.rollout(true, "committee-1").0);
        let c = h.config("committee-1");
        let (seed, network) = (c.member_master_seed_file.clone().unwrap(), NetworkManifest::load(&c.network_manifest).unwrap());
        assert!(crate::handover::needs_seed(&c.wal_dir, &network.handoff().unwrap()));
        // The node runs, and its epoch ends.
        drop(crate::wal::Wal::open(&c.wal_dir).unwrap());
        let now = network.handoff().unwrap();
        crate::handover::Closed::open(&c.wal_dir).unwrap().close(&now, &crate::terms::next_entry(&now, [9; 32], now.members_root), Some(&seed)).unwrap();
        assert!(!seed.exists() && !crate::handover::needs_seed(&c.wal_dir, &now));
        for keys in [true, false] {
            let (ok, calls) = h.rollout(keys, "committee-1");
            assert!(ok && !seed.exists(), "{calls}");
        }
        let found = crate::ops::check(&h.at("committee-1").join("etc/committee-1.toml"), true);
        assert!(found.iter().all(|f| f.0 != crate::ops::Found::Bad), "{found:?}");
    }

    /// The record of what a member's one-time keys signed goes to its host with them, once: a later rollout from the machine that made them does not lay the empty one over it.
    #[cfg(unix)]
    #[test]
    fn a_record_of_signatures_is_not_written_over() {
        let h = Hosts::new(|o| o);
        // Its members as a custody network's: that one's files need the programs of its circuits, which are not what is looked at here.
        let mut network = NetworkManifest::load(&h.m.network_manifest).unwrap();
        let (inst, keys_dir) = (network.name_ledger().unwrap().instance(), h.m.network_manifest.with_file_name("keys"));
        for (i, m) in network.members.iter_mut().enumerate() {
            let vk = crate::quorum_seat::SeatKeys::create(&keys_dir.join(format!("committee-{i}.step.key")), &[i as u8 + 1; 32], &inst).unwrap().vk(0);
            m.step_key_hex = hex::encode(dsig_solana_wire::claim_run::bytes(&vk));
        }
        network.save(&h.m.network_manifest).unwrap();
        emit_systemd_deployment(&h.m, &h.path("out")).unwrap();
        let (ok, calls) = h.rollout(true, "committee-1");
        assert!(ok, "{calls}");
        let c = h.config("committee-1");
        let file = c.step_key_file.clone().expect("a member's step_key_file");
        assert!(file.starts_with(h.at("committee-1").join(OWN)));
        drop(crate::wal::Wal::open(&c.wal_dir).unwrap());
        crate::quorum_seat::SeatKeys::open(&file, &inst).unwrap().sign(0, &[1; 4]).unwrap();
        let (ok, calls) = h.rollout(true, "committee-1");
        assert!(ok, "{calls}");
        assert!(crate::quorum_seat::SeatKeys::open(&file, &inst).unwrap().sign(0, &[2; 4]).unwrap_err().contains("another settlement"));
    }

    /// Producers keep what they signed beside their keys, every committee seat receives its flow-key share and single-use GGM ticket keys, and two seat-vouched relays roll out cleanly.
    #[cfg(unix)]
    #[test]
    fn a_network_of_producers_has_its_files() {
        let h = Hosts::new(|o| KeygenOptions { producers: vec![40, 25, 20, 10, 5], ..o });
        let network = NetworkManifest::load(h.path("out/network.toml")).unwrap();
        // Nobody has a stake there that votes for nothing, by the operator's own hand: the faucet, which this network has, has none of the token.
        let has: Vec<_> = network.holders().unwrap().iter().map(|x| x.0).collect();
        assert!(has == network.producers.as_ref().unwrap().keys().unwrap() && !network.faucet_pubkey_hex.is_empty());
        // Multi-seat staked clusters generate single-use GGM ticket slabs, FlowCurve epoch keys + per-seat secrets, and 2 distinct seat-vouched onion relays.
        let slab = network.ticket_slab.as_ref().expect("multi-seat ticket_slab");
        assert_eq!(slab.roots_hex.len(), 5);
        let flow_key = network.genesis_pool.as_ref().expect("pool").flow_key().unwrap().expect("multi-seat flow_epoch_key");
        let allocation = crate::flow_member::checked_seating(&flow_key, 5, &network.stakes(), 0).unwrap();
        assert!(flow_key.num_seats() > 5);
        crate::onion::OnionRoute::of(&network).expect("multi-seat 2-hop seat-vouched relays");
        for n in &h.m.nodes {
            let unit = fs::read_to_string(h.path(&format!("out/units/solana-squared-{}.service", n.unit_name))).unwrap();
            is_let_write(&unit, &RoleConfig::load(h.path(&format!("out/configs/{}.toml", n.unit_name))).unwrap(), &network);
        }
        for name in h.m.nodes.iter().filter(|n| n.role == RoleKind::Sequencer).map(|n| &n.unit_name) {
            let (ok, calls) = h.rollout(true, name);
            assert!(ok, "{calls}");
            let c = h.config(name);
            assert!(c.secret_key_file.as_ref().unwrap().starts_with(h.at(name).join(OWN)) && c.secret_key_file.as_ref().unwrap().exists() && c.payer_key_file.as_ref().unwrap().exists());
            assert!(crate::slots::load(&network, &c.network_manifest.with_file_name("slot-keys")).unwrap().is_some() == network.slot_keys.is_some());
            // Whichever of them is up hands out private notes. What the house trades with stays with the first.
            let faucet = crate::config::load_ed25519_signing_key(h.at(name).join(OWN).join("faucet.key")).unwrap();
            assert_eq!(hex::encode(faucet.verifying_key().to_bytes()), network.faucet_pubkey_hex);
            assert_eq!(h.at(name).join(OWN).join("house.key").exists(), name == "sequencer");
        }
        let tickets = crate::tickets::Tickets::of(&network).unwrap().expect("tickets");
        let handoff = network.handoff().unwrap();
        for n in h.m.nodes.iter().filter(|n| n.role == RoleKind::Committee) {
            let (ok, calls) = h.rollout(true, &n.unit_name);
            assert!(ok, "{calls}");
            let c = h.config(&n.unit_name);
            let flow_file = c.flow_secret_file.as_ref().expect("committee flow_secret_file");
            assert!(flow_file.exists(), "missing {}", flow_file.display());
            let bytes = zeroize::Zeroizing::new(fs::read(flow_file).unwrap());
            let group = crate::flow_member::decode(&bytes).unwrap();
            assert!(group.iter().map(|s| u32::from(s.seat)).eq(allocation.of(n.member_index.unwrap())));
            assert!(group.iter().all(|s| s.is_of(&flow_key)));
            let master = crate::config::load_secret_32(c.member_master_seed_file.as_ref().unwrap()).unwrap();
            crate::tickets::Keys::open(&tickets, &handoff, n.member_index.unwrap(), &master, &Default::default()).unwrap();
        }
        for relay in ["relay-first", "relay-second"] {
            let (ok, calls) = h.rollout(true, relay);
            assert!(ok, "{calls}");
            assert!(h.at(relay).join(format!("etc/keys/{relay}.key")).exists());
        }
    }

    /// What an operator set in a node's file goes to its host, and nodes of one network that would not hear each other are refused.
    #[test]
    fn settings_are_kept_and_one_token_is_everybodys() {
        let dir = tempfile::tempdir().unwrap();
        let (m, out) = (cluster(dir.path()), dir.path().join("out"));
        let file = |n: &str| m.network_manifest.with_file_name(format!("{n}.toml"));
        let set = |n: &str, f: &dyn Fn(RoleConfig) -> RoleConfig| f(RoleConfig::load(file(n)).unwrap()).save(file(n)).unwrap();
        set("sequencer", &|c| RoleConfig { gather_ms: 4_000, ..c });
        emit_systemd_deployment(&m, &out).unwrap();
        let c = RoleConfig::load(out.join("configs/sequencer.toml")).unwrap();
        assert!(c.gather_ms == 4_000 && c.purse.is_some());
        set("prover-0", &|c| RoleConfig { auth_token: Some("another".into()), ..c });
        assert!(emit_systemd_deployment(&m, &out).unwrap_err().contains("different auth_tokens"));
        for n in &m.nodes {
            set(&n.unit_name, &|c| RoleConfig { auth_token: None, ..c });
        }
        assert!(emit_systemd_deployment(&m, &out).unwrap_err().contains("no auth_token"));
        // Independent external seats (`outside = true`) sign `/peer` with Ed25519 seat keys and require zero shared bearer token across hosts.
        for n in &m.nodes {
            set(&n.unit_name, &|c| RoleConfig { auth_token: None, outside: true, ..c });
        }
        let out_outside = dir.path().join("out-outside");
        emit_systemd_deployment(&m, &out_outside).unwrap();
        let c_out = RoleConfig::load(out_outside.join("configs/sequencer.toml")).unwrap();
        assert!(c_out.auth_token.is_none() && c_out.outside);
    }

    #[test]
    fn clusters_that_cannot_run_are_refused() {
        let dir = tempfile::tempdir().unwrap();
        let good = cluster(dir.path());
        let out = dir.path().join("out");
        let refused = |change: &dyn Fn(&mut ClusterManifest), why: &str| {
            let mut m = good.clone();
            change(&mut m);
            let e = emit_systemd_deployment(&m, &out).unwrap_err();
            assert!(e.contains(why), "{e}");
        };
        let at = |m: &ClusterManifest, role| m.nodes.iter().position(|n| n.role == role).unwrap();
        refused(&|m| drop(m.nodes.remove(at(m, RoleKind::Sequencer))), "no host runs the sequencer");
        refused(&|m| drop(m.nodes.remove(at(m, RoleKind::Committee) + 2)), "committee members [2]");
        refused(&|m| { let i = at(m, RoleKind::Committee); m.nodes[i].member_index = Some(1) }, "member 1 runs twice");
        refused(&|m| { let i = at(m, RoleKind::Committee); m.nodes[i].member_index = Some(4) }, "member 4 of a committee of 4");
        refused(&|m| { m.nodes[1].ssh_host = m.nodes[0].ssh_host.clone(); m.nodes[1].bind_addr = "127.0.0.1:7000".into() }, "binds 127.0.0.1:7000");
        refused(&|m| { m.nodes[1].ssh_host = m.nodes[0].ssh_host.clone(); m.nodes[1].remote_dir = m.nodes[0].remote_dir.clone() + "/" }, "write-ahead log");
        refused(&|m| m.nodes[0].remote_dir = "/srv/x; true".into(), "remote_dir");
        refused(&|m| m.nodes[0].ssh_host = "-oProxyCommand=x".into(), "ssh_host");
        refused(&|m| m.fault_bound = 0, "corrupt members");
        // One machine has both relays, or a relay and the node.
        refused(&|m| { let r = m.relays.as_mut().unwrap(); r.second.ssh_host = r.first.ssh_host.clone() }, "whoever runs it sees who asks what");
        refused(&|m| { let i = at(m, RoleKind::LightClient); m.relays.as_mut().unwrap().first.ssh_host = m.nodes[i].ssh_host.clone() }, "whoever runs it sees who asks what");
        refused(&|m| { let r = m.relays.as_mut().unwrap(); r.first.addr = "two.example:9".into() }, "on one machine");
        assert!(!out.exists(), "nothing is written of a cluster that is refused");
        // Four members of whom two may be corrupt: a quorum of all four leaves no threshold above the corrupt ones.
        let mut network = NetworkManifest::load(&good.network_manifest).unwrap();
        let roster = dsig_solana_wire::bridge_vault::Handoff { fault_bound: 2, quorum: 4, ..network.handoff().unwrap() };
        network.handoff_hex = hex::encode(roster.to_bytes());
        network.save(&good.network_manifest).unwrap();
        refused(&|m| m.fault_bound = 2, "unsound");
    }
}
