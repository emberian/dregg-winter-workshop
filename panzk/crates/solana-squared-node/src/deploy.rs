// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared deploy-systemd`: a network's `systemd` user units, and a script that takes them to its hosts by ssh and rsync.
//!
//! Everything a rollout needs beside the binary and the keys is written to one directory, and nothing leaves this machine until
//! somebody runs its `rollout.sh`. Each host gets the secret keys of its own nodes and of no other.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};

use serde_json::json;

use crate::config::{ClusterManifest, ClusterNodeSpec, NetworkManifest, RoleConfig, RoleKind};

/// The files under `keys/` that a node of a role holds, as `solana-squared keygen` names them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RoleKeys {
    /// Its own Ed25519 key.
    pub secret: Option<String>,
    /// What pays for its L1 transactions.
    pub payer: Option<String>,
    /// A committee member's 32-byte schedule secret.
    pub master: Option<String>,
    /// Beside the secret key: the sequencer's faucet, on a network that has one.
    pub beside: Option<String>,
}

impl RoleKeys {
    pub(crate) fn of(role: RoleKind, index: u32) -> Self {
        let named = |s: String| Some(s);
        let none = RoleKeys { secret: None, payer: None, master: None, beside: None };
        match role {
            // A producer beside the first pays for its transactions itself.
            RoleKind::Sequencer if index > 0 => {
                RoleKeys { secret: named(format!("producer-{index}.key")), payer: named(format!("producer-{index}.key")), ..none }
            }
            RoleKind::Sequencer => {
                RoleKeys { secret: named("operator.key".into()), payer: named("payer.key".into()), beside: named("faucet.key,house.key".into()), ..none }
            }
            RoleKind::Committee => RoleKeys {
                secret: named(format!("committee-{index}.ed25519.key")),
                master: named(format!("committee-{index}.master.key")),
                ..none
            },
            RoleKind::Prover => RoleKeys { secret: named(format!("prover-{index}.key")), payer: named(format!("prover-{index}.key")), ..none },
            RoleKind::Watchtower => RoleKeys { secret: named("finder.key".into()), payer: named("finder.key".into()), ..none },
            RoleKind::LightClient => none,
        }
    }

    /// The files a node cannot start without, each once.
    fn needed(&self) -> BTreeSet<&str> {
        [&self.secret, &self.payer, &self.master].into_iter().filter_map(|k| k.as_deref()).collect()
    }
}

/// The configuration of a node of `role` whose files are under `keys`, `wal_dir` and `network_manifest`.
pub(crate) fn role_config(role: RoleKind, index: u32, bind_addr: String, keys: &Path, wal_dir: PathBuf, network_manifest: PathBuf, gpu: bool) -> RoleConfig {
    let files = RoleKeys::of(role, index);
    let at = |f: Option<String>| f.map(|f| keys.join(f));
    RoleConfig {
        role,
        bind_addr,
        wal_dir,
        network_manifest,
        secret_key_file: at(files.secret),
        payer_key_file: at(files.payer),
        member_index: (role == RoleKind::Committee).then_some(index),
        member_master_seed_file: at(files.master),
        prover_id: (role == RoleKind::Prover).then_some(index),
        producer_index: (role == RoleKind::Sequencer).then_some(index),
        gpu,
        span_batch_target: 1,
        poll_interval_ms: 100,
        round_timeout_ms: 1_500,
        gather_ms: 200,
        private_names_from: None,
        auth_token: None,
        prover_keys: vec![],
        risk: Default::default(),
        prices: Default::default(),
        purse: None,
        certs_dir: None,
        sbf_program_path: None,
        onion_bind_addr: None,
        onion_key_file: None,
        credentials: None,
    }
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
fn plain(what: &str, s: &str, extra: &str) -> Result<(), String> {
    let ok = !s.is_empty() && !s.starts_with('-') && s.chars().all(|c| c.is_ascii_alphanumeric() || extra.contains(c));
    if ok { Ok(()) } else { Err(format!("{what} {s:?}: only letters, digits and {extra:?} are allowed there")) }
}

fn quoted(s: &str) -> String {
    format!("'{}'", s.replace('\'', r"'\''"))
}

/// What a deployment's cluster must have: a sound committee, all of it assigned, one sequencer, and nodes out of each other's way.
fn validate(m: &ClusterManifest, network: &NetworkManifest) -> Result<(), String> {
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

fn url_ok(url: &str) -> bool {
    let rest = url.strip_prefix("http://").or_else(|| url.strip_prefix("https://"));
    rest.is_some_and(|r| !r.is_empty() && r.chars().all(|c| c.is_ascii_alphanumeric() || "._-:/[]".contains(c)))
}

fn unit(m: &ClusterManifest, n: &ClusterNodeSpec, binary: &str, takes_subcommand: bool) -> String {
    let dir = n.remote_dir.trim_end_matches('/');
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
Restart=always
RestartSec=2
TimeoutStopSec=30
LimitNOFILE=65536
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
ProtectSystem=strict
ReadWritePaths={dir}/wal {dir}/logs
StandardOutput=append:{dir}/logs/{name}.log
StandardError=append:{dir}/logs/{name}.log

[Install]
WantedBy=default.target
",
        role = n.role.as_str(),
        cluster = m.cluster_name,
        name = n.unit_name,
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

const ROLLOUT: &str = r#"#!/usr/bin/env bash
# Rolls the cluster out over ssh and rsync, one node at a time, and waits for each to be ready (/ready) before it goes to the next, so
# that a committee keeps its quorum. Running it again changes nothing but what differs. Written by `solana-squared deploy-systemd`.
#
#   BINARY=<path>    the binary for the hosts (default: the cluster manifest's)
#   KEYS_DIR=<dir>   the `keys` directory of `solana-squared keygen`. Each node is sent its own keys from it. Without it the keys
#                    must be on the hosts already.
#   ./rollout.sh [unit-name ...]   only these nodes
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BINARY="${BINARY:-@BINARY@}"
KEYS_DIR="${KEYS_DIR:-}"
SSH_OPTS=(-o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes)
RSH="ssh ${SSH_OPTS[*]}"
only=("$@")

[ -f "$BINARY" ] || { echo "no binary at $BINARY (set BINARY)" >&2; exit 1; }

wanted() {
  [ "${#only[@]}" -eq 0 ] && return 0
  local n
  for n in "${only[@]}"; do [ "$n" = "$1" ] && return 0; done
  return 1
}

# deploy <unit> <target> <remote dir> <url of /ready> <keys, comma separated> <keys that may be absent>
deploy() {
  local name="$1" target="$2" dir="$3" ready="$4" needed="$5" optional="$6" unit="solana-squared-$1.service" key
  wanted "$name" || return 0
  echo "== $name on $target"
  ssh "${SSH_OPTS[@]}" "$target" "umask 077 && mkdir -p '$dir/bin' '$dir/etc/keys' '$dir/wal' '$dir/logs' ~/.config/systemd/user"
  rsync -e "$RSH" --checksum "$BINARY" "$target:$dir/bin/@BINARY_NAME@"
  rsync -e "$RSH" --checksum "$here/network.toml" "$here/configs/$name.toml" "$target:$dir/etc/"
  for key in ${needed//,/ } ${optional//,/ }; do
    if [ -n "$KEYS_DIR" ] && [ -f "$KEYS_DIR/$key" ]; then
      rsync -e "$RSH" --checksum "$KEYS_DIR/$key" "$target:$dir/etc/keys/"
    fi
  done
  for key in ${needed//,/ }; do
    ssh "${SSH_OPTS[@]}" "$target" "test -f '$dir/etc/keys/$key'" \
      || { echo "$name has no $key: set KEYS_DIR, or put it at $dir/etc/keys/ on $target" >&2; return 1; }
  done
  rsync -e "$RSH" --checksum "$here/units/$unit" "$target:.config/systemd/user/"
  # The directories are the user's alone, so nobody reads a file before this.
  ssh "${SSH_OPTS[@]}" "$target" "chmod 755 '$dir/bin/@BINARY_NAME@' && chmod 600 '$dir'/etc/*.toml && find '$dir/etc/keys' -type f -exec chmod 600 {} +"
  # Without lingering a user's services stop when the user logs out.
  ssh "${SSH_OPTS[@]}" "$target" "loginctl enable-linger && systemctl --user daemon-reload && systemctl --user enable '$unit' && systemctl --user restart '$unit'"
  ssh "${SSH_OPTS[@]}" "$target" "for i in \$(seq 1 60); do curl -fsS --max-time 12 '$ready' >/dev/null 2>&1 && exit 0; sleep 1; done; curl -sS --max-time 12 '$ready'; echo; tail -n 40 '$dir/logs/$name.log'; exit 1" \
    || { echo "$name is not ready: $ready" >&2; return 1; }
  echo "   $name is ready"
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
    let mut network = NetworkManifest::load(&manifest.network_manifest)?;
    validate(manifest, &network)?;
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

    let mut written = Vec::new();
    let roster = network.handoff()?;
    write(out_dir.join("network.toml"), &toml::to_string_pretty(&network).map_err(|e| e.to_string())?, &mut written)?;
    // In a default inside double quotes, so only what a shell reads there is escaped.
    let escaped = |c: char| "\\\"$`}".contains(c).then_some('\\').into_iter().chain([c]);
    let default: String = manifest.binary_path.to_string_lossy().chars().flat_map(escaped).collect();
    let mut rollout = ROLLOUT.replace("@BINARY_NAME@", binary).replace("@BINARY@", &default);
    let mut inventory = Vec::new();
    for n in &manifest.nodes {
        let dir = PathBuf::from(n.remote_dir.trim_end_matches('/'));
        let etc = dir.join("etc");
        let config = role_config(n.role, n.index(), n.bind_addr.clone(), &etc.join("keys"), dir.join("wal"), etc.join("network.toml"), n.gpu).on_l1(&network.l1_rpc_url);
        write(out_dir.join(format!("configs/{}.toml", n.unit_name)), &toml::to_string_pretty(&config).map_err(|e| e.to_string())?, &mut written)?;
        let unit_file = format!("solana-squared-{}.service", n.unit_name);
        write(out_dir.join("units").join(&unit_file), &unit(manifest, n, binary, takes_subcommand), &mut written)?;
        let keys = RoleKeys::of(n.role, n.index());
        let local = local_url(n)?;
        let args = [
            n.unit_name.clone(),
            format!("{}@{}", n.ssh_user, n.ssh_host),
            dir.to_string_lossy().into_owned(),
            format!("{local}/ready"),
            keys.needed().into_iter().collect::<Vec<_>>().join(","),
            keys.beside.unwrap_or_default(),
        ];
        writeln!(rollout, "deploy {}", args.map(|a| quoted(&a)).join(" ")).expect("a string takes text");
        inventory.push(json!({
            "unit": unit_file, "name": n.unit_name, "role": n.role.as_str(), "member_index": n.member_index, "prover_id": n.prover_id, "gpu": n.gpu,
            "ssh": format!("{}@{}", n.ssh_user, n.ssh_host), "remote_dir": n.remote_dir, "bind_addr": n.bind_addr, "public_url": n.public_url, "ready": format!("{local}/ready"), "metrics": format!("{local}/metrics"),
        }));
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
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.join("net")) }).unwrap();
        let mut m = ClusterManifest::load(&made.cluster).unwrap();
        m.binary_path = "build/solana-squared".into();
        m.l1_rpc_url = "https://l1.example:8899".into();
        for (i, n) in m.nodes.iter_mut().enumerate() {
            n.ssh_host = format!("host{i}.example");
            n.public_url = format!("http://host{i}.example:7000");
            n.bind_addr = "0.0.0.0:7000".into();
        }
        m.nodes.iter_mut().find(|n| n.prover_id == Some(1)).unwrap().gpu = true;
        m
    }

    #[test]
    fn a_cluster_becomes_units_configs_and_a_script_that_parses() {
        let dir = tempfile::tempdir().unwrap();
        let (m, out) = (cluster(dir.path()), dir.path().join("out"));
        let written = emit_systemd_deployment(&m, &out).unwrap();
        assert_eq!(written.len(), 2 * m.nodes.len() + 3);
        let network = NetworkManifest::load(out.join("network.toml")).unwrap();
        assert_eq!(network.l1_rpc_url, m.l1_rpc_url);
        for n in &m.nodes {
            let unit = fs::read_to_string(out.join(format!("units/solana-squared-{}.service", n.unit_name))).unwrap();
            for line in [
                "Restart=always", "RestartSec=2", "LimitNOFILE=65536", "UMask=0077", "NoNewPrivileges=true", "PrivateTmp=true", "ProtectSystem=strict",
                &format!("ReadWritePaths={0}/wal {0}/logs", n.remote_dir),
                &format!("ExecStart={0}/bin/solana-squared node --config {0}/etc/{1}.toml{2}", n.remote_dir, n.unit_name, if n.gpu { " --gpu" } else { "" }),
            ] {
                assert!(unit.lines().any(|l| l == line), "{line} in\n{unit}");
            }
            let c = RoleConfig::load(out.join(format!("configs/{}.toml", n.unit_name))).unwrap();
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
        // A member's host is sent that member's two keys and no other.
        let text = fs::read_to_string(&script).unwrap();
        let member = text.lines().find(|l| l.starts_with("deploy 'committee-2'")).unwrap();
        assert!(member.contains("'committee-2.ed25519.key,committee-2.master.key' ''"), "{member}");
    }

    /// Run the script with `ssh` and `rsync` that write down what they are asked: every node is sent its own files, and a key that
    /// is nowhere stops the rollout before the node is started.
    #[cfg(unix)]
    #[test]
    fn the_script_sends_each_node_its_own_keys() {
        use std::os::unix::fs::PermissionsExt as _;
        let dir = tempfile::tempdir().unwrap();
        let (m, out, bin) = (cluster(dir.path()), dir.path().join("out"), dir.path().join("bin"));
        emit_systemd_deployment(&m, &out).unwrap();
        fs::create_dir_all(&bin).unwrap();
        let log = dir.path().join("calls");
        let stub = |name: &str, body: &str| {
            let p = bin.join(name);
            fs::write(&p, format!("#!/bin/sh\necho \"{name} $*\" >> '{}'\n{body}\n", log.display())).unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        };
        stub("rsync", "");
        let binary = dir.path().join("a binary");
        fs::write(&binary, "x").unwrap();
        let run = |keys: Option<PathBuf>, only: &str| {
            fs::write(&log, "").unwrap();
            let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
            let mut c = std::process::Command::new("bash");
            c.arg(out.join("rollout.sh")).arg(only).env("PATH", path).env("BINARY", &binary).env_remove("KEYS_DIR");
            keys.map(|k| c.env("KEYS_DIR", k));
            (c.output().unwrap().status.success(), fs::read_to_string(&log).unwrap())
        };
        stub("ssh", "");
        let (ok, calls) = run(Some(dir.path().join("net/keys")), "committee-1");
        assert!(ok, "{calls}");
        assert!(calls.contains("committee-1.master.key") && calls.contains("systemctl --user restart 'solana-squared-committee-1.service'"));
        assert!(!calls.contains("committee-0") && !calls.contains("operator.key"), "{calls}");
        stub("ssh", "case \"$*\" in *'test -f'*) exit 1;; esac");
        let (ok, calls) = run(None, "committee-1");
        assert!(!ok && !calls.contains("restart"), "{calls}");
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
        assert!(!out.exists(), "nothing is written of a cluster that is refused");
        // Four members of whom two may be corrupt: a quorum of all four leaves no threshold above the corrupt ones.
        let mut network = NetworkManifest::load(&good.network_manifest).unwrap();
        let roster = dsig_solana_wire::bridge_vault::Handoff { fault_bound: 2, quorum: 4, ..network.handoff().unwrap() };
        network.handoff_hex = hex::encode(roster.to_bytes());
        network.save(&good.network_manifest).unwrap();
        refused(&|m| m.fault_bound = 2, "unsound");
    }
}
