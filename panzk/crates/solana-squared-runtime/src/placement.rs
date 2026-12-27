
/// An example six-machine layout for stakes `30,25,20,15,10`, two provers and two relays.
pub const EXAMPLE_TOML: &str = r#"# SPDX-License-Identifier: AGPL-3.0-or-later
# Machines of a network of five producers with stakes 30,25,20,15,10, two provers and two relays.
#   scripts/stage-multi-host-devnet.sh --bin solana-squared --hosts hosts.toml check
# Copy it, and put your own machines in. docs/guide/multi-host-ha.md says what each line is for.

[[hosts]]
ssh_host = "ssq-a"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.1"
operator = "us"
site = "home"
gpu = true
runs = ["seat-0", "prover-0"]

[[hosts]]
ssh_host = "ssq-b"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.2"
operator = "us"
site = "falkenstein"
runs = ["seat-1", "light-client"]

[[hosts]]
ssh_host = "ssq-c"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.3"
operator = "us"
site = "helsinki"
runs = ["seat-2", "prover-1"]

[[hosts]]
ssh_host = "ssq-d"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "10.77.0.4"
operator = "us"
site = "ashburn"
runs = ["seat-3", "seat-4", "watchtower"]

# The relays are other people's, or they hide nothing.
[[hosts]]
ssh_host = "relay-one"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "203.0.113.10"
operator = "somebody else"
runs = ["relay-first"]

[[hosts]]
ssh_host = "relay-two"
ssh_user = "ssq"
dir = "/home/ssq/solana-squared"
addr = "203.0.113.20"
operator = "a third person"
runs = ["relay-second"]
"#;
// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared place`: which machine runs which node, checked so that any one of them can be lost for good with its disk.
//!
//! A batch is certified when members with more than two thirds of the stake signed it, and each wrote its rows of the batch to its disk before it signed ([`crate::da`]). So where no place that can be lost at once has a
//! third of the stake or more,
//! * the others go on certifying batches, for they have more than two thirds;
//! * of whoever signed any certified batch more than a third of the stake is left, whose rows make the batch again.
//!
//! A place is a `site`: machines with one power supply, one disk array or one landlord have the same. The stake of a site is that of every seat of which it has the producer or the member, for a seat needs both.
//!
//! [`crate::deploy`] checks that the nodes can run where they are put, and writes what takes them there.

use std::collections::{BTreeMap, BTreeSet};
use std::net::IpAddr;
use std::path::Path;

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::config::{ClusterManifest, ClusterNodeSpec, NetworkManifest, RelayHost, RoleKind};

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Host {
    pub ssh_host: String,
    pub ssh_user: String,
    /// Each node has a directory of its own in this one.
    pub dir: String,
    /// Where the other machines reach it: its address on the private network that joins them.
    pub addr: IpAddr,
    /// Where wallets reach a relay on it. Without one that is `addr`.
    #[serde(default)]
    pub public_addr: Option<IpAddr>,
    /// Who has the machine.
    pub operator: String,
    /// What is lost together. Without one the machine is by itself.
    #[serde(default)]
    pub site: Option<String>,
    #[serde(default)]
    pub gpu: bool,
    /// `seat-<i>` (the producer and the member of that number), `prover-<i>`, `light-client`, `watchtower`, `relay-first`, `relay-second`.
    pub runs: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Hosts {
    pub hosts: Vec<Host>,
}

impl Hosts {
    pub fn load(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        toml::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))
    }

    fn of(&self, what: &str) -> Option<&Host> {
        self.hosts.iter().find(|h| h.runs.iter().any(|r| r == what))
    }
}

/// What a network has that has to be put somewhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parts {
    pub stakes: Vec<u64>,
    pub provers: u32,
    pub relays: bool,
}

impl Parts {
    pub fn of(m: &ClusterManifest, network: &NetworkManifest) -> Result<Self, String> {
        let stakes = network.stakes();
        if stakes.len() != network.members.len() {
            return Err(format!("a network of {} producers and {} members: only where each producer is a member too can a machine be lost", stakes.len(), network.members.len()));
        }
        Ok(Parts { stakes, provers: m.nodes.iter().filter(|n| n.role == RoleKind::Prover).count() as u32, relays: m.relays.is_some() })
    }

    fn names(&self) -> Vec<String> {
        let seats = (0..self.stakes.len()).map(|i| format!("seat-{i}"));
        let provers = (0..self.provers).map(|i| format!("prover-{i}"));
        let relays = ["relay-first", "relay-second"].into_iter().filter(|_| self.relays).map(String::from);
        seats.chain(provers).chain(["light-client".into(), "watchtower".into()]).chain(relays).collect()
    }
}

/// What the network is without one site.
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Loss {
    pub site: String,
    pub hosts: Vec<String>,
    pub stake: u64,
    pub runs: Vec<String>,
    /// The sites without which it stands still, when this one is gone already.
    pub then_stops_without: Vec<String>,
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Survey {
    pub total: u64,
    pub losses: Vec<Loss>,
}

/// Whether whoever is left has more than two thirds of the stake: then batches are certified, and what was certified before can be made again from the rows of whoever is left.
fn survives(lost: u64, total: u64) -> bool {
    3 * u128::from(lost) < u128::from(total)
}

/// A part of the stake, for people: it is counted in the smallest unit.
fn percent(of: u64, total: u64) -> String {
    format!("{:.1}%", 100.0 * of as f64 / total.max(1) as f64)
}

fn site(h: &Host) -> &str {
    h.site.as_deref().unwrap_or(&h.ssh_host)
}

/// What is wrong with it, all of it, or what the loss of each site means.
pub fn survey(parts: &Parts, hosts: &Hosts) -> Result<Survey, Vec<String>> {
    let mut wrong = vec![];
    let names = parts.names();
    let mut seen = BTreeMap::<&str, usize>::new();
    let mut machines = BTreeSet::new();
    for h in &hosts.hosts {
        if !machines.insert(&h.ssh_host) {
            wrong.push(format!("{} is listed twice", h.ssh_host));
        }
        if hosts.hosts.len() > 1 && (h.addr.is_loopback() || h.addr.is_unspecified()) {
            wrong.push(format!("{}: no other machine reaches {}", h.ssh_host, h.addr));
        }
        if h.operator.trim().is_empty() {
            wrong.push(format!("{} has no operator", h.ssh_host));
        }
        for r in &h.runs {
            *seen.entry(r).or_default() += 1;
            if !names.contains(r) {
                wrong.push(format!("{} runs {r}, and the network has none", h.ssh_host));
            }
        }
    }
    let mut addrs = BTreeSet::new();
    wrong.extend(hosts.hosts.iter().filter(|h| !addrs.insert(h.addr)).map(|h| format!("{} has the address {} of another machine", h.ssh_host, h.addr)));
    for n in &names {
        match seen.get(n.as_str()) {
            None => wrong.push(format!("no machine runs {n}")),
            Some(1) => {}
            Some(k) => wrong.push(format!("{k} machines run {n}: two with one key contradict each other")),
        }
    }

    let total: u64 = parts.stakes.iter().sum();
    let mut sites = BTreeMap::<&str, Vec<&Host>>::new();
    hosts.hosts.iter().for_each(|h| sites.entry(site(h)).or_default().push(h));
    let stake = |s: &[&Host]| -> u64 {
        let seats: BTreeSet<usize> = s.iter().flat_map(|h| &h.runs).filter_map(|r| r.strip_prefix("seat-")?.parse().ok()).collect();
        seats.iter().filter_map(|i| parts.stakes.get(*i)).sum()
    };
    for (name, of) in &sites {
        let lost = stake(of);
        if !survives(lost, total) {
            wrong.push(format!("{name} has {} of the stake: without it nothing is certified any more, and the last batches may be gone with its disk. No place may have a third", percent(lost, total)));
        }
        let provers = |s: &[&Host]| s.iter().flat_map(|h| &h.runs).filter(|r| r.starts_with("prover-")).count();
        if provers(of) > 0 && provers(of) == provers(&hosts.hosts.iter().collect::<Vec<_>>()) {
            wrong.push(format!("{name} has all the provers: without it nothing settles"));
        }
    }
    if parts.relays
        && let (Some(a), Some(b), Some(node)) = (hosts.of("relay-first"), hosts.of("relay-second"), hosts.of("light-client"))
    {
        for (x, y, what) in [(a, b, "both relays"), (a, node, "the first relay and the light client"), (b, node, "the second relay and the light client")] {
            if x.operator.trim().eq_ignore_ascii_case(y.operator.trim()) {
                wrong.push(format!("{} has {what}, and so sees who asks what. Give them to different people, or make the network without relays", x.operator));
            } else if site(x) == site(y) {
                wrong.push(format!("{} has {what}: whoever has the place sees who asks what", site(x)));
            }
        }
    }
    if !wrong.is_empty() {
        return Err(wrong);
    }
    let losses = sites.iter().map(|(name, of)| Loss {
        site: (*name).into(),
        hosts: of.iter().map(|h| h.ssh_host.clone()).collect(),
        stake: stake(of),
        runs: of.iter().flat_map(|h| h.runs.iter().cloned()).collect(),
        then_stops_without: sites.iter().filter(|(other, o)| *other != name && !survives(stake(of) + stake(o), total)).map(|(o, _)| (*o).into()).collect(),
    });
    Ok(Survey { total, losses: losses.collect() })
}

impl Survey {
    pub fn text(&self) -> String {
        let mut out = String::new();
        for l in &self.losses {
            let left = self.total - l.stake;
            out += &format!("without {} ({}): {} of the stake goes on, and every certified batch can be made again\n", l.site, l.hosts.join(", "), percent(left, self.total));
            let has = |r: &str| l.runs.iter().any(|x| x == r);
            if has("light-client") {
                out += "    the page is away until a light client runs elsewhere. Money and batches do not depend on it\n";
            }
            if has("watchtower") {
                out += "    nobody watches for broken promises until a watchtower runs elsewhere\n";
            }
            if has("relay-first") || has("relay-second") {
                out += "    nobody can hide who asks until the relay runs again\n";
            }
            if !l.then_stops_without.is_empty() {
                out += &format!("    until it is back, nothing more may fail of: {}\n", l.then_stops_without.join(", "));
            }
        }
        out
    }

    pub fn json(&self) -> Value {
        json!(self)
    }
}

/// Put the nodes of `m` on `hosts`. Each keeps the port that `keygen` gave it.
pub fn place(m: &mut ClusterManifest, network: &NetworkManifest, hosts: &Hosts) -> Result<Survey, String> {
    let survey = survey(&Parts::of(m, network)?, hosts).map_err(|w| w.join("\n"))?;
    let port = |addr: &str| addr.rsplit_once(':').and_then(|a| a.1.parse::<u16>().ok()).ok_or_else(|| format!("{addr} has no port"));
    let at = |ip: IpAddr, port| std::net::SocketAddr::new(ip, port).to_string();
    let dir = |h: &Host, unit: &str| format!("{}/{unit}", h.dir.trim_end_matches('/'));
    for n in &mut m.nodes {
        let h = hosts.of(&name(n)).ok_or_else(|| format!("no machine runs {}", n.unit_name))?;
        let addr = at(h.addr, port(&n.bind_addr)?);
        (n.ssh_host, n.ssh_user, n.remote_dir) = (h.ssh_host.clone(), h.ssh_user.clone(), dir(h, &n.unit_name));
        (n.public_url, n.bind_addr) = (format!("http://{addr}"), addr);
        n.gpu = n.role == RoleKind::Prover && h.gpu;
    }
    if let Some(r) = &mut m.relays {
        let on = |x: &mut RelayHost, h: &Host| -> Result<(), String> {
            let port = port(&x.bind_addr)?;
            (x.ssh_host, x.ssh_user, x.remote_dir) = (h.ssh_host.clone(), h.ssh_user.clone(), dir(h, &x.unit_name));
            let ip = h.public_addr.unwrap_or(h.addr);
            (x.addr, x.bind_addr) = (at(ip, port), at(ip, port));
            Ok(())
        };
        let find = |what: &str| hosts.of(what).ok_or_else(|| format!("no machine runs {what}"));
        on(&mut r.first, find("relay-first")?)?;
        on(&mut r.second, find("relay-second")?)?;
        let node = find("light-client")?;
        let door = at(node.addr, port(&r.door_bind_addr)?);
        (r.door_bind_addr, r.door_addr) = (door.clone(), door);
    }
    crate::deploy::validate(m, network)?;
    Ok(survey)
}

/// What `runs` calls the node.
fn name(n: &ClusterNodeSpec) -> String {
    match n.role {
        RoleKind::Sequencer => format!("seat-{}", n.producer_index.unwrap_or(0)),
        RoleKind::Committee => format!("seat-{}", n.member_index.unwrap_or(0)),
        RoleKind::Prover => format!("prover-{}", n.prover_id.unwrap_or(0)),
        RoleKind::Watchtower => "watchtower".into(),
        RoleKind::LightClient => "light-client".into(),
    }
}

#[cfg(test)]
mod tests {
    use panzk_zkvm::solana_squared::batch::stripes;

    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};

    const STAKES: [u64; 5] = [30, 25, 20, 15, 10];

    fn host(i: u8, operator: &str, runs: &[&str]) -> Host {
        Host {
            ssh_host: format!("h{i}"),
            ssh_user: "ssq".into(),
            dir: "/srv/ssq/".into(),
            addr: IpAddr::from([10, 0, 0, i]),
            public_addr: None,
            operator: operator.into(),
            site: None,
            gpu: false,
            runs: runs.iter().map(|r| (*r).into()).collect(),
        }
    }

    fn good() -> (Parts, Hosts) {
        let hosts = vec![
            host(1, "ember", &["seat-0", "light-client"]),
            host(2, "ember", &["seat-1", "prover-0"]),
            host(3, "ember", &["seat-2", "prover-1"]),
            host(4, "ember", &["seat-3", "seat-4", "watchtower"]),
            host(5, "ann", &["relay-first"]),
            host(6, "bo", &["relay-second"]),
        ];
        (Parts { stakes: STAKES.into(), provers: 2, relays: true }, Hosts { hosts })
    }

    #[test]
    fn any_one_place_can_be_lost() {
        let (parts, hosts) = good();
        let s = survey(&parts, &hosts).unwrap();
        assert_eq!(s.losses.iter().map(|l| l.stake).collect::<Vec<_>>(), [30, 25, 20, 25, 0, 0]);
        assert_eq!(s.losses[0].then_stops_without, ["h2", "h3", "h4"]);
        assert!(s.losses[4].then_stops_without.is_empty());
        assert!(s.text().contains("without h1 (h1): 70.0% of the stake"));
    }

    #[test]
    fn a_place_that_may_not_be_lost_is_refused() {
        let refused = |change: &dyn Fn(&mut Parts, &mut Vec<Host>), why: &str| {
            let (mut p, mut h) = good();
            change(&mut p, &mut h.hosts);
            let w = survey(&p, &h).unwrap_err();
            assert!(w.iter().any(|w| w.contains(why)), "{why}: {w:?}");
        };
        let moves = |h: &mut Vec<Host>, what: &str, to: usize| {
            h.iter_mut().for_each(|h| h.runs.retain(|r| r != what));
            h[to].runs.push(what.into());
        };
        refused(&|_, h| moves(h, "seat-4", 0), "h1 has 40.0%");
        // Two machines with one power supply are one place.
        refused(&|_, h| (h[1].site, h[2].site) = (Some("rack".into()), Some("rack".into())), "rack has 45.0%");
        // A third is too much: whoever is left has two thirds and not more.
        refused(&|p, _| p.stakes = vec![1, 1, 1, 0, 0], "h1 has 33.3%");
        refused(&|_, h| moves(h, "prover-1", 1), "all the provers");
        refused(&|_, h| moves(h, "relay-second", 4), "both relays");
        refused(&|_, h| h[5].operator = "Ann ".into(), "both relays");
        refused(&|_, h| h[4].operator = "ember".into(), "the first relay and the light client");
        refused(&|_, h| (h[4].site, h[5].site) = (Some("x".into()), Some("x".into())), "x has both relays");
        refused(&|_, h| h[2].runs.push("seat-0".into()), "2 machines run seat-0");
        refused(&|_, h| h[3].runs.clear(), "no machine runs seat-3");
        refused(&|_, h| h[0].runs.push("seat-5".into()), "the network has none");
        refused(&|_, h| h[0].addr = IpAddr::from([127, 0, 0, 1]), "no other machine reaches");
        refused(&|_, h| h[0].addr = h[1].addr, "of another machine");
        // On one machine nothing can be lost.
        refused(&|_, h| h.truncate(1), "no machine runs seat-1");
    }

    /// The rule against the rows themselves: whoever certified a batch and whichever place is lost then, the rows of the others make the batch again. And the rule asks for no more than that needs.
    #[test]
    fn the_rows_that_are_left_make_every_certified_batch() {
        const K: usize = 64;
        let mut x = 11u64;
        let mut below = |n: u64| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 33) % n
        };
        let mut short = 0;
        for round in 0..200 {
            let stakes: Vec<u64> = if round == 0 { STAKES.into() } else { (0..5).map(|_| 1 + below(40)).collect() };
            let total: u64 = stakes.iter().sum();
            let rows: Vec<BTreeSet<usize>> = (0..5).map(|seat| {
                let (own, copies) = stripes::assigned(4 * K, &stakes, seat).unwrap();
                own.chain(copies).map(|r| r as usize).collect()
            }).collect();
            let sum = |of: u32| (0..5).filter(|i| of >> i & 1 == 1).map(|i| stakes[i]).sum::<u64>();
            for lost in 1..32u32 {
                for signed in (1..32u32).filter(|s| 3 * sum(*s) > 2 * total) {
                    let left: BTreeSet<usize> = (0..5).filter(|i| (signed & !lost) >> i & 1 == 1).flat_map(|i| rows[i].iter().copied()).collect();
                    if survives(sum(lost), total) {
                        assert!(left.len() >= K, "{stakes:?}: {signed:b} signed and {lost:b} is lost: {} of {K} rows", left.len());
                    } else {
                        short += usize::from(left.len() < K);
                    }
                }
            }
        }
        assert!(short > 0, "no loss that the rule refuses loses a batch, so it refuses for nothing");
    }

    #[test]
    fn the_nodes_go_where_they_are_put() {
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, provers: 2, producers: STAKES.into(), ..KeygenOptions::new(dir.path().join("net")) };
        let made = generate_cluster_configs(&o).unwrap();
        let (mut m, network) = (ClusterManifest::load(&made.cluster).unwrap(), NetworkManifest::load(&made.network).unwrap());
        m.binary_path = "build/solana-squared".into();
        let (_, mut hosts) = good();
        hosts.hosts[2].gpu = true;
        hosts.hosts[4].public_addr = Some(IpAddr::from([203, 0, 113, 5]));
        place(&mut m, &network, &hosts).unwrap();
        for n in &m.nodes {
            let h = hosts.of(&name(n)).unwrap();
            assert_eq!((&n.ssh_host, n.remote_dir.as_str()), (&h.ssh_host, format!("/srv/ssq/{}", n.unit_name).as_str()));
            assert!(n.bind_addr.starts_with(&format!("{}:", h.addr)) && n.public_url == format!("http://{}", n.bind_addr));
            assert_eq!(n.gpu, n.prover_id == Some(1));
        }
        assert!(m.relays.as_ref().unwrap().first.addr.starts_with("203.0.113.5:"));
        // What is written goes to those machines, and names them.
        let out = dir.path().join("rollout");
        crate::deploy::emit_systemd_deployment(&m, &out).unwrap();
        let there = NetworkManifest::load(out.join("network.toml")).unwrap();
        assert!(there.producers.unwrap().list.iter().zip([1, 2, 3, 4, 4]).all(|(p, i)| p.endpoint.starts_with(&format!("http://10.0.0.{i}:"))));
        // One machine alone is no place for such a network.
        let mut one = ClusterManifest::load(&made.cluster).unwrap();
        let all: Vec<String> = Parts::of(&one, &network).unwrap().names();
        let e = place(&mut one, &network, &Hosts { hosts: vec![host(1, "ember", &all.iter().map(String::as_str).collect::<Vec<_>>())] }).unwrap_err();
        assert!(e.contains("h1 has 100.0%") && e.contains("all the provers"), "{e}");
    }

    #[test]
    fn the_example_hosts_file_passes_survey() {
        let hosts: Hosts = toml::from_str(EXAMPLE_TOML).expect("valid EXAMPLE_TOML");
        let parts = Parts { stakes: STAKES.into(), provers: 2, relays: true };
        let s = survey(&parts, &hosts).expect("EXAMPLE_TOML survives any single site loss");
        assert_eq!(s.losses.len(), 6);
    }
}
