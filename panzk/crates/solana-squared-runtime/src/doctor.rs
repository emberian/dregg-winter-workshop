// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only checks from the machine that will talk to the network and prove for it.

use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use solana_address::Address as Pubkey;

use super::{Found, ask, node_urls, report};
use crate::config::{ClusterManifest, L1ExecutionKind, NetworkManifest};
use crate::l1::{HttpRpc, L1Rpc as _, VaultClient, room_name};
use crate::{deploy, peers};

type Findings = Vec<(Found, String)>;

fn finding(out: &mut Findings, what: &str, result: Result<String, String>) {
    let (kind, detail) = match result {
        Ok(s) => (Found::Good, s),
        Err(e) => (Found::Bad, e),
    };
    out.push((kind, format!("{what}  {detail}")));
}

pub(crate) fn run(path: &Path) -> Result<(), String> {
    let (m, nodes) = match ClusterManifest::load(path) {
        Ok(cluster) => {
            let mut m = NetworkManifest::load(&cluster.network_manifest)?;
            deploy::validate(&cluster, &m)?;
            m.l1_rpc_url = cluster.l1_rpc_url;
            (m, cluster.nodes.into_iter().map(|n| (n.unit_name, n.public_url)).collect())
        }
        Err(cluster_error) => {
            let m = NetworkManifest::load(path).map_err(|e| format!("network manifest: {e}\ncluster manifest: {cluster_error}"))?;
            let nodes = node_urls(&m);
            (m, nodes)
        }
    };
    let mut out = vec![];
    finding(&mut out, "manifest", super::network(&m));
    check_peers(&nodes, &mut out);
    check_l1(&m, &mut out);
    finding(&mut out, "prover", artifacts(&m));
    report(&out)
}

// During the request the peer sampled its clock somewhere between our send and
// receive times. Keep the whole possible interval, including transport delay.
#[derive(Debug, Clone, Copy)]
struct Offset<'a> {
    name: &'a str,
    low: i128,
    high: i128,
}

fn clock_span(clocks: &[Offset<'_>]) -> Result<String, String> {
    if clocks.len() < 2 {
        return Err("no peer clock to compare with this machine".into());
    }
    let slow = clocks.iter().min_by_key(|c| c.low).unwrap();
    let fast = clocks.iter().max_by_key(|c| c.high).unwrap();
    let span = fast.high - slow.low;
    let window = i128::from(peers::SKEW);
    let detail = format!("{} to {} at most {span} us (peer limit {} s)", slow.name, fast.name, window / 1_000_000);
    if span <= window {
        Ok(detail)
    } else if fast.low - slow.high > window {
        Err(format!("{detail}, outside the window. Synchronize these clocks"))
    } else {
        Err(format!("{detail}, request latency leaves too little margin to confirm. Check time sync and retry"))
    }
}

fn status(url: &str) -> Result<(serde_json::Value, u64, u64), String> {
    if url.trim().is_empty() {
        return Err("no endpoint. Use the operator's manifest".into());
    }
    let start = peers::now();
    let v = ask(&format!("{}/status", crate::net::base_url(url)), None, Duration::from_secs(5))?;
    Ok((v, start, peers::now()))
}

fn named(build: &str) -> bool {
    !build.trim().is_empty() && build != "a build that names no commit"
}

fn check_peers(nodes: &[(String, String)], out: &mut Findings) {
    let mut clocks = vec![Offset { name: "local", low: 0, high: 0 }];
    let mut expected = named(crate::BUILD).then(|| crate::BUILD.to_string());
    if expected.is_none() {
        out.push((Found::Odd, "local build has no SSQ_COMMIT. Comparing peers with one another only".into()));
    }
    // Bound the number of threads even on a large deployment. Keep manifest order.
    for group in nodes.chunks(16) {
        std::thread::scope(|scope| {
            let probes: Vec<_> = group.iter().map(|(name, url)| (name, scope.spawn(|| status(url)))).collect();
            for (name, probe) in probes {
                let (v, start, end) = match probe.join().unwrap_or_else(|_| Err("status request failed".into())) {
                    Ok(reply) => reply,
                    Err(e) => {
                        out.push((Found::Bad, format!("{name} /status  {e}")));
                        continue;
                    }
                };
                let build = v["build"].as_str().filter(|b| named(b));
                let parity = match build {
                    None => Err("missing build commit. Rebuild with SSQ_COMMIT set".into()),
                    Some(b) => {
                        let want = expected.get_or_insert_with(|| b.to_owned());
                        if b == want.as_str() { Ok(b.to_owned()) } else { Err(format!("{b}, expected {want}")) }
                    }
                };
                finding(out, &format!("{name} /status build"), parity);
                match v["unix_us"].as_u64().filter(|_| start != 0 && end >= start) {
                    Some(at) => clocks.push(Offset { name, low: i128::from(at) - i128::from(end), high: i128::from(at) - i128::from(start) }),
                    None => out.push((Found::Bad, format!("{name} /status  missing unix_us or local clock moved backwards"))),
                }
            }
        });
    }
    finding(out, "clock skew", clock_span(&clocks));
}

fn check_l1(m: &NetworkManifest, out: &mut Findings) {
    let rpc = Arc::new(HttpRpc::probe(m));
    let program = match m.program_id() {
        Ok(id) => Pubkey::new_from_array(id),
        Err(e) => return out.push((Found::Bad, e)),
    };
    // The account header alone establishes whether a program is deployed.
    // Ask for it even when there is no vault at the expected address yet.
    let accounts = match rpc.heads(&[program], 0) {
        Ok(a) => a,
        Err(e) => return out.push((Found::Bad, format!("L1 RPC  {e}"))),
    };
    out.push((Found::Good, "L1 RPC  getMultipleAccounts answered".into()));
    if accounts.first().and_then(Option::as_ref).is_some_and(|a| a.executable) {
        out.push((Found::Good, format!("vault program  {program} is executable")));
    } else {
        out.push((Found::Bad, format!("vault program  missing or not executable at {program}")));
    }
    let check = || {
        crate::vault_program::circuits_named(m)?;
        let l1 = VaultClient::new(rpc, m, None, None)?;
        l1.check_vault(m)?;
        let what = match &m.execution {
            L1ExecutionKind::L1ZkProof { .. } if m.proof_programs().is_some() => "batch and escape VK digests match",
            L1ExecutionKind::L1ZkProof { .. } => "execution and VK digests match",
            _ => "execution matches, no proof VK required",
        };
        Ok(format!("{}  {what}", l1.vault()))
    };
    finding(out, "L1 vault / VK", check());
}

fn artifacts(m: &NetworkManifest) -> Result<String, String> {
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution else {
        return Ok("this execution mode requires no external proof room".into());
    };
    let name = room_name(room);
    crate::core::room(name)?;
    let files = deploy::read_at_run_time(Some(name), m.execution.takes_roots())?;
    let mut missing = vec![];
    for (path, _) in &files {
        match std::fs::File::open(path).and_then(|f| f.metadata()) {
            Ok(info) if info.is_file() && info.len() > 0 => {}
            Ok(_) => missing.push(format!("{} (empty or not a file)", path.display())),
            Err(e) => missing.push(format!("{} ({e})", path.display())),
        }
    }
    if !missing.is_empty() {
        return Err(format!("room {name} missing artifacts: {}. Run scripts/emit-all --run solana-squared-node or set SSQ_L1_DIR to the exported rooms directory", missing.join(", ")));
    }
    m.execution.keys()?;
    crate::core::proves_for(m)?;
    Ok(format!("room {name}, {} files, local VK matches the manifest", files.len()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clock_window_includes_the_boundary_and_compares_opposite_offsets() {
        let at = |name, us| Offset { name, low: us, high: us };
        let local = at("local", 0);
        let early = at("early", -30_000_000);
        let late = at("late", 30_000_000);
        assert!(clock_span(&[local, early, late]).is_ok());
        assert!(clock_span(&[local, early, at("late", 30_000_001)]).unwrap_err().contains("outside"));
        assert!(clock_span(&[local, early, Offset { high: 30_000_001, ..late }]).unwrap_err().contains("latency"));
        assert!(clock_span(&[local]).is_err());
    }
}
