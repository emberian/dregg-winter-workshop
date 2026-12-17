// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public, read-only Fi service observations. No wallet access, signing,
//! admission, funding or settlement.
//!
//! `fi-roles [--hosts] [--devnet]` reads the public wallet relay, lab catalog,
//! model reporter, both inference offers and the Sepolia feed, and compares
//! each against the pins compiled into the web client. `--hosts` adds the
//! systemd units through SSH, `--devnet` the finalized pool registrations
//! through `scripts/fi-pool-preflight.mjs`. Exit status 0 means every
//! observation is consistent. WAIT means an operator is responding but cannot
//! accept another order now.
use dreggference_wire::service_offer::{Settlement, SignedServiceOffer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    io::Read,
    process::{Command, ExitCode},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

const ORIGIN: &str = "https://fi-demo.dregg.pro";
const MODEL: &str = "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa";
const SEPOLIA: u64 = 11_155_111;
const PINS: &str = include_str!("../../../../web/src/flows/service-pins.json");
const NETWORK: &str = include_str!("../../../../web/ops/network/devnet.json");
const ETH_PINS: &str = include_str!("../../../../web/src/flows/eth-service-pins.json");
const MANIFEST: &[u8] = include_bytes!("../../../../web/public/ethereum-deployment.json");
const PREFLIGHT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../scripts/fi-pool-preflight.mjs");
const HOSTS: [(&str, &str, &[&str]); 3] = [
    (
        "dregg-workhorse",
        "systemctl",
        &[
            "dreggfi-demo-gateway",
            "dreggfi-lab",
            "dreggfi-reach-dial@bonsai",
            "dreggfi-reach-dial@bonsai-eth",
            "dreggfi-reach-dial@status",
            "dreggfi-eth-activity.timer",
        ],
    ),
    (
        "hbox",
        "systemctl --user",
        &["dreggfi-relay", "dreggfi-sponsor", "dreggfi-sponsor-reach"],
    ),
    (
        "persvati",
        "systemctl --user",
        &[
            "dreggfi-model",
            "dreggfi-bonsai",
            "dreggfi-bonsai-eth",
            "dreggfi-worker-reach@bonsai",
            "dreggfi-worker-reach@bonsai-eth",
            "dreggfi-worker-reach@status",
            "dreggfi-worker-reach@sponsor",
        ],
    ),
];

#[derive(Clone, Copy, PartialEq, Debug)]
enum Verdict {
    Ok,
    Wait,
    Gap,
}

type Observation = (String, Verdict);

fn gap(why: &str) -> Observation {
    (why.into(), Verdict::Gap)
}

fn int(v: &Value) -> Option<i64> {
    v.as_i64()
}

fn truthy(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => n.as_f64() != Some(0.0),
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(o) => !o.is_empty(),
    }
}

/// Seconds since `stamp`, if `stamp` is an integer.
fn age(stamp: &Value, now: i64) -> Option<i64> {
    int(stamp).map(|t| now - t)
}

fn wallet(s: &Value, pins: &Value) -> Observation {
    let slot = match &s["current_slot"] {
        Value::Number(n) => n.as_u64(),
        Value::String(t) if !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) => t.parse().ok(),
        _ => None,
    };
    if s["network"] != "solana-devnet" || truthy(&s["slot_error"]) || !slot.is_some_and(|n| n > 0) {
        return gap("no valid slot");
    }
    if s["pool5_pda"] != pins["pool"] {
        return gap("different pool than the purchase client");
    }
    let text = |v: &Value| v.as_str().map_or_else(|| v.to_string(), str::to_owned);
    (
        format!(
            "slot {} · {} · {} leaves",
            slot.unwrap(),
            text(&s["min_security_tier"]),
            text(&s["leaf_count"])
        ),
        Verdict::Ok,
    )
}

/// `manifest` is the deployment manifest compiled into the client; `served`
/// is the public copy.
fn sepolia(s: &Value, manifest: &Value, served: &[u8], escrow: &Value, now: i64) -> Observation {
    if Sha256::digest(served) != Sha256::digest(MANIFEST) {
        return gap("different public deployment manifest");
    }
    let expected = serde_json::json!({
        "vault": manifest["vault"], "verifier": manifest["verifier"], "escrow": escrow,
    });
    if s["chain_id"].as_u64() != Some(SEPOLIA) || s["contracts"] != expected {
        return gap("different contracts than the installed client");
    }
    if !age(&s["observed"], now).is_some_and(|a| (0..180).contains(&a)) {
        return gap("stale public activity");
    }
    let (Some(safe), Some(head), Some(from)) =
        (int(&s["safe"]), int(&s["head"]), int(&manifest["deploymentBlock"]))
    else {
        return gap("safe head missing or inconsistent");
    };
    if !(from <= safe && safe <= head) {
        return gap("safe head missing or inconsistent");
    }
    let calls = s["transactions"].as_array().map_or(0, Vec::len);
    (
        format!("block {head} · safe {safe} · {calls} recent calls"),
        Verdict::Ok,
    )
}

/// A worker report. A ready report must carry a `DRGOFFR1` offer whose signature verifies under
/// the key it names and whose terms are the client's. Whether that key is the operator's
/// registered one is the buyer's check against the registry (`service_offer::Registry`); this
/// observation names the operator so it can be looked up.
fn offer(s: &Value, pins: &Value, now: i64) -> Observation {
    let eth = pins.get("chain_id").is_some();
    let reason = s["status"].as_str();
    let Some(available) = s["available"].as_bool() else {
        return gap("inconsistent offer");
    };
    if int(&s["version"]).is_none() || s["version"] != pins["version"] || available != (reason == Some("ready")) {
        return gap("inconsistent offer");
    }
    let observed = int(&s["observed_unix_s"]);
    if !observed.is_some_and(|o| (0..60).contains(&(now - o))) {
        return gap("missing or stale worker observation");
    }
    if !available {
        return match reason {
            Some("busy") => ("busy · serving another order".into(), Verdict::Wait),
            Some("settlement_pending") => ("awaiting confirmation of prior payment".into(), Verdict::Wait),
            Some("sponsor_waiting") => gap("awaiting fee sponsor"),
            Some("offline") => gap("worker offline"),
            _ => gap("unknown service state"),
        };
    }
    let Some(signed) = s["offer"]
        .as_str()
        .and_then(|h| hex::decode(h).ok())
        .and_then(|w| SignedServiceOffer::from_bytes(&w).ok())
    else {
        return gap("ready report without a readable signed offer");
    };
    if signed.verify_signature().is_err() {
        return gap("offer signature does not verify");
    }
    let o = &signed.offer;
    let (issued, expires) = (o.issued_unix_s as i64, o.expires_unix_s as i64);
    if issued > observed.unwrap() || !(0..60).contains(&(now - issued)) || now >= expires {
        return gap("stale or missing quote time");
    }
    let price: u128 = match pins["unit_price"].as_str().map(str::parse) {
        Some(Ok(p)) => p,
        _ => return gap("client pins carry no price"),
    };
    let settled = match o.settlement {
        Settlement::SolanaPool5 { pool, .. } => !eth && Some(hex::encode(pool).as_str()) == pool_id(),
        // Each operator has its own escrow and voucher signer; the client pins the chain and the
        // shared kernel, and checks the escrow's code and immutables before a deposit.
        Settlement::Ethereum { chain_id, p12, .. } => {
            eth && pins["chain_id"] == chain_id && pins["p12"] == format!("0x{}", hex::encode(p12))
        }
    };
    if !settled
        || hex::encode(o.model_sha256) != MODEL
        || o.unit_price != price
        || pins["max_ticks"] != o.max_ticks
        || pins["ticks_per_token"] != o.ticks_per_token
    {
        return gap("signed offer differs from the client's network, model or price");
    }
    let per = u128::from(o.ticks_per_token);
    (
        format!(
            "{} · {} tokens per lease · {} {} each · operator {}",
            pins["model"].as_str().unwrap_or("?"),
            o.max_ticks / o.ticks_per_token,
            per * price,
            if eth { "wei" } else { "lamports" },
            &hex::encode(o.operator)[..16],
        ),
        Verdict::Ok,
    )
}

/// The Devnet Pool5 pool id of the network description the gateway is installed with.
/// The escrow the site's Ethereum activity feed watches: the network description's.
fn inference_escrow() -> Value {
    serde_json::from_str::<Value>(NETWORK).map_or(Value::Null, |d| d["ethereum"]["inference_escrow"].clone())
}

fn pool_id() -> Option<&'static str> {
    static ID: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    ID.get_or_init(|| {
        serde_json::from_str::<Value>(NETWORK).ok()?["solana"]["pool_id"].as_str().map(str::to_owned)
    })
    .as_deref()
}

fn catalog(s: &Value) -> Observation {
    let routes: Vec<(&str, &str)> = s["routes"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|r| Some((r["method"].as_str()?, r["path"].as_str()?)))
        .collect();
    let missing: Vec<&str> = ["market", "tab", "projection"]
        .into_iter()
        .filter(|r| !routes.contains(&("POST", &format!("/v1/lab/{r}/run"))))
        .collect();
    if !missing.is_empty() {
        return gap(&format!("missing {}", missing.join(", ")));
    }
    let mut distinct = routes;
    distinct.sort_unstable();
    distinct.dedup();
    (
        format!("{} routes advertised · market, tab and projection listed", distinct.len()),
        Verdict::Ok,
    )
}

fn model(s: &Value, now: i64) -> Observation {
    if !age(&s["checked_unix_s"], now).is_some_and(|a| (-1..=60).contains(&a)) || s["gguf_sha256"] != MODEL {
        return gap("model pin absent or stale");
    }
    let active = age(&s["updated_unix_s"], now).is_some_and(|a| (-1..=60).contains(&a));
    (
        format!(
            "pinned GGUF · {}",
            if active { "recent client report" } else { "no recent client report" }
        ),
        Verdict::Ok,
    )
}

fn services(stdout: &str, units: &[&str]) -> Observation {
    const KNOWN: [&str; 6] = ["active", "failed", "activating", "inactive", "deactivating", "reloading"];
    let states: Vec<&str> = stdout.lines().collect();
    if states.len() != units.len() || states.iter().any(|s| !KNOWN.contains(s)) {
        return gap("unknown service state");
    }
    let text = units
        .iter()
        .zip(&states)
        .map(|(u, s)| format!("{u} {s}"))
        .collect::<Vec<_>>()
        .join(", ");
    let ok = states.iter().all(|s| *s == "active");
    (text, if ok { Verdict::Ok } else { Verdict::Gap })
}

fn keys(code: Option<i32>, stdout: &str) -> Observation {
    if !matches!(code, Some(0 | 1)) {
        return gap("key lookup unavailable");
    }
    let Ok(report) = serde_json::from_str::<Value>(stdout) else {
        return gap("key lookup unavailable");
    };
    let Some(routes) = report["routes"].as_object() else {
        return gap("key lookup unavailable");
    };
    let detail = routes
        .iter()
        .map(|(k, v)| format!("{k} {}", v["verdict"].as_str().unwrap_or("?")))
        .collect::<Vec<_>>()
        .join(", ");
    (
        format!("slot {} · {detail}", report["observed"]["slot"]),
        if code == Some(0) { Verdict::Ok } else { Verdict::Gap },
    )
}

fn fetch(agent: &ureq::Agent, path: &str, json: bool) -> Result<Vec<u8>, String> {
    let reply = agent.get(&format!("{ORIGIN}{path}")).call().map_err(|e| match e {
        ureq::Error::Status(code, _) => format!("HTTP {code}"),
        ureq::Error::Transport(t) => format!("{:?}", t.kind()),
    })?;
    if reply.status() != 200 || (json && reply.content_type() != "application/json") {
        return Err("invalid response".into());
    }
    let mut body = Vec::new();
    reply
        .into_reader()
        .take(1 << 20)
        .read_to_end(&mut body)
        .map_err(|e| format!("{:?}", e.kind()))?;
    Ok(body)
}

fn get(agent: &ureq::Agent, path: &str) -> Result<Value, String> {
    serde_json::from_slice(&fetch(agent, path, true)?).map_err(|_| "invalid JSON".into())
}

fn now() -> i64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs() as i64
}

type Job<'a> = (String, Box<dyn Fn() -> Result<Observation, String> + Send + Sync + 'a>);

fn main() -> ExitCode {
    let mut hosts = false;
    let mut devnet = false;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--hosts" => hosts = true,
            "--devnet" => devnet = true,
            _ => {
                eprintln!("usage: fi-roles [--hosts] [--devnet]");
                return ExitCode::from(2);
            }
        }
    }
    let pins: Value = serde_json::from_str(PINS).expect("service pins");
    let eth: Value = serde_json::from_str::<Value>(ETH_PINS).expect("Sepolia pins")["service"].clone();
    let manifest: Value = serde_json::from_slice(MANIFEST).expect("deployment manifest");
    let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(8)).build();
    let (agent, pins, eth, manifest) = (&agent, &pins, &eth, &manifest);

    let mut jobs: Vec<Job> = vec![
        ("wallet relay".into(), Box::new(move || Ok(wallet(&get(agent, "/v1/status")?, pins)))),
        ("lab catalog".into(), Box::new(move || Ok(catalog(&get(agent, "/v1/lab/catalog")?)))),
        ("model reporter".into(), Box::new(move || Ok(model(&get(agent, "/v1/inference/status")?, now())))),
        ("Solana offer".into(), Box::new(move || Ok(offer(&get(agent, "/v1/inference/offer")?, pins, now())))),
        (
            "Sepolia feed".into(),
            Box::new(move || {
                let activity = get(agent, "/v1/eth/activity")?;
                let served = fetch(agent, "/ethereum-deployment.json", false)?;
                Ok(sepolia(&activity, manifest, &served, &inference_escrow(), now()))
            }),
        ),
        ("Sepolia offer".into(), Box::new(move || Ok(offer(&get(agent, "/v1/eth/inference/offer")?, eth, now())))),
    ];
    if hosts {
        for (host, ctl, units) in HOSTS {
            jobs.push((
                host.into(),
                Box::new(move || {
                    let out = Command::new("ssh")
                        .args(["-oBatchMode=yes", "-oConnectTimeout=5", host])
                        .arg(format!("{ctl} is-active {}", units.join(" ")))
                        .output()
                        .map_err(|e| format!("{:?}", e.kind()))?;
                    Ok(services(&String::from_utf8_lossy(&out.stdout), units))
                }),
            ));
        }
    }
    if devnet {
        jobs.push((
            "pool keys".into(),
            Box::new(|| {
                let out = Command::new("node")
                    .args([PREFLIGHT, "--devnet", "--json"])
                    .output()
                    .map_err(|e| format!("{:?}", e.kind()))?;
                Ok(keys(out.status.code(), &String::from_utf8_lossy(&out.stdout)))
            }),
        ));
    }

    let results: Vec<Observation> = std::thread::scope(|scope| {
        let running: Vec<_> = jobs.iter().map(|(_, job)| scope.spawn(move || job())).collect();
        running
            .into_iter()
            .map(|h| match h.join() {
                Ok(Ok(observation)) => observation,
                Ok(Err(why)) => gap(&format!("unavailable · {why}")),
                Err(_) => gap("unavailable · panic"),
            })
            .collect()
    });
    for ((label, _), (description, verdict)) in jobs.iter().zip(&results) {
        let code = match verdict {
            Verdict::Ok => "OK",
            Verdict::Wait => "WAIT",
            Verdict::Gap => "GAP",
        };
        println!("{code:4}  {label:18} {description}");
    }
    println!("Read-only observations. WAIT means the operator is responding and cannot accept another order.");
    println!("No signing, admission, funding or settlement attempted.");
    if results.iter().all(|(_, v)| *v != Verdict::Gap) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::operator_endpoint::{kind, push_entry};
    use dreggference_wire::service_offer::{OfferSigner, ServiceOffer};
    use serde_json::json;

    const NOW: i64 = 1_797_490_740;

    fn pins() -> Value {
        serde_json::from_str(PINS).unwrap()
    }

    fn signed(eth: bool, edit: impl FnOnce(&mut ServiceOffer)) -> String {
        let mut endpoints = Vec::new();
        push_entry(&mut endpoints, kind::SESSION, b"wss://worker.example/bonsai").unwrap();
        let addr = |v: &Value| <[u8; 20]>::try_from(hex::decode(&v.as_str().unwrap()[2..]).unwrap()).unwrap();
        let e = serde_json::from_str::<Value>(ETH_PINS).unwrap()["service"].clone();
        let mut o = ServiceOffer {
            program_id: [1; 32],
            cluster_genesis: [2; 32],
            operator: [3; 32],
            model_id: 1,
            model_root: [4; 32],
            model_sha256: hex::decode(MODEL).unwrap().try_into().unwrap(),
            endpoints,
            settlement: if eth {
                Settlement::Ethereum {
                    chain_id: SEPOLIA, escrow: [0x11; 20], worker: [0x22; 20],
                    p12: addr(&e["p12"]), early_ticks: 4, asset: [0; 32],
                }
            } else {
                Settlement::SolanaPool5 { pool: hex::decode(pool_id().unwrap()).unwrap().try_into().unwrap(), asset: [0; 32] }
            },
            payee_owner: [5; 32],
            unit_price: if eth { 1_000_000_000_000 } else { 1 },
            max_ticks: 16,
            ticks_per_token: 4,
            worker_ed448_pk: [6; 57],
            issued_unix_s: (NOW - 4) as u64,
            expires_unix_s: (NOW + 56) as u64,
            quote: None,
        };
        edit(&mut o);
        hex::encode(OfferSigner::from_ed448_seed(&[7; 57]).sign(o).unwrap().to_bytes())
    }

    fn ready() -> Value {
        json!({"version": 2, "status": "ready", "available": true, "observed_unix_s": NOW - 1,
            "offer": signed(false, |_| {})})
    }

    #[test]
    fn ready_offer_signed_on_the_client_terms_is_ok() {
        let (text, v) = offer(&ready(), &pins(), NOW);
        assert_eq!(v, Verdict::Ok, "{text}");
        assert_eq!(text, "Ternary-Bonsai-2-2B · 4 tokens per lease · 4 lamports each · operator 0303030303030303");
    }

    #[test]
    fn offer_with_other_signed_terms_a_bad_signature_or_stale_time_is_a_gap() {
        let edits: [fn(&mut ServiceOffer); 5] = [
            |o| o.unit_price = 2,
            |o| o.max_ticks = 20,
            |o| o.model_sha256 = [0; 32],
            |o| o.settlement = Settlement::SolanaPool5 { pool: [9; 32], asset: [0; 32] },
            |o| { o.issued_unix_s -= 60; o.expires_unix_s -= 60 },
        ];
        for edit in edits {
            let mut s = ready();
            s["offer"] = json!(signed(false, edit));
            assert_eq!(offer(&s, &pins(), NOW).1, Verdict::Gap);
        }
        let mut s = ready();
        let mut wire = hex::decode(s["offer"].as_str().unwrap()).unwrap();
        let n = wire.len();
        wire[n - 1] ^= 1;
        s["offer"] = json!(hex::encode(wire));
        assert_eq!(offer(&s, &pins(), NOW).1, Verdict::Gap, "signature");
        for (key, value) in [
            ("version", json!(1)),
            ("observed_unix_s", json!(NOW - 60)),
            ("observed_unix_s", json!(NOW + 1)),
            ("available", json!(false)),
            ("offer", json!("00")),
        ] {
            let mut s = ready();
            s[key] = value.clone();
            assert_eq!(offer(&s, &pins(), NOW).1, Verdict::Gap, "{key} = {value}");
        }
    }

    #[test]
    fn unavailable_offer_waits_only_while_the_operator_is_working() {
        for (status, verdict) in [
            ("busy", Verdict::Wait),
            ("settlement_pending", Verdict::Wait),
            ("sponsor_waiting", Verdict::Gap),
            ("offline", Verdict::Gap),
            ("unheard", Verdict::Gap),
        ] {
            let mut s = ready();
            s["status"] = json!(status);
            s["available"] = json!(false);
            assert_eq!(offer(&s, &pins(), NOW).1, verdict, "{status}");
        }
    }

    #[test]
    fn sepolia_offer_prices_in_wei() {
        let eth = serde_json::from_str::<Value>(ETH_PINS).unwrap()["service"].clone();
        let mut s = ready();
        s["offer"] = json!(signed(true, |_| {}));
        let (text, v) = offer(&s, &eth, NOW);
        assert_eq!(v, Verdict::Ok, "{text}");
        assert!(text.contains("4000000000000 wei each"), "{text}");
        assert_eq!(offer(&s, &pins(), NOW).1, Verdict::Gap);
    }

    #[test]
    fn wallet_relay_requires_a_slot_and_the_client_pool() {
        let good = json!({"network": "solana-devnet", "current_slot": 533976755,
            "pool5_pda": pins()["pool"], "min_security_tier": "Everyday80", "leaf_count": 17});
        assert_eq!(wallet(&good, &pins()), ("slot 533976755 · Everyday80 · 17 leaves".into(), Verdict::Ok));
        let mut s = good.clone();
        s["current_slot"] = json!("533976755");
        assert_eq!(wallet(&s, &pins()).1, Verdict::Ok);
        for (key, value) in [
            ("current_slot", json!(0)),
            ("current_slot", json!("12a")),
            ("slot_error", json!("timeout")),
            ("network", json!("solana-mainnet")),
            ("pool5_pda", json!("4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a")),
        ] {
            let mut s = good.clone();
            s[key] = value;
            assert_eq!(wallet(&s, &pins()).1, Verdict::Gap, "{key}");
        }
    }

    #[test]
    fn sepolia_feed_checks_manifest_contracts_age_and_heads() {
        let manifest: Value = serde_json::from_slice(MANIFEST).unwrap();
        let escrow = json!("0xddaae4ac5fc18a6710cd44b6b15d6eb23de051af");
        let from = manifest["deploymentBlock"].as_i64().unwrap();
        let good = json!({"chain_id": SEPOLIA, "observed": NOW - 5, "safe": from + 10, "head": from + 12,
            "contracts": {"vault": manifest["vault"], "verifier": manifest["verifier"], "escrow": escrow},
            "transactions": [1, 2]});
        let (text, v) = sepolia(&good, &manifest, MANIFEST, &escrow, NOW);
        assert_eq!(v, Verdict::Ok, "{text}");
        let mut altered = MANIFEST.to_vec();
        altered.push(b'\n');
        assert_eq!(sepolia(&good, &manifest, &altered, &escrow, NOW).1, Verdict::Gap);
        for (key, value) in [
            ("chain_id", json!(1)),
            ("observed", json!(NOW - 180)),
            ("safe", json!(from - 1)),
            ("safe", json!(from + 13)),
            ("head", json!(null)),
        ] {
            let mut s = good.clone();
            s[key] = value;
            assert_eq!(sepolia(&s, &manifest, MANIFEST, &escrow, NOW).1, Verdict::Gap, "{key}");
        }
        let mut s = good.clone();
        s["contracts"]["escrow"] = json!("0x00");
        assert_eq!(sepolia(&s, &manifest, MANIFEST, &escrow, NOW).1, Verdict::Gap);
    }

    #[test]
    fn catalog_model_services_and_keys() {
        let route = |r: &str| json!({"method": "POST", "path": format!("/v1/lab/{r}/run")});
        let all = json!({"routes": [route("market"), route("tab"), route("projection"), {"method": "GET", "path": "/x"}]});
        assert_eq!(catalog(&all).1, Verdict::Ok);
        assert_eq!(catalog(&json!({"routes": [route("market")]})), gap("missing tab, projection"));

        let m = json!({"checked_unix_s": NOW - 2, "gguf_sha256": MODEL, "updated_unix_s": NOW - 90});
        assert_eq!(model(&m, NOW), ("pinned GGUF · no recent client report".into(), Verdict::Ok));
        assert_eq!(model(&json!({"checked_unix_s": NOW - 61, "gguf_sha256": MODEL}), NOW).1, Verdict::Gap);
        assert_eq!(model(&json!({"checked_unix_s": NOW, "gguf_sha256": "00"}), NOW).1, Verdict::Gap);

        assert_eq!(services("active\nactive\n", &["a", "b"]), ("a active, b active".into(), Verdict::Ok));
        assert_eq!(services("active\nfailed\n", &["a", "b"]).1, Verdict::Gap);
        assert_eq!(services("active\n", &["a", "b"]), gap("unknown service state"));
        assert_eq!(services("active\nunknown\n", &["a", "b"]), gap("unknown service state"));

        let report = r#"{"observed": {"slot": 7}, "routes": {"spend": {"verdict": "match"}}}"#;
        assert_eq!(keys(Some(0), report), ("slot 7 · spend match".into(), Verdict::Ok));
        assert_eq!(keys(Some(1), report).1, Verdict::Gap);
        assert_eq!(keys(Some(2), report), gap("key lookup unavailable"));
        assert_eq!(keys(Some(0), "not json"), gap("key lookup unavailable"));
    }
}
