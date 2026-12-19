//! Fetch live finality evidence, check it under a trusted starting point the
//! operator supplies, and keep the fill adapter's Ethereum head current.
//!
//! `finality sepolia --root <beacon root hex> [--beacon <url>] [--out <file>]`
//! fetches the light-client bootstrap of that finalized beacon root, the
//! current finality update and, when the update was signed in a later sync
//! period, the period's best update that hands off to the next committee.
//! It checks the capture with `checkpoint_relay::ethereum` under the
//! anchor (Sepolia under Gloas, the root and its slot, observed now) and
//! writes `{anchor, evidence}`, the input of the browser's check and of
//! `onchain::advance` for the fill adapter's head.
//!
//! `finality devnet [--rpc <url>] [--out <file>]` takes a dated
//! snapshot of the current epoch's Alpenglow rank map (vote account, node,
//! BLS key, stake per rank), the genesis hash, the shred version and the
//! epoch schedule, and checks that the ranks follow Agave's rules. A
//! snapshot is a trusted pin for that one epoch. No public RPC method
//! returns Votor certificates; `checkpoint_relay::votor::verify` checks
//! one taken from Votor traffic or a block footer under this snapshot.
//!
//! `finality anchor --rpc <url> --adapter <id> --authority <keypair> --capture <file>
//!  --spine <hex> --chain <id> --vault <hex> --code <hex> [--head <keypair>] [--window <slots>]`
//! creates and anchors a head at the capture's bootstrap (the adapter's upgrade
//! authority signs). Its observation ceiling is the anchor slot plus the trust
//! window (default 16384 slots): after that the head takes no step until the
//! authority anchors it again.
//!
//! `finality advance --rpc <url> --adapter <id> --head <address> --payer <keypair>
//!  [--capture <file>] [--beacon <url>]` seals the committees a step needs and
//! advances the head with it; without a capture it fetches one that starts at the
//! head's own beacon root. Anyone may run it; the program checks the step in full.
//! The head moves at most one sync period (8192 slots) per step, so it must be
//! advanced at least once per period.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
use base64::{engine::general_purpose::STANDARD as BASE64, Engine};
use checkpoint_relay::{
    ethereum::{self, onchain, Anchor, Fork, Network},
    votor::Schedule,
};
use dreggference_node::chain::load_keypair_file;
use dreggference_sdk::{pool_tab::build_zk_tx_v1, spine_vault::origin::adapter::ethereum as adapter_head};
use dreggference_wire::solana_fill::evidence::HEAD_ACCOUNT_BYTES;
use serde_json::{json, Value};
use solana_address::Address;
use solana_hash::Hash;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::time::{SystemTime, UNIX_EPOCH};

type Result<T> = std::result::Result<T, String>;

fn arg(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1).cloned())
}

fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock after 1970")
        .as_secs()
}

fn get(url: &str) -> Result<Value> {
    ureq::get(url)
        .set("accept", "application/json")
        .call()
        .map_err(|e| format!("GET {url}: {e}"))?
        .into_json()
        .map_err(|e| format!("GET {url}: {e}"))
}

fn rpc(url: &str, method: &str, params: Value) -> Result<Value> {
    let mut reply: Value = ureq::post(url)
        .send_json(json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}))
        .map_err(|e| format!("{method}: {e}"))?
        .into_json()
        .map_err(|e| format!("{method}: {e}"))?;
    if let Some(e) = reply.get("error") {
        return Err(format!("{method}: {e}"));
    }
    Ok(reply["result"].take())
}

const SEPOLIA_BEACON: &str = "https://ethereum-sepolia-beacon-api.publicnode.com";

fn sepolia(args: &[String]) -> Result<Value> {
    let beacon = arg(args, "--beacon").unwrap_or_else(|| SEPOLIA_BEACON.into());
    let root = arg(args, "--root").ok_or("--root <beacon root hex> is required")?;
    capture_sepolia(&beacon, &root)
}

/// Bootstrap at `root`, the current finality update and, across a period,
/// the handoff update; checked under Sepolia observed now.
fn capture_sepolia(beacon: &str, root: &str) -> Result<Value> {
    let root = root.trim_start_matches("0x").to_lowercase();
    let mut word = [0; 32];
    hex::decode_to_slice(&root, &mut word).map_err(|_| "--root must be 32 bytes of hex")?;
    let bootstrap = get(&format!("{beacon}/eth/v1/beacon/light_client/bootstrap/0x{root}"))?;
    let slot: u64 = bootstrap["data"]["header"]["beacon"]["slot"]
        .as_str()
        .and_then(|s| s.parse().ok())
        .ok_or("bootstrap slot")?;
    let finality = get(&format!("{beacon}/eth/v1/beacon/light_client/finality_update"))?;
    let signed: u64 = finality["data"]["signature_slot"]
        .as_str()
        .and_then(|s| s.parse().ok())
        .ok_or("signature slot")?;
    let period = slot / 8192;
    let mut evidence = json!({"bootstrap": bootstrap, "finality": finality});
    if signed / 8192 > period {
        let updates = get(&format!(
            "{beacon}/eth/v1/beacon/light_client/updates?start_period={period}&count=1"
        ))?;
        evidence["update"] = updates
            .as_array()
            .and_then(|u| u.first().cloned())
            .ok_or("no update for the anchor's period")?;
    }
    let observed_at = now();
    let pin = Anchor::dated(Network::SEPOLIA, word, slot, observed_at)?;
    let bytes = serde_json::to_vec(&evidence).map_err(|e| e.to_string())?;
    let f = ethereum::finalized(pin, &bytes)?;
    eprintln!(
        "Sepolia: slot {slot} -> finalized slot {} ({}/512 signed), execution block 0x{}",
        f.slot,
        f.participants,
        hex::encode(f.block)
    );
    Ok(json!({
        "anchor": {"network": "sepolia", "beaconRoot": root, "slot": slot, "observedAt": observed_at},
        "evidence": evidence
    }))
}

fn devnet(args: &[String]) -> Result<Value> {
    let url = arg(args, "--rpc").unwrap_or_else(|| "https://api.devnet.solana.com".into());
    let slot = rpc(&url, "getSlot", json!([{"commitment": "finalized"}]))?
        .as_u64()
        .ok_or("finalized slot")?;
    let rank_map = rpc(&url, "getVatActiveSetRankMap", json!([slot]))?;
    let nodes = rpc(&url, "getClusterNodes", json!([]))?;
    let mut versions: Vec<u64> = nodes
        .as_array()
        .ok_or("cluster nodes")?
        .iter()
        .filter_map(|n| n["shredVersion"].as_u64())
        .collect();
    versions.sort_unstable();
    versions.dedup();
    let [version] = versions[..] else {
        return Err(format!("cluster nodes report shred versions {versions:?}"));
    };
    let snapshot = json!({
        "network": "solana-devnet",
        "capturedAt": now(),
        "rpc": url,
        "genesisHash": rpc(&url, "getGenesisHash", json!([]))?,
        "shredVersion": version,
        "epochSchedule": rpc(&url, "getEpochSchedule", json!([]))?,
        "finalizedSlot": slot,
        "rankMap": rank_map,
    });
    let schedule = Schedule::from_snapshot(&snapshot)?;
    eprintln!(
        "Devnet: epoch {} at slot {slot}, {} ranks, {} lamports staked, shred version {}",
        schedule.epoch,
        schedule.voters.len(),
        schedule.total,
        schedule.shred_version
    );
    Ok(snapshot)
}

fn hex_bytes<const N: usize>(args: &[String], name: &str) -> Result<[u8; N]> {
    let text = arg(args, name).ok_or(format!("{name} is required"))?;
    let mut out = [0; N];
    hex::decode_to_slice(text.trim_start_matches("0x"), &mut out)
        .map_err(|_| format!("{name} must be {N} bytes of hex"))?;
    Ok(out)
}

fn address(args: &[String], name: &str) -> Result<Address> {
    arg(args, name)
        .ok_or(format!("{name} is required"))?
        .parse()
        .map_err(|_| format!("{name} must be a base58 address"))
}

fn keypair(args: &[String], name: &str) -> Result<Keypair> {
    let path = arg(args, name).ok_or(format!("{name} <keypair file> is required"))?;
    load_keypair_file(std::path::Path::new(&path)).map_err(|e| format!("{name}: {e}"))
}

/// One read-only and one signed client of the cluster.
struct Cluster {
    url: String,
}

impl Cluster {
    fn rent(&self, size: usize) -> Result<u64> {
        rpc(&self.url, "getMinimumBalanceForRentExemption", json!([size]))?
            .as_u64()
            .ok_or_else(|| "rent".into())
    }

    fn account(&self, address: &Address) -> Result<Vec<u8>> {
        let value = rpc(
            &self.url,
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        let data = value["value"]["data"][0].as_str().ok_or("missing account")?;
        BASE64.decode(data).map_err(|e| e.to_string())
    }

    /// Sign a v1 transaction (up to 4,096 bytes), send it and wait until
    /// it is confirmed.
    fn send(&self, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> Result<String> {
        let blockhash: Hash = rpc(&self.url, "getLatestBlockhash", json!([{"commitment": "confirmed"}]))?
            ["value"]["blockhash"]
            .as_str()
            .ok_or("blockhash")?
            .parse()
            .map_err(|_| "blockhash")?;
        let mut keys: Vec<&Keypair> = vec![payer];
        keys.extend(signers.iter().copied().filter(|k| k.pubkey() != payer.pubkey()));
        let tx = build_zk_tx_v1(ixs, &payer.pubkey(), &keys, blockhash, Some(1_400_000))
            .map_err(|e| e.to_string())?;
        let wire = wincode::serialize(&tx).map_err(|e| e.to_string())?;
        let signature = rpc(
            &self.url,
            "sendTransaction",
            json!([BASE64.encode(wire), {"encoding": "base64", "preflightCommitment": "confirmed"}]),
        )?
        .as_str()
        .ok_or("signature")?
        .to_string();
        for _ in 0..120 {
            std::thread::sleep(std::time::Duration::from_millis(500));
            let status = rpc(&self.url, "getSignatureStatuses", json!([[signature]]))?;
            let s = &status["value"][0];
            if !s.is_null() {
                if !s["err"].is_null() {
                    return Err(format!("{signature} failed: {}", s["err"]));
                }
                if s["confirmationStatus"] != "processed" {
                    return Ok(signature);
                }
            }
        }
        Err(format!("{signature} not confirmed"))
    }
}

fn read_capture(args: &[String]) -> Result<Value> {
    let path = arg(args, "--capture").ok_or("--capture <file> is required")?;
    serde_json::from_slice(&std::fs::read(&path).map_err(|e| format!("{path}: {e}"))?)
        .map_err(|e| format!("{path}: {e}"))
}

fn anchor(args: &[String]) -> Result<Value> {
    let cluster = Cluster {
        url: arg(args, "--rpc").ok_or("--rpc <url> is required")?,
    };
    let adapter = address(args, "--adapter")?;
    let authority = keypair(args, "--authority")?;
    let head = match arg(args, "--head") {
        Some(_) => keypair(args, "--head")?,
        None => Keypair::new(),
    };
    let capture = read_capture(args)?;
    let a = &capture["anchor"];
    let network = Network::named(a["network"].as_str().ok_or("anchor network")?).ok_or("anchor network")?;
    let mut root = [0; 32];
    hex::decode_to_slice(a["beaconRoot"].as_str().ok_or("anchor root")?, &mut root)
        .map_err(|_| "anchor root")?;
    let slot = a["slot"].as_u64().ok_or("anchor slot")?;
    let window = match arg(args, "--window") {
        Some(w) => w.parse().map_err(|_| "--window must be a slot count")?,
        None => network.window,
    };
    let network = Network { window, ..network };
    let pin = Anchor {
        beacon: root,
        slot,
        observed: slot + window,
        network,
    };
    let mut lane = [0; 92];
    lane[..32].copy_from_slice(&hex_bytes::<32>(args, "--spine")?);
    lane[32..40].copy_from_slice(
        &arg(args, "--chain")
            .ok_or("--chain is required")?
            .parse::<u64>()
            .map_err(|_| "--chain")?
            .to_be_bytes(),
    );
    lane[40..60].copy_from_slice(&hex_bytes::<20>(args, "--vault")?);
    lane[60..].copy_from_slice(&hex_bytes::<32>(args, "--code")?);
    let data = onchain::anchor(&lane, &capture["evidence"]["bootstrap"], pin)?;
    let rent = cluster.rent(HEAD_ACCOUNT_BYTES)?;
    let ixs = adapter_head::anchor(adapter, authority.pubkey(), head.pubkey(), &data, |_| rent);
    let signature = cluster.send(&ixs, &authority, &[&head])?;
    eprintln!("head {} anchored at slot {slot}: {signature}", head.pubkey());
    Ok(json!({"head": head.pubkey().to_string(), "slot": slot, "ceiling": pin.observed, "signature": signature}))
}

/// The head's current anchor and network, read back from its account.
fn current(data: &[u8]) -> Result<Anchor> {
    if data.len() != HEAD_ACCOUNT_BYTES {
        return Err("not a head account".into());
    }
    let x = &data[212..];
    let fork = match x[52] {
        0 => Fork::Fulu,
        1 => Fork::Gloas,
        _ => return Err("head layout".into()),
    };
    Ok(Anchor {
        beacon: data[132..164].try_into().unwrap(),
        slot: u64::from_be_bytes(data[164..172].try_into().unwrap()),
        observed: u64::from_be_bytes(data[204..212].try_into().unwrap()),
        network: Network {
            fork,
            version: x[48..52].try_into().unwrap(),
            fork_slot: u64::from_be_bytes(x[40..48].try_into().unwrap()),
            window: u64::from_be_bytes(x[32..40].try_into().unwrap()),
            genesis: data[172..204].try_into().unwrap(),
            genesis_time: 0,
        },
    })
}

fn advance(args: &[String]) -> Result<Value> {
    let cluster = Cluster {
        url: arg(args, "--rpc").ok_or("--rpc <url> is required")?,
    };
    let adapter = address(args, "--adapter")?;
    let head = address(args, "--head")?;
    let payer = keypair(args, "--payer")?;
    let pin = current(&cluster.account(&head)?)?;
    // Without a capture file, fetch one that starts at the head's own beacon root.
    let capture = match arg(args, "--capture") {
        Some(_) => read_capture(args)?,
        None => capture_sepolia(
            &arg(args, "--beacon").unwrap_or_else(|| SEPOLIA_BEACON.into()),
            &hex::encode(pin.beacon),
        )?,
    };
    let evidence = serde_json::to_vec(&capture["evidence"]).map_err(|e| e.to_string())?;
    let step = onchain::advance(pin, &evidence)?;
    let mut committees = Vec::new();
    let mut closes = Vec::new();
    for keys in &step.committees {
        let account = Keypair::new();
        let rent = cluster.rent(adapter_head::COMMITTEE_BYTES)?;
        let (page, seal) = adapter_head::committee(adapter, payer.pubkey(), account.pubkey(), keys, |_| rent)?;
        for packet in &page.upload {
            cluster.send(packet, &payer, &[&account])?;
        }
        cluster.send(&[seal], &payer, &[&account])?;
        committees.push(account.pubkey());
        closes.push((page.close, account));
    }
    let pages: Vec<_> = (0..adapter_head::page_count(step.update.len())?)
        .map(|_| Keypair::new())
        .collect();
    let ids: Vec<_> = pages.iter().map(Signer::pubkey).collect();
    let rents = step
        .update
        .len()
        .div_ceil(pages.len())
        .checked_add(12)
        .map(|n| cluster.rent(n))
        .ok_or("size")??;
    let (staged, write) = adapter_head::stage(
        adapter,
        payer.pubkey(),
        head,
        &committees,
        &ids,
        &step.update,
        step.block,
        |_| rents,
    )?;
    for (page, key) in staged.iter().zip(&pages) {
        for packet in &page.upload {
            cluster.send(packet, &payer, &[key])?;
        }
    }
    let signature = cluster.send(&[write], &payer, &[])?;
    for (page, key) in staged.into_iter().zip(&pages) {
        cluster.send(&[page.close], &payer, &[key])?;
    }
    // Return the committees' rent; the next step seals them again.
    for (close, key) in closes {
        cluster.send(&[close], &payer, &[&key])?;
    }
    eprintln!("head {head} advanced to execution block 0x{}: {signature}", hex::encode(step.block));
    Ok(json!({"head": head.to_string(), "block": hex::encode(step.block), "signature": signature,
        "committees": committees.iter().map(ToString::to_string).collect::<Vec<_>>()}))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("sepolia") => sepolia(&args),
        Some("devnet") => devnet(&args),
        Some("anchor") => anchor(&args),
        Some("advance") => advance(&args),
        _ => Err("usage: finality sepolia|devnet|anchor|advance (see the module documentation)".into()),
    };
    match result {
        Ok(value) => {
            let text = serde_json::to_string(&value).expect("JSON");
            match arg(&args, "--out") {
                Some(path) => std::fs::write(&path, text).unwrap_or_else(|e| {
                    eprintln!("finality: {path}: {e}");
                    std::process::exit(1)
                }),
                None => println!("{text}"),
            }
        }
        Err(e) => {
            eprintln!("finality: {e}");
            std::process::exit(1);
        }
    }
}
