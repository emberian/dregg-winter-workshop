// SPDX-License-Identifier: AGPL-3.0-or-later
//! Linux localnet capacity checks. One new account per batch, with several proofs in flight.
//! The limits are regression budgets for this load, in bytes. A proof worker and a node
//! that only verifies proofs have separate budgets.

use super::*;
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::MetadataExt;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_message::VersionedMessage;
use solana_squared_node::{l1::decode_transaction, net::MAX_BODY};

const MIB: u64 = 1 << 20;
const BATCHES: u64 = 1_000;
const WINDOW: u64 = 12;

#[derive(Default, Debug)]
struct Peak {
    rss: u64,
    wal: u64,
    disk: u64,
    start: u64,
    last: u64,
    reductions: u64,
}

fn sample(n: &Net, roles: &mut BTreeMap<String, Peak>) {
    for p in n.of.processes.iter().filter(|p| p.args[0] == "node") {
        let name = &p.name;
        let pid = n.of.pid(name).unwrap();
        let status = fs::read_to_string(format!("/proc/{pid}/status")).unwrap();
        let hwm = status.lines().find_map(|s| s.strip_prefix("VmHWM:")).unwrap();
        let bytes = hwm.split_whitespace().next().unwrap().parse::<u64>().unwrap() * 1024;
        let file = fs::metadata(n.of.dir.join("wal").join(name).join("node.wal")).unwrap();
        let size = file.len();
        let peak = roles.entry(name.clone()).or_insert_with(|| Peak { start: size, ..Peak::default() });
        peak.reductions += u64::from(peak.last > size);
        peak.disk = peak.disk.max(file.blocks() * 512);
        peak.rss = peak.rss.max(bytes);
        peak.wal = peak.wal.max(size);
        peak.last = size;
        let budget = if name.starts_with("prover-") { 2_048 } else { 512 };
        assert!(bytes > 0 && bytes <= budget * MIB, "{name} RSS {bytes} exceeds {budget} MiB");
        assert!(size.max(peak.disk) <= 128 * MIB, "{name} WAL exceeds 128 MiB: {peak:?}");
    }
}

// Measure complete HTTP bodies, including the envelope. Stop after the first byte over budget.
fn exchange(url: &str, body: Option<&[u8]>, limit: u64, peak: &mut u64) -> Value {
    let (code, r) = http(if body.is_some() { "POST" } else { "GET" }, url, &[], body);
    let mut bytes = vec![];
    r.into_reader().take(limit + 1).read_to_end(&mut bytes).unwrap();
    *peak = (*peak).max(bytes.len() as u64);
    assert!(*peak <= limit, "{url} response exceeds {limit} bytes");
    let mut v: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(code, 200, "{url}: {v}");
    v["ok"].take()
}

fn campaign(members: u32, batches: u64) {
    let n = Net::made(|o| {
        o.pool = false;
        o.explorer = false;
        o.committee_size = members;
        o.fault_bound = (members - 1) / 3;
        o.slot_len = 1;
        o.max_seqs = 1_024;
        o.ticket_bits = 2;
        o.provers = 3;
    }, |g| {
        for path in g.committee.iter().chain(&g.provers).chain([&g.sequencer, &g.watchtower, &g.light_client]) {
            let c = RoleConfig::load(path).unwrap();
            RoleConfig { gather_ms: 0, threads: Some(if g.provers.contains(path) { 4 } else { 2 }), ..c }.save(path).unwrap();
        }
    });
    let mut roles = BTreeMap::new();
    let (mut request, mut receipt, mut state) = (0, 0, 0);
    let start = Instant::now();
    // The setup of the directory of names is a batch of its own, before any of these.
    let first = n.still().0;
    assert!(first <= 1, "{first} batches of a network that nobody used");
    let batches = first + batches;
    sample(&n, &mut roles);
    let mut last = None;
    for seq in first..batches {
        if seq >= WINDOW {
            until("room for the next batch", || (n.see().seq > seq - WINDOW).then_some(()));
        }
        let mut seed = [42; 32];
        seed[..8].copy_from_slice(&seq.to_le_bytes());
        let key = SigningKey::from_bytes(&seed);
        let bytes = serde_json::to_vec(&MempoolAction::CreateAccount {
            vk: vk_of(&VkDesc::Signer(addr(&key))),
            commitment: COMMITMENT,
            number: 0,
            signer_pubkey_hex: Some(hex::encode(addr(&key))),
        }).unwrap();
        request = request.max(bytes.len());
        assert!(request <= MAX_BODY.min(1024));
        let got = exchange(&format!("{}/submit", n.gateway), Some(&bytes), 2048, &mut receipt);
        assert_eq!(num(&got["seq"]), seq);
        last = Some(account_of(&key));
        sample(&n, &mut roles);
        let progress = exchange(&format!("{}/state", n.gateway), None, 2 * MIB, &mut state);
        let observed = num(&progress["batches"]);
        if seq < first + 3 || (seq + 1) % 25 == 0 {
            println!("{members} seats: submitted {}, settled {}, gateway {observed}, elapsed {:.1?}", seq + 1, n.see().seq, start.elapsed());
        }
    }
    assert_eq!(n.still().0, batches);
    let info = exchange(&format!("{}/state", n.gateway), None, 2 * MIB, &mut state);
    assert_eq!(num(&info["batches"]), batches);
    assert_eq!(n.shown(&last.unwrap()).nonce, 0);
    sample(&n, &mut roles);
    assert_eq!(roles.len(), members as usize + 6);
    for (role, p) in &roles {
        println!("{role} rss={} wal_peak={} allocated_peak={} wal_end={} net_growth={} reductions={}",
            p.rss, p.wal, p.disk, p.last, i128::from(p.last) - i128::from(p.start), p.reductions);
    }
    println!("settled {batches}, {members} members, submit={request} receipt={receipt} state={state}");
    settlements(&n, batches);
}

fn settlements(n: &Net, batches: u64) {
    // Read the limit from each signed SETTLE. Legacy transactions set it by
    // instruction and v1 carries it in the message configuration.
    let address = Pubkey::new_from_array(n.vault()).to_string();
    let rpc = &n.l1.rpc;
    let program = Pubkey::new_from_array(n.l1.program_id);
    let mut seqs = std::collections::BTreeSet::new();
    let (mut peak, mut least_spare, mut packet) = (0, u64::MAX, 0);
    let mut before = Value::Null;
    while seqs.len() < batches as usize {
        let list = rpc.call("getSignaturesForAddress", json!([address, {"before": before, "limit": 100}])).unwrap();
        let page = list.as_array().unwrap();
        before = page.last().expect("all batch signatures in LiteSVM")["signature"].clone();
        for item in page.iter().filter(|s| s["err"].is_null()) {
            let tx = rpc.call("getTransaction", json!([item["signature"], {"encoding": "base64", "maxSupportedTransactionVersion": 1}])).unwrap();
            let raw = STANDARD.decode(text(&tx["transaction"][0])).unwrap();
            let msg = decode_transaction(&raw).unwrap().message;
            let keys = msg.static_account_keys();
            for ix in msg.instructions() {
                if keys[ix.program_id_index as usize] != program || ix.data.first() != Some(&bridge::SETTLE) {
                    continue;
                }
                let h = Header::from_bytes(ix.data[1..=HEADER_BYTES].try_into().unwrap());
                assert!(h.seq < batches && seqs.insert(h.seq));
                let limit = match &msg {
                    VersionedMessage::V1(m) => m.config.compute_unit_limit,
                    _ => {
                        let budget = ComputeBudgetInstruction::set_compute_unit_limit(0);
                        msg.instructions().iter().find_map(|i| {
                            (keys[i.program_id_index as usize] == budget.program_id && i.data.first() == budget.data.first())
                                .then(|| u32::from_le_bytes(i.data[1..].try_into().unwrap()))
                        })
                    }
                }.expect("explicit SETTLE budget") as u64;
                let used = num(&tx["meta"]["computeUnitsConsumed"]);
                assert!(used > 0 && limit <= 1_400_000 && used * 10 <= limit * 9,
                    "batch {} used {used} CU with a limit of {limit}", h.seq);
                least_spare = least_spare.min(limit - used);
                peak = peak.max(used);
                packet = packet.max(raw.len());
            }
        }
    }
    assert_eq!(seqs.len(), batches as usize);
    println!("{batches} SETTLE transactions, peak {peak} CU, minimum {least_spare} CU spare, largest packet {packet} bytes");
}

#[test]
fn resource_smoke() {
    campaign(4, 3);
    campaign(7, 3);
}

#[test]
#[ignore = "sustained localnet load"]
fn devnet_resources() {
    campaign(4, BATCHES);
}

#[test]
#[ignore = "sustained localnet load"]
fn evaluation_resources() {
    campaign(7, BATCHES);
}
