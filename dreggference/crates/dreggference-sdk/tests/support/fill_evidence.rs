//! Osaka execution evidence for a funded Solana order, from a private Anvil.
//!
//! `generate` deploys the DreggFi vault on a fresh loopback Osaka chain,
//! makes `position` unrelated deposits and one publication, then pays the
//! order in one block and publishes the root in the next (`DRGFEV04`). It
//! writes the filled order (`order.bin`), the checkpoint (`pin.bin`), the
//! witness (`fill.bin`) and three absence witnesses (`DRGNAE01`): at expiry,
//! one second after it, and after the fill. The checkpoint is written for
//! offline test administration; a real verifier selects it independently.
//! No chain consensus is modeled. Before returning, every output is
//! checked with `dreggference_wire::solana_fill::evidence`.
use dreggference_wire::solana_fill::evidence::{self, Checkpoint};
use dsig_field::keccak::keccak256 as digest;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fs,
    io::{BufReader, Read, Write},
    os::unix::net::UnixStream,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

fn artifacts() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../evm/artifacts")
}

struct Anvil {
    child: Child,
    dir: PathBuf,
}

impl Drop for Anvil {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_dir_all(&self.dir);
    }
}

impl Anvil {
    fn start() -> Self {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("dww-fill-{}-{nanos}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let child = Command::new("anvil")
            .args(["--host", "127.0.0.1", "--port", "0", "--hardfork", "osaka", "--silent", "--ipc"])
            .arg(dir.join("node.ipc"))
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()
            .expect("anvil");
        let mut node = Self { child, dir };
        for _ in 0..200 {
            assert!(node.child.try_wait().unwrap().is_none(), "local Anvil exited");
            if node.dir.join("node.ipc").exists() {
                if let Ok(id) = node.try_rpc("eth_chainId", json!([])) {
                    assert_eq!(id, "0x7a69");
                    let version = node.rpc("web3_clientVersion", json!([]));
                    assert!(version.as_str().unwrap().to_lowercase().contains("anvil"));
                    return node;
                }
            }
            thread::sleep(Duration::from_millis(50));
        }
        panic!("local Osaka unavailable");
    }

    fn try_rpc(&self, method: &str, params: Value) -> Result<Value, String> {
        let mut wire = UnixStream::connect(self.dir.join("node.ipc")).map_err(|e| e.to_string())?;
        wire.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
        let request = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params});
        writeln!(wire, "{request}").map_err(|e| e.to_string())?;
        let mut reply = serde_json::Deserializer::from_reader(BufReader::new(wire.take(64 << 20)))
            .into_iter::<Value>()
            .next()
            .ok_or("no RPC reply")?
            .map_err(|e| e.to_string())?;
        if reply["id"] != 1 {
            return Err(format!("{method}: reply id {}", reply["id"]));
        }
        match reply.get_mut("result") {
            Some(result) => Ok(result.take()),
            None => Err(format!("{method}: {}", reply["error"])),
        }
    }

    fn rpc(&self, method: &str, params: Value) -> Value {
        self.try_rpc(method, params).unwrap()
    }

    fn block(&self, tag: &str) -> Value {
        self.rpc("eth_getBlockByNumber", json!([tag, false]))
    }

    /// Send from Anvil account 0 and wait for the expected status.
    fn send(&self, data: &[u8], to: Option<&str>, value: u128) -> Value {
        let from = &self.rpc("eth_accounts", json!([]))[0];
        let mut tx = json!({"from":from,"data":hex(data),"gas":"0x1000000","value":quantity(value)});
        if let Some(to) = to {
            tx["to"] = json!(to);
        }
        let id = self.rpc("eth_sendTransaction", json!([tx]));
        for _ in 0..100 {
            let receipt = self.rpc("eth_getTransactionReceipt", json!([id]));
            if !receipt.is_null() {
                assert_eq!(receipt["status"], "0x1", "{id}");
                return receipt;
            }
            thread::sleep(Duration::from_millis(20));
        }
        panic!("no receipt for {id}");
    }

    /// Mine one sender's nonce-ordered calls in a single block.
    fn mine_ordered(&self, sender: &Value, calls: &[Call]) -> BTreeMap<String, usize> {
        let nonce = number(&self.rpc("eth_getTransactionCount", json!([sender, "latest"])));
        let mut submitted = BTreeMap::new();
        for (i, call) in calls.iter().enumerate() {
            let gas = if call.data.is_empty() { "0x5208" } else { "0x200000" };
            let tx = json!({"from":sender,"to":call.to,"data":hex(&call.data),
                "value":quantity(call.value),"gas":gas,"nonce":quantity(nonce + i as u128)});
            let id = self.rpc("eth_sendTransaction", json!([tx]));
            submitted.insert(id.as_str().unwrap().to_owned(), i);
        }
        self.rpc("evm_mine", json!([]));
        submitted
    }

    /// Run `f` on a snapshot and restore the chain afterwards.
    fn fork(&self, f: impl FnOnce()) {
        let snapshot = self.rpc("evm_snapshot", json!([]));
        f();
        assert_eq!(self.rpc("evm_revert", json!([snapshot])), true);
    }
}

#[derive(Clone)]
struct Call {
    to: String,
    data: Vec<u8>,
    value: u128,
}

fn hex(b: &[u8]) -> String {
    format!("0x{}", b.iter().map(|v| format!("{v:02x}")).collect::<String>())
}
fn quantity(n: u128) -> String {
    format!("{n:#x}")
}
fn raw(v: &Value) -> Vec<u8> {
    let s = v.as_str().expect("hex string").strip_prefix("0x").unwrap();
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}
fn number(v: &Value) -> u128 {
    u128::from_str_radix(v.as_str().unwrap().strip_prefix("0x").unwrap(), 16).unwrap()
}
/// The 32 bytes of a storage value, which the node gives as a number.
fn stored(v: &Value) -> Vec<u8> {
    let digits = v.as_str().unwrap().strip_prefix("0x").unwrap();
    raw(&json!(format!("0x{digits:0>64}")))
}
fn word(n: u128) -> Vec<u8> {
    let mut w = vec![0; 16];
    w.extend(n.to_be_bytes());
    w
}
fn minimal(n: u128) -> Vec<u8> {
    let b = n.to_be_bytes();
    b[b.iter().position(|&x| x != 0).unwrap_or(16)..].to_vec()
}
fn selector(signature: &str) -> Vec<u8> {
    digest(signature.as_bytes())[..4].to_vec()
}
fn be(b: &[u8]) -> u128 {
    b.iter().fold(0, |v, &x| (v << 8) | u128::from(x))
}

enum Rlp {
    Bytes(Vec<u8>),
    List(Vec<Rlp>),
}
use Rlp::{Bytes as B, List as L};

fn rlp(item: &Rlp) -> Vec<u8> {
    let (body, short) = match item {
        B(b) if b.len() == 1 && b[0] < 128 => return b.clone(),
        B(b) => (b.clone(), 128),
        L(items) => (items.iter().flat_map(rlp).collect::<Vec<_>>(), 192),
    };
    let mut out = if body.len() < 56 {
        vec![short + body.len() as u8]
    } else {
        let size = minimal(body.len() as u128);
        let mut v = vec![short + 55 + size.len() as u8];
        v.extend(size);
        v
    };
    out.extend(body);
    out
}
fn list_of(items: &[Vec<u8>]) -> Rlp {
    L(items.iter().cloned().map(B).collect())
}

fn header(block: &Value) -> Vec<u8> {
    const FIELDS: [&str; 21] = [
        "parentHash", "sha3Uncles", "miner", "stateRoot", "transactionsRoot", "receiptsRoot",
        "logsBloom", "difficulty", "number", "gasLimit", "gasUsed", "timestamp", "extraData",
        "mixHash", "nonce", "baseFeePerGas", "withdrawalsRoot", "blobGasUsed", "excessBlobGas",
        "parentBeaconBlockRoot", "requestsHash",
    ];
    let integers = [7, 8, 9, 10, 11, 15, 17, 18];
    rlp(&L(FIELDS
        .iter()
        .enumerate()
        .map(|(i, k)| {
            B(if integers.contains(&i) { minimal(number(&block[*k])) } else { raw(&block[*k]) })
        })
        .collect()))
}

fn receipt(r: &Value) -> Vec<u8> {
    assert_eq!((&r["type"], &r["status"]), (&json!("0x2"), &json!("0x1")));
    let logs = r["logs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| {
            let topics: Vec<_> = e["topics"].as_array().unwrap().iter().map(raw).collect();
            L(vec![B(raw(&e["address"])), list_of(&topics), B(raw(&e["data"]))])
        })
        .collect();
    let body = L(vec![
        B(vec![1]),
        B(minimal(number(&r["cumulativeGasUsed"]))),
        B(raw(&r["logsBloom"])),
        L(logs),
    ]);
    [vec![2], rlp(&body)].concat()
}

/// Rebuild the ordered receipts trie, keyed by RLP(txIndex), and return
/// each receipt's root-first path. Keys are prefix-free. Every child is
/// hashed: even a leaf with an empty path holds a 256-byte bloom.
fn receipt_proofs(block: &Value, receipts: &[Value]) -> Vec<Vec<Vec<u8>>> {
    let encoded: Vec<_> = receipts.iter().map(receipt).collect();
    let mut entries = Vec::new();
    for (i, (tx, r)) in block["transactions"].as_array().unwrap().iter().zip(receipts).enumerate() {
        assert_eq!((&r["transactionHash"], &r["blockHash"]), (tx, &block["hash"]));
        assert_eq!(number(&r["transactionIndex"]), i as u128);
        let key = rlp(&B(minimal(i as u128)));
        entries.push((key.iter().flat_map(|b| [b >> 4, b & 15]).collect::<Vec<u8>>(), i));
    }
    assert_eq!(entries.len(), receipts.len());
    fn compact(path: &[u8], leaf: bool) -> Vec<u8> {
        let flag = 2 * u8::from(leaf) + (path.len() % 2) as u8;
        let mut nibbles = vec![flag];
        if flag & 1 == 0 {
            nibbles.push(0);
        }
        nibbles.extend(path);
        nibbles.chunks(2).map(|p| (p[0] << 4) | p[1]).collect()
    }
    fn build(
        group: &[(Vec<u8>, usize)],
        depth: usize,
        encoded: &[Vec<u8>],
        paths: &mut [Vec<Vec<u8>>],
    ) -> Vec<u8> {
        let first = &group.iter().min().unwrap().0;
        let node = if group.len() == 1 {
            rlp(&L(vec![B(compact(&first[depth..], true)), B(encoded[group[0].1].clone())]))
        } else {
            let last = &group.iter().max().unwrap().0;
            let mut end = depth;
            while first[end] == last[end] {
                end += 1;
            }
            if end > depth {
                let child = build(group, end, encoded, paths);
                rlp(&L(vec![B(compact(&first[depth..end], false)), B(child)]))
            } else {
                let mut branch: Vec<Rlp> = (0..17).map(|_| B(vec![])).collect();
                for nibble in 0..16u8 {
                    let child: Vec<_> = group.iter().filter(|(k, _)| k[depth] == nibble).cloned().collect();
                    if !child.is_empty() {
                        branch[nibble as usize] = B(build(&child, depth + 1, encoded, paths));
                    }
                }
                rlp(&L(branch))
            }
        };
        for (_, j) in group {
            paths[*j].push(node.clone());
        }
        digest(&node).to_vec()
    }
    let mut paths = vec![Vec::new(); receipts.len()];
    let root = build(&entries, 0, &encoded, &mut paths);
    assert_eq!(root, raw(&block["receiptsRoot"]), "receipt trie root mismatch");
    paths.into_iter().map(|p| p.into_iter().rev().collect()).collect()
}

/// Calldata for `fillSolanaIntentOnTarget`: uint128 fields and the
/// timestamp are right-aligned, bytes16 is left-aligned.
fn target_call(terms: &[u8], payout: &[u8; 32], declared: u128) -> Vec<u8> {
    [
        &[0xc7, 0x9b, 0x6b, 0x83][..],
        &terms[..128],
        &[0; 16],
        &terms[128..176],
        &[0; 16],
        &terms[176..288],
        &[0; 24],
        &terms[288..344],
        &[0; 16],
        &terms[344..],
        &word(declared),
        payout,
    ]
    .concat()
}

struct Mined {
    block: Value,
    header: Vec<u8>,
    pin: Vec<u8>,
    /// Receipt and inclusion path of each submitted call, by call index.
    calls: BTreeMap<usize, (Value, Vec<Vec<u8>>)>,
}

/// Fill a fresh 596-byte order with its minimum + 1 wei, delivered to
/// `payout`, after `position` deposits. Publication follows in the next block.
pub fn generate(out: &Path, order: &[u8], payout: [u8; 32], position: u32) {
    assert!(position <= 31, "small local frontier only");
    let prefix: &[u8; 596] = order.try_into().expect("596-byte order");
    assert!(payout.iter().any(|&b| b != 0), "payout must be a nonzero Solana address");
    let terms = &prefix[220..];
    let expiry = be(&terms[288..296]) as u64;
    let minimum = be(&terms[176..192]);
    let delivery = minimum + 1;
    assert!(terms[144..176].iter().all(|&b| b == 0) && minimum > 0, "native ETH order");
    let node = Anvil::start();
    assert_eq!(be(&prefix[96..104]), 31337);
    let tagged = |tag: &str, parts: &[&[u8]]| {
        let mut message = tag.as_bytes().to_vec();
        parts.iter().for_each(|p| message.extend_from_slice(p));
        digest(&message)
    };
    assert_eq!(terms[..32], tagged("DRGPOOL5/SCOPE/v1", &[&prefix[..96]]));
    assert_eq!(terms[32..64], tagged("DRGPOOL5/EVM/SCOPE/v1", &[&prefix[96..156]]));
    assert!(prefix[188..220].iter().any(|&b| b != 0));
    assert_eq!(
        terms[344..],
        tagged("DRGXC/SOLANA-EVM/OPEN/v1", &[&terms[..64], &prefix[188..220]])
    );
    let intent = tagged("DRGXC/TERMS/v1", &[terms]);
    let key = tagged("DRGXC/FILLKEY/v1", &[&intent, &terms[32..64]]);
    let vault = hex(&prefix[104..124]);
    let deployed = node.send(&fs::read(artifacts().join("DreggFiVault.init.bin")).unwrap(), None, 0);
    assert_eq!(deployed["contractAddress"].as_str().unwrap().to_lowercase(), vault);
    let init = selector("initialize(bytes32,address,address,bytes32,bytes32,uint64)");
    let args = [456, 789, 1, 2, 3600].map(word).concat();
    node.send(&[&init[..], &prefix[124..156], &args[..]].concat(), Some(&vault), 0);
    let code = fs::read(artifacts().join("DreggFiVault.bin")).unwrap();
    assert_eq!(raw(&node.rpc("eth_getCode", json!([vault, "latest"]))), code);
    let slot2 = node.rpc("eth_getStorageAt", json!([vault, "0x2", "latest"]));
    assert_eq!(raw(&slot2), terms[32..64]);
    let pending = node.rpc("eth_call", json!([{"to":vault,"data":"0x0be4f422"}, "latest"]));
    assert_eq!(number(&pending), 0);

    // Unrelated deposits. Read the frontier before the fill's insertion
    // can overwrite any row during a base-four carry.
    let deposit = selector("depositEth(bytes32,bytes32,bytes24)");
    for n in 1..=u128::from(position) {
        let call = [deposit.clone(), word(n), word(0), word(n << 64)].concat();
        node.send(&call, Some(&vault), n);
    }
    if position > 0 {
        node.send(&selector("commitRoot()"), Some(&vault), 0);
    }
    let mut siblings = Vec::new();
    for level in 0..16 {
        for child in 0..(position >> (2 * level)) & 3 {
            let slot = 30 + 3 * level + child; // DreggFiVaultHelpers.vSlotFrontierBase
            let value = node.rpc("eth_getStorageAt", json!([vault, quantity(slot.into()), "latest"]));
            siblings.extend(raw(&value));
        }
    }
    fs::create_dir_all(out).unwrap();
    let latest = number(&node.block("latest")["timestamp"]) as u64;
    assert!(latest < expiry, "no time left to fill this order");

    let checkpoint = || {
        let b = node.block("latest");
        let h = header(&b);
        assert_eq!(digest(&h).to_vec(), raw(&b["hash"]));
        let pin = [&raw(&b["hash"])[..], &prefix[96..124], &digest(&code)].concat();
        (b, h, pin)
    };
    let witness = |block: &Value, slot: &[u8]| {
        let proof = node.rpc("eth_getProof", json!([vault, [hex(slot)], block["number"]]));
        assert_eq!(raw(&proof["codeHash"]), digest(&code));
        let storage = &proof["storageProof"][0];
        let account: Vec<_> = proof["accountProof"].as_array().unwrap().iter().map(raw).collect();
        let path: Vec<_> = storage["proof"].as_array().unwrap().iter().map(raw).collect();
        (account, path, stored(&storage["value"]))
    };
    // Authenticated absence of a fill at the shared fill-key mapping.
    let empty_case = |name: &str, when: u64, expected: u128| {
        node.rpc("evm_setNextBlockTimestamp", json!([when]));
        node.rpc("evm_mine", json!([]));
        let (b, h, pin) = checkpoint();
        assert_eq!(number(&b["timestamp"]), u128::from(when));
        let (account, scope_path, scope) = witness(&b, &word(2));
        assert_eq!(scope, terms[32..64]);
        let (_, path, value) = witness(&b, &digest(&[&key[..], &word(103)].concat()));
        assert_eq!(value, word(expected));
        let bundle = rlp(&L(vec![
            B(b"DRGNAE01".to_vec()),
            B(prefix.to_vec()),
            B(h),
            list_of(&account),
            list_of(&scope_path),
            list_of(&path),
        ]));
        fs::write(out.join(format!("{name}-pin.bin")), &pin).unwrap();
        fs::write(out.join(format!("{name}.bin")), &bundle).unwrap();
    };

    // The solver uses its own funded account. Its nonces order the
    // intervening plain transfers without a mempool policy.
    let accounts = node.rpc("eth_accounts", json!([]));
    let (sender, peer) = (&accounts[1], accounts[2].as_str().unwrap().to_owned());
    let transfer = Call { to: peer, data: vec![], value: 1 };
    let fill = Call { to: vault.clone(), data: target_call(terms, &payout, minimum), value: delivery };
    let commit = Call { to: vault.clone(), data: selector("commitRoot()"), value: 0 };
    let mine = |calls: &[Call], keep: &[usize]| {
        let submitted = node.mine_ordered(sender, calls);
        let (block, header, pin) = checkpoint();
        let txs: Vec<_> = block["transactions"].as_array().unwrap().clone();
        assert!(submitted.keys().all(|id| txs.contains(&json!(id))));
        let receipts: Vec<_> =
            txs.iter().map(|id| node.rpc("eth_getTransactionReceipt", json!([id]))).collect();
        let proofs = receipt_proofs(&block, &receipts);
        let mut kept = BTreeMap::new();
        for (r, path) in receipts.into_iter().zip(proofs) {
            match submitted.get(r["transactionHash"].as_str().unwrap()) {
                Some(i) if keep.contains(i) => drop(kept.insert(*i, (r, path))),
                _ => {}
            }
        }
        Mined { block, header, pin, calls: kept }
    };

    node.rpc("evm_setAutomine", json!([false]));
    node.fork(|| {
        empty_case("at-expiry", expiry, 0);
        empty_case("empty", expiry + 1, 0);
    });
    // Leave the fork's future clock explicitly.
    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs();
    let timestamp = (latest + 1).max(now);
    assert!(timestamp <= expiry, "order expired before the solver could pay");
    node.rpc("evm_setNextBlockTimestamp", json!([timestamp]));
    let filled = mine(&[transfer.clone(), transfer.clone(), fill], &[2]);
    let (fr, fp) = &filled.calls[&2];
    node.rpc("evm_setNextBlockTimestamp", json!([timestamp + 12]));
    let published = mine(&[transfer, commit], &[1]);
    assert_eq!(published.block["parentHash"], filled.block["hash"]);
    let (cr, cp) = &published.calls[&1];
    let (fi, ci) = (number(&fr["transactionIndex"]), number(&cr["transactionIndex"]));
    let fill_time = number(&filled.block["timestamp"]);
    let publish_time = number(&published.block["timestamp"]);
    assert!(fill_time <= u128::from(expiry) && fill_time < publish_time);
    let event = &fr["logs"][1];
    assert_eq!(event["address"].as_str().unwrap().to_lowercase(), vault);
    let topics: Vec<_> = event["topics"].as_array().unwrap().iter().map(raw).collect();
    assert_eq!(topics[1..], [intent.to_vec(), key.to_vec(), terms[..32].to_vec()]);
    let data = raw(&event["data"]);
    assert_eq!(data[..64], [&payout[..], &word(delivery)].concat());
    assert_eq!(data[96..], word(fill_time));
    let export = [&prefix[..], &topics.concat(), &data].concat();
    assert_eq!(export.len(), 852);
    let (account, scope_path, scope) = witness(&published.block, &word(2));
    assert_eq!(scope, terms[32..64]);
    assert_eq!(number(&fr["logs"][0]["topics"][1]), u128::from(position));
    let root_event = cr["logs"].as_array().unwrap().last().unwrap();
    assert_eq!(number(&root_event["topics"][1]), u128::from(position) + 1);
    assert_eq!(number(&root_event["data"]), publish_time);
    let bundle = rlp(&L(vec![
        B(b"DRGFEV04".to_vec()),
        B(prefix.to_vec()),
        B(published.header.clone()),
        list_of(&account),
        list_of(&scope_path),
        B(filled.header.clone()),
        B(minimal(fi)),
        list_of(fp),
        B(minimal(ci)),
        list_of(cp),
        B(siblings),
    ]));
    fs::write(out.join("order.bin"), &export).unwrap();
    fs::write(out.join("pin.bin"), &published.pin).unwrap();
    fs::write(out.join("fill.bin"), &bundle).unwrap();
    let after = (u128::from(expiry).max(publish_time) + 1) as u64;
    node.fork(|| empty_case("already-filled", after, 1));
    node.rpc("evm_setAutomine", json!([true]));
    println!("DRGFEV04 fill {} {fi} publication {} {ci} bytes {}",
        filled.block["hash"], published.block["hash"], bundle.len());

    let pin = |name: &str| Checkpoint::decode(&fs::read(out.join(name)).unwrap()).unwrap();
    let checked = evidence::verify(&pin("pin.bin"), &bundle).unwrap();
    assert_eq!((checked.legacy.as_slice(), checked.index), (export.as_slice(), position));
    let absence = |name: &str| {
        evidence::verify_empty(&pin(&format!("{name}-pin.bin")), &fs::read(out.join(format!("{name}.bin"))).unwrap())
    };
    assert_eq!(absence("empty").unwrap().intent_id, intent);
    assert_eq!(absence("at-expiry").err(), Some("still fillable"));
    assert_eq!(absence("already-filled").err(), Some("filled key"));
}
