//! Unsigned S03 deployment plans for the Lean-linked programs, and the deployment record.
//!
//! `scripts/emit-pool5` writes one deployment's programs and `schedule.json` (chain id,
//! deployer, first nonce, root publication mode, whether ExitP follows, S03 key). [`plan`]
//! turns that directory into the unsigned CREATE sequence: the eleven S03 programs from the
//! first nonce, the bootstrap that creates and initializes the vault, then for ExitP the ten
//! ExitP programs. [`verify`] reads a chain after the deployment through `curl`, read-only
//! JSON-RPC methods only, and writes the record the wallet serves as `ethereum-deployment.json`.
use dsig_field::keccak::keccak256;
use serde_json::{Value, json};
use std::{
    env, fs,
    path::Path,
    process::{Command, Stdio},
};

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
pub type Address = [u8; 20];
pub type Hash = [u8; 32];

/// The S03 programs at nonces `first .. first + 10`; the router is the last.
pub const NAMES: [&str; 11] = [
    "ring",
    "transcript",
    "merkle",
    "fold",
    "constraints",
    "pcs",
    "regular",
    "book",
    "ordinary",
    "air",
    "router",
];

/// The ExitP programs at nonces `first + 12 .. first + 21`, after the bootstrap.
pub const EXIT_NAMES: [&str; 10] = [
    "exit_ring",
    "exit_transcript",
    "exit_merkle",
    "exit_fold",
    "exit_constraints",
    "exit_pcs",
    "exit_regular",
    "exit_book",
    "exit_ordinary",
    "exit_air",
];

/// `schedule.json`, written by the Lean emitter beside the programs it linked.
pub struct Schedule {
    pub chain: u64,
    pub deployer: Address,
    pub nonce: u8,
    pub atomic: bool,
    pub exit_p: bool,
}

pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8] = b"0123456789abcdef";
    let mut s = String::with_capacity(2 + 2 * bytes.len());
    s.push_str("0x");
    for &b in bytes {
        s.push(DIGITS[(b >> 4) as usize] as char);
        s.push(DIGITS[(b & 15) as usize] as char);
    }
    s
}

pub fn unhex(v: &Value) -> Result<Vec<u8>> {
    let s = v.as_str().and_then(|s| s.strip_prefix("0x")).ok_or("expected 0x hex")?;
    if s.len() % 2 != 0 {
        return Err("odd hex length".into());
    }
    Ok((0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16))
        .collect::<std::result::Result<_, _>>()?)
}

/// A JSON-RPC quantity such as `0x0` or `0xbc6a6a`.
pub fn quantity(v: &Value) -> Result<u64> {
    let s = v.as_str().and_then(|s| s.strip_prefix("0x")).ok_or("expected 0x quantity")?;
    Ok(u64::from_str_radix(s, 16)?)
}

pub fn selector(signature: &str) -> [u8; 4] {
    keccak256(signature.as_bytes())[..4].try_into().unwrap()
}

pub fn word(data: &[u8]) -> Hash {
    let mut out = [0; 32];
    out[32 - data.len()..].copy_from_slice(data);
    out
}

/// The CREATE address of `sender` at `nonce`, RLP([sender, nonce]) for a nonce below 128.
pub fn create(sender: Address, nonce: u8) -> Address {
    assert!(nonce < 128);
    let mut rlp = [0u8; 23];
    rlp[..2].copy_from_slice(&[0xd6, 0x94]);
    rlp[2..22].copy_from_slice(&sender);
    rlp[22] = if nonce == 0 { 0x80 } else { nonce };
    keccak256(&rlp)[12..].try_into().unwrap()
}

impl Schedule {
    pub fn read(dir: &Path) -> Result<Self> {
        let file = dir.join("schedule.json");
        let s: Value = serde_json::from_slice(
            &fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))?,
        )?;
        let chain = s["chainId"].as_u64().filter(|&c| c != 0).ok_or("schedule chainId")?;
        let deployer: Address = unhex(&s["deployer"])?
            .try_into()
            .map_err(|_| "schedule deployer")?;
        let nonce = s["nonce"].as_u64().filter(|&n| n + 21 < 128).ok_or("schedule nonce")? as u8;
        let atomic = s["atomicPublication"].as_bool().ok_or("schedule atomicPublication")?;
        let exit_p = s["exitP"].as_bool().ok_or("schedule exitP")?;
        if deployer == [0; 20] || (exit_p && !atomic) {
            return Err("invalid schedule".into());
        }
        // The key the Lean router and AIR were linked to must be the one this crate proves for.
        if unhex(&s["spendVkDigest"])? != crate::transfer_key() {
            return Err("the Lean S03 key differs from this crate's transfer key".into());
        }
        Ok(Self { chain, deployer, nonce, atomic, exit_p })
    }
}

fn module(dir: &Path, name: &str) -> Result<(Vec<u8>, Hash)> {
    let read = |ext| {
        let file = dir.join(format!("{name}.{ext}"));
        fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))
    };
    let init = read("bin")?;
    let runtime = read("runtime")?;
    if !(1..=24576).contains(&runtime.len()) {
        return Err(format!("{name}: invalid EIP-170 runtime size").into());
    }
    // Lean emits PUSH2 size, DUP1, PUSH2 11, PUSH0, CODECOPY, PUSH0, RETURN.
    let [hi, lo] = (runtime.len() as u16).to_be_bytes();
    let header = [0x61, hi, lo, 0x80, 0x61, 0, 11, 0x5f, 0x39, 0x5f, 0xf3];
    if init.strip_prefix(&header) != Some(runtime.as_slice()) {
        return Err(format!("{name}: Lean initcode does not return the supplied runtime").into());
    }
    Ok((init, keccak256(&runtime)))
}

fn constructor() -> Result<Vec<u8>> {
    // The contract uses an exact 0.8.30 pragma. Prefer Foundry's offline SVM
    // install, then try solc on PATH. Use no filesystem import callback.
    let solc = env::home_dir()
        .and_then(|home| {
            ["Library/Application Support/svm", ".svm"]
                .map(|dir| home.join(dir).join("0.8.30/solc-0.8.30"))
                .into_iter()
                .find(|path| path.is_file())
        })
        .unwrap_or_else(|| "solc".into());
    let source = include_str!("../../../evm/script/PaymentBootstrap.sol");
    let input = json!({
        "language": "Solidity",
        "sources": {"src/Experiment.sol": {"content": source}},
        "settings": {
            "viaIR": true, "evmVersion": "cancun",
            "optimizer": {"enabled": true, "runs": 10000},
            "outputSelection": {"*": {"PaymentBootstrap": ["evm.bytecode.object"]}}
        }
    });
    let mut compiler = Command::new(solc)
        .args(["--standard-json", "--no-import-callback"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("need offline solc 0.8.30: {e}"))?;
    serde_json::to_writer(compiler.stdin.take().unwrap(), &input)?;
    let output = compiler.wait_with_output()?;
    if !output.status.success() {
        return Err(format!("solc failed: {}", output.status).into());
    }
    let compiled: Value = serde_json::from_slice(&output.stdout)?;
    let code = compiled["contracts"]["src/Experiment.sol"]["PaymentBootstrap"]["evm"]["bytecode"]["object"]
        .as_str()
        .filter(|s| !s.is_empty() && s.is_ascii() && s.len() % 2 == 0)
        .ok_or_else(|| format!("PaymentBootstrap compilation failed: {}", compiled["errors"]))?;
    Ok((0..code.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&code[i..i + 2], 16))
        .collect::<std::result::Result<_, _>>()?)
}

/// The unsigned CREATE sequence and the pins of every deployed runtime.
pub fn plan(dir: &Path) -> Result<Value> {
    let at = Schedule::read(dir)?;
    let dependencies: [Address; 11] =
        std::array::from_fn(|i| create(at.deployer, at.nonce + i as u8));
    let bootstrap = create(at.deployer, at.nonce + NAMES.len() as u8);
    let vault = create(bootstrap, 1);
    let key = crate::transfer_key();
    let pool = keccak256(&[b"DreggFi/S03/payment/v1".as_slice(), &key].concat());
    let scope = dreggference_wire::pool5_joinsplit_evm::evm_pool_scope(at.chain, &vault, &pool);

    let (child, child_hash) = module(dir, "vault")?;
    // PaymentBootstrap(Plan,bytes): 27 static Plan words followed by one
    // offset word. The child's CREATE is performed by the constructor.
    let mut args = vec![word(&at.chain.to_be_bytes()), word(&vault), child_hash, pool, key];
    args.extend(dependencies.iter().map(|addr| word(addr)));
    let mut contracts = Vec::new();
    let mut txs = Vec::new();
    let pin = |name: &str, address: Address, hash: Hash| {
        json!({"name":name,"address":hex(&address),"runtimeHash":hex(&hash)})
    };
    let mut deploy = |name, address, hash, init: &[u8]| {
        let mut tx = pin(name, address, hash);
        contracts.push(tx.clone());
        tx["nonce"] = json!(at.nonce as usize + txs.len());
        tx["data"] = json!(hex(init));
        txs.push(tx);
    };
    for (name, address) in NAMES.into_iter().zip(dependencies) {
        let (init, hash) = module(dir, name)?;
        args.push(hash);
        deploy(name, address, hash, &init);
    }
    let offset = (args.len() + 1) * 32;
    args.push(word(&offset.to_be_bytes()));
    args.push(word(&child.len().to_be_bytes()));
    let mut init = constructor()?;
    init.extend_from_slice(args.as_flattened());
    init.extend_from_slice(&child);
    init.resize(init.len() + child.len().next_multiple_of(32) - child.len(), 0);
    if init.len() > 49152 {
        return Err("bootstrap exceeds EIP-3860 initcode limit".into());
    }
    deploy("bootstrap", bootstrap, keccak256(&[0x5f, 0x5f, 0xfd]), &init);
    if at.exit_p {
        for (i, name) in EXIT_NAMES.into_iter().enumerate() {
            let (init, hash) = module(dir, name)?;
            deploy(name, create(at.deployer, at.nonce + 12 + i as u8), hash, &init);
        }
    }
    contracts.push(pin("vault", vault, child_hash));
    let mut plan = json!({
        "chainId":at.chain, "deployer":hex(&at.deployer), "nonce":at.nonce,
        "rate":8, "profile":"DWWP3S03",
        "vault":hex(&vault), "verifier":hex(&dependencies[10]),
        "spendVkDigest":hex(&key), "scope":hex(&scope), "poolId":hex(&pool),
        "contracts":contracts, "txs":txs
    });
    if at.atomic {
        plan["atomicPublication"] = json!(true);
    }
    if at.exit_p {
        plan["exitP"] = json!(true);
    }
    Ok(plan)
}

/// Read-only JSON-RPC through curl. The crate carries no HTTP stack of its own.
pub fn rpc(url: &str, method: &str, params: Value) -> Result<Value> {
    const READ: [&str; 6] = [
        "eth_chainId",
        "eth_call",
        "eth_getBlockByNumber",
        "eth_getCode",
        "eth_getTransactionReceipt",
        "eth_getTransactionByHash",
    ];
    if !READ.contains(&method) {
        return Err(format!("{method} is not a read").into());
    }
    let body = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}).to_string();
    let out = Command::new("curl")
        .args(["-qfsS", "--retry", "2", "--max-time", "15", "--proto", "=http,https"])
        .args(["-H", "Content-Type: application/json", "-d", &body, "--url", url])
        .output()?;
    if !out.status.success() {
        return Err(format!("{method}: curl {}", out.status).into());
    }
    let mut reply: Value = serde_json::from_slice(&out.stdout)?;
    match reply.get_mut("result") {
        Some(result) => Ok(result.take()),
        None => Err(format!("{method} failed: {}", reply["error"]).into()),
    }
}

fn fail(what: &str) -> Box<dyn std::error::Error> {
    format!("{what} mismatch").into()
}

/// One planned CREATE, mined: its receipt and transaction as the plan has them.
fn mined(url: &str, plan: &Value, tx: &Value, hash: &str) -> Result<Value> {
    let receipt = rpc(url, "eth_getTransactionReceipt", json!([hash]))?;
    if receipt["transactionHash"] != json!(hash) || receipt["status"] != json!("0x1") {
        return Err(fail(&format!("{} receipt", tx["name"])));
    }
    if receipt["contractAddress"].as_str().map(str::to_lowercase) != tx["address"].as_str().map(String::from) {
        return Err(fail(&format!("{} address", tx["name"])));
    }
    let sent = rpc(url, "eth_getTransactionByHash", json!([hash]))?;
    let from = sent["from"].as_str().map(str::to_lowercase);
    if !sent["to"].is_null()
        || from.as_deref() != plan["deployer"].as_str()
        || sent["input"] != tx["data"]
        || quantity(&sent["value"])? != 0
        || quantity(&sent["nonce"])? != tx["nonce"].as_u64().ok_or("plan nonce")?
        || sent["blockHash"] != receipt["blockHash"]
    {
        return Err(fail(&format!("{} transaction", tx["name"])));
    }
    Ok(receipt)
}

/// Check the bootstrap (and for ExitP the last ExitP CREATE) and the state at their blocks,
/// then build the deployment record.
pub fn verify(plan: &Value, url: &str, bootstrap_tx: &str, exit_tx: Option<&str>) -> Result<Value> {
    let chain = plan["chainId"].as_u64().ok_or("plan chainId")?;
    if quantity(&rpc(url, "eth_chainId", json!([]))?)? != chain {
        return Err(fail("chain"));
    }
    let txs = plan["txs"].as_array().ok_or("plan has no transactions")?;
    let exit_p = plan["exitP"] == json!(true);
    if exit_p != exit_tx.is_some() || txs.len() != if exit_p { 22 } else { 12 } {
        return Err("the ExitP transaction is required exactly for an ExitP plan".into());
    }
    let receipt = mined(url, plan, &txs[11], bootstrap_tx)?;
    let block = receipt["blockNumber"].clone();
    let call = |to: &Value, data: &[u8]| rpc(url, "eth_call", json!([{"to":to,"data":hex(data)}, block]));
    let disabled = keccak256(b"DreggFi/S03/no-cross-chain-fill/v1");
    let bridge = unhex(&txs[11]["address"])?;
    let expected: [(&str, Hash); 8] = [
        ("MAX_LEAVES", word(&(1u64 << 32).to_be_bytes())),
        ("poolId", unhex(&plan["poolId"])?.try_into().map_err(|_| "poolId")?),
        ("poolScope", unhex(&plan["scope"])?.try_into().map_err(|_| "scope")?),
        ("proofVerifier", word(&unhex(&plan["verifier"])?)),
        ("spendVkDigest", unhex(&plan["spendVkDigest"])?.try_into().map_err(|_| "key")?),
        ("spineBridge", word(&bridge)),
        ("coreceiptFillVkDigest", disabled),
        ("finalityGracePeriod", [0; 32]),
    ];
    for (name, value) in expected {
        if unhex(&call(&plan["vault"], &selector(&format!("{name}()")))?)? != value {
            return Err(fail(name));
        }
    }
    // The ExitP programs come after the bootstrap. Read them at the last one's block.
    let exit_block = match exit_tx {
        Some(hash) => {
            let last = mined(url, plan, &txs[21], hash)?;
            if quantity(&last["blockNumber"])? < quantity(&block)? {
                return Err(fail("ExitP order"));
            }
            last["blockNumber"].clone()
        }
        None => block.clone(),
    };
    for pin in plan["contracts"].as_array().ok_or("plan contracts")? {
        let at = if pin["name"].as_str().is_some_and(|n| n.starts_with("exit_")) { &exit_block } else { &block };
        let code = unhex(&rpc(url, "eth_getCode", json!([pin["address"], at]))?)?;
        if json!(hex(&keccak256(&code))) != pin["runtimeHash"] {
            return Err(fail(pin["name"].as_str().unwrap_or("contract")));
        }
    }
    // The registered router must answer its receipt callback on this chain.
    let key: Hash = unhex(&plan["spendVkDigest"])?.try_into().map_err(|_| "key")?;
    let mut data = selector("verifyReceipt(bytes32,bytes32,bytes)").to_vec();
    data.extend([key, [0; 32], word(&96u64.to_be_bytes()), [0; 32]].as_flattened());
    if unhex(&call(&plan["verifier"], &data)?)? != [0; 32] {
        return Err(fail("receipt callback"));
    }
    let header = rpc(url, "eth_getBlockByNumber", json!([block, false]))?;
    if header["hash"] != receipt["blockHash"] {
        return Err(fail("deployment block"));
    }
    let mut record = plan.clone();
    let fields = record.as_object_mut().ok_or("plan object")?;
    fields.shift_remove("txs");
    fields.insert("deploymentBlock".into(), json!(quantity(&block)?));
    fields.insert("deploymentHash".into(), receipt["blockHash"].clone());
    fields.insert("deploymentTx".into(), json!(bootstrap_tx));
    if let Some(hash) = exit_tx {
        fields.insert("exitPTx".into(), json!(hash));
    }
    Ok(record)
}
