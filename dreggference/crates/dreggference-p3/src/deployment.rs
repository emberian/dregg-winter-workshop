//! Unsigned S03 deployment plans for the Lean-linked programs, and the deployment record.
//!
//! `scripts/emit-pool5` writes one deployment's programs and `schedule.json` (chain id,
//! deployer, first nonce, root publication mode, whether ExitP follows, S03 key). [`plan`]
//! turns that directory into the unsigned CREATE sequence: the eleven S03 programs from the
//! first nonce, the bootstrap that creates and initializes the vault, then for ExitP the ten
//! ExitP programs. [`verify`] reads a chain after the deployment through `curl`, read-only
//! JSON-RPC methods only, and writes the record the wallet serves as `ethereum-deployment.json`.
use dreggference_wire::service_offer::escrow_masked_code_hash;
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
        let key = crate::transfer_key();
        if unhex(&s["spendVkDigest"])? != key {
            return Err(format!(
                "the Lean S03 key {} differs from this crate's transfer key {}",
                s["spendVkDigest"],
                hex(&key)
            )
            .into());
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

/// Creation code of `contract` in `source`, compiled offline by solc 0.8.30 as `src/Experiment.sol`.
fn solidity(source: &str, contract: &str) -> Result<Vec<u8>> {
    Ok(compile(source, contract)?.0)
}

/// Creation code, deployed code (immutables zero) and the immutable byte ranges of `contract`.
fn compile(source: &str, contract: &str) -> Result<(Vec<u8>, Vec<u8>, Vec<(u32, u32)>)> {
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
    let input = json!({
        "language": "Solidity",
        "sources": {"src/Experiment.sol": {"content": source}},
        "settings": {
            "viaIR": true, "evmVersion": "cancun",
            "optimizer": {"enabled": true, "runs": 10000},
            "outputSelection": {"*": {contract: [
                "evm.bytecode.object", "evm.deployedBytecode.object",
                "evm.deployedBytecode.immutableReferences"]}}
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
    let evm = &compiled["contracts"]["src/Experiment.sol"][contract]["evm"];
    let object = |v: &Value| -> Result<Vec<u8>> {
        let code = v.as_str()
            .filter(|s| !s.is_empty() && s.is_ascii() && s.len() % 2 == 0)
            .ok_or_else(|| format!("{contract} compilation failed: {}", compiled["errors"]))?;
        Ok((0..code.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&code[i..i + 2], 16))
            .collect::<std::result::Result<_, _>>()?)
    };
    let mut ranges = Vec::new();
    for refs in evm["deployedBytecode"]["immutableReferences"].as_object().into_iter().flat_map(|m| m.values()) {
        for r in refs.as_array().ok_or("immutable references")? {
            let start = r["start"].as_u64().ok_or("immutable start")? as u32;
            let length = r["length"].as_u64().ok_or("immutable length")? as u32;
            ranges.push((start, length));
        }
    }
    ranges.sort();
    Ok((object(&evm["bytecode"]["object"])?, object(&evm["deployedBytecode"]["object"])?, ranges))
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
    let mut init = solidity(include_str!("../../../evm/script/PaymentBootstrap.sol"), "PaymentBootstrap")?;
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

/// POST a JSON body through curl on its standard input: a proof's calldata
/// exceeds Linux's 128 KiB limit on one command-line argument.
fn curl(args: &[&str], body: &str) -> Result<std::process::Output> {
    use std::io::Write;
    let mut child = Command::new("curl")
        .args(args)
        .args(["-H", "Content-Type: application/json", "--data-binary", "@-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child.stdin.take().ok_or("curl stdin")?.write_all(body.as_bytes())?;
    Ok(child.wait_with_output()?)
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
    let out = curl(
        &["-qfsS", "--retry", "2", "--max-time", "15", "--proto", "=http,https", "--url", url],
        &body,
    )?;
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

// ---------------------------------------------------------------------------
// The whole Ethereum set: the payment deployment above, then the Lean P12
// kernel and the InferenceLease escrow from the next two nonces.

const SERVICE_PINS: &str = include_str!("../../../web/src/flows/service-pins.json");

fn service_pin(name: &str) -> Result<Hash> {
    let pins: Value = serde_json::from_str(SERVICE_PINS)?;
    let raw = unhex(&json!(format!("0x{}", pins[name].as_str().ok_or("service pin")?)))?;
    Ok(raw.try_into().map_err(|_| format!("service pin {name}"))?)
}

/// A private Anvil on loopback with the given chain id. It takes no outside URL.
pub struct Anvil {
    child: std::process::Child,
    pub url: String,
}

impl Drop for Anvil {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Anvil {
    pub fn start(chain: u64) -> Result<Self> {
        let port = std::net::TcpListener::bind(("127.0.0.1", 0))?.local_addr()?.port();
        let child = Command::new("anvil")
            .args(["--host", "127.0.0.1", "--port", &port.to_string(), "--hardfork", "osaka"])
            .args(["--chain-id", &chain.to_string(), "--silent"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()
            .map_err(|e| format!("anvil: {e}"))?;
        let anvil = Self { child, url: format!("http://127.0.0.1:{port}") };
        let until = std::time::Instant::now() + std::time::Duration::from_secs(15);
        loop {
            if let Ok(id) = anvil.call("eth_chainId", json!([])) {
                if quantity(&id)? != chain {
                    return Err("Anvil chain id".into());
                }
                return Ok(anvil);
            }
            if std::time::Instant::now() > until {
                return Err("Anvil did not start".into());
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
    }

    pub fn call(&self, method: &str, params: Value) -> Result<Value> {
        let body = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}).to_string();
        let out = curl(&["-qfsS", "--max-time", "300", "--url", &self.url], &body)?;
        if !out.status.success() {
            return Err(format!("{method}: curl {}", out.status).into());
        }
        let mut reply: Value = serde_json::from_slice(&out.stdout)?;
        match reply.get_mut("result") {
            Some(result) => Ok(result.take()),
            None => Err(format!("{method}: {}", reply["error"]).into()),
        }
    }

    /// Send one transaction and return its mined receipt, whatever its status.
    pub fn send(&self, from: &Value, to: Option<&Value>, data: &[u8], value: u128) -> Result<Value> {
        let mut tx = json!({"from":from,"data":hex(data),"gas":"0x1000000","value":format!("0x{value:x}")});
        if let Some(to) = to {
            tx["to"] = to.clone();
        }
        let hash = self.call("eth_sendTransaction", json!([tx]))?;
        for _ in 0..500 {
            let receipt = self.call("eth_getTransactionReceipt", json!([hash]))?;
            if !receipt.is_null() {
                return Ok(receipt);
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        Err(format!("transaction {hash} not mined").into())
    }
}

/// Send every planned CREATE as the planned deployer from its planned nonce, in order. Each must
/// succeed at its planned address; a pinned runtime must match. Returns the receipts.
pub fn deploy(anvil: &Anvil, deployer: &Value, nonce: u64, txs: &[Value]) -> Result<Vec<Value>> {
    anvil.call("anvil_impersonateAccount", json!([deployer]))?;
    anvil.call("anvil_setBalance", json!([deployer, "0x56bc75e2d63100000"]))?;
    anvil.call("anvil_setNonce", json!([deployer, format!("0x{nonce:x}")]))?;
    let mut receipts = Vec::new();
    for tx in txs {
        let receipt = anvil.send(deployer, None, &unhex(&tx["data"])?, 0)?;
        if receipt["status"] != json!("0x1") || receipt["contractAddress"] != tx["address"] {
            return Err(format!("CREATE {} failed", tx["name"]).into());
        }
        if !tx["runtimeHash"].is_null() {
            let code = unhex(&anvil.call("eth_getCode", json!([tx["address"], "latest"]))?)?;
            if json!(hex(&keccak256(&code))) != tx["runtimeHash"] {
                return Err(fail(tx["name"].as_str().unwrap_or("contract")));
            }
        }
        receipts.push(receipt);
    }
    Ok(receipts)
}

/// One enrolled operator's escrow terms: the address that signs its vouchers, its Pool5 owner
/// root (the escrow's `workerOwner`) and its price in wei per tick.
#[derive(Clone, Debug)]
pub struct Operator {
    pub worker: Address,
    pub owner: Hash,
    pub price: u128,
}

/// The whole Ethereum deployment from one emitted ExitP directory: the 22 payment CREATEs, the
/// Lean P12 kernel, then one InferenceLease escrow per operator, all sharing that kernel and the
/// model the service pins name. It is rehearsed on a private Anvil with the plan's chain id,
/// which fixes each escrow's runtime hash, checks it against solc's deployed object with the
/// immutables masked, and measures the gas of every CREATE. Nothing is signed.
pub fn plan_ethereum(dir: &Path, operators: &[Operator]) -> Result<Value> {
    let at = Schedule::read(dir)?;
    let n = operators.len();
    if !at.exit_p || n == 0 || at.nonce as usize + 22 + n >= 128 {
        return Err("need an ExitP schedule and 1 or more operators within nonce 127".into());
    }
    for o in operators {
        if o.worker == at.deployer || o.worker == [0; 20] || o.owner == [0; 32] || o.price == 0 {
            return Err("each operator needs a nonzero worker apart from the deployer, an owner and a price".into());
        }
    }
    let payment = plan(dir)?;
    let (kernel, kernel_hash) = module(dir, "p12")?;
    let p12 = create(at.deployer, at.nonce + 22);
    let model = service_pin("model_sha256")?;
    let (creation, deployed, ranges) =
        compile(include_str!("../../../evm/script/InferenceLease.sol"), "InferenceLease")?;
    let masked = escrow_masked_code_hash(&deployed, &ranges).ok_or("immutable ranges")?;
    if masked != keccak256(&deployed) {
        return Err("solc left immutable bytes in the deployed object".into());
    }
    let mut txs = payment["txs"].as_array().ok_or("payment txs")?.clone();
    let tx = |name: &str, address: Address, hash: Value, nonce: u8, data: &[u8]| {
        json!({"name":name,"address":hex(&address),"runtimeHash":hash,"nonce":nonce,"data":hex(data)})
    };
    txs.push(tx("p12", p12, json!(hex(&kernel_hash)), at.nonce + 22, &kernel));
    let mut escrows = Vec::new();
    for (i, o) in operators.iter().enumerate() {
        let nonce = at.nonce + 23 + i as u8;
        let escrow = create(at.deployer, nonce);
        let mut init = creation.clone();
        for arg in [word(&p12), word(&o.worker), o.owner, model, word(&o.price.to_be_bytes())] {
            init.extend_from_slice(&arg);
        }
        txs.push(tx(&format!("escrow{i}"), escrow, Value::Null, nonce, &init));
        escrows.push(escrow);
    }

    let anvil = Anvil::start(at.chain)?;
    let receipts = deploy(&anvil, &payment["deployer"], at.nonce as u64, &txs)?;
    let mut operator_pins = Vec::new();
    for (i, (o, escrow)) in operators.iter().zip(&escrows).enumerate() {
        let code = unhex(&anvil.call("eth_getCode", json!([hex(escrow), "latest"]))?)?;
        if escrow_masked_code_hash(&code, &ranges) != Some(masked) {
            return Err(format!("escrow {i} differs from solc's deployed object outside its immutables").into());
        }
        let runtime = hex(&keccak256(&code));
        txs[23 + i]["runtimeHash"] = json!(runtime);
        operator_pins.push(json!({
            "escrow":hex(escrow), "worker":hex(&o.worker), "workerOwner":hex(&o.owner),
            "weiPerTick":o.price.to_string(), "runtimeHash":runtime}));
    }
    let mut total = 0u64;
    for (tx, receipt) in txs.iter_mut().zip(&receipts) {
        let used = quantity(&receipt["gasUsed"])?;
        tx["gasUsed"] = json!(used);
        total += used;
    }
    let mut payment = payment;
    payment["txs"] = json!(txs[..22]);
    let first = &operator_pins[0];
    let mut contracts = vec![json!({"name":"p12","address":hex(&p12),"runtimeHash":hex(&kernel_hash)})];
    for (i, pin) in operator_pins.iter().enumerate() {
        contracts.push(json!({"name":format!("escrow{i}"),"address":pin["escrow"],"runtimeHash":pin["runtimeHash"]}));
    }
    let inference = json!({
        "chainId":at.chain, "deployer":hex(&at.deployer), "nonce":at.nonce as u64 + 22,
        "worker":first["worker"], "workerOwner":first["workerOwner"], "weiPerTick":first["weiPerTick"],
        "modelSha256":hex(&model), "p12":hex(&p12), "escrow":first["escrow"],
        "escrowCode":{"maskedRuntimeHash":hex(&masked),
            "immutables":ranges.iter().map(|&(s, l)| json!([s, l])).collect::<Vec<_>>()},
        "operators":operator_pins, "contracts":contracts,
        "txs": txs[22..]
    });
    Ok(json!({
        "chainId":at.chain, "deployer":hex(&at.deployer), "nonce":at.nonce,
        "ethereum":payment, "inference":inference, "anvilGas":total
    }))
}

/// Check the last escrow CREATE against the plan, the kernel and every escrow runtime and
/// every escrow's five terms at its block, then write the inference record.
pub fn verify_inference(plan: &Value, url: &str, escrow_tx: &str) -> Result<Value> {
    let txs = plan["txs"].as_array().ok_or("inference txs")?;
    let operators = plan["operators"].as_array().ok_or("plan operators")?;
    let chain = plan["chainId"].as_u64().ok_or("plan chainId")?;
    if quantity(&rpc(url, "eth_chainId", json!([]))?)? != chain || txs.len() != 1 + operators.len() {
        return Err(fail("chain"));
    }
    let receipt = mined(url, plan, txs.last().ok_or("inference txs")?, escrow_tx)?;
    let block = receipt["blockNumber"].clone();
    for pin in plan["contracts"].as_array().ok_or("plan contracts")? {
        let code = unhex(&rpc(url, "eth_getCode", json!([pin["address"], block]))?)?;
        if json!(hex(&keccak256(&code))) != pin["runtimeHash"] {
            return Err(fail(pin["name"].as_str().unwrap_or("contract")));
        }
    }
    for o in operators {
        for name in ["worker", "workerOwner", "weiPerTick", "p12", "modelSha256"] {
            let expected = match name {
                "weiPerTick" => word(&o[name].as_str().ok_or("price")?.parse::<u128>()?.to_be_bytes()),
                "p12" | "modelSha256" => word(&unhex(&plan[name])?),
                _ => word(&unhex(&o[name])?),
            };
            let call = json!({"to":o["escrow"],"data":hex(&selector(&format!("{name}()")))});
            if unhex(&rpc(url, "eth_call", json!([call, block]))?)? != expected {
                return Err(fail(name));
            }
        }
    }
    if rpc(url, "eth_getBlockByNumber", json!([block, false]))?["hash"] != receipt["blockHash"] {
        return Err(fail("escrow block"));
    }
    let mut record = serde_json::Map::new();
    record.insert("deploymentTx".into(), json!(escrow_tx));
    record.insert("deploymentBlock".into(), json!(quantity(&block)?));
    record.insert("deploymentHash".into(), receipt["blockHash"].clone());
    for (k, v) in plan.as_object().ok_or("plan object")? {
        if k != "txs" {
            record.insert(k.clone(), v.clone());
        }
    }
    Ok(Value::Object(record))
}

/// Both records of a deployed `plan_ethereum` plan, and the `ethereum` section of a network
/// description (`dreggfi-network/1`) that names them.
pub fn verify_ethereum(
    plan: &Value,
    url: &str,
    bootstrap_tx: &str,
    exit_tx: &str,
    escrow_tx: &str,
) -> Result<(Value, Value, Value)> {
    let payment = verify(&plan["ethereum"], url, bootstrap_tx, Some(exit_tx))?;
    let inference = verify_inference(&plan["inference"], url, escrow_tx)?;
    let chain = plan["chainId"].as_u64().ok_or("plan chainId")?;
    let header = rpc(url, "eth_getBlockByNumber", json!([format!("0x{:x}", payment["deploymentBlock"].as_u64().ok_or("block")?), false]))?;
    let created = iso8601(quantity(&header["timestamp"])?);
    let section = json!({
        "chain_id": chain,
        "name": if chain == 11155111 { "sepolia".to_string() } else { format!("chain-{chain}") },
        "vault": payment["vault"], "verifier": payment["verifier"],
        "inference_escrow": inference["escrow"], "deployment_block": payment["deploymentBlock"],
        "created": created
    });
    Ok((payment, inference, section))
}

/// UTC `YYYY-MM-DDTHH:MM:SSZ` for a Unix time (proleptic Gregorian, days from civil).
pub fn iso8601(unix: u64) -> String {
    let (days, secs) = (unix / 86400, unix % 86400);
    let z = days as i64 + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z", secs / 3600, secs / 60 % 60, secs % 60)
}
