//! Unsigned S03 deployment plans for the Lean-linked modules, and the deployment record.
//!
//! `pool5-plan <modules-dir> <fresh-plan.json>`: the atomic local schedule on chain 31337
//! (modules from `EmitPool5.lean s03`). No RPC or signing.
//! `pool5-plan --sepolia <modules-dir> <fresh-plan.json>`: the published Sepolia schedule
//! (modules from `EmitPool5.lean s03-sepolia`).
//! `pool5-plan verify <plan.json> <rpc-url> <bootstrap-tx> <fresh-record.json>`: read the
//! chain at the bootstrap receipt's block through `curl`, check the creation transaction, every
//! runtime hash, the vault configuration and the router callback, then write the record the
//! wallet serves as `ethereum-deployment.json`. Read-only JSON-RPC methods only.
use dsig_field::keccak::keccak256;
use serde_json::{Value, json};
use std::{
    env, fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Address = [u8; 20];
type Hash = [u8; 32];

/// One deployment schedule. It must agree with the Lean linker that emitted the modules
/// (`P3LocalLink.link` or `P3LocalLink.linkSepolia`); the router hash pins that agreement.
struct Schedule {
    chain: u64,
    deployer: Address,
    nonce: u8,
    router: &'static str,
    atomic: bool,
}

const LOCAL: Schedule = Schedule {
    chain: 31337,
    deployer: [
        0xf3, 0x9f, 0xd6, 0xe5, 0x1a, 0xad, 0x88, 0xf6, 0xf4, 0xce, 0x6a, 0xb8, 0x82, 0x72, 0x79,
        0xcf, 0xff, 0xb9, 0x22, 0x66,
    ],
    nonce: 0,
    // NativePayment.atomicDelivery linked to this chain's vault, AIR, PCS and S03 key.
    router: "0xb49621da668ffc34f63c8db4876222096e50c8bd5dbb13b112330c6552ed3fda",
    atomic: true,
};

const SEPOLIA: Schedule = Schedule {
    chain: 11155111,
    deployer: [
        0xcf, 0xfa, 0x81, 0xf7, 0x54, 0x1b, 0xb9, 0xc9, 0x2e, 0xea, 0x50, 0x74, 0xbb, 0xb8, 0x58,
        0xbb, 0xc0, 0xfc, 0x55, 0x00,
    ],
    nonce: 4,
    // NativePayment.sepoliaDelivery, as recorded in web/public/ethereum-deployment.json.
    router: "0xc19b3d765c22072a2886039c468c77329d629e98e20ad89813dc0432b69d3b3c",
    atomic: false,
};
const NAMES: [&str; 11] = [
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

fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8] = b"0123456789abcdef";
    let mut s = String::with_capacity(2 + 2 * bytes.len());
    s.push_str("0x");
    for &b in bytes {
        s.push(DIGITS[(b >> 4) as usize] as char);
        s.push(DIGITS[(b & 15) as usize] as char);
    }
    s
}

fn create(sender: Address, nonce: u8) -> Address {
    // RLP([sender, nonce]) for the small nonces in this fixed deployment.
    assert!(nonce < 128);
    let mut rlp = [0u8; 23];
    rlp[..2].copy_from_slice(&[0xd6, 0x94]);
    rlp[2..22].copy_from_slice(&sender);
    rlp[22] = if nonce == 0 { 0x80 } else { nonce };
    keccak256(&rlp)[12..].try_into().unwrap()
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
    let source = include_str!("../../../../evm/script/PaymentBootstrap.sol");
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
        .as_str().filter(|s| !s.is_empty() && s.is_ascii() && s.len() % 2 == 0)
        .ok_or_else(|| format!("PaymentBootstrap compilation failed: {}", compiled["errors"]))?;
    Ok((0..code.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&code[i..i + 2], 16))
        .collect::<std::result::Result<_, _>>()?)
}

fn word(data: &[u8]) -> Hash {
    let mut out = [0; 32];
    out[32 - data.len()..].copy_from_slice(data);
    out
}

fn plan(dir: &Path, at: &Schedule) -> Result<Value> {
    let dependencies: [Address; 11] = std::array::from_fn(|i| create(at.deployer, at.nonce + i as u8));
    let bootstrap = create(at.deployer, at.nonce + NAMES.len() as u8);
    let vault = create(bootstrap, 1);
    let key = dreggference_p3::transfer_key();
    let pool = keccak256(&[b"DreggFi/S03/payment/v1".as_slice(), &key].concat());
    let scope = keccak256(
        &[
            b"DRGPOOL5/EVM/SCOPE/v1".as_slice(),
            &at.chain.to_be_bytes(),
            &vault,
            &pool,
        ]
        .concat(),
    );

    let (child, child_hash) = module(dir, "vault")?;
    // PaymentBootstrap(Plan,bytes): 27 static Plan words followed by one
    // offset word. The child's CREATE is performed by the constructor.
    let mut args = vec![
        word(&at.chain.to_be_bytes()),
        word(&vault),
        child_hash,
        pool,
        key,
    ];
    args.extend(dependencies.iter().map(|addr| word(addr)));
    let mut contracts = Vec::new();
    let mut txs = Vec::new();
    let pin = |name: &str, address: Address, hash: Hash| json!({"name":name,"address":hex(&address),"runtimeHash":hex(&hash)});
    let mut deploy = |name, address, hash, init: &[u8]| {
        let mut tx = pin(name, address, hash);
        contracts.push(tx.clone());
        tx["nonce"] = json!(at.nonce as usize + txs.len());
        tx["data"] = json!(hex(init));
        txs.push(tx);
    };
    for (name, address) in NAMES.into_iter().zip(dependencies) {
        let (init, hash) = module(dir, name)?;
        if name == "router" && hex(&hash) != at.router {
            return Err(format!("router {} does not match chain {}'s Lean link", hex(&hash), at.chain).into());
        }
        args.push(hash);
        deploy(name, address, hash, &init);
    }
    let offset = (args.len() + 1) * 32;
    args.push(word(&offset.to_be_bytes()));
    args.push(word(&child.len().to_be_bytes()));
    let mut init = constructor()?;
    init.extend_from_slice(args.as_flattened());
    init.extend_from_slice(&child);
    init.resize(
        init.len() + child.len().next_multiple_of(32) - child.len(),
        0,
    );
    if init.len() > 49152 {
        return Err("bootstrap exceeds EIP-3860 initcode limit".into());
    }
    deploy(
        "bootstrap",
        bootstrap,
        keccak256(&[0x5f, 0x5f, 0xfd]),
        &init,
    );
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
    Ok(plan)
}

/// Read-only JSON-RPC through curl. The binary carries no HTTP stack of its own.
fn rpc(url: &str, method: &str, params: Value) -> Result<Value> {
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

fn unhex(v: &Value) -> Result<Vec<u8>> {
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
fn quantity(v: &Value) -> Result<u64> {
    let s = v.as_str().and_then(|s| s.strip_prefix("0x")).ok_or("expected 0x quantity")?;
    Ok(u64::from_str_radix(s, 16)?)
}

fn selector(signature: &str) -> [u8; 4] {
    keccak256(signature.as_bytes())[..4].try_into().unwrap()
}

/// Check the bootstrap receipt and the state at its block, then build the deployment record.
fn verify(plan: &Value, url: &str, tx_hash: &str) -> Result<Value> {
    let fail = |what: &str| -> Box<dyn std::error::Error> { format!("{what} mismatch").into() };
    let chain = plan["chainId"].as_u64().ok_or("plan chainId")?;
    if quantity(&rpc(url, "eth_chainId", json!([]))?)? != chain {
        return Err(fail("chain"));
    }
    let receipt = rpc(url, "eth_getTransactionReceipt", json!([tx_hash]))?;
    let last = plan["txs"].as_array().and_then(|t| t.last()).ok_or("plan has no transactions")?;
    if receipt["transactionHash"] != json!(tx_hash) || receipt["status"] != json!("0x1") {
        return Err(fail("bootstrap receipt"));
    }
    if receipt["contractAddress"].as_str().map(str::to_lowercase) != last["address"].as_str().map(String::from) {
        return Err(fail("bootstrap address"));
    }
    let tx = rpc(url, "eth_getTransactionByHash", json!([tx_hash]))?;
    let from = tx["from"].as_str().map(str::to_lowercase);
    if !tx["to"].is_null()
        || from.as_deref() != plan["deployer"].as_str()
        || tx["input"] != last["data"]
        || quantity(&tx["value"])? != 0
        || quantity(&tx["nonce"])? != last["nonce"].as_u64().ok_or("plan nonce")?
        || tx["blockHash"] != receipt["blockHash"]
    {
        return Err(fail("deployment transaction"));
    }
    let block = receipt["blockNumber"].clone();
    let call = |to: &Value, data: &[u8]| rpc(url, "eth_call", json!([{"to":to,"data":hex(data)}, block]));
    let disabled = keccak256(b"DreggFi/S03/no-cross-chain-fill/v1");
    let bridge = unhex(&last["address"])?;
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
    for pin in plan["contracts"].as_array().ok_or("plan contracts")? {
        let code = unhex(&rpc(url, "eth_getCode", json!([pin["address"], block]))?)?;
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
    fields.insert("deploymentTx".into(), json!(tx_hash));
    Ok(record)
}

fn main() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let args = args.iter().map(String::as_str).collect::<Vec<_>>();
    let (value, output) = match args.as_slice() {
        [dir, output] => (plan(Path::new(dir), &LOCAL)?, *output),
        ["--sepolia", dir, output] => (plan(Path::new(dir), &SEPOLIA)?, *output),
        ["verify", plan, url, tx, output] => {
            let plan: Value = serde_json::from_slice(&fs::read(plan)?)?;
            let tx = tx.to_lowercase();
            if tx.len() != 66 || !tx.starts_with("0x") || unhex(&json!(tx)).is_err() {
                return Err("bad bootstrap transaction hash".into());
            }
            (verify(&plan, url, &tx)?, *output)
        }
        _ => {
            return Err("usage: pool5-plan [--sepolia] <modules-dir> <fresh-plan.json>\n       \
                        pool5-plan verify <plan.json> <rpc-url> <bootstrap-tx> <fresh-record.json>"
                .into());
        }
    };
    let mut bytes = serde_json::to_vec_pretty(&value)?;
    bytes.push(b'\n');
    fs::File::create_new(output)?.write_all(&bytes)?;
    Ok(())
}
