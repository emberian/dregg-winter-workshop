//! Unsigned local Osaka plan for a fresh Anvil chain and the Lean S03 modules.
//! Usage: pool5-plan <modules-dir> <fresh-plan.json>. No RPC or signing.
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

const CHAIN: u64 = 31337;
const DEPLOYER: Address = [
    0xf3, 0x9f, 0xd6, 0xe5, 0x1a, 0xad, 0x88, 0xf6, 0xf4, 0xce, 0x6a, 0xb8, 0x82, 0x72, 0x79, 0xcf,
    0xff, 0xb9, 0x22, 0x66,
];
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
// NativePayment.atomicDelivery linked to this chain's vault, AIR, PCS and S03 key.
const ATOMIC_ROUTER: &str = "0xb49621da668ffc34f63c8db4876222096e50c8bd5dbb13b112330c6552ed3fda";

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

fn plan(dir: &Path) -> Result<Value> {
    let dependencies: [Address; 11] = std::array::from_fn(|i| create(DEPLOYER, i as u8));
    let bootstrap = create(DEPLOYER, NAMES.len() as u8);
    let vault = create(bootstrap, 1);
    let key = dreggference_p3::transfer_key();
    let pool = keccak256(&[b"DreggFi/S03/payment/v1".as_slice(), &key].concat());
    let scope = keccak256(
        &[
            b"DRGPOOL5/EVM/SCOPE/v1".as_slice(),
            &CHAIN.to_be_bytes(),
            &vault,
            &pool,
        ]
        .concat(),
    );

    let (child, child_hash) = module(dir, "vault")?;
    // PaymentBootstrap(Plan,bytes): 27 static Plan words followed by one
    // offset word. The child's CREATE is performed by the constructor.
    let mut args = vec![
        word(&CHAIN.to_be_bytes()),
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
        tx["nonce"] = json!(txs.len());
        tx["data"] = json!(hex(init));
        txs.push(tx);
    };
    for (name, address) in NAMES.into_iter().zip(dependencies) {
        let (init, hash) = module(dir, name)?;
        if name == "router" && hex(&hash) != ATOMIC_ROUTER {
            return Err("expected the atomic local S03 rate-8 router".into());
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
    Ok(json!({
        "chainId":CHAIN, "deployer":hex(&DEPLOYER), "nonce":0,
        "profile":"DWWP3S03", "rate":8, "atomicPublication":true,
        "vault":hex(&vault), "verifier":hex(&dependencies[10]),
        "spendVkDigest":hex(&key), "poolId":hex(&pool), "scope":hex(&scope),
        "contracts":contracts, "txs":txs
    }))
}

fn main() -> Result<()> {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    let [dir, output] = args.as_slice() else {
        return Err("usage: pool5-plan <modules-dir> <fresh-plan.json>".into());
    };
    let bytes = serde_json::to_vec_pretty(&plan(Path::new(dir))?)?;
    fs::File::create_new(output)?.write_all(&bytes)?;
    Ok(())
}
