//! Deploy the planned CREATE sequence of each emitted ExitP directory on a fresh Anvil with the
//! directory's chain id, impersonating its deployer from its first nonce; verify the deployment
//! record; deposit one ETH note; withdraw it in full with a native ExitP proof.
//!
//! The directories are `POOL5_EXITP_MODULES=<dir>[:<dir>...]`, each from
//! `scripts/emit-pool5 exitp CHAIN DEPLOYER NONCE DIR`; without it the test runs the Lake
//! executable `emit-pool5` (built by `lake build emit-pool5` in `dreggference/lean`) for chain
//! 31337 from Anvil's first account at nonce 0 and for chain 11155111 from the Sepolia deployer
//! at nonce 26. Needs `anvil` and offline solc 0.8.30.
use dreggference_p3::{
    EvmNote, Input, Witness,
    deployment::{self, Schedule, hex, quantity, selector, unhex, word},
    exit_evm_body, prove_exit, verify_exit,
};
use dreggference_wire::{
    pool5::{pool5_nullifier, pool5_owner_root, pool5_pk_prf},
    pool5_joinsplit_evm::evm_paths_at,
};
use dsig_field::keccak::keccak256;
use serde_json::{Value, json};
use std::{
    net::TcpListener,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread::sleep,
    time::{Duration, Instant},
};

struct Anvil {
    child: Child,
    url: String,
}

impl Drop for Anvil {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Anvil {
    fn start(chain: u64) -> Self {
        let port = TcpListener::bind(("127.0.0.1", 0)).unwrap().local_addr().unwrap().port();
        let child = Command::new("anvil")
            .args(["--host", "127.0.0.1", "--port", &port.to_string(), "--hardfork", "osaka"])
            .args(["--chain-id", &chain.to_string(), "--silent"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .spawn()
            .expect("anvil on PATH");
        let anvil = Self { child, url: format!("http://127.0.0.1:{port}") };
        let until = Instant::now() + Duration::from_secs(15);
        loop {
            if let Ok(id) = anvil.try_call("eth_chainId", json!([])) {
                assert_eq!(quantity(&id).unwrap(), chain);
                return anvil;
            }
            assert!(Instant::now() < until, "Anvil did not start");
            sleep(Duration::from_millis(50));
        }
    }

    fn try_call(&self, method: &str, params: Value) -> Result<Value, String> {
        let body = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}).to_string();
        let out = Command::new("curl")
            .args(["-qfsS", "--max-time", "120", "-H", "Content-Type: application/json"])
            .args(["-d", &body, "--url", &self.url])
            .output()
            .map_err(|e| e.to_string())?;
        if !out.status.success() {
            return Err(format!("{method}: curl {}", out.status));
        }
        let mut reply: Value = serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
        match reply.get_mut("result") {
            Some(result) => Ok(result.take()),
            None => Err(format!("{method}: {}", reply["error"])),
        }
    }

    fn call(&self, method: &str, params: Value) -> Value {
        self.try_call(method, params).unwrap()
    }

    /// Send and mine one transaction; returns the receipt.
    fn send(&self, from: &Value, to: Option<&Value>, data: &[u8], value: u128) -> Value {
        let mut tx = json!({"from":from,"data":hex(data),"gas":"0x1000000","value":format!("0x{value:x}")});
        if let Some(to) = to {
            tx["to"] = to.clone();
        }
        let hash = self.call("eth_sendTransaction", json!([tx]));
        for _ in 0..200 {
            let receipt = self.call("eth_getTransactionReceipt", json!([hash]));
            if !receipt.is_null() {
                return receipt;
            }
            sleep(Duration::from_millis(20));
        }
        panic!("transaction {hash} not mined");
    }

    fn view(&self, to: &Value, signature: &str, arg: &[u8]) -> Vec<u8> {
        let data = [selector(signature).as_slice(), arg].concat();
        unhex(&self.call("eth_call", json!([{"to":to,"data":hex(&data)}, "latest"]))).unwrap()
    }

    fn balance(&self, address: &[u8; 20]) -> u128 {
        quantity(&self.call("eth_getBalance", json!([hex(address), "latest"]))).unwrap() as u128
    }
}

/// `exitPrivate(bytes statement, bytes proof)`.
fn exit_call(statement: &[u8], body: &[u8]) -> Vec<u8> {
    let padded = |b: &[u8]| {
        let mut v = word(&(b.len() as u64).to_be_bytes()).to_vec();
        v.extend_from_slice(b);
        v.resize(32 + b.len().next_multiple_of(32), 0);
        v
    };
    let (a, b) = (padded(statement), padded(body));
    let mut data = selector("exitPrivate(bytes,bytes)").to_vec();
    data.extend(word(&64u64.to_be_bytes()));
    data.extend(word(&((64 + a.len()) as u64).to_be_bytes()));
    data.extend(a);
    data.extend(b);
    data
}

fn deposit_then_exit(dir: &Path) {
    let schedule = Schedule::read(dir).unwrap();
    assert!(schedule.exit_p && schedule.atomic, "{}: not an ExitP schedule", dir.display());
    let plan = deployment::plan(dir).unwrap();
    let chain = schedule.chain;
    let node = Anvil::start(chain);

    // The planned deployer from its planned nonce, as the owner will sign it.
    let deployer = plan["deployer"].clone();
    node.call("anvil_impersonateAccount", json!([deployer]));
    node.call("anvil_setBalance", json!([deployer, "0x56bc75e2d63100000"]));
    node.call("anvil_setNonce", json!([deployer, format!("0x{:x}", schedule.nonce)]));
    let mut hashes = Vec::new();
    for tx in plan["txs"].as_array().unwrap() {
        let receipt = node.send(&deployer, None, &unhex(&tx["data"]).unwrap(), 0);
        assert_eq!(receipt["status"], "0x1", "CREATE {}", tx["name"]);
        assert_eq!(receipt["contractAddress"], tx["address"], "CREATE {}", tx["name"]);
        hashes.push(receipt["transactionHash"].as_str().unwrap().to_owned());
    }
    let record = deployment::verify(&plan, &node.url, &hashes[11], Some(&hashes[21])).unwrap();
    assert_eq!(record["chainId"], json!(chain));
    assert_eq!(record["exitP"], json!(true));
    let (vault, router) = (&plan["vault"], &plan["verifier"]);

    // One standard ETH note for a test credential.
    let accounts = node.call("eth_accounts", json!([]));
    let sk = [7u8; 32];
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &[0; 32]);
    let amount = 1_000_000_007u128;
    let note = EvmNote::standard([0; 32], amount, owner, [9; 24]);
    let mut data = selector("depositEthAndCommit(bytes32,bytes32,bytes24)").to_vec();
    data.extend(owner);
    data.extend([0; 32]);
    data.extend([9; 24]);
    data.extend([0; 8]);
    assert_eq!(node.send(&accounts[1], Some(vault), &data, amount)["status"], "0x1");

    let (root, paths) = evm_paths_at(&[note.commitment()], &[0, 0]).unwrap();
    assert_eq!(node.view(vault, "currentRoot()", &[]), root);
    let scope: [u8; 32] = unhex(&plan["scope"]).unwrap().try_into().unwrap();
    assert_eq!(node.view(vault, "poolScope()", &[]), scope);
    let recipient = [0x5a; 20];
    let input = |note: EvmNote, path| Input {
        is_dummy: note.amount == 0,
        sk_spend: sk,
        guardian_policy_root: [0; 32],
        note,
        leaf_idx: 0,
        path,
    };
    let [real, dummy] = <[_; 2]>::try_from(paths).unwrap();
    let exit = Witness {
        depth: 16,
        pool_scope: scope,
        pool_root: root,
        tx_asset: [0; 32],
        inputs: [input(note, real), input(EvmNote::standard([0; 32], 0, owner, [10; 24]), dummy)],
        outputs: [EvmNote::standard([0; 32], 0, [0; 32], [0; 24]); 3],
        pub_out: amount,
        recipient,
        memo_hash: keccak256(&[]),
    };
    let (statement, proof) = prove_exit(&exit, [chain as u8; 32]).unwrap();
    verify_exit(&statement, &proof).unwrap();
    let body = exit_evm_body(&statement, &proof).unwrap();
    let call = exit_call(&statement.fields().concat(), &body);

    // The router is linked for this chain id only: on another id the same call reverts.
    let other = if chain == 31337 { 11155111u64 } else { 31337 };
    node.call("anvil_setChainId", json!([other]));
    assert_eq!(node.send(&accounts[2], Some(router), &call, 0)["status"], "0x0");
    assert_eq!(node.balance(&recipient), 0);
    node.call("anvil_setChainId", json!([chain]));

    let receipt = node.send(&accounts[2], Some(router), &call, 0);
    assert_eq!(receipt["status"], "0x1", "ExitP withdrawal on chain {chain}");
    assert_eq!(node.balance(&recipient), amount);
    let nf = pool5_nullifier(&sk, &note.commitment(), 0, &scope);
    assert_eq!(statement.nf0, nf);
    assert_eq!(node.view(vault, "nullifiers(bytes32)", &nf), word(&[1]));
    assert_eq!(node.view(vault, "vaultLiability(bytes32)", &[0; 32]), [0; 32]);
    // The note is spent: the same call does not pay again.
    assert_eq!(node.send(&accounts[2], Some(router), &call, 0)["status"], "0x0");
    assert_eq!(node.balance(&recipient), amount);
    eprintln!(
        "chain {chain}: deposit and ExitP withdrawal of {amount} wei, {} gas, record vault {}",
        quantity(&receipt["gasUsed"]).unwrap(),
        record["vault"]
    );
}

/// Emit one ExitP schedule with the Lake executable into a fresh directory under `root`.
fn emit(root: &Path, chain: u64, deployer: &str, nonce: u8) -> PathBuf {
    let exe = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/emit-pool5");
    let dir = root.join(format!("exitp-{chain}"));
    let status = Command::new(&exe)
        .args(["exitp", &chain.to_string(), deployer, &nonce.to_string()])
        .arg(&dir)
        .stdout(Stdio::null())
        .status()
        .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    assert!(status.success(), "emit-pool5 exitp {chain}");
    dir
}

#[test]
#[ignore = "needs the emit-pool5 Lake executable (or POOL5_EXITP_MODULES), anvil and solc 0.8.30"]
fn deposit_then_exitp_on_each_emitted_chain() {
    let scratch = std::env::temp_dir().join(format!("exitp-anvil-{}", std::process::id()));
    let dirs: Vec<PathBuf> = match std::env::var("POOL5_EXITP_MODULES") {
        Ok(dirs) => dirs.split(':').filter(|d| !d.is_empty()).map(PathBuf::from).collect(),
        Err(_) => vec![
            emit(&scratch, 31337, "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266", 0),
            emit(&scratch, 11155111, "0xcffa81f7541bb9c92eea5074bbb858bbc0fc5500", 26),
        ],
    };
    assert!(!dirs.is_empty());
    for dir in &dirs {
        deposit_then_exit(dir);
    }
    let _ = std::fs::remove_dir_all(&scratch);
}

/// The published Sepolia deployment, re-linked from Lean and re-planned, has the served record's
/// addresses, runtime hashes, scope and configuration.
#[test]
#[ignore = "needs the emit-pool5 Lake executable and solc 0.8.30"]
fn published_sepolia_plan_matches_the_served_record() {
    let exe = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/emit-pool5");
    let scratch = std::env::temp_dir().join(format!("s03-sepolia-{}", std::process::id()));
    let dir = scratch.join("s03-sepolia");
    let status = Command::new(&exe).arg("s03-sepolia").arg(&dir).stdout(Stdio::null()).status().unwrap();
    assert!(status.success());
    let mut plan = deployment::plan(&dir).unwrap();
    plan.as_object_mut().unwrap().shift_remove("txs");
    let served: Value = serde_json::from_slice(&std::fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../web/public/ethereum-deployment.json"),
    ).unwrap()).unwrap();
    let mut served = served.as_object().unwrap().clone();
    for field in ["deploymentBlock", "deploymentHash", "deploymentTx"] {
        served.shift_remove(field);
    }
    assert_eq!(plan, Value::Object(served));
    let _ = std::fs::remove_dir_all(&scratch);
}
