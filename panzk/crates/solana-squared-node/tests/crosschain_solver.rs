// SPDX-License-Identifier: AGPL-3.0-or-later
//! A real signing RPC, emitted contracts, a LiteSVM network and a separate
//! solver process. This harness supplies final block checkpoints and acts
//! as the gate's anchor authority. It never signs on behalf of the solver.
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::Wallet;
use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::vault_order::{MAGIC, escrow};
use oblivious_naming::NamingScopeMode;
use panzk_zkvm::solana_squared::named_crosschain_invoice::{NamedCrosschainInvoice, Request, Route};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Spending};
use panzk_zkvm::solana_squared::shielded_note::{exit_binding, exit_notes};
use panzk_zkvm::solana_squared::step::claims::key_of;
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_squared_node::book::PoolEnv;
use solana_squared_node::cli::{LocalnetHandle, LocalnetOptions, localnet_up};
use solana_squared_node::crosschain_solver::service::{Config, Contract, Intent, Opening};
use solana_squared_node::l1::{L1Adapter, L1Rpc, SolanaRpcL1Client};
use solana_squared_node::wire::{PaidNote, ShieldedRecordWire};

#[path = "multi_node/ports.rs"]
mod ports;

struct Process(Child);
impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
struct Net(LocalnetHandle);
impl Drop for Net {
    fn drop(&mut self) { let _ = self.0.down(); }
}

fn wait<T>(what: &str, mut read: impl FnMut() -> Option<T>) -> T {
    let start = Instant::now();
    loop {
        if let Some(v) = read() { return v }
        assert!(start.elapsed() < Duration::from_secs(180), "timed out waiting for {what}");
        std::thread::sleep(Duration::from_millis(300));
    }
}

fn hex(b: &[u8]) -> String { format!("0x{}", hex::encode(b)) }
fn bytes<const N: usize>(v: &Value) -> [u8; N] {
    hex::decode(v.as_str().unwrap().trim_start_matches("0x")).unwrap().try_into().unwrap()
}
fn save(path: &Path, v: &impl serde::Serialize) {
    let tmp = path.with_extension("tmp");
    fs::write(&tmp, serde_json::to_vec(v).unwrap()).unwrap();
    fs::rename(tmp, path).unwrap();
}

fn record(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire {
        commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]),
        body_hex: hex::encode(r.body), sealed_hex: None,
    }
}

fn tool(name: &str) -> PathBuf {
    if let Some(path) = std::env::var_os(name.to_uppercase()) { return path.into() }
    for dir in std::env::split_paths(&std::env::var_os("PATH").unwrap()) {
        if dir.join(name).is_file() { return dir.join(name) }
        if let Ok(path) = dir.join("forge").canonicalize() {
            let candidate = path.with_file_name(name);
            if candidate.is_file() { return candidate }
        }
    }
    name.into()
}

fn code(source: &str, name: &str) -> String {
    if let Some(dir) = std::env::var_os("ORDER_BIN_DIR") {
        return fs::read_to_string(PathBuf::from(dir).join(format!("{name}.bin"))).unwrap();
    }
    let forge = Command::new(tool("forge")).current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dreggference/evm"))
        .args(["inspect", &format!("{source}:{name}"), "bytecode"]).output().unwrap();
    assert!(forge.status.success(), "{}", String::from_utf8_lossy(&forge.stderr));
    String::from_utf8(forge.stdout).unwrap().trim().trim_start_matches("0x").to_owned()
}

#[test]
#[ignore = "needs Anvil, the emitted Solana program and evm-crosschain-deploy"]
fn a_named_order_becomes_sol_and_pays_back_on_base() {
    round_trip(false);
    round_trip(true);
}

fn round_trip(token_order: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let base = ports::free_ports();
    let url = format!("http://127.0.0.1:{}", base + 93);
    let _evm = Process(Command::new(tool("anvil")).args(["--port", &(base + 93).to_string(), "--chain-id", "8453",
        "--hardfork", "osaka", "--gas-limit", "60000000", "--silent"]).stdout(Stdio::null()).spawn().unwrap());
    wait("Anvil", || std::net::TcpStream::connect(("127.0.0.1", base + 93)).ok());
    let rpc = |method: &str, params: Value| -> Value {
        let v: Value = ureq::post(&url).send_json(json!({"jsonrpc":"2.0","id":1,"method":method,"params":params})).unwrap().into_json().unwrap();
        assert!(v["error"].is_null(), "{method}: {}", v["error"]);
        v["result"].clone()
    };
    let users = rpc("eth_accounts", json!([]));
    let (maker, authority, payee, recipient) = (&users[0], &users[1], &users[2], &users[3]);
    let send = |tx: Value| {
        let hash = rpc("eth_sendTransaction", json!([tx]));
        let r = wait("mined transaction", || {
            let receipt = rpc("eth_getTransactionReceipt", json!([hash]));
            (!receipt.is_null()).then_some(receipt)
        });
        assert_eq!(r["status"], "0x1", "{r}");
        r
    };

    let delivery = send(json!({"from":maker,"data":format!("0x{}",code("src/CrosschainOrders.sol", "OrderDelivery"))}))["contractAddress"].clone();
    let delivery = Contract { address: bytes(&delivery), code_hash: H.keccak256(&hex::decode(&rpc("eth_getCode", json!([delivery,"latest"])).as_str().unwrap()[2..]).unwrap()) };
    let net = Net(localnet_up(&LocalnetOptions {
        base_port: base, binary: Some(PathBuf::from(env!("CARGO_BIN_EXE_solana-squared"))),
        ..LocalnetOptions::new(dir.join("net"))
    }).unwrap());
    let m = &net.0.manifest;
    let l1 = SolanaRpcL1Client::from_manifest(m, None, None).unwrap();
    let (program, genesis, vault) = (m.program_id().unwrap(), m.namespace().unwrap(), m.vault_address().unwrap());
    let notes = PoolEnv::of(m).unwrap().unwrap().notes;
    let emit = |leaf: [u8; 32]| -> Value {
        save(&dir.join("setup.json"), &json!({
            "chainId":8453,"program":hex(&program),"genesis":hex(&genesis),"vault":hex(&vault),
            "salt":hex(&[43;32]),"anchorAuthority":authority,"minSlot":1,"gap":60,
            "batches":[{"seq":42,"bankHash":hex(&[27;32]),"leaves":[hex(&leaf)]}]
        }));
        assert!(Command::new(std::env::var_os("EVM_CROSSCHAIN_DEPLOY").unwrap()).arg("emit").arg(dir).status().unwrap().success());
        serde_json::from_slice(&fs::read(dir.join("bundle.json")).unwrap()).unwrap()
    };
    let bundle = emit([1; 32]);
    let contract = |i: usize| {
        let c = &bundle["contracts"][i];
        Contract { address: bytes(&c["address"]), code_hash: bytes(&c["codeHash"]) }
    };
    for c in bundle["contracts"].as_array().unwrap() {
        rpc("anvil_setCode", json!([c["address"],c["runtime"]]));
        for pair in c["storage"].as_array().unwrap() {
            rpc("anvil_setStorageAt", json!([c["address"],pair[0],pair[1]]));
        }
    }
    let (verifier, gate, escrow) = (contract(1), contract(2), contract(3));
    let word = |n: u128| format!("{n:064x}");
    let address = |a: &[u8;20]| format!("{:0>64}", hex::encode(a));
    let (token, escrow) = if token_order {
        let mock = code("test/DreggFiTestHelpers.sol", "MockERC20");
        let name = format!("{}{:0<64}", word(4), hex::encode("Test"));
        let args = [word(96), word(160), word(6), name.clone(), name].concat();
        let token = bytes::<20>(&send(json!({"from":maker,"data":format!("0x{mock}{args}")}))["contractAddress"]);
        let init = code("src/CrosschainOrders.sol", "TokenOrderEscrow");
        let args = [address(&token), address(&gate.address), hex::encode(program), hex::encode(genesis), hex::encode(vault)].concat();
        let at = send(json!({"from":maker,"data":format!("0x{init}{args}")}))["contractAddress"].clone();
        let runtime = rpc("eth_getCode", json!([at,"latest"]));
        let escrow = Contract { address: bytes(&at), code_hash: H.keccak256(&hex::decode(&runtime.as_str().unwrap()[2..]).unwrap()) };
        let call = |sender: &Value, method: &str, to: &[u8;20]| {
            let selector = hex(&H.keccak256(method.as_bytes())[..4]);
            send(json!({"from":sender, "to":hex(&token), "data":format!("{selector}{}{}",address(to),word(500_000_000))}));
        };
        call(maker, "mint(address,uint256)", &bytes(maker));
        call(maker, "approve(address,uint256)", &escrow.address);
        call(payee, "approve(address,uint256)", &delivery.address);
        (token, escrow)
    } else {
        ([0;20], escrow)
    };
    let balance = |who: &Value| {
        let v = if token_order {
            rpc("eth_call", json!([{"to":hex(&token),"data":format!("0x70a08231{}",address(&bytes(who)))},"latest"]))
        } else { rpc("eth_getBalance", json!([who,"latest"])) };
        u128::from_str_radix(&v.as_str().unwrap()[2..], 16).unwrap()
    };
    let route = Route { src_chain_id: 8453, escrow: escrow.address, gate: gate.address, program, genesis, vault, notes };
    let now = u64::from_str_radix(&rpc("eth_getBlockByNumber", json!(["latest",false]))["timestamp"].as_str().unwrap()[2..],16).unwrap();
    let request = Request {
        name_key: NamingScopeMode::GlobalHandle { handle: "alice".into() }.derive_name_key().unwrap(),
        principal_pin: NamedCrosschainInvoice::principal_pin(&[9;32]), min_record_seq: 1,
        route, token, amount: if token_order { 500_000_000 } else { 500_000_000_000_000_000 }, maker: bytes(maker), lamports: 100_000_000,
        fee: 50_000, back: [11;32], expiry: now + 86400, nullifier: [12;32],
    };
    let sk = [4; 32];
    let wallet = Wallet::from_seed(&[3;32], &pool5_pk_prf(&sk));
    let destination = wallet.address(&wallet.index(&[7;8]));
    let issue = if token_order { NamedCrosschainInvoice::issue_token } else { NamedCrosschainInvoice::issue };
    let bill = issue(request, &destination, &[9;32], &[14;32]).unwrap();
    let plan = *bill.compile(&request, now).unwrap().plan();
    let id = plan.id().unwrap();
    let at = Pubkey::find_program_address(&[MAGIC, &id], &Pubkey::from(program)).0;
    send(json!({"from":maker,"to":hex(&escrow.address),"value":format!("{:#x}",if token_order { 0 } else { request.amount }),"data":hex(&plan.fund_call().unwrap())}));
    let orders = dir.join("orders");
    fs::create_dir(&orders).unwrap();
    let state = dir.join("state");
    let config = dir.join("config.json");
    let checkpoint = || {
        let head = rpc("eth_getBlockByNumber", json!(["latest",false]));
        let cfg = Config {
            network: net.0.dir.join("network.toml"), payer_key: net.0.dir.join("keys/payer.key"),
            orders: orders.clone(), state: state.clone(), chain_id: 8453, signer_rpc: url.clone(), payee: bytes(payee),
            genesis, escrow, gate, verifier, delivery, token, records_wprg: dir.join("records.wprg"),
            vk_digest: bytes(&bundle["records"]["vkDigest"]), max_fee_per_gas: 3_000_000_000,
            max_debit_lamports: 500_000_000, max_landing_fee: 100_000, buy_per_sol: if token_order { 100_000_000 } else { 100_000_000_000_000_000 },
            sell_per_sol: if token_order { 90_000_000 } else { 90_000_000_000_000_000 }, min_spread: 1, extra_lamports: 10_000_000, extra_cost: 0,
            chains: serde_json::from_value(json!({"ethereum":[{"chain_id":8453,"final_blocks_hex":[hex::encode(bytes::<32>(&head["hash"]))]}]})).unwrap(),
            relayer: serde_json::from_value(json!({"ethereum":[{"chain_id":8453,"rpc_url":url}],"poll_interval_ms":750})).unwrap(),
        };
        save(&config, &cfg);
    };
    let start = || Process(Command::new(env!("CARGO_BIN_EXE_crosschain-solver")).arg("--config").arg(&config).spawn().unwrap());
    let order = |batch| Intent::Fill {
        order_data_hex: hex::encode(plan.order_data().unwrap()),
        note: PaidNote { asset: panzk_zkvm::solana_squared::NATIVE, amount: bill.note.amount, owner_hex: hex::encode(bill.note.owner_root), salt_hex: hex::encode(bill.note.salt) },
        record: record(&bill.record), batch,
    };
    checkpoint();
    save(&orders.join("fill.json"), &order(None));
    let before = balance(payee);
    let solver = start();
    let a = wait("final vault record", || l1.rpc.finalized_accounts(&[at]).unwrap().remove(0));
    let outcome = plan.record(&program, &a.owner, &a.data).unwrap();
    assert_eq!(outcome.payee, bytes::<20>(payee));
    let settle = escrow::settle(&plan.terms().unwrap(), &program, &genesis, &at.to_bytes(), &outcome);
    let leaf = H.keccak256(&settle[escrow::FUND_CALL..]);
    let block = &emit(leaf)["records"]["batches"][0];
    let opening = Opening {
        seq: 42, bank_hash: bytes(&block["bankHash"]), anchor: bytes(&block["anchor"]), index: 0,
        siblings: std::array::from_fn(|i| bytes(&block["records"][0]["siblings"][i])),
    };
    save(&orders.join("fill.json"), &order(Some(Box::new(opening))));
    let read_state = || -> Value {
        let v: Value = ureq::get(&format!("{}/state", m.light_client_url)).call().unwrap().into_json().unwrap();
        v["ok"]["of"].clone()
    };
    let cm = hex::encode(bill.note.commitment());
    let leaves = wait("recipient note", || {
        let v = read_state();
        let leaves = v["leaves"].as_array()?;
        leaves.iter().any(|l| l == &cm).then(|| leaves.clone())
    });
    drop(solver);
    assert_eq!(balance(payee), before, "a solver must wait for the authority");
    let register = [&H.keccak256(b"setAnchor(bytes32)")[..4], &bytes::<32>(&block["anchor"])].concat();
    send(json!({"from":authority,"to":hex(&gate.address),"data":hex(&register)}));
    checkpoint();
    let solver = start();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let index = leaves.iter().position(|l| l == &cm).unwrap() as u32;
    for v in &leaves { tree.insert(bytes(v)).unwrap(); }
    let owned = bill.record.open(&wallet, &sk).unwrap();
    let scope = amm::scope(&m.step_chain().unwrap().instance(), &notes);
    let (lamports, fee) = (75_000_000, 50_000);
    let amount = if token_order { 1_000_000 } else { 1_000_000_000_000_000u64 };
    let initial = balance(recipient);
    save(&orders.join("deliver.json"), &Intent::Deliver { nonce: [19;32], recipient: bytes(recipient), lamports, amount });
    let quote: Value = wait("reverse quote", || {
        fs::read_dir(&state).ok()?.flatten().map(|f| f.path())
            .filter(|p| p.extension().is_some_and(|e| e == "quote"))
            .filter_map(|p| serde_json::from_slice::<Value>(&fs::read(p).ok()?).ok())
            .find(|q| q["nonce"] == json!(vec![19u8; 32]) && q["recipient"] == json!(bytes::<20>(recipient))
                && q["token"] == json!(token) && q["lamports"] == lamports && q["amount"] == amount && q["chain_id"] == 8453)
    });
    let to = quote["deposit"].as_str().unwrap().parse::<Pubkey>().unwrap().to_bytes();
    assert_eq!(balance(recipient), initial, "no payment before the SOL exit");
    let (change, memo) = amm::pay_to(&destination, panzk_zkvm::solana_squared::NATIVE, owned.note.amount - lamports - fee, &[21;32]).unwrap();
    let spend = Spending::new(scope, exit_binding(&scope, &key_of(&to), lamports, fee), &owned, index, &tree,
        exit_notes(&owned, lamports + fee, (change.owner_root, change.salt)).unwrap(), lamports + fee)
        .unwrap().prove_for(m.bin_profile(), [32;32], false).unwrap();
    save(&orders.join("exit.json"), &Intent::Cashout {
        to, lamports, fee, spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(record(&memo)), admission_hex: None,
    });
    wait("solver reimbursement", || (balance(payee) > before + request.amount / 2).then_some(()));
    wait("reverse payout", || (balance(recipient) == initial + u128::from(amount)).then_some(()));
    let exit_path = state.join(format!("{}.exit", hex::encode(H.keccak256(&spend.to_bytes()))));
    let seq = wait("published exit journal", || fs::read(&exit_path).ok());
    assert_eq!(l1.balance(&to).unwrap(), lamports, "payment not final at old checkpoint");
    drop(solver);
    // Drop only the receipt, retaining the pre-submit cursor as if the
    // node's reply had been lost in transit.
    fs::remove_file(&exit_path).unwrap();
    checkpoint();
    let _again = start();
    assert_eq!(wait("exit recovered after restart", || fs::read(&exit_path).ok()), seq);
    wait("sweep after storage proof", || (l1.balance(&to).unwrap() == 0).then_some(()));
    assert_eq!(balance(recipient), initial + u128::from(amount));
    let height = u64::from_str_radix(&rpc("eth_blockNumber", json!([])).as_str().unwrap()[2..], 16).unwrap();
    let mut calls = Vec::new();
    for n in 1..=height {
        let b = rpc("eth_getBlockByNumber", json!([format!("{n:#x}"),true]));
        for tx in b["transactions"].as_array().unwrap() {
            if &tx["from"] != payee || tx["to"] == hex(&token) { continue }
            let raw = rpc("eth_getRawTransactionByHash", json!([tx["hash"]]));
            let size = (raw.as_str().unwrap().len() - 2) / 2;
            let selector = &tx["input"].as_str().unwrap()[..10];
            println!("{selector} {size} signed bytes");
            assert!(size < 131_072);
            calls.push(selector.to_string());
        }
    }
    let expected = ["stageFront(bytes32,bytes32,bytes,bytes32)", "admitBatch(bytes32,uint64,bytes32,bytes)",
        "proveLeaf(bytes32,bytes32,uint256,bytes32[16])", "settle()", "pay(bytes32,address,address,uint256)"];
    assert_eq!(calls, expected.map(|s| hex(&H.keccak256(s.as_bytes())[..4])));
    assert_eq!(read_state()["leaves"].as_array().unwrap().iter().filter(|v| *v == &cm).count(), 1);
}
