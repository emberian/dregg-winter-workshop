//! The whole Ethereum deployment, as `eth-deploy plan` writes it for two operators, on a fresh Anvil with chain
//! id 11155111: every CREATE as the planned deployer from its planned nonce, both records
//! verified, then a deposit, an S03 transfer, an ExitP withdrawal of the received note and an
//! inference escrow open and collect.
//!
//! The Lean programs come from the Lake executable `emit-pool5` (`lake build emit-pool5` in
//! `dreggference/lean`) or from `POOL5_EXITP_MODULES=<dir>`. Needs `anvil` and offline solc
//! 0.8.30.
use dreggference_p3::{
    EvmNote, Input, Witness,
    deployment::{self, Anvil, Operator, hex, quantity, selector, unhex, word},
    exit_evm_body, prove_exit, prove_transfer, verify_exit, verify_transfer,
};
use dreggference_wire::{
    pool5::{pool5_nullifier, pool5_owner_root, pool5_pk_prf},
    pool5_joinsplit_evm::evm_paths_at,
};
use dsig_field::keccak::{keccak256, turboshake256};
use serde_json::{Value, json};
use std::{
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const CHAIN: u64 = 11155111;
const DEPLOYER: &str = "0xcffa81f7541bb9c92eea5074bbb858bbc0fc5500";
const WORKER: [u8; 20] = [0x77; 20];
const WORKER_OWNER: [u8; 32] = [0x66; 32];
const PRICE: u128 = 1_000_000_000_000;

fn owner(key: u8) -> [u8; 32] {
    pool5_owner_root(&pool5_pk_prf(&[key; 32]), &[0; 32])
}

fn note(key: u8, amount: u128, salt: u8) -> EvmNote {
    EvmNote::standard([0; 32], amount, owner(key), [salt; 24])
}

fn inputs(leaves: &[[u8; 32]], key: u8, positions: [u32; 2], notes: [EvmNote; 2]) -> ([u8; 32], [Input; 2]) {
    let (root, paths) = evm_paths_at(leaves, &positions).unwrap();
    (
        root,
        std::array::from_fn(|i| Input {
            is_dummy: notes[i].amount == 0,
            sk_spend: [key; 32],
            guardian_policy_root: [0; 32],
            note: notes[i],
            leaf_idx: positions[i].into(),
            path: paths[i].clone(),
        }),
    )
}

/// ABI encoding of a call whose arguments are all `bytes`.
fn bytes_call(signature: &str, args: &[&[u8]]) -> Vec<u8> {
    let mut head = selector(signature).to_vec();
    let mut tail = Vec::new();
    for arg in args {
        head.extend(word(&((32 * args.len() + tail.len()) as u64).to_be_bytes()));
        tail.extend(word(&(arg.len() as u64).to_be_bytes()));
        tail.extend_from_slice(arg);
        tail.resize(tail.len().next_multiple_of(32), 0);
    }
    head.extend(tail);
    head
}

fn turbo(data: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    turboshake256(data, 0x1f, &mut out);
    out
}

fn view(node: &Anvil, to: &Value, signature: &str, arg: &[u8]) -> Vec<u8> {
    let data = [selector(signature).as_slice(), arg].concat();
    unhex(&node.call("eth_call", json!([{"to":to,"data":hex(&data)}, "latest"])).unwrap()).unwrap()
}

fn balance(node: &Anvil, address: &[u8]) -> u128 {
    let v = node.call("eth_getBalance", json!([hex(address), "latest"])).unwrap();
    u128::from_str_radix(v.as_str().unwrap().trim_start_matches("0x"), 16).unwrap()
}

fn ok(receipt: Value, what: &str) -> Value {
    assert_eq!(receipt["status"], "0x1", "{what}");
    receipt
}

fn emitted(root: &Path) -> PathBuf {
    if let Ok(dir) = std::env::var("POOL5_EXITP_MODULES") {
        return dir.into();
    }
    let exe = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/emit-pool5");
    let dir = root.join("modules");
    let status = Command::new(&exe)
        .args(["exitp", &CHAIN.to_string(), DEPLOYER, "26"])
        .arg(&dir)
        .stdout(Stdio::null())
        .status()
        .unwrap_or_else(|e| panic!("{}: {e}", exe.display()));
    assert!(status.success(), "emit-pool5 exitp");
    dir
}

#[test]
#[ignore = "needs the emit-pool5 Lake executable (or POOL5_EXITP_MODULES), anvil and solc 0.8.30"]
fn sepolia_redeploy_on_anvil() {
    let scratch = std::env::temp_dir().join(format!("sepolia-redeploy-{}", std::process::id()));
    let dir = emitted(&scratch);
    // Two operators: escrows share the kernel and differ only in their immutables.
    let operators = [Operator { worker: WORKER, owner: WORKER_OWNER, price: PRICE },
        Operator { worker: [0x78; 20], owner: [0x67; 32], price: 2 * PRICE }];
    let plan = deployment::plan_ethereum(&dir, &operators).unwrap();
    assert_eq!(plan["chainId"], json!(CHAIN));
    eprintln!("planned 25 CREATEs, {} gas on the rehearsal", plan["anvilGas"]);

    // Deploy as the owner will: every CREATE from the planned deployer and nonce.
    let node = Anvil::start(CHAIN).unwrap();
    let txs: Vec<Value> = [&plan["ethereum"]["txs"], &plan["inference"]["txs"]]
        .iter()
        .flat_map(|t| t.as_array().unwrap().clone())
        .collect();
    assert_eq!(txs.len(), 25);
    let receipts = deployment::deploy(&node, &plan["deployer"], plan["nonce"].as_u64().unwrap(), &txs).unwrap();
    let hash = |i: usize| receipts[i]["transactionHash"].as_str().unwrap().to_owned();
    let (payment, inference, section) =
        deployment::verify_ethereum(&plan, &node.url, &hash(11), &hash(21), &hash(24)).unwrap();
    let escrows = inference["operators"].as_array().unwrap();
    assert_eq!(escrows.len(), 2);
    assert_ne!(escrows[0]["runtimeHash"], escrows[1]["runtimeHash"]);
    assert_eq!(payment["exitP"], json!(true));
    assert_eq!(section["inference_escrow"], inference["escrow"]);
    let (vault, router, escrow) = (&payment["vault"], &payment["verifier"], &inference["escrow"]);
    let scope: [u8; 32] = unhex(&payment["scope"]).unwrap().try_into().unwrap();
    let accounts = node.call("eth_accounts", json!([])).unwrap();
    let (payer, relayer) = (&accounts[1], &accounts[2]);

    // Two deposits for key 1.
    let deposits = [note(1, 603, 1), note(1, 400, 2)];
    for n in &deposits {
        let mut data = selector("depositEthAndCommit(bytes32,bytes32,bytes24)").to_vec();
        data.extend(n.owner_root);
        data.extend([0; 32]);
        data.extend(n.salt);
        data.extend([0; 8]);
        ok(node.send(payer, Some(vault), &data, n.amount).unwrap(), "deposit");
    }
    let mut leaves = deposits.map(|n| n.commitment()).to_vec();

    // An S03 transfer of 739 to key 2 with 264 change, published atomically.
    let (root, payer_inputs) = inputs(&leaves, 1, [0, 1], deposits);
    assert_eq!(view(&node, vault, "currentRoot()", &[]), root);
    let received = note(2, 739, 3);
    // The router checks the memo's length, clear header and hash; the three discovery
    // envelopes are opaque to it.
    let mut memo = b"DRGUMEM1".to_vec();
    memo.resize(6386, 0x5a);
    let transfer = Witness {
        depth: 16,
        pool_scope: scope,
        pool_root: root,
        tx_asset: [0; 32],
        inputs: payer_inputs,
        outputs: [received, note(1, 264, 4), note(1, 0, 5)],
        pub_out: 0,
        recipient: [0; 20],
        memo_hash: keccak256(&memo),
    };
    let (sent, payment_proof) = prove_transfer(&transfer, &[123; 32]).unwrap();
    verify_transfer(&sent, &payment_proof).unwrap();
    let call = bytes_call("spendDelivered(bytes,bytes,bytes)", &[&sent.fields().concat(), &memo, &payment_proof]);
    let r = ok(node.send(relayer, Some(router), &call, 0).unwrap(), "S03 transfer");
    eprintln!("S03 transfer: {} gas", quantity(&r["gasUsed"]).unwrap());
    leaves.extend(sent.cm_out);
    assert_eq!(view(&node, vault, "nullifiers(bytes32)", &sent.nf0), word(&[1]));

    // ExitP: key 2 withdraws the received note in full.
    let (root, recipient_inputs) = inputs(&leaves, 2, [2, 0], [received, note(2, 0, 6)]);
    assert_eq!(view(&node, vault, "currentRoot()", &[]), root);
    let payout = [0x5a; 20];
    let exit = Witness {
        depth: 16,
        pool_scope: scope,
        pool_root: root,
        tx_asset: [0; 32],
        inputs: recipient_inputs,
        outputs: [EvmNote::standard([0; 32], 0, [0; 32], [0; 24]); 3],
        pub_out: 739,
        recipient: payout,
        memo_hash: keccak256(&[]),
    };
    let (paid, proof) = prove_exit(&exit, [198; 32]).unwrap();
    verify_exit(&paid, &proof).unwrap();
    assert_eq!(paid.nf0, pool5_nullifier(&[2; 32], &sent.cm_out[0], 2, &scope));
    let call = bytes_call("exitPrivate(bytes,bytes)", &[&paid.fields().concat(), &exit_evm_body(&paid, &proof).unwrap()]);
    // The router is linked for chain 11155111: on another chain id the same call reverts.
    // Anvil signs a dev account's transaction for the chain id it started with, so the
    // relayer is impersonated (sent unsigned) across the switch.
    node.call("anvil_impersonateAccount", json!([relayer])).unwrap();
    node.call("anvil_setChainId", json!([31337])).unwrap();
    assert_eq!(node.send(relayer, Some(router), &call, 0).unwrap()["status"], "0x0");
    node.call("anvil_setChainId", json!([CHAIN])).unwrap();
    let r = ok(node.send(relayer, Some(router), &call, 0).unwrap(), "ExitP withdrawal");
    eprintln!("ExitP withdrawal: {} gas", quantity(&r["gasUsed"]).unwrap());
    assert_eq!(balance(&node, &payout), 739);
    assert_eq!(view(&node, vault, "vaultLiability(bytes32)", &[0; 32]), word(&264u64.to_be_bytes()));
    assert_eq!(node.send(relayer, Some(router), &call, 0).unwrap()["status"], "0x0");
    assert_eq!(balance(&node, &payout), 739);

    // Inference escrow: the payer opens four ticks; the worker collects three; the rest refunds.
    let model: [u8; 32] = unhex(&inference["modelSha256"]).unwrap().try_into().unwrap();
    let payer_addr: [u8; 20] = unhex(payer).unwrap().try_into().unwrap();
    let nonce = [0x31; 32];
    let block = node.call("eth_getBlockByNumber", json!(["latest", false])).unwrap();
    let expiry = quantity(&block["timestamp"]).unwrap() + 3600;
    let mut label = [0; 32];
    label[..17].copy_from_slice(b"DRGFI/ETH/DTIK/v1");
    let scope = keccak256(
        &[label, word(&CHAIN.to_be_bytes()), word(&unhex(escrow).unwrap()), word(&payer_addr),
          word(&WORKER), WORKER_OWNER, model, nonce, word(&PRICE.to_be_bytes())].concat(),
    );
    let params = [4u64, 1, expiry].map(u64::to_le_bytes).concat();
    let domain = turbo(&[&b"DRGPWDOM/1"[..], &params, &WORKER_OWNER, &scope].concat());
    let seed = [0x42; 32];
    let chain_of = |from: [u8; 32], n: u64| (0..n).fold(from, |w, _| turbo(&[&b"DRGPW12\x01"[..], &domain, &w].concat()));
    let pay_root = chain_of(seed, 4);
    let channel = keccak256(&[scope, pay_root].concat());
    let mut open = selector("open(bytes32,bytes32,uint64,uint64)").to_vec();
    open.extend([nonce, pay_root, word(&4u64.to_be_bytes()), word(&expiry.to_be_bytes())].concat());
    ok(node.send(payer, Some(escrow), &open, 4 * PRICE).unwrap(), "escrow open");
    let tick = 3u32;
    let app = turbo(&[&b"DRGPAYW/v1"[..], &pay_root, &domain].concat());
    let voucher = [&b"DTIK0001"[..], &app, &scope, &tick.to_le_bytes(), &chain_of(seed, 4 - tick as u64)].concat();
    assert_eq!(voucher.len(), 108);
    let worker = json!(hex(&WORKER));
    node.call("anvil_impersonateAccount", json!([worker])).unwrap();
    node.call("anvil_setBalance", json!([worker, "0xde0b6b3a7640000"])).unwrap();
    let before = balance(&node, &WORKER);
    let collect = [selector("collect(bytes32,bytes)").as_slice(), &channel,
        &word(&64u64.to_be_bytes()), &word(&108u64.to_be_bytes()), &voucher, &[0; 20]].concat();
    let r = ok(node.send(&worker, Some(escrow), &collect, 0).unwrap(), "escrow collect");
    let fee = quantity(&r["gasUsed"]).unwrap() as u128
        * u128::from_str_radix(r["effectiveGasPrice"].as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
    assert_eq!(balance(&node, &WORKER) + fee, before + 3 * PRICE);
    let payer_before = balance(&node, &payer_addr);
    let refund = [selector("refund(bytes32)").as_slice(), &channel].concat();
    let r = ok(node.send(relayer, Some(escrow), &refund, 0).unwrap(), "escrow refund");
    assert_eq!(r["logs"].as_array().unwrap().len(), 1);
    assert_eq!(balance(&node, &payer_addr), payer_before + PRICE);
    let _ = std::fs::remove_dir_all(&scratch);
}
