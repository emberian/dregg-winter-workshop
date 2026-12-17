//! Two queries on one local Osaka chain. The reader trusts its local
//! Anvil tip or its own previously retained reader directory.
#[path = "capture_history/archive.rs"]
mod archive;
#[path = "capture_history/encoding.rs"]
mod encoding;

use archive::Result;
use checkpoint_relay::anvil::{quantity, Anvil};
use encoding::*;
use serde_json::{json, Value};
use std::{env, fs, path::Path};

fn word(n: u64) -> Bytes {
    let mut out = vec![0; 32];
    out[24..].copy_from_slice(&n.to_be_bytes());
    out
}

fn call(name: &str, args: &[Bytes]) -> Bytes {
    [hash(name.as_bytes())[..4].to_vec(), args.concat()].concat()
}

fn fill_data(terms: &[u8], payout: &[u8]) -> Bytes {
    // ABI pads integers on the left and the fixed bytes16 on the right.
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
        &word(99),
        payout,
    ]
    .concat()
}

fn storage(node: &Anvil, vault: &str, slots: &[Bytes]) -> Result<Value> {
    let keys: Vec<_> = slots
        .iter()
        .map(|s| format!("0x{}", hex::encode(s)))
        .collect();
    node.rpc("eth_getProof", json!([vault, keys, "latest"]))
}

/// Mine the two fixed batches in sender nonce order.
fn batch(
    node: &Anvil,
    solver: &str,
    peer: &str,
    vault: &str,
    data: &[u8],
    fill: bool,
    time: u64,
) -> Result<(Bytes, Bytes, Value)> {
    let nonce = quantity(&node.rpc("eth_getTransactionCount", json!([solver, "latest"]))?)?;
    let before = if fill { 2 } else { 1 };
    for i in 0..before {
        node.send(solver, Some(peer), 1, &[], Some(nonce + i))?;
    }
    let tx = node.send(
        solver,
        Some(vault),
        if fill { 100 } else { 0 },
        data,
        Some(nonce + before),
    )?;
    let block = node.mine(time)?;
    let h = header(&block, if fill { 9 } else { 10 })?;
    let mut receipts = node.rpc("eth_getBlockReceipts", json!(["latest"]))?;
    let rows = receipts.as_array_mut().ok_or("missing receipts")?;
    if rows.len() != before as usize + 1 || rows[before as usize]["transactionHash"] != tx {
        return Err("wrong final transaction".into());
    }
    let proof = final_receipt_path(&block, rows)?;
    Ok((h, proof, rows.pop().ok_or("empty batch")?))
}

fn capture(out: &Path) -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../dreggference");
    let artifacts = root.join("evm/artifacts");
    let fixture: [u8; 852] =
        fs::read(root.join("crates/dreggference-sdk/tests/fixtures/solana-fill.bin"))?
            .try_into()
            .map_err(|_| "wrong fixture length")?;
    let paid = &fixture[..596];
    let terms = &paid[220..];
    let timestamp = u64::from_be_bytes(fixture[844..].try_into()?);
    let expiry = u64::from_be_bytes(terms[288..296].try_into()?);
    let vault = format!("0x{}", hex::encode(&paid[104..124]));
    let node = Anvil::start(out, timestamp - 105)?;
    let accounts: Vec<String> = serde_json::from_value(node.rpc("eth_accounts", json!([]))?)?;
    let [owner, solver, peer, ..] = accounts.as_slice() else {
        return Err("expected three fixture accounts".into());
    };
    let deploy = node.execute(
        owner,
        None,
        0,
        &fs::read(artifacts.join("DreggFiVault.init.bin"))?,
    )?;
    if raw(&deploy["contractAddress"])? != paid[104..124] {
        return Err("unexpected fixture vault".into());
    }
    let init = call(
        "initialize(bytes32,address,address,bytes32,bytes32,uint64)",
        &[
            paid[124..156].to_vec(),
            word(456),
            word(789),
            word(1),
            word(2),
            word(3600),
        ],
    );
    node.execute(owner, Some(&vault), 0, &init)?;
    let code = fs::read(artifacts.join("DreggFiVault.bin"))?;
    if raw(&node.rpc("eth_getCode", json!([vault, "latest"]))?)? != code {
        return Err("wrong deployed runtime".into());
    }
    for n in 1..=5 {
        let mut salt = word(n);
        salt.rotate_left(8);
        let deposit = call(
            "depositEth(bytes32,bytes32,bytes24)",
            &[word(n), word(0), salt],
        );
        node.execute(owner, Some(&vault), n, &deposit)?;
    }
    let commit = call("commitRoot()", &[]);
    node.execute(owner, Some(&vault), 0, &commit)?;
    // 5 = 11 in base four. One child at each of the first two levels.
    let mut siblings = Vec::new();
    for slot in ["0x1e", "0x21"] {
        siblings.extend(raw(
            &node.rpc("eth_getStorageAt", json!([vault, slot, "latest"]))?
        )?);
    }
    node.rpc("evm_setAutomine", json!([false]))?;
    let fill = fill_data(terms, &fixture[724..756]);
    let (h9, p9, receipt) = batch(&node, solver, peer, &vault, &fill, true, timestamp)?;
    let (h10, p10, _) = batch(&node, solver, peer, &vault, &commit, false, timestamp + 12)?;
    let event = &receipt["logs"][1];
    let mut export = paid.to_vec();
    for topic in event["topics"].as_array().ok_or("missing fill event")? {
        export.extend(raw(topic)?);
    }
    export.extend(raw(&event["data"])?);
    if export != fixture {
        return Err("mined fill differs from browser export".into());
    }
    let proof = storage(&node, &vault, &[word(2)])?;
    let bundle = list(&[
        bytes(b"DRGFEV04"),
        bytes(paid),
        bytes(&h10),
        path(&proof["accountProof"])?,
        path(&proof["storageProof"][0]["proof"])?,
        bytes(&h9),
        bytes(&[2]),
        p9,
        bytes(&[1]),
        p10,
        bytes(&siblings),
    ]);
    let reader = out.join("reader");
    let archive = out.join("archive");
    fs::create_dir(&reader)?;
    fs::create_dir(&archive)?;
    fs::write(reader.join("paid"), paid)?;
    fs::write(archive.join("fill"), bundle)?;

    // A second valid order, with no payment, escrow or refund transaction.
    let mut second = paid.to_vec();
    let salt = hash(b"second local query");
    second[188..220].copy_from_slice(&salt);
    let nonce = hash(&[b"DRGXC/SOLANA-EVM/OPEN/v1".as_slice(), &terms[..64], &salt].concat());
    second[564..].copy_from_slice(&nonce);
    fs::write(reader.join("unfilled"), &second)?;
    let intent = hash(&[b"DRGXC/TERMS/v1".as_slice(), &second[220..]].concat());
    let key = hash(&[b"DRGXC/FILLKEY/v1".as_slice(), &intent, &terms[32..64]].concat());
    for n in 1..=64 {
        let block = node.mine(expiry + n)?;
        let h = header(&block, 10 + n)?;
        fs::write(archive.join((10 + n).to_string()), &h)?;
        if n == 16 {
            let slot = hash(&[key.as_slice(), &word(103)].concat());
            let state = storage(&node, &vault, &[word(2), slot])?;
            let paths = &state["storageProof"];
            if quantity(&paths[1]["value"])? != 0 {
                return Err("expected unfilled order".into());
            }
            fs::write(
                archive.join("gap"),
                list(&[
                    bytes(b"DRGNAE01"),
                    bytes(&second),
                    bytes(&h),
                    path(&state["accountProof"])?,
                    path(&paths[0]["proof"])?,
                    path(&paths[1]["proof"])?,
                ]),
            )?;
        }
        if n == 64 {
            let tip = [
                raw(&block["hash"])?,
                paid[96..124].to_vec(),
                hash(&code),
                (expiry + n).to_be_bytes().to_vec(),
            ]
            .concat();
            fs::write(reader.join("tip"), tip)?;
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let dir = tempfile::tempdir()?;
    let (out, source) = match args.as_slice() {
        [out] => {
            capture(dir.path())?;
            (out, dir.path())
        }
        [out, flag, saved] if flag == "--from" => (out, Path::new(saved)),
        _ => return Err("capture_history NEW_DIRECTORY [--from SAVED_CAPTURE]".into()),
    };
    let data = archive::checked(source)?;
    let target = Path::new(out);
    fs::create_dir(target)?;
    fs::create_dir(target.join("reader"))?;
    fs::create_dir(target.join("archive"))?;
    for (key, record) in data {
        fs::write(target.join(archive::path(key)), record)?;
    }
    println!("Osaka history verified. Fill 9, publication 10, separate gap 26, trusted tip 74.");
    Ok(())
}
