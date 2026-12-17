//! Exercise the buyer's independent read path against the actual stream.
//! The owner controls an isolated directory which the worker never receives.
use super::{directory, eth, put_json, success, Case, Chain, Order, Paths};
use anyhow::{ensure, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path, process::Command};

pub(super) fn dispatch(
    root: &Path,
    request: &[u8; 32],
    channel: &[u8; 32],
    ed: &[u8; 57],
    ml: &[u8; 32],
    bytes: (usize, usize),
) -> Result<()> {
    // The buyer can only have emitted the frame after the private commit.
    let query = fs::read(root.join("query"))?;
    ensure!(
        query.len() == 532
            && &query[..8] == b"DRGPRV01"
            && &query[8..40] == channel
            && query[40..48] == 96u64.to_le_bytes()
            && &query[80..112] == request,
        "private checkpoint disagrees with the actual pending request"
    );
    ensure!(!root.join("reply").try_exists()? && !root.join("pins.json").try_exists()?);
    put_json(
        &root.join("pins.json"),
        &json!({
            "channel":hex::encode(channel), "seq":96,"worker_ed448":hex::encode(ed),"mldsa44_pin":hex::encode(ml),
            "dpwBytesIn": bytes.0, "dpwBytesOut":bytes.1,
            "query_pin":hex::encode(Sha256::digest(&query)), "request_sha256":hex::encode(request)
        }),
    )
}

pub(super) fn arrival(
    root: &Path,
    response: &crate::capture::Reply,
    buyer_gone: bool,
) -> Result<()> {
    let receipt = hex::decode(&response.receipt_wire_hex)?;
    ensure!(receipt.len() == 4135 && response.seq == 96);
    let wire = [b"DRGANS01".as_slice(), &receipt, &response.response()?].concat();
    // This transport already owned the in-flight connection. There is
    // no new request and no order secret needed to preserve an answer.
    if buyer_gone {
        ensure!(!root.join("reply").try_exists()?);
        eth::atomic_write(&root.join("reply"), &wire)?;
    }
    let path = root.join("pins.json");
    let mut pins: Value = serde_json::from_slice(&fs::read(&path)?)?;
    ensure!(pins.get("reply_pin").is_none());
    pins["reply_pin"] = json!(hex::encode(Sha256::digest(&wire)));
    pins["receipt_digest"] = json!(hex::encode(Sha256::digest(
        [b"DRGCHN/SRCPT/v2".as_slice(), &receipt[..289]].concat()
    )));
    put_json(&path, &pins)
}

pub(super) fn read(
    p: &Paths,
    case: Case,
    order: &Order,
    chain: &Chain,
    bank: &eth::Bank,
    tx: &eth::Word,
) -> Result<()> {
    let root = p.dir.join("owner");
    let prompt = p.dir.join("prompt");
    let mut pins: Value = serde_json::from_slice(&fs::read(root.join("pins.json"))?)?;
    let original = p.dir.join("outbox");
    if original.try_exists()? {
        fs::remove_dir_all(&original)?;
    }
    if p.operator.try_exists()? {
        fs::remove_dir_all(&p.operator)?;
    }
    let paid = bank.lease(&order.channel)?;
    ensure!(paid.closed && paid.paid == if case == Case::Relay { 4 } else { 3 });
    let payment = eth::statement(bank, &order.channel, tx, paid.paid, bank.price)?;
    ensure!(
        payment.refundable_wei == 0
            && payment.refunded_wei
                == if case == Case::Relay {
                    0
                } else {
                    u128::from(bank.price)
                }
    );
    let recover = || -> Result<Value> {
        let mut cmd = Command::new(&p.buyer);
        cmd.env_clear()
            .current_dir(&root)
            .arg("resume")
            .arg(&prompt)
            .arg(&root)
            .env("DREGG_BONSAI_2B_GGUF", &p.model)
            .env("DWW_RESUME_SEQ", "96")
            .env("RAYON_NUM_THREADS", "2")
            .env("DSIG_THREADS", "2");
        for (env_key, field) in [
            ("DWW_RESUME_CHANNEL", "channel"),
            ("DWW_RESUME_PIN", "query_pin"),
            ("DPW_WORKER_ED448_PK", "worker_ed448"),
            ("DPW_WORKER_MLDSA44_HASH", "mldsa44_pin"),
            ("DWW_RESUME_REPLY_PIN", "reply_pin"),
        ] {
            cmd.env(
                env_key,
                pins[field].as_str().context("missing private pin")?,
            );
        }
        success(&cmd.output()?)
    };
    let answer = recover()?;
    ensure!(
        answer["tokens"] == json!([11751, 13])
            && answer["text"] == " Paris."
            && answer["receipt_digest"] == pins["receipt_digest"]
            && answer["request_sha256"] == pins["request_sha256"]
            && answer["query_pin"] == pins["query_pin"]
            && answer["channel"] == pins["channel"]
            && answer["seq"] == 96
    );
    if let Some(live) = pins.get("live") {
        ensure!(
            answer["tokens"] == live["tokens"]
                && answer["tip"] == live["tip"]
                && answer["text"] == live["text"],
            "reopened output differs from live buyer"
        );
    }
    ensure!(
        recover()? == answer
            && chain.count(order.signer)? == 1
            && bank.lease(&order.channel)? == paid
            && eth::statement(bank, &order.channel, tx, paid.paid, bank.price)? == payment,
        "unrepeatable read or payment changed"
    );
    println!("{case:?}: owner reopened original signed projection 96 twice without worker, sketch, or outbox ({} B private, {} B reply), {} paid ticks, one signer nonce",
        root.join("query").metadata()?.len(),root.join("reply").metadata()?.len(), paid.paid);
    if case == Case::Before {
        // Opt-in export for the isolated synthetic passkey+WASM interop
        // test. A new private directory only. No operator or wallet keys.
        if let Some(path) = env::var_os("DWW_TEST_OWNER_EXPORT") {
            let dir = Path::new(&path);
            ensure!(dir.is_absolute(), "expected absolute fixture directory");
            directory(dir)?;
            for name in ["query", "reply"] {
                fs::copy(root.join(name), dir.join(name))?;
            }
            fs::copy(prompt, dir.join("prompt"))?;
            let logs=bank.rpc("eth_getLogs",json!([{
                "fromBlock":"0x0","toBlock":"latest","address":payment.escrow,
                "topics":[eth::encode(&eth::keccak(b"Opened(bytes32,address,uint64,uint64)")),eth::encode(&order.channel)]
            }]))?;
            ensure!(
                logs.as_array().is_some_and(|l| l.len() == 1),
                "expected a single funding transaction"
            );
            pins["funding_tx"] = logs[0]["transactionHash"].clone();
            pins["escrow"] = json!(payment.escrow);
            pins["payer"] = json!(payment.payer);
            pins["price_wei"] = json!(payment.price_wei);
            pins["expiry"] = json!(payment.expiry);
            pins["max_ticks"] = json!(payment.cap);
            pins["paid_ticks"] = json!(payment.tick);
            pins["chain_id"] = json!(payment.chain_id);
            pins["settlement"] = serde_json::to_value(payment)?;
            pins["expected"] = answer;
            put_json(&dir.join("pins.json"), &pins)?;
        }
    }
    Ok(())
}
