//! Signed local Agave capture to separately funded Osaka orders.
//! bank-join NEW_DIR [--open-code|--joined]. No RPC URL argument.
//! The local publisher trusts its enrolled voter, ledger and helper binaries.
use checkpoint_relay::{anvil, bank, delta};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use sha3::Keccak256;
use std::{
    env, fs,
    io::{BufRead, BufReader, Read, Write},
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
#[path = "bank_join/evm.rs"]
mod evm;
#[path = "bank_join/proof.rs"]
mod proof;
use evm::{Order, Origin};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Key = [u8; 32];

fn digest(fields: &[&[u8]]) -> Key {
    let mut h = Keccak256::new();
    for f in fields {
        h.update(f);
    }
    h.finalize().into()
}
fn require(ok: bool, msg: impl AsRef<str>) -> Result<()> {
    if !ok {
        return Err(msg.as_ref().to_owned().into());
    }
    Ok(())
}
fn string(v: &Value) -> Result<&str> {
    v.as_str().ok_or_else(|| "missing string".into())
}
fn number(v: &Value) -> Result<u64> {
    v.as_u64().ok_or_else(|| "missing number".into())
}
fn fixed<const N: usize>(v: &Value) -> Result<[u8; N]> {
    let mut b = [0; N];
    hex::decode_to_slice(string(v)?, &mut b)?;
    Ok(b)
}
fn read(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}
fn binary(var: &str, name: &str) -> Result<PathBuf> {
    Ok(env::var_os(var)
        .map(PathBuf::from)
        .unwrap_or(env::current_exe()?.with_file_name(name))
        .canonicalize()
        .map_err(|e| format!("{var}: {e}"))?)
}
fn capture(
    base: &Path,
    origin: &mut Origin,
    joined: bool,
    approved: Key,
) -> Result<(Vec<Order>, Value)> {
    let mut cmd = Command::new(binary("BANK_CAPTURE", "bank-capture")?);
    cmd.arg(base);
    if !joined {
        cmd.arg("--open-code");
    }
    let mut child = cmd.stdout(Stdio::piped()).stdin(Stdio::piped()).spawn()?;
    let session = (|| -> Result<(Vec<Order>, Value)> {
        let mut reader = BufReader::new(child.stdout.take().ok_or("capture output")?);
        let mut writer = child.stdin.take().ok_or("capture input")?;
        let mut receive = || -> Result<Value> {
            let mut line = String::new();
            require(
                reader.read_line(&mut line)? > 0,
                "unexpected EOF from bank-capture",
            )?;
            Ok(serde_json::from_str(&line)?)
        };
        let mut orders = Vec::new();
        let mut proposal = receive()?;
        // The validator is now up and blocked on the controller's reply.
        // Hold the receiver's enrollment across the capture and offline replay.
        let enrolled = bank::local_anchor(approved)?;
        for name in ["fill", "expire", "second"] {
            if name != "fill" {
                proposal = receive()?;
            }
            require(
                proposal["program"] == enrolled["program"]
                    && proposal["genesis"] == enrolled["genesis"],
                "wrong capture deployment before funding",
            )?;
            let mut order = origin.prepare(name, &proposal)?;
            writeln!(
                writer,
                "{}",
                json!({"terms":hex::encode(&order.terms),"payee":hex::encode(order.payee)})
            )?;
            writer.flush()?;
            origin.fund(&mut order, &receive()?)?;
            writeln!(writer, "{}", json!({"pin":hex::encode(order.pin)}))?;
            writer.flush()?;
            println!("{name} funded {}", hex::encode(order.pin));
            orders.push(order);
        }
        let receipt = receive()?;
        require(
            receipt["op"] == "captured" && receipt["funding"] == "interactive",
            "incomplete interactive capture",
        )?;
        Ok((orders, enrolled))
    })();
    // Closing stdin on errors lets the capture process stop its own validator.
    let status = child.wait()?;
    let orders = session?;
    require(status.success(), "capture failed")?;
    Ok(orders)
}

fn main() -> Result<()> {
    let args: Vec<String> = env::args().skip(1).collect();
    let (name, joined) = match args.as_slice() {
        [d] => (d, false),
        [d, m] if m == "--open-code" || m == "--joined" => (d, m == "--joined"),
        _ => return Err("bank-join NEW_DIRECTORY [--open-code|--joined]".into()),
    };
    let cert = env::var_os("FROZEN_CERT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("agave/target/debug/frozen-cert")
        })
        .canonicalize()?;
    let exporter = binary("BANK_EXPORT", "bank-export")?;
    let program = Path::new("program.so").canonicalize()?;
    let approved: Key = Sha256::digest(fs::read(&program)?).into();
    let base = env::var_os("DREGGFERENCE")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../dreggference"));
    fs::DirBuilder::new().mode(0o700).create(name)?;
    let dest = Path::new(name).canonicalize()?;
    let mut gate = joined.then(|| proof::Gate::new(&dest)).transpose()?;
    let captured = dest.join("capture");
    let exported = dest.join("export");
    let tmp = tempfile::tempdir()?;
    let mut origin = Origin::new(&base, tmp.path())?;
    let (mut orders, enrolled) = capture(&captured, &mut origin, joined, approved)?;
    fs::write(
        dest.join("receiver.json"),
        serde_json::to_vec_pretty(&enrolled)?,
    )?;
    let original = read(&captured.join("policy.json"))?;
    require(
        Command::new(exporter)
            .arg(&captured)
            .arg(&program)
            .arg(&exported)
            .env("FROZEN_CERT", &cert)
            .status()?
            .success(),
        "bank export failed",
    )?;
    let anchor = read(&exported.join("anchor.json"))?;
    require(
        anchor == enrolled,
        "export differs from pre-funding enrollment",
    )?;
    let policy = read(&exported.join("policy.json"))?;
    require(
        policy == original && fixed::<32>(&anchor["elf"])? == approved,
        "export policy or approved ELF changed",
    )?;
    let mut records = Vec::new();
    for o in &orders {
        let label = if o.name == "fill" { "credit" } else { &o.name };
        let mut request = policy[label].clone();
        request["outcome"] = json!(if label == "credit" { "fill" } else { "expiry" });
        require(
            fixed::<32>(&anchor["genesis"])? == o.genesis
                && fixed::<32>(&anchor["program"])? == o.program
                && request["tier"] == 1
                && request["terms"] == hex::encode(&o.terms)
                && request["pin"] == hex::encode(o.pin)
                && request["payer"] == hex::encode(o.payer)
                && request["payee"] == hex::encode(o.payee),
            "funded order mismatch",
        )?;
        origin.check(o, 1)?;
        let edge = read(&exported.join(format!("{label}.json")))?;
        let later = label == "credit" || request["reobserved"] == true;
        let record = if let Some(checker) = &mut gate {
            // In this profile deployment continuity comes from the stopped
            // ledger replay in bank-export. The XOF proof covers the delta.
            let record = bank::accept(&cert, &anchor, &request, &edge, later)?;
            checker.check(label, &anchor, &request, &edge, &record)?;
            record
        } else {
            require(later, "expected a later code-opening credit")?;
            bank::observe_credits(&cert, &anchor, &[&request], &edge)?[0]
        };
        require(
            request["record"] == hex::encode(record)
                && edge["record"] == request["record"]
                && record[136] == if label == "credit" { 1 } else { 2 },
            "unexpected record",
        )?;
        println!(
            "verified {label} slot {} root {}",
            edge["slot"],
            hex::encode(digest(&[b"JSP2REV1/ACCOUNT/v1", &record]))
        );
        records.push(record);
    }
    require(records[1] != records[2], "duplicate expiry")?;
    for (i, r) in records.iter().enumerate() {
        let (o, later) = orders[i..].split_first_mut().ok_or("missing order")?;
        let sibling = if i == 1 {
            Some(later.first().ok_or("missing sibling")?)
        } else {
            None
        };
        let result = origin.finish(o, r, sibling)?;
        fs::write(
            dest.join(format!("{}.result", o.name)),
            serde_json::to_vec_pretty(&result)?,
        )?;
        println!(
            "{} {} solver={} maker={} rejected={}",
            o.name,
            result["outcome"],
            result["solver_delta"],
            result["maker_delta"],
            result["rejected"].as_array().unwrap().len()
        );
    }
    Ok(())
}
