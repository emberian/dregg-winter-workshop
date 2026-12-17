//! Cold bank observations. The test fixture pins are used only by 'test'.
//! Receiver paths take independent policy and never enroll the packet's sender.
use checkpoint_relay::{bank, deployment};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};
#[path = "bank_replay/controls.rs"]
mod controls;
#[path = "bank_replay/trace.rs"]
mod trace;

type Check<T> = Result<T, String>;
const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const NAMES: [&str; 3] = ["credit", "expire", "second"];

fn bytes(path: impl AsRef<Path>) -> Check<Vec<u8>> {
    let path = path.as_ref();
    let mut out = Vec::new();
    let limit = 32 << 20;
    fs::File::open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?
        .take(limit + 1)
        .read_to_end(&mut out)
        .map_err(|e| e.to_string())?;
    if out.len() > limit as usize {
        return Err("file too large".into());
    }
    Ok(out)
}
fn read(path: impl AsRef<Path>) -> Check<Value> {
    serde_json::from_slice(&bytes(path)?).map_err(|e| e.to_string())
}
fn receive(cert: &Path, pins: &Value, packet: &Value, history: bool) -> Check<Value> {
    let policy = &pins["policy"];
    let a = &pins["anchor"];
    let records = if history {
        bank::recover(cert, pins, packet)?
    } else {
        let mut reads = bank::observe_credits(cert, a, &[&policy["credit"]], &packet["credit"])?;
        reads.extend(bank::observe_credits(
            cert,
            a,
            &[&policy["expire"], &policy["second"]],
            &packet["expire"],
        )?);
        reads
    };
    if records.len() != 3 {
        return Err("incomplete projection".into());
    }
    let mut out = json!({});
    for (name, record) in NAMES.iter().zip(records) {
        out[*name] = json!(hex::encode(record));
    }
    Ok(out)
}

/// Run7 requires an independently checked deployment history. The rollback
/// observation concerns the net marker change and makes no absence claim.
fn run7(
    cert: &Path,
    pins: &Value,
    mut load: impl FnMut(&str) -> Check<Value>,
    recovery: bool,
) -> Check<Value> {
    let a = &pins["anchor"];
    let p = &pins["policy"];
    let mut out = json!({});
    for name in NAMES {
        let record = bank::accept(
            cert,
            a,
            &p[name],
            &load(name)?,
            name == "credit" || p[name]["reobserved"] == true,
        )?;
        out[name] = json!(hex::encode(record));
    }
    if out["expire"] == out["second"] {
        return Err("duplicate expiry".into());
    }
    if !recovery {
        let record = bank::accept(cert, a, &p["fill"], &load("fill")?, false)?;
        out["fill"] = json!(hex::encode(record));
        if out["fill"] != out["credit"] {
            return Err("credit changed record".into());
        }
        let rollback = load("rollback")?;
        let opened = bank::authenticate(cert, a, &rollback)?;
        if rollback["slot"] != p["rollback"]
            || opened.rows.iter().any(|row| row.key == record[64..96])
        {
            return Err("rollback marker".into());
        }
    }
    Ok(out)
}

fn main() -> Check<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let cert = env::var_os("FROZEN_CERT")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(ROOT).join("agave/target/debug/frozen-cert"));
    const USAGE: &str = concat!(
        "bank-replay test [ELF] | xof | trace DIR | pack ARCHIVE OUTPUT [--history] [--full] | ",
        "receive PACKET PINS ELF|--full [--history] | verify RUN7_DIRECTORY PINS [--recovery]"
    );
    match args.first().map(String::as_str) {
        Some("xof") if args.len() == 1 => {
            // Leaf primitive for the Lean replay. Only the caller selects
            // the encoded account image. No state or verification flags.
            let max = 73 + (10 << 20);
            let mut bytes = Vec::new();
            std::io::stdin()
                .lock()
                .take(max + 1)
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            if !(73..=max).contains(&(bytes.len() as u64)) {
                return Err("account image size".into());
            }
            let mut result = [0u8; 2048];
            blake3::Hasher::new()
                .update(&bytes)
                .finalize_xof()
                .fill(&mut result);
            std::io::stdout()
                .lock()
                .write_all(&result)
                .map_err(|e| e.to_string())
        }
        Some("trace") if args.len() == 2 => trace::run(&cert, Path::new(&args[1])),
        Some("test") if args.len() <= 2 => controls::run(&cert, args.get(1).map(Path::new)),
        Some("pack")
            if (3..=5).contains(&args.len())
                && args[3..]
                    .iter()
                    .all(|x| matches!(x.as_str(), "--history" | "--full")) =>
        {
            let packet = deployment::pack(
                &bytes(&args[1])?,
                !args[3..].iter().any(|x| x == "--full"),
                args[3..].iter().any(|x| x == "--history"),
            )?;
            fs::write(&args[2], packet).map_err(|e| e.to_string())
        }
        Some("receive") if args.len() == 4 || (args.len() == 5 && args[4] == "--history") => {
            let pins = read(&args[2])?;
            let elf = if args[3] == "--full" {
                None
            } else {
                Some(bytes(&args[3])?)
            };
            let restored = deployment::restore(&bytes(&args[1])?, &pins, elf.as_deref())?;
            println!("{}", receive(&cert, &pins, &restored, args.len() == 5)?);
            Ok(())
        }
        Some("verify") if args.len() == 3 || (args.len() == 4 && args[3] == "--recovery") => {
            let d = Path::new(&args[1]);
            let out = run7(
                &cert,
                &read(&args[2])?,
                |name| read(d.join(format!("{name}.json"))),
                args.len() == 4,
            )?;
            println!("{out}");
            Ok(())
        }
        _ => Err(USAGE.into()),
    }
}
