//! Compare the two signed local histories and emit the journal's two clocks.
//! `--enroll-local` is reserved for the trusted capture side. The cold path
//! reads independently supplied pins and never writes them.
#[path = "policy_history/log.rs"]
mod log;
#[cfg(test)]
#[path = "policy_history/tests.rs"]
mod tests;
#[path = "policy_history/tree.rs"]
mod tree;

use log::{Decision, Document, History, Pins};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    env,
    fs::{self, File},
    io::Write,
    path::Path,
    process::Command,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const ISSUE: u64 = 10_002;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receiver {
    extended: Pins,
    steady: Pins,
}

fn parse<T: DeserializeOwned + Serialize>(bytes: &[u8]) -> Result<T> {
    // The typed decode rejects duplicate/unknown fields. Also reject positional
    // arrays in place of objects, and explicit null in place of an absent cursor.
    let data: T = serde_json::from_slice(bytes)?;
    if serde_json::to_value(&data)? != serde_json::from_slice::<Value>(bytes)? {
        return Err("noncanonical policy document shape".into());
    }
    Ok(data)
}

fn read(path: &Path) -> Result<Document> {
    parse(&fs::read(path)?)
}

fn enroll(capture: &Path, receiver: &Path) -> Result<()> {
    let pins = Receiver {
        extended: read(&capture.join("extended.json"))?.enroll()?,
        steady: read(&capture.join("steady.json"))?.enroll()?,
    };
    let bytes = serde_json::to_vec_pretty(&pins)?;
    let mut file = File::create_new(receiver)?;
    file.write_all(&bytes)?;
    file.write_all(b"\n")?;
    file.sync_all()?;
    Ok(())
}

fn query(history: &History, issued: u64, compiler: &Path) -> Result<Decision> {
    let decision = history.query(issued)?;
    let spans: Vec<_> = history
        .spans()
        .map(|(a, b, w)| format!("{a}:{b}:{w}"))
        .collect();
    let policy = |args: &[String]| -> Result<String> {
        let output = Command::new(compiler.join("policy"))
            .args(args)
            .args(&spans)
            .output()?;
        if !output.status.success() {
            return Err("native Lean policy declined the query".into());
        }
        Ok(String::from_utf8(output.stdout)?.trim().to_owned())
    };
    let latest = policy(&[issued.to_string()])?;
    let expected = decision
        .latest_open
        .map_or_else(|| "none".to_string(), |slot| slot.to_string());
    if latest != expected {
        return Err("latest opening disagrees with Lean".into());
    }
    if let Some(cutoff) = decision.cutoff {
        if policy(&["cutoff".into(), history.through.to_string()])? != cutoff.to_string() {
            return Err("historical cutoff disagrees with Lean".into());
        }
    }
    Ok(decision)
}

fn disclosure(compiler: &Path, a: &Decision, b: &Decision) -> Result<()> {
    let bit = |d: &Decision| -> Result<u8> { Ok(d.live.ok_or("missing live decision")?.into()) };
    // If free retention is allowed the same action can serve both histories.
    // Prompt disposal requires distinguishing them by the historical live bit.
    for (args, expected) in [
        (["1".into(), "0:0".into(), "1:0".into()], None),
        (["1".into(), "0,1:0".into(), "1:0".into()], Some(json!([]))),
        (
            [
                "1,1".into(),
                format!("0:0,{}", bit(a)?),
                format!("1:0,{}", bit(b)?),
            ],
            Some(json!([1])),
        ),
    ] {
        let output = Command::new(compiler.join("message")).args(args).output()?;
        let table: Value = serde_json::from_slice(&output.stdout)?;
        let valid = match expected {
            Some(fields) => {
                output.status.success() && table["status"] == "ok" && table["fields"] == fields
            }
            None => output.status.code() == Some(1) && table["status"] == "impossible",
        };
        if !valid {
            return Err("unexpected disclosure decision".into());
        }
    }
    Ok(())
}

fn compare(capture: &Path, receiver: &Path, compiler: &Path) -> Result<[u64; 2]> {
    let pins: Receiver = parse(&fs::read(receiver)?)?;
    let observe = |name: &str, expected: &Pins| -> Result<(History, Decision)> {
        let path = capture.join(format!("{name}.json"));
        let history = read(&path)?.check(expected)?;
        let horizon = history.through;
        let (left, right) = history.split(1)?;
        let right = right
            .document()
            .check(&[left.pins()[1].clone(), expected[1].clone()])?;
        let folded = left.reduce(horizon)?.join(right.reduce(horizon)?)?;
        if folded != history.reduce(horizon)? || left.join(right)? != history {
            return Err("split history changed the reduction".into());
        }
        // Reopen with only the capture, independently enrolled pins, question
        // and compiler. The child executes both native Lean policy queries.
        let output = Command::new(env::current_exe()?)
            .arg("query")
            .arg(path)
            .args(expected)
            .arg(ISSUE.to_string())
            .arg("--compiler")
            .arg(compiler)
            .output()?;
        if !output.status.success() {
            return Err(format!(
                "cold {name} reader failed: {}",
                String::from_utf8_lossy(&output.stderr)
            )
            .into());
        }
        let cold: Decision = parse(&output.stdout)?;
        if cold != history.query(ISSUE)? || folded.cutoff() != cold.cutoff {
            return Err("cold decision disagrees with local fold".into());
        }
        eprintln!("{name} {}", serde_json::to_string(&cold)?);
        Ok((history, cold))
    };
    let (steady, a) = observe("steady", &pins.steady)?;
    let (extended, b) = observe("extended", &pins.extended)?;
    if pins.steady[0] != pins.extended[0]
        || pins.steady[1] == pins.extended[1]
        || !steady.same_state(&extended)
        || a.through != 65_000
        || b.through != 65_000
        || a.deadline != Some(63_432)
        || b.deadline != Some(71_030)
        || read(&capture.join("steady.json"))?
            .check(&pins.extended)
            .is_ok()
        || steady.split(1)?.0.join(extended.split(1)?.1).is_ok()
    {
        return Err("unexpected signed history endpoints or crossed replay".into());
    }
    disclosure(compiler, &a, &b)?;
    Ok([
        a.watermark.ok_or("missing steady clock")?,
        b.watermark.ok_or("missing extended clock")?,
    ])
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, rest @ ..] if cmd == "tree" => tree::run(rest),
        [capture, receiver, flag] if flag == "--enroll-local" =>
            enroll(Path::new(capture), Path::new(receiver)),
        [capture, receiver, flag, compiler] if flag == "--compiler" => {
            let [steady, extended] = compare(Path::new(capture), Path::new(receiver), Path::new(compiler))?;
            println!("[{steady}, {extended}]");
            Ok(())
        }
        [cmd, path, start, end, issued, flag, compiler] if cmd == "query" && flag == "--compiler" => {
            let history = read(Path::new(path))?.check(&[start.clone(), end.clone()])?;
            println!("{}", serde_json::to_string(&query(&history, issued.parse()?, Path::new(compiler))?)?);
            Ok(())
        }
        _ => Err("usage: policy-history CAPTURE RECEIVER (--compiler DIR | --enroll-local)\n       policy-history query FILE START_PIN END_PIN ISSUED --compiler DIR".into()),
    }
}
