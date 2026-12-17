use super::*;
use serde_json::{json, Value};
use std::{fs, os::unix::fs::DirBuilderExt, path::PathBuf, thread};

// The node side takes the approved result digest as input. The corresponding
// native_r1 workspace test has the live buyer, funding and arithmetic verifier.
#[test]
#[ignore = "requires an authenticated projection 24 in DWW_R1_CAPTURE"]
fn concurrent_holders_and_detached_reader() -> Result<()> {
    let input = PathBuf::from(env::var_os("DWW_R1_CAPTURE").ok_or("private capture required")?);
    let root = tempfile::tempdir()?;
    let dir = |name: &str| -> Result<PathBuf> {
        let path = root.path().join(name);
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        Ok(path)
    };
    let state = dir("state")?;
    let trust = dir("trust")?;
    let custody = dir("custody")?;
    let pins: Value = read(&input.join("pins.json"), 4096)?;
    let order = json!({
        "mandate":hex(&random()), "request_sha256":pins["request_sha256"],
        "channel":pins["channel"], "mldsa44_pin":pins["mldsa44_pin"],
        "seq":24, "price_wei":1_000_000_000_000u64, "tick":1
    });
    fs::write(state.join("order.json"), serde_json::to_vec(&order)?)?;
    fs::copy(input.join("request.json"), state.join("request.json"))?;
    let call = |name: &str, extra: &[&str]| -> Result<Value> {
        let mut args = vec![
            name.to_string(),
            state.display().to_string(),
            trust.display().to_string(),
        ];
        args.extend(extra.iter().map(|s| s.to_string()));
        Ok(serde_json::from_str(&run(&args)?)?)
    };
    let suspended = call("suspend", &[])?;
    assert_eq!(suspended["phase"], "suspended");
    assert_eq!(suspended["spent"], 0);
    assert_eq!(call("inspect", &[])?, suspended);
    let mut reply: Value = read(&input.join("receipt.json"), 8 << 20)?;
    reply["seq"] = json!(24);
    let bytes = serde_json::to_vec(&reply)?;
    let result = hex(&Sha256::digest(&bytes));
    fs::write(custody.join("receipt.json"), bytes)?;
    let grant = [custody.to_str().unwrap(), &result];
    let parked = call("certify", &grant)?;
    assert_eq!(parked["phase"], "parked");
    assert_eq!(parked["spent"], 0);
    assert_eq!(parked["form"], suspended["form"]);
    // All future invocations have access to public roots alone.
    fs::rename(trust.join("checker.seed"), root.path().join("offline"))?;
    assert_eq!(call("certify", &grant)?, parked);
    fs::rename(&custody, root.path().join("unavailable"))?;
    let charged = thread::scope(|scope| {
        let contender = scope.spawn(|| call("charge", &[]).unwrap());
        let first = call("charge", &[]).unwrap();
        assert_eq!(first, contender.join().unwrap());
        first
    });
    assert_eq!(charged["phase"], "charged");
    assert_eq!(charged["spent"], 1);
    assert_eq!(charged["result"], result);
    assert_eq!(charged["receipt_digest"], parked["receipt_digest"]);
    assert_eq!(charged["form"], suspended["form"]);
    assert_eq!(call("charge", &[])?, charged);
    let reader = dir("reader")?;
    fs::copy(trust.join("head.json"), reader.join("head.json"))?;
    let archive = root.path().join("portable");
    assert_eq!(call("export", &[archive.to_str().unwrap()])?, charged);
    assert_eq!(archive.read_dir()?.count(), 3);
    fs::rename(&state, root.path().join("retired-state"))?;
    fs::rename(&trust, root.path().join("retired-trust"))?;
    let inspected: Value = serde_json::from_str(&run(&[
        "inspect".into(),
        archive.display().to_string(),
        reader.display().to_string(),
    ])?)?;
    assert_eq!(inspected, charged);
    Ok(())
}
