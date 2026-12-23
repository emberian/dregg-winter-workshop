//! The detached report of an R1 order, read with the buyer, provider, model and signing service offline.
use ed25519_dalek::{Signature, VerifyingKey};
use serde_json::Value;
use std::{path::Path, process::Command};

fn from_hex<const N: usize>(value: &Value) -> [u8; N] {
    let text = value.as_str().unwrap();
    assert_eq!(text.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
}

/// The signed envelope exactly as the order host exports it. With one
/// retained key file, two exports of an unchanged order are the same bytes.
pub fn export(order: &Path, key: &Path) -> Vec<u8> {
    let report = Command::new(env!("CARGO_BIN_EXE_market-node"))
        .env_clear()
        .env("DSIG_THREADS", "2")
        .env("RAYON_NUM_THREADS", "2")
        .arg("r1-receipt")
        .arg(order)
        .arg(key)
        .output()
        .unwrap();
    assert!(
        report.status.success(),
        "{}",
        String::from_utf8_lossy(&report.stderr)
    );
    report.stdout
}

/// Check the envelope's signature under its own key and return the report.
pub fn payload(envelope: &[u8]) -> Value {
    let e: Value = serde_json::from_slice(envelope).unwrap();
    let key = VerifyingKey::from_bytes(&from_hex(&e["public_key"])).unwrap();
    let payload = e["payload"].as_str().unwrap();
    key.verify_strict(
        format!("DreggFi/R1/receipt/v1\0{payload}").as_bytes(),
        &Signature::from_bytes(&from_hex(&e["signature"])),
    )
    .unwrap();
    serde_json::from_str(payload).unwrap()
}

pub fn inspect(order: &Path) -> Value {
    let signer = tempfile::Builder::new()
        .permissions(<std::fs::Permissions as std::os::unix::fs::PermissionsExt>::from_mode(0o700))
        .tempdir()
        .unwrap();
    payload(&export(order, &signer.path().join("key")))
}
