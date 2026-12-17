//! Optional read-only projection of the local paid client's heartbeat.
//! A status snapshot conveys neither a proof nor payment authority.
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    io::Read,
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};

const MODEL: &str = "Ternary-Bonsai-2-2B";
const ROOT: &str = "24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e";
const MAX_BYTES: u64 = 4096;

#[derive(Deserialize)]
struct Snapshot {
    model: String,
    model_commitment: String,
    ready: bool,
    phase: String,
    verified_ticks: u64,
    max_ticks: u64,
    updated_unix_s: u64,
}

fn project(bytes: &[u8], now: u64) -> Option<Value> {
    let s: Snapshot = serde_json::from_slice(bytes).ok()?;
    if bytes.len() as u64 > MAX_BYTES
        || s.model != MODEL
        || s.model_commitment != ROOT
        || now.checked_sub(s.updated_unix_s)? > 60
        || s.verified_ticks > s.max_ticks
        || s.max_ticks > 16
        || s.ready != (s.phase == "ready")
        || !matches!(
            s.phase.as_str(),
            "loading"
                | "approval"
                | "funding"
                | "ready"
                | "proving"
                | "awaiting_ack"
                | "exhausted"
                | "expired"
                | "error"
                | "offline"
        )
    {
        return None;
    }
    Some(
        json!({"model":MODEL,"model_commitment":ROOT,"ready":s.ready,
        "verified_ticks":s.verified_ticks,"max_ticks":s.max_ticks,
        "updated_unix_s":s.updated_unix_s,"phase":s.phase}),
    )
}

pub(super) fn snapshot(path: &Path) -> Option<Value> {
    if !path.is_absolute() || !path.is_file() {
        return None;
    }
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .ok()?
        .take(MAX_BYTES + 1)
        .read_to_end(&mut bytes)
        .ok()?;
    project(
        &bytes,
        SystemTime::now().duration_since(UNIX_EPOCH).ok()?.as_secs(),
    )
}

pub(super) fn read() -> Value {
    std::env::var_os("DREGG_INFERENCE_STATUS")
        .and_then(|p| snapshot(Path::new(&p)))
        .unwrap_or_else(|| json!({"ready":false,"phase":"unavailable"}))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn pinned_fresh_status_only() {
        let s = json!({"model":MODEL,"model_commitment":ROOT,"ready":false,"phase":"proving",
            "verified_ticks":2,"max_ticks":4,"updated_unix_s":100,"prompt":"discard"});
        let read = |v: &Value, now| project(&serde_json::to_vec(v).unwrap(), now);
        let safe = read(&s, 160).unwrap();
        assert_eq!(safe["verified_ticks"], 2);
        assert!(safe.get("prompt").is_none());
        assert!(read(&s, 161).is_none() && read(&s, 99).is_none());
        let mut delivering = s.clone();
        delivering["phase"] = json!("awaiting_ack");
        delivering["verified_ticks"] = json!(4);
        assert_eq!(read(&delivering, 100).unwrap()["ready"], false);
        delivering["ready"] = json!(true);
        assert!(read(&delivering, 100).is_none());
        let mut ready = s.clone();
        ready["phase"] = json!("ready");
        ready["ready"] = json!(true);
        assert!(read(&ready, 100).is_some());
        ready["extra"] = json!(" ".repeat(4096));
        assert!(read(&ready, 100).is_none());
        for (field, bad) in [
            ("model", json!("other")),
            ("model_commitment", json!("other")),
            ("phase", json!("other")),
            ("verified_ticks", json!(5)),
            ("ready", json!("true")),
            ("ready", json!(true)),
            ("max_ticks", json!(17)),
        ] {
            let mut changed = s.clone();
            changed[field] = bad;
            assert!(read(&changed, 100).is_none());
        }
    }
}
