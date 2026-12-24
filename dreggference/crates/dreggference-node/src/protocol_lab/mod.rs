// SPDX-License-Identifier: AGPL-3.0-or-later
//! Developer protocol workbench: `/v1/lab/*` JSON routes that run the real constructions on demand.
//!
//! Every route executes the library code it names (`dreggference_sdk::oblivious_naming`,
//! `dsig_dark_coord::cuckoo_module_ble`, `panzk_zkvm::{prefix_umem, soonvar, lair, bushel_host,
//! commons_mind, reflective_tactics}`) and reports what that code returned: digests, byte sizes,
//! verdicts, refusal reasons and wall-clock timings. Nothing in a response is a canned value.
//!
//! The workbench state lives behind its own locks, apart from the daemon's ledger state, so a slow
//! proof never holds the daemon's lock. At most [`MAX_INFLIGHT_LAB_JOBS`] lab requests run at once;
//! further requests get HTTP 429.
//!
//! Routes (all `POST`, JSON body; an empty body is `{}`), plus `GET /v1/lab/catalog`:
//! - `/v1/lab/{market,projection,tab}/run` (independent local protocol roles)
//! - `/v1/lab/naming/register`, `/v1/lab/naming/pir-query`, `/v1/lab/naming/directory` ([`naming`])
//! - `/v1/lab/ble/demo` ([`ble`])
//! - `/v1/lab/grants/step` ([`grants`])
//! - `/v1/lab/lair/step` ([`lair`])
//! - `/v1/lab/poa/step` ([`poa`])
//! - `/v1/lab/zolean/prove` ([`zolean`])

use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use serde_json::{json, Value};

pub mod ble;
pub mod grants;
pub mod lair;
mod market;
pub mod naming;
pub mod poa;
mod toolcalls;
mod toolcall_episode;
mod projection;
mod tab;
pub mod zolean;

/// Upper bound on concurrently running lab requests (each may run a prover for seconds).
pub const MAX_INFLIGHT_LAB_JOBS: usize = 2;

/// Largest accepted lab request body.
pub const MAX_LAB_BODY_BYTES: usize = 64 * 1024;

static LAB_INFLIGHT: AtomicUsize = AtomicUsize::new(0);

struct InflightGuard;

impl InflightGuard {
    fn acquire() -> Option<Self> {
        let prev = LAB_INFLIGHT.fetch_add(1, Ordering::SeqCst);
        if prev >= MAX_INFLIGHT_LAB_JOBS {
            LAB_INFLIGHT.fetch_sub(1, Ordering::SeqCst);
            None
        } else {
            Some(Self)
        }
    }
}

impl Drop for InflightGuard {
    fn drop(&mut self) {
        LAB_INFLIGHT.fetch_sub(1, Ordering::SeqCst);
    }
}

/// One lab route: method, path and a one-line description (served by `GET /v1/lab/catalog`).
pub const LAB_ROUTES: &[(&str, &str, &str)] = &[
    ("GET", "/v1/lab/catalog", "this list"),
    ("POST", "/v1/lab/market/run", "Check signed worker adverts and select a worker for a model"),
    ("POST", "/v1/lab/projection/run", "Verify a worker's signed encrypted projection before decryption"),
    ("POST", "/v1/lab/tab/run", "Release PayWord ticks and collect against a local tab"),
    ("POST", "/v1/lab/naming/register", "zero-reveal ObliviousNaming registration (4 scope modes) into the lab directory"),
    ("POST", "/v1/lab/naming/pir-query", "BsgsSubringEngine EpochPIR lookup: hit or gap-miss with gap bounds"),
    ("POST", "/v1/lab/naming/directory", "the lab directory as published: roots, epoch, and each occupied slot's key"),
    ("POST", "/v1/lab/ble/demo", "DRGBLE1 depth-12 ternary Cuckoo BLE: register, encrypt, prove, decrypt, roommate isolation"),
    ("POST", "/v1/lab/grants/step", "Authmesh grants: delegate, narrow, present a chain for a call; refusals name the clause"),
    ("POST", "/v1/lab/toolcalls/step", "Tool calls under a bench grant: the desk releases the credential into one pqtlsn-witnessed call; refusals name the clause"),
    ("POST", "/v1/lab/lair/step", "PrefixRadixUmem blind frames, Soonvar pipelining + LVar narrowing, reactive triggers, RatchetOptimize trials"),
    ("POST", "/v1/lab/poa/step", "Public Operatorless Agent (CommonsMind) state machine steps"),
    ("POST", "/v1/lab/zolean/prove", "reflective tactic runs on the SemVm prover with negative traps"),
];

/// Dispatches a `/v1/lab/*` request. Returns `None` when `path` is not a lab route, so the caller
/// can fall through to its own 404.
pub fn handle_lab_request(method: &str, path: &str, raw_body: &[u8]) -> Option<(u16, Value)> {
    if !path.starts_with("/v1/lab/") {
        return None;
    }
    if method == "GET" && path == "/v1/lab/catalog" {
        let routes: Vec<Value> = LAB_ROUTES
            .iter()
            .map(|(m, p, d)| json!({"method": m, "path": p, "description": d}))
            .collect();
        return Some((200, json!({"routes": routes, "max_inflight": MAX_INFLIGHT_LAB_JOBS})));
    }
    if method != "POST" {
        return Some((405, json!({"error": format!("{method} not allowed on {path}")})));
    }
    let handler: fn(&Value) -> (u16, Value) = match path {
        "/v1/lab/market/run" => market::handle_run,
        "/v1/lab/projection/run" => projection::handle_run,
        "/v1/lab/tab/run" => tab::handle_run,
        "/v1/lab/naming/register" => naming::handle_register,
        "/v1/lab/naming/pir-query" => naming::handle_pir_query,
        "/v1/lab/naming/directory" => naming::handle_directory,
        "/v1/lab/ble/demo" => ble::handle_demo,
        "/v1/lab/grants/step" => grants::handle_step,
        "/v1/lab/toolcalls/step" => toolcalls::handle_step,
        "/v1/lab/lair/step" => lair::handle_step,
        "/v1/lab/poa/step" => poa::handle_step,
        "/v1/lab/zolean/prove" => zolean::handle_prove,
        _ => return Some((404, json!({"error": format!("unknown lab route {path}")}))),
    };
    if raw_body.len() > MAX_LAB_BODY_BYTES {
        return Some((413, json!({"error": "lab request body exceeds 64 KiB"})));
    }
    let body: Value = if raw_body.iter().all(|b| b.is_ascii_whitespace()) {
        json!({})
    } else {
        match serde_json::from_slice(raw_body) {
            Ok(v @ Value::Object(_)) => v,
            Ok(_) => return Some((400, json!({"error": "lab request body must be a JSON object"}))),
            Err(e) => return Some((400, json!({"error": format!("invalid JSON body: {e}")}))),
        }
    };
    let Some(_guard) = InflightGuard::acquire() else {
        return Some((429, json!({"error": "lab is busy; retry shortly", "max_inflight": MAX_INFLIGHT_LAB_JOBS})));
    };
    let started = Instant::now();
    let (status, mut resp) = handler(&body);
    if let Value::Object(map) = &mut resp {
        map.insert("route".into(), json!(path));
        map.insert("total_ms".into(), json!(ms_since(started)));
    }
    Some((status, resp))
}

/// Lowercase hex.
pub fn hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }
    s
}

/// Public fixture selector shared by the three local role demonstrations.
fn demo_seed(body: &Value) -> Result<u16, (u16, Value)> {
    body.get("seed")
        .and_then(Value::as_u64)
        .and_then(|seed| u16::try_from(seed).ok())
        .ok_or_else(|| bad_request("seed must be an integer from 0 through 65535"))
}

/// Milliseconds elapsed since `t`, with microsecond resolution.
pub fn ms_since(t: Instant) -> f64 {
    (t.elapsed().as_micros() as f64) / 1000.0
}

/// Reads an optional string field.
pub fn str_field<'a>(body: &'a Value, key: &str) -> Option<&'a str> {
    body.get(key).and_then(Value::as_str)
}

/// Reads an optional boolean field, defaulting to `false`.
pub fn bool_field(body: &Value, key: &str) -> bool {
    body.get(key).and_then(Value::as_bool).unwrap_or(false)
}

/// A `400` response carrying `msg`.
pub fn bad_request(msg: impl Into<String>) -> (u16, Value) {
    (400, json!({"error": msg.into()}))
}

/// A `422` response: the request was well formed and the construction refused it. Used for
/// refusals the caller asked to see only when the route itself could not produce a report.
pub fn refused(msg: impl Into<String>) -> (u16, Value) {
    (422, json!({"error": msg.into()}))
}

/// Test-side router call: lab tests run in parallel and share the in-flight cap, so this waits
/// for a free slot instead of reporting the server's 429.
#[cfg(test)]
pub(crate) fn route_waiting(method: &str, path: &str, raw_body: &[u8]) -> (u16, Value) {
    let deadline = Instant::now() + std::time::Duration::from_secs(120);
    loop {
        let resp = handle_lab_request(method, path, raw_body).expect("lab route");
        if resp.0 != 429 || Instant::now() > deadline {
            return resp;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn non_lab_paths_fall_through() {
        assert!(handle_lab_request("POST", "/v1/wibe/claim", b"{}").is_none());
    }

    #[test]
    fn catalog_lists_every_post_route() {
        let (status, v) = handle_lab_request("GET", "/v1/lab/catalog", b"").unwrap();
        assert_eq!(status, 200);
        assert_eq!(v["routes"].as_array().unwrap().len(), LAB_ROUTES.len());
    }

    #[test]
    fn role_demos_validate_fixture_selectors() {
        for seed in [0, 65_535] {
            assert_eq!(demo_seed(&json!({"seed": seed})), Ok(seed));
        }
        for path in ["/v1/lab/market/run", "/v1/lab/projection/run", "/v1/lab/tab/run"] {
            for seed in [json!(null), json!(-1), json!(65_536), json!(0.5), json!("7")] {
                let body = json!({"seed": seed, "ticks": 1}).to_string();
                let (status, resp) = route_waiting("POST", path, body.as_bytes());
                assert_eq!(status, 400, "{path} accepted {body}");
                assert_eq!(resp["route"], path);
                assert!(resp["error"].is_string());
            }
        }
    }

    #[test]
    fn malformed_bodies_are_rejected_before_any_work() {
        let (s, _) = handle_lab_request("POST", "/v1/lab/ble/demo", b"[1,2]").unwrap();
        assert_eq!(s, 400);
        let (s, _) = handle_lab_request("POST", "/v1/lab/ble/demo", b"{not json").unwrap();
        assert_eq!(s, 400);
        let (s, _) = handle_lab_request("GET", "/v1/lab/ble/demo", b"").unwrap();
        assert_eq!(s, 405);
        let (s, _) = handle_lab_request("POST", "/v1/lab/nope", b"{}").unwrap();
        assert_eq!(s, 404);
    }
}
