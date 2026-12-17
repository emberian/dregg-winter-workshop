//! JSON-RPC over HTTPS to Helius, with every response kept verbatim on disk.
//!
//! The API key is read from a file when the client is made and lives only in the request URL
//! (`https://mainnet.helius-rpc.com/?api-key=…`, the form Helius documents). The URL is never
//! formatted into an error, a log line or a file: errors name the method, the label of the
//! call and the HTTP status or transport error kind, and [`Rpc`] has no `Debug`.
//!
//! Each call has a cache file `raw/<method>-<label>.json` holding the response body exactly
//! as received. A later run with the same method and label reads the file instead of the
//! network, so a capture can be re-derived offline and the derived files name the raw files
//! they came from. Calls whose answer moves with time (the finalized slot, current account
//! state, current vote accounts) take a label that says so; `--fresh` makes them ask again.
//! Every network request appends one line (method, label, HTTP status, bytes) to
//! `raw/requests.log`, which is how the request budget is counted.

use serde_json::{json, Value};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

pub struct Rpc {
    url: String,
    raw: PathBuf,
    fresh: bool,
    requests: usize,
}

/// A JSON-RPC error object returned by the node: the request reached it and was answered.
#[derive(Debug)]
pub struct NodeError {
    pub code: i64,
    pub message: String,
}

pub enum Outcome {
    Ok(Value),
    Node(NodeError),
}

const ENDPOINT: &str = "https://mainnet.helius-rpc.com/?api-key=";
/// Responses are read whole; a full mainnet block in base64 is tens of megabytes.
const BODY_LIMIT: u64 = 1 << 30;

impl Rpc {
    pub fn new(key_file: &Path, raw: PathBuf, fresh: bool) -> Result<Rpc, String> {
        let key = fs::read_to_string(key_file)
            .map_err(|e| format!("reading the key file {}: {}", key_file.display(), e.kind()))?;
        let key = key.trim();
        if key.is_empty() || !key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-') {
            return Err(format!("the key file {} does not hold one API key", key_file.display()));
        }
        fs::create_dir_all(&raw).map_err(|e| format!("creating {}: {e}", raw.display()))?;
        Ok(Rpc { url: format!("{ENDPOINT}{key}"), raw, fresh, requests: 0 })
    }

    pub fn requests(&self) -> usize {
        self.requests
    }

    pub fn raw_dir(&self) -> &Path {
        &self.raw
    }

    /// The cache path of a call. Labels are chosen by callers from slots, addresses and words.
    pub fn raw_path(&self, method: &str, label: &str) -> PathBuf {
        self.raw.join(format!("{method}-{label}.json"))
    }

    /// Call `method`, from the cache when present. `moving` marks an answer that changes with
    /// time; `--fresh` asks the network again for those.
    pub fn call(&mut self, method: &str, params: Value, label: &str, moving: bool) -> Result<(Outcome, PathBuf), String> {
        let path = self.raw_path(method, label);
        let body = match fs::read(&path) {
            Ok(bytes) if !(moving && self.fresh) => bytes,
            _ => {
                let bytes = self.post(method, &params, label)?;
                fs::write(&path, &bytes).map_err(|e| format!("writing {}: {e}", path.display()))?;
                bytes
            }
        };
        let mut v: Value = serde_json::from_slice(&body)
            .map_err(|e| format!("{method} {label}: response is not JSON ({e}); raw in {}", path.display()))?;
        drop(body);
        let Some(obj) = v.as_object_mut() else {
            return Err(format!("{method} {label}: response is not a JSON object"));
        };
        if let Some(err) = obj.get("error") {
            let code = err.get("code").and_then(Value::as_i64).unwrap_or(0);
            let message = err.get("message").and_then(Value::as_str).unwrap_or("").to_string();
            return Ok((Outcome::Node(NodeError { code, message }), path));
        }
        match obj.remove("result") {
            Some(r) => Ok((Outcome::Ok(r), path)),
            None => Err(format!("{method} {label}: response has neither result nor error")),
        }
    }

    /// [`Rpc::call`] when a node error is fatal for the caller.
    pub fn result(&mut self, method: &str, params: Value, label: &str, moving: bool) -> Result<(Value, PathBuf), String> {
        match self.call(method, params, label, moving)? {
            (Outcome::Ok(v), p) => Ok((v, p)),
            (Outcome::Node(e), _) => Err(format!("{method} {label}: node error {}: {}", e.code, e.message)),
        }
    }

    fn post(&mut self, method: &str, params: &Value, label: &str) -> Result<Vec<u8>, String> {
        let request = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
        let sent = ureq::post(&self.url)
            .header("Content-Type", "application/json")
            .header("User-Agent", "solana-capture/0.1")
            .config()
            .http_status_as_error(false)
            .build()
            .send(request.as_bytes());
        self.requests += 1;
        let (status, outcome) = match sent {
            Ok(mut response) => {
                let status = response.status().as_u16();
                let body = response.body_mut().with_config().limit(BODY_LIMIT).read_to_vec();
                (status, body.map_err(transport))
            }
            Err(e) => (0, Err(transport(e))),
        };
        let bytes = outcome.as_ref().map_or(0, Vec::len);
        self.log(method, label, status, bytes);
        let body = outcome.map_err(|kind| format!("{method} {label}: transport error: {kind}"))?;
        if status != 200 {
            // Helius error bodies are short JSON or text and do not echo the URL.
            let text = String::from_utf8_lossy(&body[..body.len().min(300)]).into_owned();
            return Err(format!("{method} {label}: HTTP {status}: {text}"));
        }
        Ok(body)
    }

    fn log(&self, method: &str, label: &str, status: u16, bytes: usize) {
        let line = format!("{method}\t{label}\t{status}\t{bytes}\n");
        if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(self.raw.join("requests.log")) {
            let _ = f.write_all(line.as_bytes());
        }
    }
}

/// Name a transport error without its payload: some `ureq` errors carry the request URI.
fn transport(e: ureq::Error) -> String {
    use ureq::Error as E;
    match e {
        E::StatusCode(c) => format!("status {c}"),
        E::Io(io) => format!("i/o {:?}", io.kind()),
        E::Timeout(t) => format!("timeout {t:?}"),
        E::HostNotFound => "host not found".into(),
        E::ConnectionFailed => "connection failed".into(),
        E::BodyExceedsLimit(n) => format!("body exceeds {n} bytes"),
        E::Tls(s) => format!("tls: {s}"),
        E::TooManyRedirects | E::RedirectFailed => "redirect".into(),
        _ => "other (detail withheld: it may contain the request URL)".into(),
    }
}
