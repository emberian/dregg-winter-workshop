//! Private, single-order fi-demo origin. No proxy to a live settlement network.
use crate::{encrypted::Bounded, market::r1_report};
use ed25519_dalek::{Signer, SigningKey};
use rand_core::{OsRng, RngCore};
use serde_json::{json, Value};
use std::{
    env,
    fs::{self, File},
    io::{Read, Seek, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    process::Command,
    sync::{Arc, Mutex},
};
use tempfile::NamedTempFile;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|x| format!("{x:02x}")).collect()
}

fn private(path: &Path) -> Result<()> {
    let m = path.symlink_metadata()?;
    if !m.is_dir() || m.mode() & 0o077 != 0 || m.uid() != unsafe { libc::geteuid() } {
        return Err("use an owner-only private directory".into());
    }
    Ok(())
}

fn identity(path: &Path) -> Result<SigningKey> {
    let parent = path.parent().ok_or("missing key directory")?;
    private(parent)?;
    if !path.try_exists()? {
        let mut file = NamedTempFile::new_in(parent)?;
        let mut seed = zeroize::Zeroizing::new([0u8; 32]);
        OsRng
            .try_fill_bytes(&mut *seed)
            .map_err(|_| "no randomness")?;
        file.write_all(&*seed)?;
        file.as_file().sync_all()?;
        file.persist_noclobber(path)?;
        File::open(parent)?.sync_all()?;
    }
    let m = path.symlink_metadata()?;
    if !m.is_file()
        || m.mode() & 0o077 != 0
        || m.len() != 32
        || m.uid() != unsafe { libc::geteuid() }
    {
        return Err("invalid receipt key".into());
    }
    let bytes = zeroize::Zeroizing::new(fs::read(path)?);
    Ok(SigningKey::from_bytes(bytes.as_slice().try_into()?))
}

fn receipt(order: &Path, key: &SigningKey) -> Result<(Value, String)> {
    let mut report = r1_report::inspect(order)?;
    // A public hash of two tokens would permit dictionary guesses. Bind
    // delivery to this order with an opening only the local buyer sees.
    let blind = zeroize::Zeroizing::new(blake3::derive_key(
        "DreggFi/R1/order-opening/v1",
        key.as_bytes(),
    ));
    let opening = blake3::keyed_hash(&blind, &report.terminal);
    let commitment = dreggference_wire::receipt::sha256(&[
        b"DreggFi/R1/delivery/v1\0",
        opening.as_bytes(),
        &report.delivery,
    ]);
    report.summary["commitment"] = hex(&commitment).into();
    let payload = serde_json::to_string(&report.summary)?;
    let sig = key.sign(format!("DreggFi/R1/receipt/v1\0{payload}").as_bytes());
    Ok((
        json!({"public_key":hex(key.verifying_key().as_bytes()),"signature":hex(&sig.to_bytes()),"payload":payload}),
        hex(opening.as_bytes()),
    ))
}

pub(super) fn run(args: &[String]) -> Result<()> {
    let [cmd, first, last] = args else {
        return Err("expected two arguments; see help".into());
    };
    let root = std::path::absolute(last)?;
    if cmd == "r1-receipt" {
        println!("{}", receipt(Path::new(first), &identity(&root)?)?.0);
        return Ok(());
    }
    serve(first, root)
}

use dreggference_wire::tab_voucher::TabTickFrame;
use http_body_util::{BodyExt, Full, Limited};
use hyper::{
    body::{Bytes, Incoming},
    server::conn::http1,
    service::service_fn,
    Request, Response,
};
use hyper_util::rt::TokioIo;
use std::{convert::Infallible, time::Duration};

#[derive(serde::Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Purchase {
    Text { prompt: String },
    Exact { ids: Vec<u32> },
}

impl Purchase {
    fn valid(&self) -> bool {
        match self {
            Self::Text { prompt } => (1..=16384).contains(&prompt.len()),
            Self::Exact { ids } => (1..=256).contains(&ids.len()),
        }
    }
}

struct Host {
    root: PathBuf,
    dist: PathBuf,
    host: String,
    session: String,
    key: SigningKey,
    state: Mutex<Value>,
    finished: tokio::sync::Notify,
}

fn status(root: &Path, error: Option<&str>) -> Value {
    let order = root.join("order");
    let saved = order.join("request.bin").is_file();
    let mut state = json!({"phase":if saved {"recoverable"} else {"ready"}});
    if let Some(msg) = error {
        state["error"] = json!(msg);
    }
    state
}

impl Host {
    // A progress indicator only. The signed total always comes from
    // first_spend and buyer note recovery, never the progress files.
    fn current(&self) -> Value {
        let order = self.root.join("order");
        let mut state = {
            let mut saved = self.state.lock().unwrap();
            if saved["phase"] == "ready" && order.join("request.bin").exists() {
                *saved = status(&self.root, None);
            }
            saved.clone()
        };
        // A prior web process may have died while its native buyer
        // still holds the order. Observe it without starting a retry.
        if (state["phase"] == "ready" || state["phase"] == "recoverable")
            && File::open(&order)
                .is_ok_and(|f| matches!(f.try_lock(), Err(std::fs::TryLockError::WouldBlock)))
        {
            state = json!({"phase":"running"});
        }
        let groups: u32 = ["initial", "replacement"]
            .iter()
            .filter_map(|leg| {
                let wire = fs::read(order.join(leg).join("buyer/authorized")).ok()?;
                Some(TabTickFrame::from_wire_bytes(&wire).ok()?.tick)
            })
            .fold(0u32, u32::saturating_add);
        state["groups"] = json!(groups.min(4));
        state["peer"] = json!(fs::read(order.join("settlement.mode"))
            .map(|m| m == [2])
            .unwrap_or_else(|_| env::var_os("DREGG_R1_PROVIDER").is_some()));
        state
    }

    fn purchase(&self, input: Option<Purchase>) -> Result<Value> {
        let order = self.root.join("order");
        // Keep the running image even if Cargo relinks the binary mid-order.
        #[cfg(target_os = "linux")]
        let mut cmd = Command::new("/proc/self/exe");
        #[cfg(not(target_os = "linux"))]
        let mut cmd = Command::new(env::current_exe()?);
        cmd.arg("buy-encrypted").arg(&order);
        if let Some(input) = input {
            // An anonymous descriptor survives a web host crash without
            // leaving a second plaintext prompt file in the order directory.
            let mut file = tempfile::tempfile_in(&self.root)?;
            match input {
                Purchase::Text { prompt } => {
                    cmd.arg("--prompt-stdin");
                    file.write_all(prompt.as_bytes())?;
                }
                Purchase::Exact { ids } => {
                    cmd.arg("--ids-stdin");
                    serde_json::to_writer(&mut file, &ids)?;
                }
            }
            file.rewind()?;
            cmd.stdin(file);
        } else if !order.join("request.bin").is_file() {
            return Err("no durable request to reopen".into());
        }
        let mut diagnostic = tempfile::tempfile_in(&self.root)?;
        let start = std::time::Instant::now();
        let output = cmd
            .stderr(diagnostic.try_clone()?)
            .bounded_for(64 << 10, 3600)?;
        eprintln!("fi-r1: buyer {} in {:?}", output.status, start.elapsed());
        match output.status.code() {
            Some(0) => {
                #[derive(serde::Deserialize, serde::Serialize)]
                struct Delivery {
                    tokens: [u32; 2],
                    text: Option<String>,
                    bytes: Vec<u8>,
                }
                let result: Delivery = serde_json::from_slice(&output.stdout)?;
                let (receipt, opening) = receipt(&order, &self.key)?;
                Ok(json!({"phase":"complete","result":result,"receipt":receipt,"opening":opening}))
            }
            Some(76) => {
                let (receipt, opening) = receipt(&order, &self.key)?;
                Ok(json!({"phase":"refunded","receipt":receipt,"opening":opening}))
            }
            Some(75) => Ok(status(
                &self.root,
                Some("Awaiting operator payout. Reopen after collection."),
            )),
            _ => {
                diagnostic.rewind()?;
                let mut bytes = Vec::new();
                diagnostic.take(1 << 20).read_to_end(&mut bytes)?;
                // Only fixed messages cross into the page. Raw helper
                // diagnostics can contain paths, IDs and private values.
                let text = String::from_utf8_lossy(&bytes);
                let advice = if text.contains("tokenizer round trip")
                    || text.contains("pinned vocabulary")
                {
                    "Check the exact token IDs and 256-token limit."
                } else if text.contains("SHA-256") || text.contains("DREGG_BONSAI_2B_GGUF") {
                    "Check the model path and pinned GGUF digest."
                } else if !order.join("request.bin").is_file() {
                    "Check the native helper paths, model, sketches and order directory."
                } else {
                    "The buyer stopped. Reopen this order to recover its last saved state."
                };
                Ok(status(&self.root, Some(advice)))
            }
        }
    }

    fn start(self: &Arc<Self>, input: Option<Purchase>) -> Result<()> {
        let mut state = self.state.lock().unwrap();
        let expected = if input.is_some() {
            "ready"
        } else {
            "recoverable"
        };
        if state["phase"] != expected {
            return Err("order changed".into());
        }
        let host = self.clone();
        std::thread::Builder::new().spawn(move || {
            let outcome = std::panic::catch_unwind(|| host.purchase(input))
                .unwrap_or_else(|_| Err("buyer monitor stopped".into()))
                .unwrap_or_else(|e| {
                    eprintln!("fi-r1: {e}");
                    status(&host.root, Some("Could not confirm completion. Check the host and reopen the saved order."))
                });
            *host.state.lock().unwrap() = outcome;
            host.finished.notify_waiters();
        })?;
        *state = json!({"phase":"running"});
        Ok(())
    }

    async fn handle(self: Arc<Self>, req: Request<Incoming>) -> Reply {
        let header = |name: &str| {
            req.headers()
                .get(name)
                .and_then(|v| v.to_str().ok())
                .unwrap_or("")
        };
        if header("host") != self.host {
            return error(403, "Local access only.");
        }
        let path = req.uri().path();
        if !path.starts_with("/r1/") {
            if req.method() != "GET" {
                return error(405, "GET only.");
            }
            return self
                .asset(
                    path,
                    req.uri().query() == Some(&format!("r1={}", self.session)),
                )
                .await
                .unwrap_or_else(|| error(404, "Asset not found."));
        }
        if header("x-dregg-r1") != self.session {
            return error(403, "Open the private launch URL.");
        }
        if path == "/r1/status" && req.method() == "GET" {
            // Subscribe before inspecting the state to cover a completion
            // concurrent with the request. Keep progress updates bounded.
            let changed = self.finished.notified();
            if req.uri().query() == Some("wait") && self.current()["phase"] == "running" {
                let _ = tokio::time::timeout(Duration::from_secs(2), changed).await;
            }
            return data(200, self.current());
        }
        if req.method() != "POST"
            || header("origin") != format!("http://{}", self.host)
            || header("content-type") != "application/json"
        {
            return error(403, "Expected local JSON request.");
        }
        let buy = path == "/r1/buy";
        if !buy && path != "/r1/reopen" {
            return error(404, "Unknown action.");
        }
        let Ok(body) = Limited::new(req.into_body(), 100_000).collect().await else {
            return error(413, "Request too large.");
        };
        let bytes = body.to_bytes();
        let input = if buy {
            match serde_json::from_slice::<Purchase>(&bytes) {
                Ok(v) if v.valid() => Some(v),
                _ => {
                    return error(
                        400,
                        "Expected a nonempty prompt up to 16 KiB or 1–256 token IDs.",
                    )
                }
            }
        } else {
            if serde_json::from_slice::<Value>(&bytes).ok() != Some(json!({})) {
                return error(400, "Reopen takes no input.");
            }
            None
        };
        if self.start(input).is_err() {
            return error(409, "Order state changed. Refresh this page.");
        }
        data(200, self.current())
    }

    async fn asset(&self, path: &str, launched: bool) -> Option<Reply> {
        let name = if path == "/" {
            "index.html"
        } else {
            path.strip_prefix('/')?
        };
        let ty = match name.rsplit('.').next()? {
            "html" if name == "index.html" => "text/html; charset=utf-8",
            "js" => "text/javascript",
            "css" => "text/css",
            "svg" => "image/svg+xml",
            "woff2" => "font/woff2",
            "png" => "image/png",
            "ico" => "image/x-icon",
            "wasm" => "application/wasm",
            "json" => "application/json",
            _ => return None,
        };
        let file = tokio::fs::canonicalize(self.dist.join(name)).await.ok()?;
        if !file.starts_with(&self.dist) {
            return None;
        }
        let mut bytes = tokio::fs::read(file).await.ok()?;
        if launched && name == "index.html" {
            let inject = format!(
                r#"<meta name="dregg-r1" content="{}"><meta name="dregg-r1-session" content="{}"></head>"#,
                hex(self.key.verifying_key().as_bytes()),
                self.session
            );
            bytes = String::from_utf8(bytes)
                .ok()?
                .replacen("</head>", &inject, 1)
                .into_bytes();
        }
        Some(response(200, ty, bytes))
    }
}

type Reply = Response<Full<Bytes>>;
fn response(code: u16, ty: &str, body: Vec<u8>) -> Reply {
    Response::builder().status(code).header("Content-Type",ty)
        .header("Cache-Control","no-store").header("Referrer-Policy","no-referrer")
        .header("X-Content-Type-Options","nosniff")
        .header("Cross-Origin-Resource-Policy","same-origin")
        .header("Content-Security-Policy","default-src 'self'; connect-src 'self'; img-src 'self' data:; frame-ancestors 'none'; base-uri 'none'; form-action 'none'")
        .body(Full::new(Bytes::from(body))).unwrap()
}
fn data(code: u16, body: Value) -> Reply {
    response(code, "application/json", serde_json::to_vec(&body).unwrap())
}
fn error(code: u16, msg: &str) -> Reply {
    data(code, json!({"error":msg}))
}

fn serve(first: &str, root: PathBuf) -> Result<()> {
    let dist = fs::canonicalize(first)?;
    if !dist.join("index.html").is_file() {
        return Err("expected built fi-demo DIST".into());
    }
    if !root.try_exists()? {
        fs::DirBuilder::new().mode(0o700).create(&root)?;
    }
    private(&root)?;
    let root = root.canonicalize()?;
    if root.starts_with(&dist) || dist.starts_with(&root) {
        return Err("keep private orders separate from DIST".into());
    }
    let lock = File::open(&root)?;
    lock.try_lock()
        .map_err(|_| "another host owns this directory")?;
    if root.join("order").try_exists()? {
        private(&root.join("order"))?;
    }
    if env::var_os("DREGG_COMPACT_ORDER").is_some_and(|v| v != "0") {
        return Err("expected noncompact R1".into());
    }
    let key = identity(&root.join("receipt.key"))?;
    let mut entropy = [0; 32];
    OsRng
        .try_fill_bytes(&mut entropy)
        .map_err(|_| "no randomness")?;
    let session = hex(&entropy);
    let state = Mutex::new(status(&root, None));
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()?
        .block_on(async move {
            let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
            let host = listener.local_addr()?.to_string();
            println!("http://{host}/?r1={session}#buy/native");
            eprintln!(
                "Private launch URL. Receipt key {}",
                hex(key.verifying_key().as_bytes())
            );
            let app = Arc::new(Host {
                host,
                root,
                dist,
                key,
                session,
                state,
                finished: tokio::sync::Notify::new(),
            });
            let slots = Arc::new(tokio::sync::Semaphore::new(32));
            loop {
                let permit = slots.clone().acquire_owned().await?;
                let (stream, _) = listener.accept().await?;
                let app = app.clone();
                tokio::spawn(async move {
                    let _slot = permit;
                    let service = service_fn(move |req| {
                        let app = app.clone();
                        async move { Ok::<_, Infallible>(app.handle(req).await) }
                    });
                    let conn = http1::Builder::new()
                        .keep_alive(false)
                        .serve_connection(TokioIo::new(stream), service);
                    let _ = tokio::time::timeout(Duration::from_secs(30), conn).await;
                });
            }
        })
}
