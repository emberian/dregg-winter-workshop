//! Buy encrypted Bonsai tokens from a worker the Solana Devnet registry lists,
//! on the buyer's own machine.
//!
//! This is the network side of a purchase. `confidential_buyer` keeps the
//! prompt, sketches and private recurrent state and emits one DTIK voucher
//! per group of verified projections; `inference-tab` holds the Devnet
//! wallet, funds one lease at a time and produces the signed grant and the
//! 224-byte buyer prefix. This program accepts the live worker's signed offer
//! (`DRGOFFR1`) only through the Devnet registry and only on the service terms
//! compiled in from the web client, relays the encrypted compute stream over a
//! local loopback socket that only the buyer child can open (it must present a
//! fresh 32-byte secret first), and releases each voucher to the worker's
//! control channel only after the buyer saved and checked the result it pays
//! for.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
use futures_util::{SinkExt, StreamExt};
use rand_core::{OsRng, RngCore};
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde_json::{json, Map, Value};
use std::{
    env,
    ffi::{OsStr, OsString},
    fmt, fs,
    io::{self, Read},
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
    sync::Arc,
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use tokio::{
    io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt},
    net::{TcpListener, TcpStream},
    process::{ChildStdin, ChildStdout},
    time::timeout,
};
use dreggference_node::chain::RpcChainClient;
use dreggference_node::service_offer::{OfferRefusal, Registry};
use dreggference_wire::service_offer::SignedServiceOffer;
use tokio_tungstenite::{
    client_async_with_config,
    tungstenite::{client::IntoClientRequest, protocol::WebSocketConfig, Message},
    WebSocketStream,
};

const HOST: &str = "fi-demo.dregg.pro";
/// The terms this buyer pays on (network, pool, asset, model and price), the same file the
/// browser buyer installs. No operator is pinned: its keys, payee and endpoint come from its
/// signed offer, which the registry confirms.
const PINS: &str = include_str!("../../../../web/src/flows/service-pins.json");
/// The deployment the site is built for: the registry program and cluster an offer must be
/// enrolled in, the RPC the registry is read from, the Pool5 pool id and the serving root
/// (`authority.serve_root`, which the owner writes when the market grant key exists).
const DESCRIPTION: &str = include_str!("../../../../web/ops/network/devnet.json");
const OFFER_LIMIT: usize = 16384;
/// Room for WebSocket ping and close frames; a tick reply is one byte.
const CONTROL_LIMIT: usize = 125;
const COMPUTE_LIMIT: usize = 65536;
const TICKS_PER_TOKEN: u64 = 4;
const MAX_TOKENS: u64 = 64;

const USAGE: &str = "buy-confidential prepare PROMPT [--ids]
buy-confidential buy PROMPT NEW_DIR --devnet-payer KEYPAIR --max-lamports N [--tokens 1-64]
                 [--worker-owner HEX] [--offer FILE] [--ids] [--helius]
buy-confidential use-funded PROMPT DIR [--tokens 1-4] [--worker-owner HEX] [--offer FILE] [--ids] [--helius]
buy-confidential verify PROMPT DIR [--ids]
buy-confidential status DIR [--helius]
buy-confidential refund DIR [--helius]

Set CONFIDENTIAL_BUYER and INFERENCE_TAB to the two executables if they are not on PATH.
Buying costs four Devnet lamports per token plus fees and any vault rent.";

#[derive(Debug)]
enum Refusal {
    /// The worker is busy or offline. A later offer may succeed.
    Unavailable,
    Refused(String),
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unavailable => f.write_str("Worker unavailable"),
            Self::Refused(m) => f.write_str(m),
        }
    }
}
impl std::error::Error for Refusal {}

type Error = Box<dyn std::error::Error + Send + Sync>;
type Result<T, E = Error> = std::result::Result<T, E>;

fn require(ok: bool, message: &str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(Refusal::Refused(message.into()).into())
    }
}

/// A JSON object whose keys are all distinct. serde_json keeps the last of
/// two equal keys, so a reader and the worker could disagree on a field.
struct Unique(Map<String, Value>);

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = Unique;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut m: A) -> Result<Unique, A::Error> {
                let mut out = Map::new();
                while let Some((k, v)) = m.next_entry::<String, Value>()? {
                    if out.insert(k, v).is_some() {
                        return Err(serde::de::Error::custom("duplicate field"));
                    }
                }
                Ok(Unique(out))
            }
        }
        d.deserialize_map(V)
    }
}

fn unique(raw: &[u8], what: &str) -> Result<Map<String, Value>, Refusal> {
    serde_json::from_slice::<Unique>(raw)
        .map(|u| u.0)
        .map_err(|_| Refusal::Refused(format!("Invalid {what} or duplicate fields")))
}

fn pins() -> Map<String, Value> {
    unique(PINS.as_bytes(), "service pins").expect("compiled service pins")
}

fn description() -> Value {
    serde_json::from_str(DESCRIPTION).expect("compiled network description")
}

/// The registry's verdict on a raw worker report at a UNIX time: the verified offer
/// ([`Registry::accept_report`] in a live purchase), or why it is refused.
type Accept<'a> = &'a dyn Fn(&[u8], u64) -> Result<SignedServiceOffer, OfferRefusal>;

/// Accept a worker report only if the registry confirms its signed offer (`accept`), the offer
/// is signed on the pinned service's terms, report and offer are fresh, and the payee is the
/// pinned one when there is a pin. Returns the accepted offer's fields
/// (`SignedServiceOffer::describe_json`): the operator, its session endpoint, payee and
/// receipt keys.
fn check_offer(raw: &[u8], owner: Option<&str>, now: i64, accept: Accept<'_>) -> Result<Map<String, Value>, Refusal> {
    let refuse = |m: &str| Err(Refusal::Refused(m.into()));
    if raw.len() > OFFER_LIMIT {
        return refuse("Oversized worker offer");
    }
    let report = unique(raw, "worker offer")?;
    if report.get("available") != Some(&Value::Bool(true)) {
        return Err(Refusal::Unavailable);
    }
    if report.get("status") != Some(&json!("ready")) {
        return refuse("Worker not ready");
    }
    let terms = pins();
    if terms["unit_price"] != json!("1") || terms["max_ticks"] != json!(16) || terms["ticks_per_token"] != json!(TICKS_PER_TOKEN) {
        return refuse("Unexpected buyer service pins");
    }
    let signed = accept(raw, u64::try_from(now).unwrap_or(0)).map_err(|e| match e {
        OfferRefusal::Unavailable => Refusal::Unavailable,
        OfferRefusal::Refused(m) => Refusal::Refused(m),
    })?;
    let offer = unique(signed.describe_json().as_bytes(), "accepted offer")?;
    let pool = description()["solana"]["pool_id"].clone();
    let want = [
        ("settlement", &json!("solana-pool5")),
        ("pool", &pool),
        ("asset", &terms["asset"]),
        ("model_sha256", &terms["model_sha256"]),
        ("unit_price", &terms["unit_price"]),
        ("max_ticks", &terms["max_ticks"]),
        ("ticks_per_token", &terms["ticks_per_token"]),
    ];
    for (field, value) in want {
        if offer.get(field) != Some(value) {
            return refuse(&format!("Offer {field} differs from the pinned service"));
        }
    }
    match (i64::try_from(signed.offer.issued_unix_s).ok(), report.get("observed_unix_s").and_then(Value::as_i64)) {
        (Some(stamp), Some(observed)) if stamp <= observed && observed <= now && now - stamp < 60 => {}
        _ => return refuse("Offer is stale or clock is incorrect"),
    }
    if !offer["endpoint"].as_str().is_some_and(|e| e.starts_with("wss://")) {
        return refuse("Offer names no session endpoint");
    }
    if owner.is_some_and(|o| offer["worker_owner"] != json!(o)) {
        return refuse("Worker owner pin mismatch");
    }
    Ok(offer)
}

fn now() -> i64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs() as i64)
}

fn fetch_offer(path: Option<&Path>, owner: Option<&str>, accept: Accept<'_>) -> Result<Map<String, Value>, Refusal> {
    let mut raw = Vec::new();
    let read = match path {
        Some(p) => fs::File::open(p).and_then(|f| f.take(OFFER_LIMIT as u64 + 1).read_to_end(&mut raw)),
        None => {
            // No redirects: the report comes from the service host itself; its offer is checked
            // against the registry whoever relays it.
            let agent = ureq::AgentBuilder::new()
                .redirects(0)
                .timeout(Duration::from_secs(15))
                .build();
            match agent
                .get(&format!("https://{HOST}/v1/inference/offer"))
                .set("Cache-Control", "no-cache")
                .call()
            {
                Ok(r) if r.status() == 200 => {
                    r.into_reader().take(OFFER_LIMIT as u64 + 1).read_to_end(&mut raw)
                }
                _ => return Err(Refusal::Refused("Could not retrieve the worker offer".into())),
            }
        }
    };
    read.map_err(|_| Refusal::Refused("Could not read the worker offer".into()))?;
    check_offer(&raw, owner, now(), accept)
}

trait Io: AsyncRead + AsyncWrite + Unpin + Send {}
impl<T: AsyncRead + AsyncWrite + Unpin + Send> Io for T {}
type Ws = WebSocketStream<Box<dyn Io>>;

/// Open one WebSocket with a fixed message limit. `wss` uses the public web
/// roots; `ws` is accepted for loopback endpoints only.
async fn channel(url: &str, limit: usize) -> Result<Ws> {
    let request = url.into_client_request()?;
    let uri = request.uri().clone();
    let host = uri.host().ok_or("missing host")?.to_owned();
    let tls = match uri.scheme_str() {
        Some("wss") => true,
        Some("ws") if host == "127.0.0.1" || host == "localhost" => false,
        _ => return Err("Refusing a worker endpoint that is not wss".into()),
    };
    let port = uri.port_u16().unwrap_or(if tls { 443 } else { 80 });
    let tcp = timeout(Duration::from_secs(15), TcpStream::connect((host.as_str(), port))).await??;
    tcp.set_nodelay(true)?;
    let stream: Box<dyn Io> = if tls {
        let mut roots = tokio_rustls::rustls::RootCertStore::empty();
        roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
        let config = tokio_rustls::rustls::ClientConfig::builder()
            .with_root_certificates(roots)
            .with_no_client_auth();
        let name = tokio_rustls::rustls::pki_types::ServerName::try_from(host.clone())?;
        let connector = tokio_rustls::TlsConnector::from(Arc::new(config));
        Box::new(timeout(Duration::from_secs(15), connector.connect(name, tcp)).await??)
    } else {
        Box::new(tcp)
    };
    let config = WebSocketConfig::default()
        .max_message_size(Some(limit))
        .max_frame_size(Some(limit));
    let (ws, _) = timeout(
        Duration::from_secs(15),
        client_async_with_config(request, stream, Some(config)),
    )
    .await??;
    Ok(ws)
}

/// Next data message, answering pings while waiting.
async fn binary(ws: &mut Ws) -> Result<Option<Vec<u8>>> {
    loop {
        match ws.next().await {
            None | Some(Ok(Message::Close(_))) => return Ok(None),
            Some(Ok(Message::Ping(_) | Message::Pong(_) | Message::Frame(_))) => continue,
            Some(Ok(Message::Binary(b))) => return Ok(Some(b.to_vec())),
            Some(Ok(Message::Text(_))) => return Err("Expected binary worker data".into()),
            Some(Err(e)) => return Err(e.into()),
        }
    }
}

/// The worker answers tick N with exactly the single byte N.
async fn acknowledge(control: &mut Ws, tick: u8) -> Result<()> {
    let reply = timeout(Duration::from_secs(90), binary(control)).await??;
    require(reply.as_deref() == Some(&[tick][..]), &format!("Worker refused tick {tick}"))
}

fn same(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).fold(0u8, |acc, (x, y)| acc | (x ^ y)) == 0
}

/// Relay one encrypted compute session. The local peer must present the
/// fresh secret before any byte reaches the worker; the secret is then the
/// first message on the compute channel.
async fn tunnel(listener: &TcpListener, nonce: [u8; 32], endpoint: &str) -> Result<()> {
    let (mut peer, _) = listener.accept().await?;
    let mut presented = [0u8; 32];
    peer.read_exact(&mut presented).await?;
    require(same(&presented, &nonce), "Local buyer mismatch")?;
    let mut ws = channel(&format!("{endpoint}/compute"), COMPUTE_LIMIT).await?;
    ws.send(Message::binary(nonce.to_vec())).await?;
    let (mut reader, mut writer) = peer.split();
    let mut buf = vec![0u8; COMPUTE_LIMIT];
    loop {
        tokio::select! {
            n = reader.read(&mut buf) => {
                let n = n?;
                if n == 0 {
                    return Ok(());
                }
                ws.send(Message::binary(buf[..n].to_vec())).await?;
            }
            data = binary(&mut ws) => match data? {
                None => return Ok(()),
                Some(d) => {
                    require(!d.is_empty(), "Expected binary compute data")?;
                    writer.write_all(&d).await?;
                }
            },
        }
    }
}

/// Release each voucher from the buyer child to the worker, in order. At a
/// group boundary the buyer has already saved the paid prefix; check it
/// belongs to this lease before releasing that group's last voucher.
async fn vouchers(
    out: &mut ChildStdout,
    input: &mut ChildStdin,
    control: &mut Ws,
    outbox: &Path,
    leaf: &[u8],
    offset: u64,
    count: u64,
) -> Result<()> {
    let ticks = count * TICKS_PER_TOKEN;
    for tick in 1..=ticks {
        let mut frame = [0u8; 108];
        out.read_exact(&mut frame).await?;
        require(frame.starts_with(b"DTIK0001"), "Unexpected buyer output")?;
        if tick % TICKS_PER_TOKEN == 0 {
            let paid = offset + tick / TICKS_PER_TOKEN;
            let result: Value =
                serde_json::from_slice(&fs::read(outbox.join(format!("step-{paid}/result.json")))?)?;
            let saved_leaf: Option<Vec<u8>> = result["leaf"]
                .as_array()
                .and_then(|a| a.iter().map(|v| v.as_u64().and_then(|b| u8::try_from(b).ok())).collect());
            let tokens = result["tokens"].as_array().map(Vec::len);
            require(
                saved_leaf.as_deref() == Some(leaf) && tokens == Some(paid as usize + 1),
                "Result came from a different lease or step",
            )?;
            println!(
                "{}",
                json!({"verified": paid, "tokens": result["tokens"], "text": result["text"]})
            );
        }
        control.send(Message::binary(frame.to_vec())).await?;
        acknowledge(control, tick as u8).await?;
        input.write_all(&[tick as u8]).await?;
        input.flush().await?;
        eprintln!("Worker acknowledged group {tick}/{ticks}");
    }
    let mut end = [0u8; 8];
    out.read_exact(&mut end).await?;
    require(&end == b"LEASEOK1", "Buyer did not finish this lease")
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Action {
    Prepare,
    Buy,
    UseFunded,
    Verify,
    Status,
    Refund,
}

#[derive(Debug)]
struct Args {
    action: Action,
    prompt: Option<PathBuf>,
    directory: Option<PathBuf>,
    ids: bool,
    helius: bool,
    payer: Option<PathBuf>,
    max_lamports: i64,
    tokens: u64,
    owner: Option<String>,
    offer: Option<PathBuf>,
}

fn parse(argv: &[OsString]) -> Result<Args> {
    let mut it = argv.iter();
    let action = match it.next().and_then(|a| a.to_str()) {
        Some("prepare") => Action::Prepare,
        Some("buy") => Action::Buy,
        Some("use-funded") => Action::UseFunded,
        Some("verify") => Action::Verify,
        Some("status") => Action::Status,
        Some("refund") => Action::Refund,
        _ => return Err(USAGE.into()),
    };
    let mut positional = Vec::new();
    let mut args = Args {
        action,
        prompt: None,
        directory: None,
        ids: false,
        helius: false,
        payer: None,
        max_lamports: -1,
        tokens: 1,
        owner: None,
        offer: None,
    };
    let (mut cap, mut tokens) = (false, false);
    let buying = matches!(action, Action::Buy | Action::UseFunded);
    while let Some(a) = it.next() {
        let mut value = || it.next().cloned().ok_or(USAGE);
        match a.to_str() {
            Some("--ids") if !matches!(action, Action::Status | Action::Refund) && !args.ids => args.ids = true,
            Some("--helius") if matches!(action, Action::Buy | Action::UseFunded | Action::Status | Action::Refund) && !args.helius => args.helius = true,
            Some("--devnet-payer") if action == Action::Buy && args.payer.is_none() => args.payer = Some(value()?.into()),
            Some("--max-lamports") if action == Action::Buy && !cap => {
                args.max_lamports = value()?.to_str().ok_or(USAGE)?.parse()?;
                cap = true;
            }
            Some("--tokens") if buying && !tokens => {
                args.tokens = value()?.to_str().ok_or(USAGE)?.parse()?;
                tokens = true;
            }
            Some("--worker-owner") if buying && args.owner.is_none() => {
                args.owner = Some(value()?.into_string().map_err(|_| USAGE)?)
            }
            Some("--offer") if buying && args.offer.is_none() => args.offer = Some(value()?.into()),
            Some(s) if s.starts_with("--") => return Err(USAGE.into()),
            _ => positional.push(PathBuf::from(a)),
        }
    }
    let wanted = match action {
        Action::Prepare => 1,
        Action::Status | Action::Refund => 1,
        _ => 2,
    };
    if positional.len() != wanted || (action == Action::Buy && (args.payer.is_none() || !cap)) {
        return Err(USAGE.into());
    }
    let cwd = env::current_dir()?;
    let mut positional = positional.into_iter().map(|p| cwd.join(p));
    if !matches!(action, Action::Status | Action::Refund) {
        args.prompt = positional.next();
    }
    if action != Action::Prepare {
        args.directory = positional.next();
    }
    args.payer = args.payer.map(|p| cwd.join(p));
    Ok(args)
}

fn private_directory(dir: &Path) -> Result<()> {
    let md = fs::symlink_metadata(dir).map_err(|_| "Expected a private buyer-owned directory (0700)")?;
    // SAFETY: geteuid has no preconditions.
    let me = unsafe { libc::geteuid() };
    require(
        md.is_dir() && md.uid() == me && md.mode() & 0o077 == 0,
        "Expected a private buyer-owned directory (0700)",
    )
}

/// The processes and network a purchase uses. Tests substitute a recorder.
trait Host {
    fn buyer(&mut self, args: &[&OsStr]) -> Result<()>;
    fn tab(&mut self, action: &str, dir: &Path, args: &[&OsStr], helius: bool) -> Result<Vec<u8>>;
    fn offer(&mut self, path: Option<&Path>, owner: Option<&str>) -> Result<Map<String, Value>, Refusal>;
    fn purchase(&mut self, order: &mut Order<'_>) -> Result<()>;
}

/// One continuing purchase: the first lease and every later lease it funds.
struct Order<'a> {
    args: &'a Args,
    directory: PathBuf,
    offer: Map<String, Value>,
    first: Map<String, Value>,
}

impl Order<'_> {
    fn fund(&self, host: &mut dyn Host, dir: &Path, offset: u64, count: u64) -> Result<()> {
        // Authorize only the current slice. A later deposit needs a new
        // offer and a completed, acknowledged prior slice from the child.
        let a = self.args;
        require(
            (1..=4).contains(&count)
                && offset + count <= a.tokens
                && (TICKS_PER_TOKEN * (offset + count)) as i64 <= a.max_lamports,
            "Order exceeds the service cap",
        )?;
        fs::DirBuilder::new().mode(0o700).create(dir)?;
        host.tab("wallet", dir, &[], a.helius)?;
        let owner = self.offer["worker_owner"].as_str().ok_or("offer owner")?;
        host.tab("config", dir, &[OsStr::new(owner)], a.helius)?;
        eprintln!(
            "Funding lease {} for {} Devnet lamports. Fees and any rent are additional.",
            offset / 4 + 1,
            count * TICKS_PER_TOKEN
        );
        let payer = a.payer.as_deref().ok_or("missing payer")?;
        let lamports = (count * TICKS_PER_TOKEN).to_string();
        let count = count.to_string();
        host.tab(
            "fund",
            dir,
            &[
                OsStr::new("--devnet-payer"),
                payer.as_os_str(),
                OsStr::new("--max-lamports"),
                OsStr::new(&lamports),
                OsStr::new("--tokens"),
                OsStr::new(&count),
            ],
            a.helius,
        )?;
        Ok(())
    }

    /// Wait for the same worker to be ready again, then fund the next lease.
    fn next_lease(&mut self, host: &mut dyn Host, offset: u64, count: u64) -> Result<()> {
        eprintln!("Waiting for the worker and sponsor before funding the next lease.");
        let owner = self.first["worker_owner"].as_str().map(str::to_owned);
        let deadline = std::time::Instant::now() + Duration::from_secs(600);
        let offer = loop {
            match host.offer(None, owner.as_deref()) {
                Ok(o) => break o,
                Err(Refusal::Unavailable) if std::time::Instant::now() < deadline => {
                    std::thread::sleep(Duration::from_secs(5))
                }
                Err(e) => return Err(e.into()),
            }
        };
        for field in ["operator", "endpoint", "worker_owner", "worker_ed448_pk", "worker_mldsa44_hash"] {
            require(offer.get(field) == self.first.get(field), "Worker changed between leases")?;
        }
        // Every later lease sits beside the first in the purchase directory (purchase/lease-N),
        // where the Compute page's status, use-funded and refund commands look for it.
        let root = self.args.directory.as_deref().ok_or(USAGE)?;
        let path = root.join(format!("lease-{}", offset / 4 + 1));
        self.offer = offer;
        self.fund(host, &path, offset, count)?;
        self.directory = path;
        Ok(())
    }
}

fn run(args: &Args, host: &mut dyn Host) -> Result<()> {
    let directory = args.directory.clone();
    if !matches!(args.action, Action::Prepare | Action::Buy) {
        private_directory(directory.as_deref().ok_or(USAGE)?)?;
    }
    match args.action {
        Action::Status => {
            let raw = host.tab("inspect", directory.as_deref().ok_or(USAGE)?, &[], args.helius)?;
            println!("{}", serde_json::from_slice::<Value>(&raw)?);
            return Ok(());
        }
        Action::Refund => {
            host.tab("refund", directory.as_deref().ok_or(USAGE)?, &[], args.helius)?;
            return Ok(());
        }
        _ => {}
    }
    let prompt = args.prompt.as_deref().ok_or(USAGE)?;
    let options: &[&OsStr] = if args.ids { &[OsStr::new("--ids")] } else { &[] };
    if args.action != Action::Verify {
        let sketches = env::var_os("PRIVATE_SKETCH_DIR")
            .map(PathBuf::from)
            .or_else(|| env::var_os("HOME").map(|h| Path::new(&h).join(".local/share/dreggference/buyer-sketch")))
            .ok_or("set PRIVATE_SKETCH_DIR")?;
        fs::DirBuilder::new().recursive(true).mode(0o700).create(&sketches)?;
        private_directory(&sketches)?;
        // SAFETY: single-threaded here; children inherit the chosen directory.
        unsafe { env::set_var("PRIVATE_SKETCH_DIR", &sketches) };
        let dir = directory.as_deref();
        match args.action {
            Action::Buy => {
                require(
                    (1..=MAX_TOKENS).contains(&args.tokens)
                        && (TICKS_PER_TOKEN * args.tokens) as i64 <= args.max_lamports,
                    "Use 1–64 paid tokens and a service cap of at least four lamports per token",
                )?;
                require(
                    fs::symlink_metadata(dir.ok_or(USAGE)?).is_err(),
                    "Keep the original purchase. Check status before another deposit",
                )?;
            }
            Action::UseFunded => {
                require((1..=4).contains(&args.tokens), "An existing lease covers 1–4 paid tokens")?;
                require(
                    fs::symlink_metadata(dir.ok_or(USAGE)?.join("outbox")).is_err(),
                    "Buyer session already started. Use verify or status",
                )?;
            }
            _ => {}
        }
        let mut cmd: Vec<&OsStr> = vec![OsStr::new("prepare"), prompt.as_os_str()];
        cmd.extend(options);
        host.buyer(&cmd)?;
        if args.action == Action::Prepare {
            return Ok(());
        }
        if let Some(saved) = &args.offer {
            host.offer(Some(saved), args.owner.as_deref())?;
        }
        let offer = host.offer(None, args.owner.as_deref())?;
        let mut order = Order {
            args,
            directory: directory.clone().ok_or(USAGE)?,
            first: offer.clone(),
            offer,
        };
        if args.action == Action::Buy {
            order.fund(host, &order.directory.clone(), 0, args.tokens.min(4))?;
        }
        host.purchase(&mut order)?;
    }
    let outbox = directory.ok_or(USAGE)?.join("outbox");
    let mut cmd: Vec<&OsStr> = vec![OsStr::new("verify"), prompt.as_os_str(), outbox.as_os_str()];
    cmd.extend(options);
    host.buyer(&cmd)
}

struct Live {
    buyer: OsString,
    tab: OsString,
    /// The deployment's registry and a client for the RPC it is read from, opened on the first
    /// offer.
    registry: Option<(Registry, RpcChainClient)>,
}

impl Live {
    /// The registry of the deployment this buyer is built for, read over the description's RPC,
    /// which must serve the description's cluster.
    fn registry(&mut self) -> Result<&(Registry, RpcChainClient), Refusal> {
        if self.registry.is_none() {
            let refuse = |m: String| Refusal::Refused(m);
            let d = description();
            let registry = Registry::from_description(&d)
                .map_err(|e| refuse(format!("This buyer's network description names no usable registry: {e}")))?;
            let rpc = d["solana"]["rpc"].as_str().ok_or_else(|| refuse("The network description names no RPC".into()))?;
            let mut chain = RpcChainClient::new(rpc).map_err(|e| refuse(format!("Registry RPC: {e}")))?;
            let genesis = chain.verify_not_mainnet().map_err(|e| refuse(format!("Registry RPC: {e}")))?;
            if d["solana"]["genesis"].as_str() != Some(genesis.as_str()) {
                return Err(refuse("The registry RPC serves another cluster".into()));
            }
            self.registry = Some((registry, chain));
        }
        Ok(self.registry.as_ref().expect("opened above"))
    }
}

impl Host for Live {
    fn buyer(&mut self, args: &[&OsStr]) -> Result<()> {
        let status = Command::new(&self.buyer).args(args).stdin(Stdio::null()).status()?;
        require(status.success(), &format!("confidential_buyer {} stopped", args[0].to_string_lossy()))
    }

    fn tab(&mut self, action: &str, dir: &Path, args: &[&OsStr], helius: bool) -> Result<Vec<u8>> {
        // The grant and buyer prefix are private. Capture them; never
        // inherit a terminal or print them on failure.
        let mut cmd = Command::new(&self.tab);
        cmd.arg(action).arg(dir).args(args);
        if helius {
            cmd.arg("--helius");
        }
        let out = cmd.stdin(Stdio::null()).stderr(Stdio::inherit()).output()?;
        require(out.status.success(), &format!("inference-tab {action} stopped"))?;
        Ok(out.stdout)
    }

    fn offer(&mut self, path: Option<&Path>, owner: Option<&str>) -> Result<Map<String, Value>, Refusal> {
        let (registry, chain) = self.registry()?;
        fetch_offer(path, owner, &|raw, now| registry.accept_report(chain, raw, now))
    }

    fn purchase(&mut self, order: &mut Order<'_>) -> Result<()> {
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_all()
            .build()?;
        runtime.block_on(purchase(self, order))
    }
}

/// One native buyer process keeps the same private recurrent state across
/// leases. Only the wallet lease, DPW session and connections change.
async fn purchase(host: &mut Live, order: &mut Order<'_>) -> Result<()> {
    let args = order.args;
    let prompt = args.prompt.as_deref().ok_or(USAGE)?;
    let outbox = order.directory.join("outbox");
    let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
    let port = listener.local_addr()?.port().to_string();
    let mut child: Option<(tokio::process::Child, ChildStdin, ChildStdout)> = None;
    let result: Result<()> = async {
        let mut offset = 0;
        while offset < args.tokens {
            let count = (args.tokens - offset).min(4);
            if offset > 0 {
                let alive = matches!(child.as_mut().map(|c| c.0.try_wait()), Some(Ok(None)));
                require(alive, "Cannot continue on a fresh reservation")?;
                order.next_lease(host, offset, count)?;
            }
            let directory = order.directory.clone();
            let grant = host.tab("grant", &directory, &[], args.helius)?;
            require(!grant.is_empty() && grant.len() <= OFFER_LIMIT, "Invalid private grant")?;
            let parsed: Value = serde_json::from_slice(&grant)?;
            require(
                parsed["request"]["max_ticks"] == json!((TICKS_PER_TOKEN * count).to_string()),
                "Funded token count differs from the request",
            )?;
            let mut nonce = [0u8; 32];
            OsRng.fill_bytes(&mut nonce);
            let endpoint = order.offer["endpoint"].as_str().ok_or("offer endpoint")?.to_owned();
            let owner = order.offer["worker_owner"].as_str().ok_or("offer owner")?.to_owned();
            timeout(Duration::from_secs(660), async {
                let mut control = channel(&format!("{endpoint}/control"), CONTROL_LIMIT).await?;
                control.send(Message::binary([&grant[..], &nonce].concat())).await?;
                acknowledge(&mut control, 0).await?;
                let prefix = host.tab("buyer", &directory, &[], args.helius)?;
                require(
                    prefix.len() == 224
                        && hex(&prefix[96..128]) == owner
                        && u64::from_le_bytes(prefix[192..200].try_into().unwrap()) == count * TICKS_PER_TOKEN
                        && u64::from_le_bytes(prefix[200..208].try_into().unwrap()) == 1,
                    "Buyer lease disagrees with selected worker, count or price",
                )?;
                if child.is_none() {
                    let mut cmd = tokio::process::Command::new(&host.buyer);
                    cmd.arg("buy").arg(prompt).arg(&outbox).arg("--tokens").arg(args.tokens.to_string());
                    if args.ids {
                        cmd.arg("--ids");
                    }
                    let mut c = cmd
                        .env("POOL5_PORT", &port)
                        .env("DPW_WORKER_ED448_PK", order.offer["worker_ed448_pk"].as_str().unwrap_or(""))
                        .env("DPW_WORKER_MLDSA44_HASH", order.offer["worker_mldsa44_hash"].as_str().unwrap_or(""))
                        .stdin(Stdio::piped())
                        .stdout(Stdio::piped())
                        .kill_on_drop(true)
                        .spawn()?;
                    let (i, o) = (c.stdin.take().unwrap(), c.stdout.take().unwrap());
                    child = Some((c, i, o));
                }
                let (_, input, out) = child.as_mut().unwrap();
                input.write_all(&prefix).await?;
                input.write_all(&nonce).await?;
                input.flush().await?;
                tokio::try_join!(
                    tunnel(&listener, nonce, &endpoint),
                    vouchers(out, input, &mut control, &outbox, &prefix[64..96], offset, count),
                )?;
                Ok::<_, Error>(())
            })
            .await
            .map_err(|_| "Timed out waiting for the buyer or worker")??;
            offset += count;
        }
        let (c, input, out) = child.as_mut().ok_or("no buyer started")?;
        let mut extra = [0u8; 1];
        require(out.read(&mut extra).await? == 0, "Unexpected extra buyer output")?;
        input.shutdown().await.ok();
        require(c.wait().await?.success(), "Buyer did not finish cleanly")
    }
    .await;
    if let Some((mut c, input, _)) = child {
        drop(input);
        if result.is_err() {
            c.kill().await.ok();
        }
    }
    result
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() -> ExitCode {
    // SAFETY: umask has no preconditions.
    unsafe { libc::umask(0o077) };
    let argv: Vec<OsString> = env::args_os().skip(1).collect();
    if argv.first().is_some_and(|a| a == "--help") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    let args = match parse(&argv) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    let mut host = Live {
        buyer: env::var_os("CONFIDENTIAL_BUYER").unwrap_or_else(|| "confidential_buyer".into()),
        tab: env::var_os("INFERENCE_TAB").unwrap_or_else(|| "inference-tab".into()),
        registry: None,
    };
    match run(&args, &mut host) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            let message = match e.downcast_ref::<io::Error>() {
                Some(io) if io.kind() == io::ErrorKind::NotFound => "File or executable unavailable".to_owned(),
                _ => e.to_string(),
            };
            eprintln!("{message}");
            if matches!(args.action, Action::Buy | Action::Status | Action::UseFunded) {
                eprintln!(
                    "If funding may have started, keep the purchase directory. \
                     Check the original reservation before any new deposit."
                );
            }
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
#[path = "buy-confidential/tests.rs"]
mod tests;
