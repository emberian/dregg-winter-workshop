// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public demo gateway. Only the four catalog and exercise endpoints use
//! the lab. The paid clients speak directly to their respective supervisors.
//!
//! `gateway --config /absolute/path/to/NETWORK.json` serves the network that
//! file describes: its `gateway` object names the listen address, the web
//! root and every upstream (wallet relay, lab, model status, the two worker
//! offers and the Sepolia activity feed). The same binary and routes serve
//! the deployed hosts (`web/ops/network/devnet.json`) and a loopback stack
//! (`web/ops/network/local.json`); no address is compiled in. String values
//! may reference `${NAME}` from the environment, `${RUN}` (the environment's
//! `FI_RUN`) and `${BIN}` (the directory of this executable); an unset
//! reference is an error.
//!
//! `gateway --local-wallet /absolute/path/to/web/dist` serves just the built
//! frontend on an ephemeral loopback port and prints its origin to stdout.
#[path = "ops/http.rs"]
mod http;
use http::{Request, Response};
use std::{
    fs::File,
    io::{self, Read, Write},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    sync::Arc,
    time::{Duration, SystemTime},
};
use tokio::sync::Semaphore;

/// Where one network's gateway listens and what it forwards to.
#[derive(Clone, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Upstreams {
    bind: String,
    /// Holds `web/`, `models-ptq1-0/`, `flappy/` and `map/`.
    root: PathBuf,
    /// The wallet relay (`dreggfi-devnetd serve`).
    wallet: String,
    lab: String,
    /// Model heartbeat (`model-status`).
    status: String,
    offer: String,
    eth_offer: String,
    /// Snapshot written by `eth-activity`.
    eth_feed: PathBuf,
    /// The description's `authority.serve_root`: the pin of the principal whose Authmesh grant
    /// lets an operator serve a model. With none, no operator is authorized and no worker report
    /// is relayed as available.
    #[serde(skip)]
    serve_root: Option<[u8; 32]>,
}

/// Replace each `${NAME}` in `text` with `lookup(NAME)`.
fn expand(text: &str, lookup: &dyn Fn(&str) -> Option<String>) -> Result<String, String> {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find("${") {
        let end = rest[start..]
            .find('}')
            .ok_or_else(|| format!("unterminated reference in {text:?}"))?;
        let name = &rest[start + 2..start + end];
        out.push_str(&rest[..start]);
        out.push_str(&lookup(name).ok_or_else(|| format!("${{{name}}} is not set"))?);
        rest = &rest[start + end + 1..];
    }
    out.push_str(rest);
    Ok(out)
}

fn environment(name: &str) -> Option<String> {
    match name {
        "RUN" => std::env::var("FI_RUN").ok(),
        "BIN" => std::env::current_exe()
            .ok()?
            .parent()?
            .to_str()
            .map(str::to_owned),
        _ => std::env::var(name).ok(),
    }
}

impl Upstreams {
    /// The `gateway` object of a network description. Other top-level keys
    /// belong to other roles and are not read here.
    fn parse(description: &str, lookup: &dyn Fn(&str) -> Option<String>) -> Result<Self, String> {
        let mut root: serde_json::Value =
            serde_json::from_str(description).map_err(|e| e.to_string())?;
        if root["schema"] != "dreggfi-network/1" {
            return Err("expected a dreggfi-network/1 description".into());
        }
        let serve_root = match root["authority"]["serve_root"].as_str() {
            None => None,
            Some(text) => Some(
                hex::decode(expand(text, lookup)?)
                    .ok()
                    .and_then(|b| b.try_into().ok())
                    .ok_or("authority.serve_root is not 32 bytes of hex")?,
            ),
        };
        let mut gateway = root["gateway"].take();
        for value in gateway
            .as_object_mut()
            .ok_or("the description has no gateway object")?
            .values_mut()
        {
            if let serde_json::Value::String(text) = value {
                *text = expand(text, lookup)?;
            }
        }
        let mut parsed: Self = serde_json::from_value(gateway).map_err(|e| e.to_string())?;
        parsed.serve_root = serve_root;
        for upstream in [
            &parsed.wallet,
            &parsed.lab,
            &parsed.status,
            &parsed.offer,
            &parsed.eth_offer,
        ] {
            let url = url::Url::parse(upstream).map_err(|e| format!("{upstream}: {e}"))?;
            if url.scheme() != "http" || url.host().is_none() || !url.username().is_empty() {
                return Err(format!("{upstream}: expected a plain http upstream"));
            }
        }
        for base in [&parsed.wallet, &parsed.lab] {
            if base.ends_with('/') || url::Url::parse(base).is_ok_and(|u| u.path() != "/") {
                return Err(format!("{base}: expected an origin without a path"));
            }
        }
        if !parsed.root.is_absolute() || !parsed.eth_feed.is_absolute() {
            return Err("gateway root and eth_feed must be absolute paths".into());
        }
        Ok(parsed)
    }
}

fn path(target: &str) -> &str {
    target.split('?').next().unwrap()
}

fn allow(method: &str, target: &str) -> Result<bool, u16> {
    let p = path(target);
    if method == "POST" {
        if ["/v1/payword/", "/v1/inference/", "/v1/eth/"]
            .iter()
            .any(|prefix| p.starts_with(prefix))
        {
            return Err(410);
        }
        if !p.starts_with("/v1/") {
            return Err(405);
        }
    } else if !matches!(method, "GET" | "HEAD") {
        return Err(405);
    }
    if p.starts_with("/v1/") {
        // URL clients remove dot segments. Don't let the selected route
        // change between this decision and the request sent on the wire.
        // Only the path matters here, so any origin serves for the parse.
        let url = url::Url::parse(&format!("http://upstream{target}")).map_err(|_| 400u16)?;
        if url.path() != p {
            return Err(400);
        }
    }
    Ok(true)
}

fn upstream<'a>(to: &'a Upstreams, method: &str, target: &str) -> (&'a str, Duration) {
    let p = path(target);
    let host = match p {
        "/v1/lab/catalog" | "/v1/lab/market/run" | "/v1/lab/projection/run" | "/v1/lab/tab/run" => {
            to.lab.as_str()
        }
        _ => to.wallet.as_str(),
    };
    let settlement = method == "POST" && matches!(p, "/v1/intent/swap" | "/v1/relay/joinsplit");
    (
        host,
        Duration::from_secs(if settlement { 900 } else { 180 }),
    )
}

fn proxy(agent: &ureq::Agent, req: &Request, host: &str, timeout: Duration) -> Response {
    let request = agent
        .request(&req.method, &format!("{host}{}", req.target))
        .set("Content-Type", &req.content_type)
        .set("Accept", http::JSON)
        .set("Accept-Encoding", "identity")
        .timeout(timeout);
    let result = if req.body.is_empty() {
        request.call()
    } else {
        request.send_bytes(&req.body)
    };
    let reply = match result {
        Ok(reply) | Err(ureq::Error::Status(_, reply)) => reply,
        Err(_) => return Response::bytes(502, br#"{"error":"upstream_unreachable"}"#.to_vec()),
    };
    // We stream exactly the declared byte count and do not propagate an
    // upstream encoding. Refuse a representation we cannot faithfully relay.
    if reply
        .all("Content-Encoding")
        .iter()
        .any(|e| !e.eq_ignore_ascii_case("identity"))
    {
        return Response::bytes(502, br#"{"error":"unexpected_encoding"}"#.to_vec());
    }
    let length = match (
        reply.header("Transfer-Encoding"),
        reply.all("Content-Length").as_slice(),
    ) {
        (None, [n]) if n.bytes().all(|x| x.is_ascii_digit()) => n.parse().ok(),
        _ => None,
    };
    Response {
        status: reply.status(),
        content_type: reply.header("Content-Type").unwrap_or(http::JSON).into(),
        cache: None,
        location: None,
        extra_headers: &[],
        length,
        body: reply.into_reader(),
    }
}

fn bounded_json(reader: impl Read, limit: u64) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    reader.take(limit + 1).read_to_end(&mut bytes).ok()?;
    if bytes.len() as u64 > limit
        || !serde_json::from_slice::<serde_json::Value>(&bytes)
            .ok()?
            .is_object()
    {
        return None;
    }
    Some(bytes)
}

/// Largest worker report relayed: a ready offer carries its `DRGOFFR1` bytes in hex (about 8 KiB).
const MAX_REPORT: u64 = 16 << 10;

/// Whether a worker report may be relayed as it is: it claims nothing (not available, not
/// ready), or it carries a `DRGOFFR1` offer signed by its key and a serving grant
/// (`serve_grant`) by which the root pinned by `serve_root` lets that key serve the offer's model
/// at `now_unix_s`. The registry check (identity, bond, endpoints) stays with the buyer.
fn authorized(report: &[u8], serve_root: Option<&[u8; 32]>, now_unix_s: u64) -> bool {
    use dreggference_wire::service_offer::{authority, SignedServiceOffer};
    let Ok(report) = serde_json::from_slice::<serde_json::Value>(report) else {
        return false;
    };
    if report["available"] != serde_json::Value::Bool(true) && report["status"] != "ready" {
        return true;
    }
    let bytes = |field: &str| report[field].as_str().and_then(|h| hex::decode(h).ok());
    let (Some(root), Some(wire), Some(grant)) = (serve_root, bytes("offer"), bytes("serve_grant")) else {
        return false;
    };
    let (Ok(signed), Ok(grant)) = (SignedServiceOffer::from_bytes(&wire), dregg_authmesh::GrantRecord::from_bytes(&grant)) else {
        return false;
    };
    let claim = signed.serving_claim();
    signed.verify_signature().is_ok()
        && grant
            .grant_to(&claim.host, root, &signed.mldsa44_pk, dregg_authmesh::Target::index(claim.target.0, claim.target.1), authority::SERVE, &claim.message, now_unix_s)
            .is_ok()
}

const OFFER_UNAVAILABLE: &[u8] = br#"{"version":2,"available":false}"#;

/// Relay a worker report. For an offer route (`serving` holds the description's serving root,
/// itself possibly absent) the gateway relays a report that claims availability only when
/// [`authorized`] accepts it, and says only that the worker is unavailable otherwise or when the
/// worker cannot be reached. The site this gateway serves trusts it for that check; a native
/// buyer repeats it, with the registry check besides.
fn model(agent: &ureq::Agent, endpoint: &str, serving: Option<Option<&[u8; 32]>>, now_unix_s: u64) -> Response {
    let data = agent
        .get(endpoint)
        .timeout(Duration::from_secs(3))
        .call()
        .ok()
        .filter(|r| r.status() == 200)
        .and_then(|r| bounded_json(r.into_reader(), MAX_REPORT))
        .filter(|report| serving.is_none_or(|root| authorized(report, root, now_unix_s)))
        .unwrap_or_else(|| match serving {
            Some(_) => OFFER_UNAVAILABLE.to_vec(),
            None => br#"{"phase":"unavailable","ready":false}"#.to_vec(),
        });
    Response::bytes(200, data)
}

fn activity(feed: &Path, now: SystemTime) -> Response {
    let data = File::open(feed).ok().and_then(|file| {
        let modified = file.metadata().ok()?.modified().ok()?;
        if now.duration_since(modified).ok()? >= Duration::from_secs(180) {
            return None;
        }
        bounded_json(file, 256 * 1024)
    });
    data.map_or_else(|| Response::error(503), |data| Response::bytes(200, data))
}

fn asset(root: &Path, p: &str) -> Result<Response, u16> {
    if matches!(p, "/flappy" | "/map") {
        let mut redirect = Response::bytes(301, Vec::new());
        redirect.location = Some(if p == "/flappy" { "/flappy/" } else { "/map/" });
        return Ok(redirect);
    }
    let (base, sub) = if p.starts_with("/models/") {
        let file = match p {
            "/models/ternary-bonsai-2-2b.gguf" => "Ternary-Bonsai-2-2B-PTQ1_0.gguf",
            "/models/LICENSE" => "LICENSE",
            "/models/NOTICE.txt" => "NOTICE.txt",
            _ => return Err(404),
        };
        ("models-ptq1-0", file)
    } else if let Some(file) = p.strip_prefix("/flappy/") {
        ("flappy", file)
    } else if let Some(file) = p.strip_prefix("/map/") {
        ("map", file)
    } else {
        ("web", p.trim_start_matches('/'))
    };
    let base = root.join(base).canonicalize().map_err(|_| 404u16)?;
    static_file(&base, sub, p)
}

fn static_file(base: &Path, sub: &str, p: &str) -> Result<Response, u16> {
    if sub.starts_with('/') || sub.split('/').any(|s| s == "..") {
        return Err(403);
    }
    let mut full = base.join(sub);
    if full.is_dir() {
        full.push("index.html");
    }
    let full = full.canonicalize().map_err(|_| 404u16)?;
    if !full.starts_with(base) {
        return Err(403);
    }
    if !full.is_file() {
        return Err(404);
    }
    let file = File::open(&full).map_err(|_| 404u16)?;
    let length = Some(file.metadata().map_err(|_| 404u16)?.len());
    let extension = full.extension().and_then(|ext| ext.to_str()).unwrap_or("");
    let mime = match extension {
        "wasm" => "application/wasm",
        "js" => "text/javascript",
        _ if p == "/models/LICENSE" => "text/plain",
        _ => mime_guess::from_path(&full)
            .first_raw()
            .unwrap_or("application/octet-stream"),
    };
    let cache = if p.starts_with("/models/") {
        "no-store"
    } else if extension == "wasm" {
        "public, max-age=300"
    } else {
        "no-cache"
    };
    Ok(Response {
        status: 200,
        content_type: mime.into(),
        cache: Some(cache),
        location: None,
        extra_headers: &[],
        length,
        body: Box::new(file),
    })
}

fn route(to: &Upstreams, agent: &ureq::Agent, req: &Request) -> Response {
    let p = path(&req.target);
    if req.method != "POST" {
        if let Some((endpoint, offer)) = monitor(to, &req.target) {
            let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_secs());
            return model(agent, endpoint, offer.then_some(to.serve_root.as_ref()), now);
        }
        match p {
            "/v1/eth/activity" => return activity(&to.eth_feed, SystemTime::now()),
            _ if p.starts_with("/v1/eth/") => return Response::error(404),
            _ if !p.starts_with("/v1/") => return asset(&to.root, p).unwrap_or_else(Response::error),
            _ => {}
        }
    }
    let (host, timeout) = upstream(to, &req.method, &req.target);
    proxy(agent, req, host, timeout)
}

fn monitor<'a>(to: &'a Upstreams, target: &str) -> Option<(&'a str, bool)> {
    match path(target) {
        "/v1/inference/offer" => Some((&to.offer, true)),
        "/v1/eth/inference/offer" => Some((&to.eth_offer, true)),
        "/v1/inference/status" => Some((&to.status, false)),
        _ => None,
    }
}

// No upstream client or service directories in local mode. The browser
// talks directly to a local node. Restrict workers as well as the page.
#[derive(Clone)]
enum Gateway {
    Public(Arc<Upstreams>, ureq::Agent),
    LocalWallet(Arc<Path>),
}

fn allow_local(method: &str, target: &str) -> Result<bool, u16> {
    if !matches!(method, "GET" | "HEAD") {
        return Err(405);
    }
    let mut segments = path(target).split('/').filter(|s| !matches!(*s, "" | "."));
    if segments.next() == Some("v1") {
        return Err(404);
    }
    Ok(true)
}

fn local_wallet(dist: &Path, req: &Request) -> Response {
    let p = path(&req.target);
    let mut reply = static_file(dist, p.trim_start_matches('/'), p).unwrap_or_else(Response::error);
    reply.extra_headers = &[
        ("Cross-Origin-Opener-Policy", "same-origin"),
        ("Cross-Origin-Embedder-Policy", "require-corp"),
        (
            "Content-Security-Policy",
            "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; \
            worker-src 'self' blob:; connect-src 'self' http://127.0.0.1:*; img-src 'self' data:; \
            object-src 'none'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'",
        ),
    ];
    reply
}

fn dispatch(mut socket: TcpStream, gateway: Gateway, slots: Arc<Semaphore>) -> io::Result<()> {
    let Ok(slot) = slots.try_acquire_owned() else {
        socket.set_write_timeout(Some(Duration::from_secs(1)))?;
        Response::bytes(503, br#"{"error":"gateway_busy"}"#.to_vec()).write(
            &mut socket,
            false,
            false,
        )?;
        return Ok(());
    };
    std::thread::Builder::new().spawn(move || {
        let _slot = slot;
        let timeout = Duration::from_secs(30);
        let _ = match gateway {
            Gateway::Public(to, agent) => {
                http::serve(socket, timeout, allow, |req| route(&to, &agent, req))
            }
            Gateway::LocalWallet(dist) => {
                http::serve(socket, timeout, allow_local, |req| local_wallet(&dist, req))
            }
        };
    })?;
    Ok(())
}

fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (server, gateway) = match args.as_slice() {
        [flag, description] if flag == "--config" && Path::new(description).is_absolute() => {
            let to = Upstreams::parse(&std::fs::read_to_string(description)?, &environment)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
            (
                TcpListener::bind(&to.bind)?,
                Gateway::Public(
                    Arc::new(to),
                    ureq::AgentBuilder::new().redirects(0).build(),
                ),
            )
        }
        [flag, dist] if flag == "--local-wallet" && Path::new(dist).is_absolute() => {
            let dist = Path::new(dist).canonicalize()?;
            if !dist.is_dir() || static_file(&dist, "", "/").is_err() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "Expected a web dist directory containing index.html",
                ));
            }
            let server = TcpListener::bind("127.0.0.1:0")?;
            println!("http://{}", server.local_addr()?);
            io::stdout().flush()?;
            (server, Gateway::LocalWallet(dist.into()))
        }
        _ => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Usage: gateway --config /absolute/path/to/NETWORK.json | --local-wallet /absolute/path/to/web/dist",
            ))
        }
    };
    // At most 32 simultaneous 8 MiB request bodies behind Caddy.
    let slots = Arc::new(Semaphore::new(32));
    for connection in server.incoming() {
        if let Err(error) =
            connection.and_then(|socket| dispatch(socket, gateway.clone(), slots.clone()))
        {
            eprintln!("Gateway unable to accept connection: {error}");
            std::thread::sleep(Duration::from_millis(50));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        fs,
        io::{BufRead, BufReader, Write},
        os::unix::fs::symlink,
        thread,
    };

    fn agent() -> ureq::Agent {
        ureq::AgentBuilder::new().redirects(0).build()
    }

    const DEVNET: &str = include_str!("../../../../web/ops/network/devnet.json");
    const LOCAL: &str = include_str!("../../../../web/ops/network/local.json");

    fn deployed() -> Upstreams {
        Upstreams::parse(DEVNET, &|_| None).unwrap()
    }

    #[test]
    fn both_shipped_networks_describe_a_gateway() {
        // The deployed description names every address outright.
        let to = deployed();
        assert_eq!(to.bind, "10.10.1.10:47921");
        assert_eq!(to.root, Path::new("/opt/dreggfi-demo"));
        // The loopback one takes its two directories from the launcher.
        let local = Upstreams::parse(LOCAL, &|name| match name {
            "FI_WEB_ROOT" => Some("/srv/fi".into()),
            "RUN" => Some("/run/fi".into()),
            "SERVE_ROOT" => Some("52".repeat(32)),
            _ => None,
        })
        .unwrap();
        assert_eq!(local.root, Path::new("/srv/fi"));
        assert_eq!(local.eth_feed, Path::new("/run/fi/eth-activity/feed.json"));
        assert!(local.bind.starts_with("127.0.0.1:"));
        let unset = Upstreams::parse(LOCAL, &|name| match name {
            "RUN" => Some("/run/fi".into()),
            "SERVE_ROOT" => Some("52".repeat(32)),
            _ => None,
        });
        assert_eq!(unset.unwrap_err(), "${FI_WEB_ROOT} is not set");
    }

    #[test]
    fn refuses_descriptions_it_cannot_route_exactly() {
        let with = |field: &str, value: &str| {
            let mut root: serde_json::Value = serde_json::from_str(DEVNET).unwrap();
            root["gateway"][field] = value.into();
            Upstreams::parse(&root.to_string(), &|_| None)
        };
        assert!(with("wallet", "http://100.64.0.2:47920").is_ok());
        for (field, value) in [
            ("wallet", "http://100.64.0.2:47920/v1"),
            ("wallet", "https://100.64.0.2:47920"),
            ("lab", "http://user@127.0.0.1:47923"),
            ("offer", "100.64.0.1:47924"),
            ("root", "relative/root"),
            ("eth_feed", "${FEED"),
            ("extra", "x"),
        ] {
            assert!(with(field, value).is_err(), "{field} = {value}");
        }
        let mut other: serde_json::Value = serde_json::from_str(DEVNET).unwrap();
        other["schema"] = "dreggfi-network/0".into();
        assert!(Upstreams::parse(&other.to_string(), &|_| None).is_err());
    }

    #[test]
    fn a_described_network_serves_its_site_and_forwards_to_its_relay() {
        let root = tempfile::tempdir().unwrap();
        let base = root.path().canonicalize().unwrap();
        fs::create_dir(base.join("web")).unwrap();
        fs::write(base.join("web/index.html"), "site").unwrap();
        let body = br#"{"network":"local"}"#;
        let (wallet, relay) = once(
            format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n", body.len())
                .into_bytes()
                .into_iter()
                .chain(body.iter().copied())
                .collect(),
        );
        let to = Upstreams::parse(LOCAL, &|name| match name {
            "FI_WEB_ROOT" => base.to_str().map(str::to_owned),
            "RUN" => base.to_str().map(str::to_owned),
            "SERVE_ROOT" => Some("52".repeat(32)),
            _ => None,
        })
        .map(|to| Upstreams { wallet, ..to })
        .unwrap();
        let get = |target: &str| {
            let mut reply = route(
                &to,
                &agent(),
                &Request {
                    method: "GET".into(),
                    target: target.into(),
                    content_type: String::new(),
                    body: Vec::new(),
                },
            );
            let mut data = String::new();
            reply.body.read_to_string(&mut data).unwrap();
            (reply.status, data)
        };
        assert_eq!(get("/"), (200, "site".into()));
        assert_eq!(get("/v1/status"), (200, r#"{"network":"local"}"#.into()));
        assert!(relay.join().unwrap().0.starts_with("GET /v1/status "));
        // No snapshot has been written under this run directory.
        assert_eq!(get("/v1/eth/activity").0, 503);
    }

    #[test]
    fn local_wallet_serves_isolated_dist_without_api_routes() {
        let root = tempfile::tempdir().unwrap();
        let dist = root.path().canonicalize().unwrap();
        fs::create_dir(dist.join("assets")).unwrap();
        fs::write(dist.join("index.html"), "wallet").unwrap();
        fs::write(dist.join("assets/vault-123.wasm"), "module").unwrap();
        // Even a file in dist cannot make the API namespace available.
        fs::create_dir(dist.join("v1")).unwrap();
        fs::write(dist.join("v1/status"), "private").unwrap();
        let gateway = Gateway::LocalWallet(dist.into());
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let request = |line: &str| {
            let mut client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            client
                .set_read_timeout(Some(Duration::from_secs(5)))
                .unwrap();
            dispatch(
                listener.accept().unwrap().0,
                gateway.clone(),
                Arc::new(Semaphore::new(1)),
            )
            .unwrap();
            write!(client, "{line} HTTP/1.1\r\nConnection: close\r\n\r\n").unwrap();
            let mut reply = String::new();
            client.read_to_string(&mut reply).unwrap();
            reply
        };
        let page = request("GET /");
        assert!(page.starts_with("HTTP/1.1 200 "));
        assert!(page.ends_with("\r\n\r\nwallet"));
        assert!(page.contains("Cross-Origin-Opener-Policy: same-origin\r\n"));
        assert!(page.contains("Cross-Origin-Embedder-Policy: require-corp\r\n"));
        assert!(page.contains("connect-src 'self' http://127.0.0.1:*;"));
        let module = request("GET /assets/vault-123.wasm?v=2");
        assert!(module.contains("Content-Type: application/wasm\r\n"));
        assert!(module.ends_with("\r\n\r\nmodule"));
        assert!(request("HEAD /").contains("Content-Length: 6\r\n"));
        assert!(request("GET /v1/status?x").starts_with("HTTP/1.1 404 "));
        assert!(request("POST /v1/intent/swap").starts_with("HTTP/1.1 405 "));
    }

    #[test]
    fn refuses_additional_connections_when_busy() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        dispatch(
            listener.accept().unwrap().0,
            Gateway::Public(Arc::new(deployed()), agent()),
            Arc::new(Semaphore::new(0)),
        )
        .unwrap();
        let mut reply = String::new();
        client.read_to_string(&mut reply).unwrap();
        assert!(reply.starts_with("HTTP/1.1 503 "));
        assert!(reply.contains("gateway_busy"));
    }

    #[test]
    fn lab_and_settlement_routes_are_exact() {
        let to = deployed();
        for route in ["catalog", "market/run", "projection/run", "tab/run"] {
            assert_eq!(upstream(&to, "GET", &format!("/v1/lab/{route}?v=1")).0, to.lab);
        }
        for route in [
            "/v1/lab/naming/register",
            "/v1/status",
            "/v1/sync",
            "/v1/lab/lair/step",
            "/v1/lab/tab/run-extra",
            "/v1/swap?next=/v1/lab/market/run",
        ] {
            assert_eq!(upstream(&to, "GET", route).0, to.wallet);
        }
        for route in ["/v1/relay/joinsplit", "/v1/intent/swap?now=true"] {
            assert_eq!(upstream(&to, "POST", route).1.as_secs(), 900);
            assert_eq!(upstream(&to, "GET", route).1.as_secs(), 180);
        }
        assert_eq!(upstream(&to, "POST", "/v1/intent/swap-extra").1.as_secs(), 180);
    }

    #[test]
    fn rejects_before_forwarding_and_closes() {
        let too_many = format!("Content-Length: {}", http::MAX_BODY + 1);
        for (route, headers, status) in [
            ("/v1/status", "Content-Length: nope", 400),
            ("/v1/status", "Content-Length: 1\r\nContent-Length: 1", 400),
            ("/v1/status", "Transfer-Encoding: chunked", 400),
            ("/v1/status", "Content-Length: 1", 400),
            ("/v1/status", &too_many, 413),
            ("/v1/eth/inference/offer", "Content-Length: 2", 410),
            ("/v1/inference/offer", "Content-Length: 2", 410),
            ("/v1/payword/register", "Expect: 100-continue", 410),
            ("/v1/lab/%2e%2e/inference/offer", "Content-Length: 0", 400),
            ("/map/", "Content-Length: 0", 405),
        ] {
            let request = format!("POST {route} HTTP/1.1\r\n{headers}\r\n\r\n");
            let mut reply = Vec::new();
            assert!(
                !http::exchange(&mut request.as_bytes(), &mut reply, allow, &|_| panic!(
                    "forwarded {request}"
                ))
                .unwrap()
            );
            let text = String::from_utf8(reply).unwrap();
            assert!(text.starts_with(&format!("HTTP/1.1 {status} ")), "{text}");
            assert!(text.contains("Connection: close"));
        }
    }

    // Only loopback. Observe the request actually emitted by the HTTP client.
    fn once(response: Vec<u8>) -> (String, thread::JoinHandle<(String, Vec<u8>)>) {
        let server = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", server.local_addr().unwrap());
        let worker = thread::spawn(move || {
            let (mut socket, _) = server.accept().unwrap();
            socket
                .set_read_timeout(Some(Duration::from_secs(5)))
                .unwrap();
            let mut reader = BufReader::new(&socket);
            let mut headers = String::new();
            while !headers.ends_with("\r\n\r\n") {
                assert!(reader.read_line(&mut headers).unwrap() > 0);
            }
            let length: usize = headers
                .lines()
                .find_map(|l| {
                    l.to_ascii_lowercase()
                        .strip_prefix("content-length:")
                        .and_then(|s| s.trim().parse().ok())
                })
                .unwrap_or(0);
            let mut body = vec![0; length];
            reader.read_exact(&mut body).unwrap();
            socket.write_all(&response).unwrap();
            (headers, body)
        });
        (url, worker)
    }

    #[test]
    fn worker_routes_and_unavailable_fallback() {
        let to = deployed();
        assert_eq!(
            monitor(&to, "/v1/inference/offer?ignored=true"),
            Some((to.offer.as_str(), true))
        );
        assert_eq!(
            monitor(&to, "/v1/eth/inference/offer?ignored=true"),
            Some((to.eth_offer.as_str(), true))
        );
        assert_eq!(
            monitor(&to, "/v1/inference/status"),
            Some((to.status.as_str(), false))
        );
        assert_eq!(monitor(&to, "/v1/eth/inference/offer-extra"), None);
        for (code, content, offer, expected) in [
            (200, "{}".into(), true, "{}"),
            (
                200,
                "x".repeat(MAX_REPORT as usize + 1),
                true,
                r#"{"version":2,"available":false}"#,
            ),
            (
                503,
                "{}".into(),
                false,
                r#"{"phase":"unavailable","ready":false}"#,
            ),
        ] {
            let (url, server) = once(
                format!(
                    "HTTP/1.1 {code} OK\r\nContent-Length: {}\r\n\r\n{content}",
                    content.len()
                )
                .into_bytes(),
            );
            let mut response = model(&agent(), &format!("{url}/status"), offer.then_some(None), 0);
            assert_eq!(response.status, 200);
            assert_eq!(response.cache, Some("no-store"));
            let mut data = String::new();
            response.body.read_to_string(&mut data).unwrap();
            assert_eq!(data, expected);
            assert!(server.join().unwrap().0.starts_with("GET /status "));
        }
    }

    #[test]
    fn relays_an_available_offer_only_with_a_serving_grant_from_the_pinned_root() {
        use dregg_authmesh::{AuthGrant, GrantRecord, GrantScope, PrincipalGenesis, MLDSA44_AUTH_CONTEXT};
        use dreggference_wire::operator_endpoint::{kind, push_entry};
        use dreggference_wire::service_offer::{authority, OfferSigner, ServiceOffer, Settlement};
        const NOW: u64 = 1_800_000_000;
        let operator = OfferSigner::from_ed448_seed(&[0x44; 57]);
        let mut endpoints = Vec::new();
        push_entry(&mut endpoints, kind::SESSION, b"wss://operator.example/bonsai").unwrap();
        let offer = ServiceOffer {
            program_id: [1; 32],
            cluster_genesis: [2; 32],
            operator: [3; 32],
            model_id: 7,
            model_root: [4; 32],
            model_sha256: [5; 32],
            endpoints,
            settlement: Settlement::SolanaPool5 { pool: [6; 32], asset: [0; 32] },
            payee_owner: [8; 32],
            unit_price: 1,
            max_ticks: 16,
            ticks_per_token: 4,
            worker_ed448_pk: [9; 57],
            issued_unix_s: NOW,
            expires_unix_s: NOW + 60,
            quote: None,
        };
        let wire = operator.sign(offer.clone()).unwrap().to_bytes();
        // A grant from the root with key seed `seed` to the operator for `model`.
        let grant = |seed: u8, model: u64| {
            let (pk, sk) = qsag_cred::ml_dsa_keygen_from_seed(qsag_cred::MlDsaLevel::MlDsa44, &[seed; 32]);
            let pk: [u8; 1312] = pk.try_into().unwrap();
            let root = PrincipalGenesis::of_key(&pk).id();
            let (bushel, object) = authority::serve_target(model);
            let child = AuthGrant {
                root,
                holder: PrincipalGenesis::of_key(operator.pk()).id(),
                scope: GrantScope::Object(bushel, dregg_authmesh::ObjectName::index(object)),
                ops_mask: 1 << authority::SERVE,
                offset: 0,
                cap: 0,
                expiry_era: NOW + 3600,
                caveats: Vec::new(),
            };
            let mut record = GrantRecord::default();
            let message = record.delegation_message(&offer.authority_host(), root, &child);
            let tag = qsag_cred::ml_dsa_sign_deterministic(&sk, &message, MLDSA44_AUTH_CONTEXT).unwrap();
            record.push(pk, child, tag);
            (PrincipalGenesis::of_key(&pk).pin(), record.to_bytes())
        };
        let report = |grant: &[u8]| {
            serde_json::json!({"version": 2, "status": "ready", "available": true, "offer": hex::encode(&wire), "serve_grant": hex::encode(grant)})
                .to_string()
                .into_bytes()
        };
        let (root, good) = grant(0x52, 7);
        assert!(authorized(&report(&good), Some(&root), NOW));
        // Not with no root pinned, after the grant expires, for a grant of another model or from
        // another root, with the grant cut short, or with no grant at all.
        assert!(!authorized(&report(&good), None, NOW));
        assert!(!authorized(&report(&good), Some(&root), NOW + 3601));
        assert!(!authorized(&report(&grant(0x52, 8).1), Some(&root), NOW));
        assert!(!authorized(&report(&grant(0x53, 7).1), Some(&root), NOW));
        assert!(!authorized(&report(&good[..good.len() - 1]), Some(&root), NOW));
        let bare = serde_json::json!({"version": 2, "status": "ready", "available": true, "offer": hex::encode(&wire)});
        assert!(!authorized(bare.to_string().as_bytes(), Some(&root), NOW));
        // A report that claims nothing passes as it is.
        assert!(authorized(br#"{"version":2,"status":"busy","available":false}"#, None, NOW));
    }

    #[test]
    fn preserves_success_and_conflict_bodies_and_next_request() {
        let body = vec![b'x'; http::CHUNK * 2 + 15];
        for status in [200, 409] {
            let mut source = format!(
                "HTTP/1.1 {status} Reply\r\nContent-Length: {}\r\n\r\n",
                body.len()
            )
            .into_bytes();
            source.extend_from_slice(&body);
            let (url, server) = once(source);
            let mut request=&b"POST /v1/submit?a=1 HTTP/1.1\r\nContent-Length: 002\r\nContent-Type: text/plain\r\n\r\n{}GET /next HTTP/1.1\r\n\r\n"[..];
            let mut out = Vec::new();
            let keep = http::exchange(&mut request, &mut out, allow, &|r| {
                proxy(&agent(), r, &url, Duration::from_secs(5))
            })
            .unwrap();
            assert!(keep);
            assert!(out.starts_with(format!("HTTP/1.1 {status} ").as_bytes()));
            assert!(out.ends_with(&body));
            assert!(request.starts_with(b"GET /next"));
            let (headers, sent) = server.join().unwrap();
            assert!(headers.starts_with("POST /v1/submit?a=1 HTTP"));
            assert!(headers.contains("Content-Type: text/plain"));
            assert!(headers.contains("Accept-Encoding: identity"));
            assert_eq!(sent, b"{}");
        }
    }

    #[test]
    fn refuses_unnegotiated_encoding() {
        let (url, server) = once(
            b"HTTP/1.1 200 OK\r\nContent-Encoding: br\r\nContent-Length: 2\r\n\r\nxx".to_vec(),
        );
        let mut req = &b"GET /v1/status HTTP/1.1\r\n\r\n"[..];
        let mut out = Vec::new();
        http::exchange(&mut req, &mut out, allow, &|r| {
            proxy(&agent(), r, &url, Duration::from_secs(5))
        })
        .unwrap();
        assert!(out.starts_with(b"HTTP/1.1 502 "));
        server.join().unwrap();
    }

    #[test]
    fn head_preserves_length_and_partial_reply_never_appends_error() {
        for (method, source, expected, keep) in [
            ("HEAD", "Content-Length: 50\r\n\r\n", "", true),
            ("GET", "Content-Length: 50\r\n\r\npartial", "partial", false),
            ("GET", "\r\npartial", "partial", false),
            (
                "GET",
                "Transfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n",
                "abc",
                false,
            ),
        ] {
            let (url, server) = once(format!("HTTP/1.1 200 OK\r\n{source}").into_bytes());
            let mut out = Vec::new();
            let request = format!("{method} /v1/test HTTP/1.1\r\n\r\n");
            let reuse = http::exchange(&mut request.as_bytes(), &mut out, allow, &|r| {
                proxy(&agent(), r, &url, Duration::from_secs(5))
            })
            .unwrap_or(false);
            server.join().unwrap();
            let response = String::from_utf8(out).unwrap();
            let (headers, data) = response.split_once("\r\n\r\n").unwrap();
            assert!(headers.starts_with("HTTP/1.1 200"));
            if method == "HEAD" {
                assert!(headers.contains("Content-Length: 50"));
            }
            assert_eq!(data, expected);
            assert_eq!(reuse, keep);
        }
    }

    #[test]
    fn activity_requires_a_recent_nonempty_bounded_feed() {
        let root = tempfile::tempdir().unwrap();
        let feed = root.path().join("feed.json");
        assert_eq!(activity(&feed, SystemTime::now()).status, 503);
        fs::write(&feed, b"{}").unwrap();
        let stamp = feed.metadata().unwrap().modified().unwrap();
        let fresh = activity(&feed, stamp + Duration::from_secs(179));
        assert_eq!(fresh.status, 200);
        assert_eq!(fresh.cache, Some("no-store"));
        assert_eq!(activity(&feed, stamp - Duration::from_secs(1)).status, 503);
        assert_eq!(
            activity(&feed, stamp + Duration::from_secs(180)).status,
            503
        );
        for length in [0, 256 * 1024 + 1] {
            fs::write(&feed, vec![0; length]).unwrap();
            assert_eq!(activity(&feed, SystemTime::now()).status, 503);
        }
        fs::write(&feed, b"{").unwrap();
        assert_eq!(activity(&feed, SystemTime::now()).status, 503);
    }

    #[test]
    fn restricts_public_files_including_directory_index() {
        let root = tempfile::tempdir().unwrap();
        let root = root.path();
        let web = root.join("web");
        fs::create_dir(&web).unwrap();
        fs::create_dir(root.join("models-ptq1-0")).unwrap();
        fs::write(root.join("models-ptq1-0/LICENSE"), "license").unwrap();
        fs::write(root.join("outside"), "private").unwrap();
        symlink(root.join("outside"), web.join("index.html")).unwrap();
        fs::write(web.join("app.wasm"), "module").unwrap();
        assert_eq!(asset(root, "/map").unwrap().location, Some("/map/"));
        assert_eq!(
            asset(root, "/models/LICENSE").unwrap().cache,
            Some("no-store")
        );
        assert_eq!(asset(root, "/models/unknown").err(), Some(404));
        assert_eq!(asset(root, "/").err(), Some(403));
        assert_eq!(asset(root, "/../outside").err(), Some(403));
        let module = asset(root, "/app.wasm").unwrap();
        assert_eq!(module.content_type, "application/wasm");
        assert_eq!(module.cache, Some("public, max-age=300"));
    }
}
