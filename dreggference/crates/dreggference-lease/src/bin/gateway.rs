// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public demo gateway. Only the four catalog and exercise endpoints use
//! the lab. The paid clients speak directly to their respective supervisors.
//! `gateway --local-wallet /absolute/path/to/web/dist` serves just the built
//! frontend on an ephemeral loopback port and prints its origin to stdout.
#[path = "ops/http.rs"]
mod http;
use http::{Request, Response};
use std::{
    fs::File,
    io::{self, Read, Write},
    net::{TcpListener, TcpStream},
    path::Path,
    sync::Arc,
    time::{Duration, SystemTime},
};
use tokio::sync::Semaphore;

const BIND: &str = "10.10.1.10:47921";
const ROOT: &str = "/opt/dreggfi-demo";
const WALLET: &str = "http://100.64.0.2:47920";
const LAB: &str = "http://127.0.0.1:47923";
const STATUS: &str = "http://100.64.0.1:47922/status";
const OFFER: &str = "http://100.64.0.1:47924/v1/inference/offer";
const ETH_OFFER: &str = "http://100.64.0.1:47925/v1/eth/inference/offer";
const FEED: &str = "/var/lib/dreggfi-eth-activity/feed.json";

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
        let url = url::Url::parse(&format!("{WALLET}{target}")).map_err(|_| 400u16)?;
        if url.path() != p {
            return Err(400);
        }
    }
    Ok(true)
}

fn upstream(method: &str, target: &str) -> (&'static str, Duration) {
    let p = path(target);
    let host = match p {
        "/v1/lab/catalog" | "/v1/lab/market/run" | "/v1/lab/projection/run" | "/v1/lab/tab/run" => {
            LAB
        }
        _ => WALLET,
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

fn model(agent: &ureq::Agent, endpoint: &str, offer: bool) -> Response {
    let data = agent
        .get(endpoint)
        .timeout(Duration::from_secs(3))
        .call()
        .ok()
        .filter(|r| r.status() == 200)
        .and_then(|r| bounded_json(r.into_reader(), 4096))
        .unwrap_or_else(|| {
            if offer {
                br#"{"version":1,"available":false}"#.to_vec()
            } else {
                br#"{"phase":"unavailable","ready":false}"#.to_vec()
            }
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

fn route(agent: &ureq::Agent, req: &Request) -> Response {
    let p = path(&req.target);
    if req.method != "POST" {
        if let Some((endpoint, offer)) = monitor(&req.target) {
            return model(agent, endpoint, offer);
        }
        match p {
            "/v1/eth/activity" => return activity(Path::new(FEED), SystemTime::now()),
            _ if p.starts_with("/v1/eth/") => return Response::error(404),
            _ if !p.starts_with("/v1/") => {
                return asset(Path::new(ROOT), p).unwrap_or_else(Response::error)
            }
            _ => {}
        }
    }
    let (host, timeout) = upstream(&req.method, &req.target);
    proxy(agent, req, host, timeout)
}

fn monitor(target: &str) -> Option<(&'static str, bool)> {
    match path(target) {
        "/v1/inference/offer" => Some((OFFER, true)),
        "/v1/eth/inference/offer" => Some((ETH_OFFER, true)),
        "/v1/inference/status" => Some((STATUS, false)),
        _ => None,
    }
}

// No upstream client or service directories in local mode. The browser
// talks directly to a local node. Restrict workers as well as the page.
#[derive(Clone)]
enum Gateway {
    Public(ureq::Agent),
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
            Gateway::Public(agent) => http::serve(socket, timeout, allow, |req| route(&agent, req)),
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
        [] => (
            TcpListener::bind(BIND)?,
            Gateway::Public(ureq::AgentBuilder::new().redirects(0).build()),
        ),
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
                "Usage: gateway [--local-wallet /absolute/path/to/web/dist]",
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
            Gateway::Public(agent()),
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
        for route in ["catalog", "market/run", "projection/run", "tab/run"] {
            assert_eq!(upstream("GET", &format!("/v1/lab/{route}?v=1")).0, LAB);
        }
        for route in [
            "/v1/lab/naming/register",
            "/v1/status",
            "/v1/sync",
            "/v1/lab/lair/step",
            "/v1/lab/tab/run-extra",
            "/v1/swap?next=/v1/lab/market/run",
        ] {
            assert_eq!(upstream("GET", route).0, WALLET);
        }
        for route in ["/v1/relay/joinsplit", "/v1/intent/swap?now=true"] {
            assert_eq!(upstream("POST", route).1.as_secs(), 900);
            assert_eq!(upstream("GET", route).1.as_secs(), 180);
        }
        assert_eq!(upstream("POST", "/v1/intent/swap-extra").1.as_secs(), 180);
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
        assert_eq!(
            monitor("/v1/inference/offer?ignored=true"),
            Some((OFFER, true))
        );
        assert_eq!(
            monitor("/v1/eth/inference/offer?ignored=true"),
            Some((ETH_OFFER, true))
        );
        assert_eq!(monitor("/v1/inference/status"), Some((STATUS, false)));
        assert_eq!(monitor("/v1/eth/inference/offer-extra"), None);
        for (code, content, offer, expected) in [
            (200, "{}".into(), true, "{}"),
            (
                200,
                "x".repeat(4097),
                true,
                r#"{"version":1,"available":false}"#,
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
            let mut response = model(&agent(), &format!("{url}/status"), offer);
            assert_eq!(response.status, 200);
            assert_eq!(response.cache, Some("no-store"));
            let mut data = String::new();
            response.body.read_to_string(&mut data).unwrap();
            assert_eq!(data, expected);
            assert!(server.join().unwrap().0.starts_with("GET /status "));
        }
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
