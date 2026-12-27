// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared front`: what strangers reach of a network. It serves a built web app at `/` and, under `/node`, what a browser needs of the node that
//! serves wallets: to look, to hand in an action, and to ask the faucet. It holds no key and no state, and it is the one process with a public address.
//!
//! **Named or not there.** A request is passed on when [`looks`] or [`acts`] names it. `/peer`, `/rpc`, `/metrics` and what a node
//! may add later answer 404 here. Provers reach the sequencer through it, by the two paths of [`crate::prove`], where the configuration says which node that is ([`FrontConfig::sequencer`]). So does a member of the committee who is not the operator, by the messages that it signs ([`crate::peers`]): `/peer` is
//! the sequencer's there and `/peer/light-client` that of the node that serves wallets. Without a peer's signature neither is there.
//! An action goes on only if it is of a kind in [`KINDS`]: none of them costs the sequencer more than some hashes, the check of
//! one proof and one run of the ledger's program. One costs more: a crank of an agent whose mind is a brain, with no thought shown, has the producer run and prove that brain, once for
//! each episode ([`crate::agent::Thoughts`]).
//!
//! **More networks.** One site can have several ([`FrontConfig::also`]): the first is at `/node`, another at `/<its place>/node`, and `GET /networks` says which there are.
//! They share nothing but the address: each has limits of its own, and its page at its place, `/` or `/<its place>/`. A page signs what the nodes of its own commit take, so networks
//! of different commits are on one site when each has the page of its commit ([`Also::web_root`]).
//!
//! **A node that is away.** What the node that serves wallets does not answer goes to the next of [`FrontConfig::others`], so that one of them may be away and nobody notices ([`crate::upstream`]): a look to any that shows
//! no less than was shown before, and an action so that it cannot run twice.
//!
//! **Limits.** Each address (of IPv6, each /64) has a number of looks, actions, sockets and faucet payments, and the 65,536 of a /48, which one customer can have, have as many actions and payments
//! together as [`NETWORK`] addresses. All of them together have a number of actions a
//! minute, since each batch costs the operator a proof, fees on L1 and one of the committee's keys. What is refused for one of these limits is not counted on the others. A look that many want at once is asked of the node once a
//! second, and events come from one socket for all.
//!
//! **Slow senders.** What a body holds is counted before a byte of it is read: each address has [`BODIES`] at once, each /48 as many as [`NETWORK`] addresses, and all together have [`BYTES`]. An address that
//! connects by itself has [`CONNECTIONS`]. So nobody keeps the others out by requests that never end, and no request makes this process larger than it may be.
//!
//! **Who asks.** The address is the connection's, or, of a connection from one of `behind`, the last that a proxy put into `X-Forwarded-For`. It is kept in
//! memory for as long as its limits need it, and in no log.

pub use solana_squared_runtime::front::*;
use crate::net::{Reply, refuse, reply, websocket};
use crate::{peers, prove};
use crate::wire::WsEvent;
use std::collections::HashMap;
use std::net::{IpAddr, SocketAddr};
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use bytes::Bytes;
use futures_util::StreamExt as _;
use http_body_util::{BodyExt as _, Full, Limited};
use hyper::body::Incoming;
use hyper::header::{self, HeaderMap, HeaderName, HeaderValue};
use hyper::{Method, Request, Response, StatusCode};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{Semaphore, broadcast, watch};

include!("server.rs");

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_test_build_serves_its_own_machine_alone() {
        for (bind, here) in [("127.0.0.1:47931", true), ("[::1]:80", true), ("localhost:80", true), ("0.0.0.0:80", false), ("100.64.0.7:47931", false), ("example.org:80", false)] {
            assert_eq!(for_strangers(bind, true).is_ok(), here, "{bind}");
            assert!(for_strangers(bind, false).is_ok(), "{bind}");
        }
    }

    /// Everything that the wallet asks of a node goes by here on a public site: a path that it names and this does not pass is a button that fails there and works on a developer's
    /// own network. The paths are read out of the wallet's `Node`.
    #[tokio::test]
    async fn a_network_has_its_own_place() {
        assert_eq!((under("", "/node/state"), under("/programs", "/programs/node/state")), (Some("/state"), Some("/state")));
        for (at, p) in [("", "/programs/node/state"), ("", "/nodes"), ("", "/node.txt"), ("/programs", "/node/state"), ("/programs", "/programs"), ("/programs", "/programsnode/state")] {
            assert_eq!(under(at, p), None, "{at} {p}");
        }

        // Echo what the sequencer actually receives, including the exact query the prover signed.
        let upstream = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let to = format!("http://{}", upstream.local_addr().unwrap());
        tokio::spawn(listen(upstream, 8, |_, req| async move {
            let target = req.uri().path_and_query().unwrap();
            reply(StatusCode::OK, format!("{} {target}", req.method()).into_bytes(), false)
        }));
        let a = Also { at: String::new(), web_root: None, node: to.clone(), others: vec![], faucet: None, solana: None, explorer: None, sequencer: Some(to), limits: Limits::default() };
        let (_running, stop) = watch::channel(false);
        let http = reqwest::Client::builder().no_proxy().timeout(Duration::from_secs(5)).build().unwrap();
        let mounts = ["", "/play", "/nodewest", "/nodes"];
        let networks = mounts.map(|at| (at.to_owned(), Arc::new(Front::new(&a, &[], http.clone(), stop.clone())))).into();
        let site = Arc::new(Site { apps: vec![], networks, origin: None });
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        tokio::spawn(listen(listener, 8, move |from, req| site.clone().serve(from, req)));
        for at in mounts {
            for (method, target) in [(Method::GET, "/v1/prover/lease?book=a%2Fb&wait_ms=1&book=x+y"), (Method::POST, "/v1/prover/submit")] {
                let req = http.request(method.clone(), format!("http://{addr}{at}/node{target}")).header(header::AUTHORIZATION, "test");
                let r = req.send().await.unwrap();
                assert_eq!(r.status(), StatusCode::OK, "{at} {target}");
                assert_eq!(r.bytes().await.unwrap().as_ref(), format!("{method} {target}").as_bytes(), "{at}");
            }
        }
        // Public read-only directory v2 lookup routes pass through the front; cleartext `/opening` stays refused.
        let snap = "ab".repeat(32);
        let ask = format!("/names/v2/ask/{snap}");
        for (method, target, body) in [(Method::GET, "/names/v2/snapshot", None), (Method::POST, ask.as_str(), Some(&b"query"[..]))] {
            let mut req = http.request(method.clone(), format!("http://{addr}/node{target}"));
            if let Some(b) = body { req = req.body(b); }
            let r = req.send().await.unwrap();
            assert_eq!(r.status(), StatusCode::OK, "{method} {target}");
            assert_eq!(r.bytes().await.unwrap().as_ref(), format!("{method} {target}").as_bytes());
        }
        for (method, target) in [(Method::GET, ask.as_str()), (Method::POST, "/names/v2/snapshot"), (Method::POST, &format!("{ask}/opening"))] {
            let r = http.request(method.clone(), format!("http://{addr}/node{target}")).send().await.unwrap();
            assert_eq!(r.status(), StatusCode::NOT_FOUND, "{method} {target} must be refused");
        }
    }

    #[test]
    fn who_asks_is_a_proxys_word_only_where_it_is_ours() {
        let (proxy, stranger) = (IpAddr::from([100, 64, 0, 3]), IpAddr::from([8, 8, 8, 8]));
        let mut h = HeaderMap::new();
        h.insert("x-forwarded-for", HeaderValue::from_static("1.1.1.1, 2.2.2.2"));
        assert_eq!(who(proxy, &h, &[proxy]), IpAddr::from([2, 2, 2, 2]), "what the proxy added, and not what it was told");
        assert_eq!(who(stranger, &h, &[proxy]), stranger);
        assert_eq!(who(proxy, &HeaderMap::new(), &[proxy]), proxy);
        let six = |s: &str| known_as(s.parse().unwrap());
        assert_eq!(six("2001:db8:1:2:3::4"), six("2001:db8:1:2::9"));
        assert_ne!(six("2001:db8:1:2::1"), six("2001:db8:1:3::1"));
        assert_eq!(six("::ffff:9.9.9.9"), IpAddr::from([9, 9, 9, 9]));
    }

    #[test]
    fn a_site_is_the_files_it_had_at_the_start() {
        let dir = tempfile::tempdir().unwrap();
        assert!(site(dir.path()).is_err());
        std::fs::write(dir.path().join("index.html"), "x").unwrap();
        std::fs::create_dir(dir.path().join("assets")).unwrap();
        std::fs::write(dir.path().join("assets/a.wasm"), "y").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("/etc/hosts", dir.path().join("hosts")).unwrap();
        let s = site(dir.path()).unwrap();
        let mut names: Vec<_> = s.keys().map(String::as_str).collect();
        names.sort_unstable();
        assert_eq!(names, ["/assets/a.wasm", "/index.html"]);
        assert_eq!(s["/assets/a.wasm"].mime, "application/wasm");
        // Whoever asks for a part of the site by its path is sent to it in the app. A file that is not here is not. A path is written back only if it has nothing that means something in an address.
        let file = |body: &'static str| File { mime: "text/html; charset=utf-8", body: Bytes::from_static(body.as_bytes()), br: None };
        let play = HashMap::from([("/index.html".to_string(), file("of the playground")), ("/assets/b.js".to_string(), file("b"))]);
        let here = Site { apps: vec![(String::new(), Arc::new(s)), ("/play".into(), Arc::new(play))], networks: vec![], origin: None };
        let says = |path: &str| { let r = here.file(path, &HeaderMap::new()); (r.status().as_u16(), r.headers().get(header::LOCATION).map(|l| l.to_str().unwrap().to_string())) };
        for (path, to) in [("/explorer", "/#/explorer"), ("/ledger/12", "/#/ledger/12"), ("/play", "/play/"), ("/play/ledger/12", "/play/#/ledger/12"), ("/playing", "/#/playing"), ("//evil", "/#/evil")] {
            assert_eq!(says(path), (307, Some(to.to_string())), "{path}");
        }
        for path in ["/assets/b.wasm", "/robots.txt", "/play/assets/a.wasm", "/assets/b.js", "/a%0d%0ab", "/a?b"] {
            assert_eq!(says(path), (404, None), "{path}");
        }
        // Each place has the page of its own network, and what is under a digest there is kept as at the first.
        let (at, app, path) = here.app("/play/assets/b.js").unwrap();
        assert_eq!((at, app.len(), path), ("/play", 2, "/assets/b.js"));
        for path in ["/", "/assets/a.wasm", "/play/", "/play/assets/b.js"] {
            let r = here.file(path, &HeaderMap::new());
            assert_eq!((r.status(), r.headers()[header::CACHE_CONTROL].to_str().unwrap().contains("immutable")), (StatusCode::OK, path.contains("/assets/")), "{path}");
        }
    }

    #[tokio::test]
    async fn a_file_goes_out_under_brotli_to_whoever_takes_it() {
        let dir = tempfile::tempdir().unwrap();
        for (name, body) in [("index.html", "x"), ("a.wasm", "plain"), ("a.wasm.br", "packed"), ("alone.br", "z")] {
            std::fs::write(dir.path().join(name), body).unwrap();
        }
        let s = Site { apps: vec![(String::new(), Arc::new(site(dir.path()).unwrap()))], networks: vec![], origin: None };
        let get = async |path: &str, takes: &str| {
            let mut h = HeaderMap::new();
            h.insert(header::ACCEPT_ENCODING, HeaderValue::from_str(takes).unwrap());
            let r = s.file(path, &h);
            let says = |n: HeaderName| r.headers().get(n).map(|v| v.to_str().unwrap().to_string());
            let (encoding, vary, mime) = (says(header::CONTENT_ENCODING), says(header::VARY), says(header::CONTENT_TYPE));
            (r.status().as_u16(), encoding, vary, mime, r.into_body().collect().await.unwrap().to_bytes())
        };
        let (vary, wasm) = (Some("accept-encoding".to_string()), Some("application/wasm".to_string()));
        assert_eq!(get("/a.wasm", "gzip, deflate, br;q=0.9, zstd").await, (200, Some("br".into()), vary.clone(), wasm.clone(), "packed".into()));
        for takes in ["gzip", "br;q=0", ""] {
            assert_eq!(get("/a.wasm", takes).await, (200, None, vary.clone(), wasm.clone(), "plain".into()));
        }
        assert_eq!(get("/index.html", "br").await.1, None);
        assert_eq!(get("/a.wasm.br", "br").await.0, 404);
        assert_eq!(get("/alone.br", "br").await.0, 200);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn studio_routes_show_a_shown_piece_and_nothing_of_a_private_one() {
        use panzk_zkvm::solana_squared::collection::{CANVAS_WORDS, Record};
        use crate::studio_desk::StoredPiece;

        let make_piece = |number: u64, kind: u8, shown: bool, tint: u64| {
            let mut canvas = Box::new([0u64; CANVAS_WORDS]);
            for word in canvas.iter_mut().take(16) {
                *word = 0xFF88_4422_FF22_66CC ^ tint;
            }
            let record = Record {
                kind,
                art: [0x41u8.wrapping_add(number as u8); 50],
                traits: [0x51; 50],
                cipher: [0x61u8.wrapping_add(number as u8); 50],
                content: [0x71; 50],
                shown,
                holder: [0x81; 50],
                moves: 0,
            };
            StoredPiece::new(number, [0x31u8.wrapping_add(number as u8); 50], record, canvas)
        };
        let shown = make_piece(0, 0, true, 0);
        // The same piece with another canvas: another name, and another picture.
        // All indices are zero. The low word is the colour actually used by those pixels.
        let repainted = make_piece(0, 0, true, 0xFF);
        let private = make_piece(1, 2, false, 0);
        let other = make_piece(3, 1, true, 0);
        assert_ne!(shown.content_id, repainted.content_id);

        let ours = IpAddr::from([127, 0, 0, 1]);
        let node_listener = TcpListener::bind((ours, 0)).await.unwrap();
        let node_addr = node_listener.local_addr().unwrap();
        // A node that answers as it should for the shown piece, and that for three ids answers what it must not: a private piece's bytes, a
        // piece that was not asked for, and bytes that are no piece.
        let answers: Arc<Vec<(String, Bytes)>> = Arc::new(vec![
            ("/studio/piece/0".into(), shown.to_bytes().into()),
            (format!("/studio/piece/{}", shown.content_id), shown.to_bytes().into()),
            (format!("/studio/piece/{}", &shown.content_id[..16]), shown.to_bytes().into()),
            (format!("/studio/piece/{}", repainted.content_id), repainted.to_bytes().into()),
            ("/studio/piece/1".into(), private.to_bytes().into()),
            (format!("/studio/piece/{}", private.content_id), private.to_bytes().into()),
            ("/studio/piece/2".into(), other.to_bytes().into()),
            ("/studio/piece/4".into(), Bytes::from_static(b"no piece")),
        ]);
        tokio::spawn(listen(node_listener, 16, move |_, req| {
            let (path, answers) = (req.uri().path().to_string(), answers.clone());
            async move {
                match answers.iter().find(|(at, _)| *at == path) {
                    Some((_, b)) => passed(StatusCode::OK, b.clone()),
                    None => refuse(StatusCode::NOT_FOUND, "not here"),
                }
            }
        }));

        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("index.html"),
            "<!doctype html><html><head><meta property=\"og:title\" content=\"Old\"><title>Solana²</title><link rel=\"icon\" href=\"./solana2.svg\"><link rel=\"stylesheet\" href=\"./assets/main.css\"></head><body><div id=\"app\"></div><script type=\"module\" src=\"./assets/main.js\"></script></body></html>",
        )
        .unwrap();
        let a = Also { at: String::new(), web_root: None, node: format!("http://{node_addr}"), others: vec![], faucet: None, solana: None, explorer: None, sequencer: None, limits: Limits::default() };
        let (_running, stop) = watch::channel(false);
        let front = Arc::new(Front::new(&a, &[], reqwest::Client::builder().no_proxy().build().unwrap(), stop));
        let site = Arc::new(Site { apps: vec![(String::new(), Arc::new(site(dir.path()).unwrap()))], networks: vec![(String::new(), front.clone())], origin: None });
        let get = |site: Arc<Site>, path: String| async move {
            let r = site.studio_ssr(ours, &HeaderMap::new(), &path).await.unwrap();
            let (status, cache) = (r.status(), r.headers()[header::CACHE_CONTROL].to_str().unwrap().to_string());
            (status, cache, r.into_body().collect().await.unwrap().to_bytes())
        };
        let page = |b: Bytes| String::from_utf8(b.to_vec()).unwrap();

        // A shown piece: its page by its name, and its picture.
        let (status, cache, body) = get(site.clone(), format!("/studio/{}", shown.content_id)).await;
        let html = page(body);
        assert_eq!((status, cache.as_str()), (StatusCode::OK, "no-cache"));
        assert!(html.contains("property=\"og:title\" content=\"Agate #0 — Solana² ZK Studio\"") && !html.contains("Old"));
        assert!(html.contains(&format!("property=\"og:image\" content=\"/studio/{}.png\"", shown.content_id)));
        assert!(html.contains("name=\"solana2-route\" content=\"studio/0\"") && html.contains("href=\"/solana2.svg\"") && html.contains("src=\"/assets/main.js\""));

        // The picture under the piece's name may be kept for good. Under its number, or the beginning of its name, it may not.
        let (status, cache, by_name) = get(site.clone(), format!("/studio/{}.png", shown.content_id)).await;
        assert_eq!((status, cache.as_str()), (StatusCode::OK, "public, max-age=86400, immutable"));
        assert!(by_name.starts_with(b"\x89PNG\r\n\x1a\n"));
        for id in ["0".to_string(), shown.content_id[..16].to_string()] {
            let (status, cache, by_other) = get(site.clone(), format!("/studio/{id}.png")).await;
            assert_eq!((status, cache.as_str(), &by_other), (StatusCode::OK, "no-cache", &by_name), "{id}");
        }
        // Another canvas is another name and another picture: the one that was kept is not shown for it.
        let (status, cache, new_picture) = get(site.clone(), format!("/studio/{}.png", repainted.content_id)).await;
        assert_eq!((status, cache.as_str()), (StatusCode::OK, "public, max-age=86400, immutable"));
        assert!(new_picture != by_name, "the changed palette entry must change the rendered image");
        assert_eq!(front.studio_pngs.lock().unwrap().len(), 2);

        // A private piece, of which this node even answers the bytes: no picture, and a page that says nothing of it.
        for id in ["1".to_string(), private.content_id.clone()] {
            let (status, _, _) = get(site.clone(), format!("/studio/{id}.png")).await;
            assert_eq!(status, StatusCode::NOT_FOUND, "{id}");
            let (status, cache, body) = get(site.clone(), format!("/studio/{id}")).await;
            let html = page(body);
            assert_eq!((status, cache.as_str()), (StatusCode::OK, "no-cache"));
            assert!(!html.contains("og:image") && !html.contains("Weave") && !html.contains("#1") && html.contains(&format!("name=\"solana2-route\" content=\"studio/{id}\"")), "{id}");
            assert!(!html.contains(&hex::encode(private.record.art)) && !html.contains(&hex::encode(private.record.cipher)) && !html.contains(&hex::encode(private.process)));
        }
        // A piece that was not asked for, and bytes that are no piece, are not taken either.
        for id in ["2", "4"] {
            assert_eq!(get(site.clone(), format!("/studio/{id}.png")).await.0, StatusCode::NOT_FOUND, "{id}");
            assert!(page(get(site.clone(), format!("/studio/{id}")).await.2).contains("Solana² ZK Generative Studio"), "{id}");
        }
        assert_eq!(front.studio_pngs.lock().unwrap().len(), 2);

        // With an origin, the page's address and its picture's are whole.
        let placed = Arc::new(Site { apps: vec![(String::new(), Arc::new(super::site(dir.path()).unwrap()))], networks: vec![(String::new(), front)], origin: Some("https://solana2.example".into()) });
        let html = page(get(placed, "/studio/0".into()).await.2);
        assert!(html.contains(&format!("property=\"og:image\" content=\"https://solana2.example/studio/{}.png\"", shown.content_id)));
        assert!(html.contains(&format!("property=\"og:url\" content=\"https://solana2.example/studio/{}\"", shown.content_id)));
    }
}
