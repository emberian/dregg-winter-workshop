// SPDX-License-Identifier: AGPL-3.0-or-later
//! Carry a TCP service across iroh, so a worker needs neither a public
//! address nor a shared private network.
//!
//! ```text
//! reach-bridge key KEY_FILE
//! reach-bridge serve KEY_FILE ALPN TARGET READY_FILE [--allow ENDPOINT_ID]...
//! reach-bridge dial LISTEN ROUTE ALPN [--key KEY_FILE]
//! ```
//!
//! `key` creates the endpoint's secret key (32 bytes, owner-only) and prints
//! its endpoint ID, the identity an operator signs into its offer and its
//! on-chain endpoint record. `serve` answers every iroh connection under
//! ALPN by joining each of its streams to a new TCP connection to TARGET (a
//! loopback service such as the Bonsai supervisor), and writes its route to
//! READY_FILE once reachable. With `--allow`, it answers only the named
//! endpoints: a service for one known caller (the sponsor's reports) is
//! admitted by that caller's key, proven in the handshake. `dial` listens
//! on the TCP socket LISTEN and carries each accepted connection to ROUTE,
//! whose endpoint ID the handshake must prove; `--key` gives the dialer a
//! stable identity for such a service. Reach (direct UDP, number 0's relays, or the
//! operator's own) comes from `DREGG_REACH`, as for every market endpoint
//! (see `dreggference_node::paid_service::peer`).
//!
//! Without `--allow` the bridge decides nothing about access. Whoever
//! reaches the service still needs what the service asks for: a funded grant and its lease
//! nonce for confidential inference, the fee payer's signature for the
//! sponsor's reports. The dialer's guarantee is the other way round: the
//! bytes it forwards reach the endpoint the operator signed for, and nobody
//! between them, relay included, reads or changes them.
//!
//! Deployed (see `docs/notes/fi-operations.md`, "Reaching a worker"): the
//! worker host runs `serve` beside its supervisor; the site's gateway host
//! runs `dial` where the site's reverse proxy expects the worker; the
//! sponsor host runs `dial` on loopback for its reports.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
use dreggference_node::paid_service::peer;
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use std::{
    fs::OpenOptions,
    io::{Read, Write},
    net::SocketAddr,
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
    sync::Arc,
    time::Duration,
};
use tokio::{
    net::{TcpListener, TcpStream},
    sync::Semaphore,
};

type Result<T> = std::result::Result<T, String>;
/// Concurrent carried connections per bridge.
const SLOTS: usize = 64;
const USAGE: &str = "reach-bridge key KEY_FILE | serve KEY_FILE ALPN TARGET READY_FILE [--allow ENDPOINT_ID]... | dial LISTEN ROUTE ALPN [--key KEY_FILE]";

fn create_key(file: &Path) -> Result<iroh::EndpointId> {
    let secret = zeroize::Zeroizing::new(draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?);
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .custom_flags(libc::O_NOFOLLOW)
        .open(file)
        .map_err(|e| format!("{}: {e}", file.display()))?;
    f.write_all(&secret[..])
        .and_then(|_| f.sync_all())
        .map_err(|e| e.to_string())?;
    Ok(iroh::SecretKey::from_bytes(&secret).public())
}

fn read_key(file: &Path) -> Result<zeroize::Zeroizing<[u8; 32]>> {
    let mut f = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(file)
        .map_err(|e| format!("{}: {e}", file.display()))?;
    let meta = f.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.mode() & 0o077 != 0 || meta.len() != 32 {
        return Err("expected an owner-only 32-byte endpoint key".into());
    }
    let mut key = zeroize::Zeroizing::new([0; 32]);
    f.read_exact(&mut key[..]).map_err(|e| e.to_string())?;
    Ok(key)
}

fn alpn(text: &str) -> Result<Vec<u8>> {
    if text.is_empty() || text.len() > 255 || !text.is_ascii() {
        return Err("expected an ASCII ALPN of 1 to 255 bytes".into());
    }
    Ok(text.as_bytes().to_vec())
}

fn socket(text: &str) -> Result<SocketAddr> {
    text.parse().map_err(|_| format!("expected IP:PORT, got {text}"))
}

/// Accept connections for as long as the endpoint lives. Each stream of a
/// connection is one TCP connection to `target`.
async fn serve(
    endpoint: iroh::Endpoint,
    alpn: Vec<u8>,
    target: SocketAddr,
    allow: Arc<Vec<iroh::EndpointId>>,
) {
    let slots = Arc::new(Semaphore::new(SLOTS));
    while let Some(incoming) = endpoint.accept().await {
        let (slots, alpn, allow) = (slots.clone(), alpn.clone(), allow.clone());
        tokio::spawn(async move {
            let Ok(Ok(conn)) = tokio::time::timeout(Duration::from_secs(20), incoming).await else {
                return;
            };
            if conn.alpn() != alpn {
                conn.close(1u32.into(), b"unexpected protocol");
                return;
            }
            if !allow.is_empty() && !allow.contains(&conn.remote_id()) {
                conn.close(1u32.into(), b"unexpected caller");
                return;
            }
            while let Ok(streams) = conn.accept_bi().await {
                let Ok(slot) = slots.clone().try_acquire_owned() else {
                    continue;
                };
                tokio::spawn(async move {
                    let _slot = slot;
                    if let Ok(tcp) = TcpStream::connect(target).await {
                        peer::splice(tcp, streams).await;
                    }
                });
            }
        });
    }
}

/// Carry each TCP connection on `listener` to `route` on one iroh
/// connection, reopened when lost.
async fn dial(listener: TcpListener, endpoint: iroh::Endpoint, route: String, alpn: Vec<u8>) {
    let slots = Arc::new(Semaphore::new(SLOTS));
    let current = Arc::new(tokio::sync::Mutex::new(None::<iroh::endpoint::Connection>));
    loop {
        let Ok((tcp, _)) = listener.accept().await else {
            continue;
        };
        let Ok(slot) = slots.clone().try_acquire_owned() else {
            continue;
        };
        let (endpoint, route, alpn, current) =
            (endpoint.clone(), route.clone(), alpn.clone(), current.clone());
        tokio::spawn(async move {
            let _slot = slot;
            let conn = {
                let mut held = current.lock().await;
                match held.as_ref().filter(|c| c.close_reason().is_none()) {
                    Some(c) => c.clone(),
                    None => match peer::connect(&endpoint, &route, &alpn).await {
                        Ok(c) => held.insert(c).clone(),
                        Err(e) => {
                            eprintln!("reach-bridge: {e}");
                            return;
                        }
                    },
                }
            };
            if let Ok(streams) = conn.open_bi().await {
                peer::splice(tcp, streams).await;
            }
        });
    }
}

fn run(args: &[String]) -> Result<()> {
    match args {
        [cmd, file] if cmd == "key" => {
            println!("{}", create_key(Path::new(file))?);
            Ok(())
        }
        [cmd, file, protocol, target, ready, rest @ ..] if cmd == "serve" => {
            let secret = read_key(Path::new(file))?;
            let (protocol, target) = (alpn(protocol)?, socket(target)?);
            let mut allow = Vec::new();
            for pair in rest.chunks(2) {
                match pair {
                    [flag, id] if flag == "--allow" => allow.push(
                        id.parse::<iroh::EndpointId>()
                            .map_err(|_| format!("invalid endpoint ID {id}"))?,
                    ),
                    _ => return Err(USAGE.into()),
                }
            }
            let rt = peer::runtime()?;
            rt.block_on(async {
                let at = SocketAddr::new(std::net::Ipv4Addr::UNSPECIFIED.into(), 0);
                let endpoint = peer::bind(at, Some(*secret), &protocol).await?;
                let route = peer::descriptor(&endpoint)?;
                std::fs::write(ready, format!("{route}\n")).map_err(|e| e.to_string())?;
                println!("{route}");
                serve(endpoint, protocol, target, Arc::new(allow)).await;
                Err("endpoint closed".into())
            })
        }
        [cmd, listen, route, protocol, rest @ ..] if cmd == "dial" => {
            let (listen, protocol) = (socket(listen)?, alpn(protocol)?);
            let secret = match rest {
                [] => None,
                [flag, file] if flag == "--key" => Some(read_key(Path::new(file))?),
                _ => return Err(USAGE.into()),
            };
            peer::parse(route)?;
            let rt = peer::runtime()?;
            rt.block_on(async {
                let listener = TcpListener::bind(listen).await.map_err(|e| e.to_string())?;
                let source = peer::source(&peer::parse(route)?);
                let endpoint = peer::bind(source, secret.as_deref().copied(), &protocol).await?;
                eprintln!("reach-bridge: {} -> {route}", listener.local_addr().map_err(|e| e.to_string())?);
                dial(listener, endpoint, route.clone(), protocol).await;
                Ok(())
            })
        }
        _ => Err(USAGE.into()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(e) = run(&args) {
        eprintln!("reach-bridge: {e}");
        std::process::exit(1);
    }
}
