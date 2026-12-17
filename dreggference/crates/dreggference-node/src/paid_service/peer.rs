//! Market and R1 iroh connections, reachable from anywhere.
//!
//! An operator's endpoint is named by its iroh endpoint ID, the Ed25519 key
//! its TLS handshake proves. The dialer pins that ID: it comes from what the
//! operator signed (the signed offer and the on-chain endpoint record), never
//! from a transport address or a resolver. Addresses only say where to send
//! packets, so any address is acceptable, public or private, and an endpoint
//! with no address at all is reached through a relay.
//!
//! Access is decided above the transport. Every protocol on these
//! connections binds its application authorization to this handshake with
//! the TLS exporter ([`binding`]): the market's signed offers and
//! reservations, the payout host's signed claims, the funding peer's
//! observations and the R1 session's pinned caller. No allowlist of IP
//! addresses takes part.
//!
//! # Reaching an endpoint
//!
//! How a process reaches and is reached is one setting, `DREGG_REACH`, read
//! once per process. Unset, endpoints use direct UDP only, on the socket each
//! role names (`DREGG_LISTEN` and friends): one host, a LAN or a tailnet.
//! Set, it is a JSON object:
//!
//! * `"relays": "n0"` uses number 0's public relays and their address lookup
//!   (pkarr records signed by the endpoint key, published to and resolved from
//!   `dns.iroh.link`). An endpoint behind any NAT is reachable by its ID.
//! * `"relays": ["https://relay.example.org/"]` uses the relays an operator
//!   runs (`iroh-relay`), and no lookup service: the route a buyer receives
//!   names the relay.
//! * `"relay_only": true` removes every UDP socket. The endpoint's own
//!   network address is then never sent to a peer; only its relay sees it.
//!
//! A relay's TLS certificate is checked against the public web roots, so an
//! operator's relay serves a publicly trusted certificate (`iroh-relay`
//! obtains one by ACME).
//!
//! Relays forward ciphertext between two endpoints that already authenticate
//! each other end to end. A relay sees which endpoint IDs talk, when, and
//! how much, and the addresses of both; it cannot read or change a session.
//!
//! # Which path where
//!
//! * The native market and R1 peers (this module, [`super::r1_link`], the
//!   funding peer and the payout host) use relays: reachability is the point
//!   there, the sessions are long interactive streams, and the buyer is
//!   identified to the operator by its funded reservation in any case.
//! * The browser's confidential inference goes through the site's gateway,
//!   which already stands between the buyer's address and the worker.
//! * Where the buyer's network address must be hidden from the worker and
//!   from every relay, requests go over `dregg-onion` circuits
//!   ([`crate::onion_transport`]): fixed-size cells, three hops, replies on
//!   single-use reply blocks. That transport carries request and reply
//!   frames, not interactive streams.
//!
//! # Routes
//!
//! A route is written `iroh://ID[@IP:PORT[,IP:PORT]...][?relay=URL[&relay=URL]...]`
//! with ID in lowercase hex. Its grammar is
//! [`dreggference_wire::operator_endpoint::Route`], which also writes it as
//! the entries the on-chain endpoint record and the signed offer carry
//! (kind 2: the 32-byte ID; kind 4: a relay URL; kind 5: a direct socket).
use dreggference_wire::operator_endpoint::Route;
use iroh::{
    dns::DnsResolver,
    endpoint::{presets, Connection, PortmapperConfig},
    Endpoint, EndpointAddr, EndpointId, NetReportConfig, RelayMap, RelayMode, RelayUrl, SecretKey,
};
use std::{
    net::{Ipv4Addr, Ipv6Addr, SocketAddr},
    sync::OnceLock,
    time::Duration,
};
use tokio::runtime::{Builder, Runtime};

const HANDSHAKE: Duration = Duration::from_secs(5);
/// How long a handshake may take when the route goes through a relay: the
/// relay connection itself is set up on first use.
const RELAYED_HANDSHAKE: Duration = Duration::from_secs(20);
/// How long a bound endpoint may take to connect to a home relay.
const ONLINE: Duration = Duration::from_secs(20);
const EXPORTER: &[u8] = b"EXPORTER-dreggference-market-v1";

/// Share this runtime across connections. Keep inference off the network threads.
pub fn runtime() -> Result<Runtime, String> {
    Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .map_err(|e| format!("market runtime: {e}"))
}

/// The relays an endpoint uses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Relays {
    /// Direct UDP only.
    None,
    /// Number 0's public relays and address lookup.
    N0,
    /// Relays the operator names; no lookup service.
    Listed(Vec<RelayUrl>),
}

/// How this process reaches peers and is reached. See the module docs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reach {
    pub relays: Relays,
    pub relay_only: bool,
}

impl Reach {
    pub const DIRECT: Reach = Reach {
        relays: Relays::None,
        relay_only: false,
    };

    /// Parse the `DREGG_REACH` object.
    pub fn from_json(text: &str) -> Result<Self, String> {
        let value: serde_json::Value =
            serde_json::from_str(text).map_err(|e| format!("DREGG_REACH: {e}"))?;
        let object = value.as_object().ok_or("DREGG_REACH: expected an object")?;
        if let Some(key) = object
            .keys()
            .find(|k| !matches!(k.as_str(), "relays" | "relay_only"))
        {
            return Err(format!("DREGG_REACH: unknown field {key}"));
        }
        let relays = match object.get("relays") {
            None => Relays::None,
            Some(serde_json::Value::String(s)) if s == "n0" => Relays::N0,
            Some(serde_json::Value::Array(urls)) if !urls.is_empty() => Relays::Listed(
                urls.iter()
                    .map(|u| relay_url(u.as_str().ok_or("DREGG_REACH: relay URLs are strings")?))
                    .collect::<Result<_, _>>()?,
            ),
            Some(_) => return Err("DREGG_REACH: relays is \"n0\" or a nonempty list".into()),
        };
        if matches!(&relays, Relays::Listed(urls) if urls.len() > Route::MAX) {
            return Err("DREGG_REACH: too many relays".into());
        }
        let relay_only = match object.get("relay_only") {
            None => false,
            Some(v) => v.as_bool().ok_or("DREGG_REACH: relay_only is a boolean")?,
        };
        if relay_only && relays == Relays::None {
            return Err("DREGG_REACH: relay_only needs relays".into());
        }
        Ok(Self { relays, relay_only })
    }

    pub fn relayed(&self) -> bool {
        self.relays != Relays::None
    }
}

/// This process's reach: `DREGG_REACH`, read once.
pub fn reach() -> Result<&'static Reach, String> {
    static REACH: OnceLock<Result<Reach, String>> = OnceLock::new();
    REACH
        .get_or_init(|| match std::env::var("DREGG_REACH") {
            Ok(text) => Reach::from_json(&text),
            Err(std::env::VarError::NotPresent) => Ok(Reach::DIRECT),
            Err(_) => Err("DREGG_REACH: not UTF-8".into()),
        })
        .as_ref()
        .map_err(Clone::clone)
}

fn relay_url(text: &str) -> Result<RelayUrl, String> {
    let route = format!("iroh://{}?relay={text}", "0".repeat(64));
    let canonical = Route::parse(&route)
        .map_err(|_| format!("relay URL {text}: expected https://HOST[:PORT]/"))?
        .relays
        .remove(0);
    canonical.parse().map_err(|e| format!("relay URL {text}: {e}"))
}

fn direct(addr: SocketAddr) -> bool {
    !addr.ip().is_unspecified() && !addr.ip().is_multicast() && addr.port() != 0
}

fn protocol(alpn: &[u8]) -> Result<(), String> {
    if !(1..=255).contains(&alpn.len()) {
        return Err("expected a nonempty market ALPN of at most 255 bytes".into());
    }
    Ok(())
}

/// The socket to bind for dialing `remote`: loopback for a loopback route,
/// otherwise every interface of the route's address family. A route with
/// only relays dials from every IPv4 interface.
pub fn source(remote: &EndpointAddr) -> SocketAddr {
    match remote.ip_addrs().next() {
        Some(a) if a.ip().is_loopback() => SocketAddr::new(a.ip(), 0),
        Some(a) if a.is_ipv6() => SocketAddr::new(Ipv6Addr::UNSPECIFIED.into(), 0),
        _ => SocketAddr::new(Ipv4Addr::UNSPECIFIED.into(), 0),
    }
}

/// The socket a restarted service binds to keep the route it published:
/// `requested`, with the retained port when it asks for any port. A route
/// with no direct address (relay-only) keeps nothing but its ID and relays.
pub fn rebind(prior: &str, requested: SocketAddr) -> Result<SocketAddr, String> {
    let Some(old) = parse(prior)?.ip_addrs().next().copied() else {
        return Ok(requested);
    };
    let mut at = requested;
    if at.port() == 0 {
        at.set_port(old.port());
    }
    if at.port() != old.port() || (!at.ip().is_unspecified() && at.ip() != old.ip()) {
        return Err("endpoint address differs from the retained route".into());
    }
    Ok(at)
}

/// Bind an endpoint on `addr` under this process's [`reach`]. Under
/// `relay_only` the endpoint has no UDP socket and `addr` is not used.
pub async fn bind(
    addr: SocketAddr,
    secret: Option<[u8; 32]>,
    alpn: &[u8],
) -> Result<Endpoint, String> {
    bind_with(reach()?, addr, secret, alpn).await
}

/// [`bind`] under an explicit reach.
pub async fn bind_with(
    reach: &Reach,
    addr: SocketAddr,
    secret: Option<[u8; 32]>,
    alpn: &[u8],
) -> Result<Endpoint, String> {
    protocol(alpn)?;
    let mut builder = Endpoint::builder(presets::Minimal)
        .clear_address_lookup()
        .portmapper_config(PortmapperConfig::Disabled)
        .alpns(vec![alpn.to_vec()]);
    builder = match &reach.relays {
        // No relay, no lookup, no gateway discovery and no DNS source.
        Relays::None => builder
            .relay_mode(RelayMode::Disabled)
            .net_report_config(NetReportConfig::minimal())
            .dns_resolver(DnsResolver::builder().disable_fallback().build()),
        Relays::N0 => builder.preset(presets::N0),
        Relays::Listed(urls) => {
            builder.relay_mode(RelayMode::Custom(RelayMap::from_iter(urls.iter().cloned())))
        }
    };
    builder = builder.clear_ip_transports();
    if !reach.relay_only {
        builder = builder
            .bind_addr(addr)
            .map_err(|e| format!("invalid market address: {e}"))?;
    }
    if let Some(bytes) = secret {
        builder = builder.secret_key(SecretKey::from_bytes(&bytes));
    }
    let ep = builder
        .bind()
        .await
        .map_err(|e| format!("bind market peer: {e}"))?;
    if !reach.relay_only {
        let actual = ep.bound_sockets();
        if !matches!(actual.as_slice(), [bound] if bound.ip()==addr.ip() && bound.port()!=0 && (addr.port()==0 || bound.port()==addr.port()))
        {
            ep.close().await;
            return Err("iroh did not bind the requested socket".into());
        }
    }
    if reach.relayed() && tokio::time::timeout(ONLINE, ep.online()).await.is_err() {
        ep.close().await;
        return Err("no relay accepted the market endpoint".into());
    }
    Ok(ep)
}

/// Advertise this endpoint's route: its ID, the exact bound socket (or the
/// interfaces' addresses under a wildcard bind) unless relay-only, and its
/// home relay.
pub fn descriptor(ep: &Endpoint) -> Result<String, String> {
    if ep.is_closed() {
        return Err("no active iroh endpoint".into());
    }
    let seen = ep.addr();
    let mut addrs: Vec<SocketAddr> = ep.bound_sockets();
    if addrs.iter().any(|a| a.ip().is_unspecified()) {
        addrs = seen.ip_addrs().copied().collect();
    }
    addrs.retain(|a| direct(*a));
    addrs.truncate(Route::MAX);
    let mut relays: Vec<String> = seen.relay_urls().map(|r| r.as_str().to_owned()).collect();
    relays.sort();
    relays.truncate(Route::MAX);
    if addrs.is_empty() && relays.is_empty() {
        return Err("no address or relay for the market endpoint".into());
    }
    let route = Route {
        id: *ep.id().as_bytes(),
        direct: addrs,
        relays,
    };
    let text = route.to_text();
    parse(&text)?;
    Ok(text)
}

/// Parse a route (`dreggference_wire::operator_endpoint::Route`). Its ID is
/// the identity the handshake must prove.
pub fn parse(s: &str) -> Result<EndpointAddr, String> {
    let route = Route::parse(s).map_err(|e| {
        format!("route {s}: {e:?}; expected iroh://ENDPOINT_ID[@IP:PORT,...][?relay=URL&...]")
    })?;
    let id = EndpointId::from_bytes(&route.id).map_err(|_| "invalid iroh endpoint ID")?;
    let mut out = EndpointAddr::new(id);
    for addr in route.direct {
        out = out.with_ip_addr(addr);
    }
    for relay in route.relays {
        out = out.with_relay_url(relay.parse().map_err(|e| format!("relay URL {relay}: {e}"))?);
    }
    Ok(out)
}

/// Retry only a transport reset or deadline; an authentication or ALPN
/// error requires a different endpoint or a corrected trust pin.
pub const INTERRUPTED: &str = "market peer handshake interrupted";

fn handshake_error(e: iroh::endpoint::ConnectError) -> String {
    use iroh::endpoint::{ConnectError, ConnectingError, ConnectionError};
    match &e {
        ConnectError::Connection {
            source: ConnectionError::Reset | ConnectionError::TimedOut,
            ..
        }
        | ConnectError::Connecting {
            source:
                ConnectingError::ConnectionError {
                    source: ConnectionError::Reset | ConnectionError::TimedOut,
                    ..
                },
            ..
        } => INTERRUPTED.to_owned(),
        _ => format!("market peer handshake failed: {e}"),
    }
}
pub async fn connect(endpoint: &Endpoint, remote: &str, alpn: &[u8]) -> Result<Connection, String> {
    connect_with(endpoint, remote, alpn, Default::default()).await
}

/// Detect loss independently of the application deadline. Proof generation
/// and initial sketch generation can legitimately silence a live connection.
pub fn session_options(heartbeat: Duration) -> iroh::endpoint::ConnectOptions {
    let transport = iroh::endpoint::QuicTransportConfig::builder()
        .keep_alive_interval(heartbeat)
        .default_path_keep_alive_interval(heartbeat)
        .max_idle_timeout(Some(
            (heartbeat * 5).try_into().expect("short QUIC timeout"),
        ))
        .build();
    iroh::endpoint::ConnectOptions::new().with_transport_config(transport)
}

/// Apply connection-specific transport settings under the same route, timeout
/// and identity checks as ordinary market discovery.
pub async fn connect_with(
    endpoint: &Endpoint,
    remote: &str,
    alpn: &[u8],
    options: iroh::endpoint::ConnectOptions,
) -> Result<Connection, String> {
    protocol(alpn)?;
    let addr = parse(remote)?;
    let expected = addr.id;
    let budget = if addr.ip_addrs().next().is_some() {
        HANDSHAKE
    } else {
        RELAYED_HANDSHAKE
    };
    let connection = tokio::time::timeout(budget, async {
        let connecting = endpoint.connect_with_opts(addr, alpn, options).await?;
        Ok::<_, iroh::endpoint::ConnectError>(connecting.await?)
    })
    .await
    .map_err(|_| INTERRUPTED)?
    .map_err(handshake_error)?;
    if connection.remote_id() != expected || connection.alpn() != alpn {
        connection.close(1u32.into(), b"unexpected peer");
        return Err("unexpected market peer or protocol".into());
    }
    Ok(connection)
}

pub fn binding(connection: &Connection) -> Result<[u8; 32], String> {
    let mut out = [0u8; 32];
    connection
        .export_keying_material(&mut out, EXPORTER, connection.alpn())
        .map_err(|_| "cannot bind market session to the iroh connection")?;
    Ok(out)
}

/// Join a local TCP connection to one iroh stream until both directions end.
pub async fn splice(
    mut socket: tokio::net::TcpStream,
    (tx, rx): (iroh::endpoint::SendStream, iroh::endpoint::RecvStream),
) {
    let mut remote = tokio::io::join(rx, tx);
    let _ = tokio::io::copy_bidirectional(&mut socket, &mut remote).await;
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALPN: &[u8] = b"dreggference/test/peer/1";

    #[test]
    fn routes_name_an_id_any_unicast_socket_and_https_relays() {
        let id = SecretKey::from_bytes(&[23; 32]).public();
        for addr in [
            "127.0.0.1:7011",
            "10.0.0.2:7012",
            "198.51.100.9:1234",
            "[2001:db8::1]:8877",
            "[::1]:9002",
        ] {
            let text = format!("iroh://{id}@{addr}");
            let parsed = parse(&text).unwrap();
            assert_eq!(parsed.id, id);
            assert_eq!(
                parsed.ip_addrs().copied().collect::<Vec<_>>(),
                vec![addr.parse::<SocketAddr>().unwrap()]
            );
            assert_eq!(parsed.relay_urls().count(), 0);
        }
        let both = format!(
            "iroh://{id}@203.0.113.5:4433,[2001:db8::7]:4433?relay=https://relay.example.org/&relay=https://127.0.0.1:3340/"
        );
        let parsed = parse(&both).unwrap();
        assert_eq!(parsed.ip_addrs().count(), 2);
        assert_eq!(parsed.relay_urls().count(), 2);
        assert_eq!(Route::parse(&both).unwrap().to_text(), both);
        // An ID alone is a route for an endpoint found by address lookup.
        assert_eq!(parse(&format!("iroh://{id}")).unwrap(), EndpointAddr::new(id));
        for bad in [
            "@0.0.0.0:6000",
            "@[::]:6000",
            "@example.invalid:7001",
            "@127.0.0.1:0",
            "@224.0.0.1:5",
            "@127.0.0.1:4000/path",
            "@[::ffff:198.51.100.1]:5678",
            "@127.0.0.1:4000@127.0.0.1:4000",
            "@127.0.0.1:1,127.0.0.1:1",
            "?relay=http://relay.example.org/",
            "?relay=https://relay.example.org/path",
            "?relay=https://user@relay.example.org/",
            "?relay=https://relay.example.org/?x=1",
            "?peer=https://relay.example.org/",
            "?relay=https://a.example/&relay=https://a.example/",
        ] {
            assert!(parse(&format!("iroh://{id}{bad}")).is_err(), "{bad}");
        }
        assert!(parse("iroh://x@127.0.0.1:4040").is_err());
        assert!(parse(&format!("iroh://{}@127.0.0.1:1", id.to_z32())).is_err());
        assert!(parse(&format!("tcp://{id}@127.0.0.1:4001")).is_err());
    }

    #[test]
    fn reach_is_direct_unless_relays_are_named() {
        assert_eq!(Reach::from_json("{}").unwrap(), Reach::DIRECT);
        let n0 = Reach::from_json(r#"{"relays":"n0","relay_only":true}"#).unwrap();
        assert_eq!(n0.relays, Relays::N0);
        assert!(n0.relay_only);
        let own = Reach::from_json(r#"{"relays":["https://relay.example.org/"]}"#).unwrap();
        assert!(matches!(own.relays, Relays::Listed(ref u) if u.len() == 1));
        for bad in [
            r#"{"relay_only":true}"#,
            r#"{"relays":[]}"#,
            r#"{"relays":"n1"}"#,
            r#"{"relays":["http://relay.example.org/"]}"#,
            r#"{"relays":"n0","roots":["/ca.der"]}"#,
            r#"{"relays":"n0","listen":"0.0.0.0:0"}"#,
            "[]",
        ] {
            assert!(Reach::from_json(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn direct_loopback_binds_peer_identity_and_each_handshake() {
        runtime().unwrap().block_on(async {
            tokio::time::timeout(Duration::from_secs(15), async {
                let local: SocketAddr = "127.0.0.1:0".parse().unwrap();
                let seed = [33; 32];
                let server = bind_with(&Reach::DIRECT, local, Some(seed), ALPN)
                    .await
                    .unwrap();
                let address = descriptor(&server).unwrap();
                assert_eq!(source(&parse(&address).unwrap()), local);
                let client = bind_with(&Reach::DIRECT, local, None, ALPN).await.unwrap();
                assert_eq!(server.id(), SecretKey::from_bytes(&seed).public());
                let mut last = None;
                for _ in 0..2 {
                    let accepting = server.clone();
                    let expected = client.id();
                    let task = tokio::spawn(async move {
                        let conn = accepting.accept().await.unwrap().await.unwrap();
                        assert_eq!(conn.remote_id(), expected);
                        let key = binding(&conn).unwrap();
                        let (mut tx, mut rx) = conn.accept_bi().await.unwrap();
                        assert_eq!(rx.read_to_end(128).await.unwrap(), b"challenge");
                        tx.write_all(b"reply").await.unwrap();
                        tx.finish().unwrap();
                        conn.closed().await;
                        key
                    });
                    let conn = connect(&client, &address, ALPN).await.unwrap();
                    assert_eq!(conn.remote_id(), server.id());
                    let key = binding(&conn).unwrap();
                    let (mut tx, mut rx) = conn.open_bi().await.unwrap();
                    tx.write_all(b"challenge").await.unwrap();
                    tx.finish().unwrap();
                    assert_eq!(rx.read_to_end(128).await.unwrap(), b"reply");
                    conn.close(0u32.into(), b"done");
                    assert_eq!(task.await.unwrap(), key);
                    assert_ne!(last, Some(key));
                    last = Some(key);
                }
                // A route naming the right socket but another ID is refused.
                let other = SecretKey::from_bytes(&[34; 32]).public();
                let (_, at) = address.split_once('@').unwrap();
                assert!(connect(&client, &format!("iroh://{other}@{at}"), ALPN)
                    .await
                    .is_err());
                client.close().await;
                server.close().await;
            })
            .await
            .expect("direct peer liveness");
        });
    }
}
