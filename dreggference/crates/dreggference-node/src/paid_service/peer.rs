//! Direct private-market iroh connections. The endpoint ID is pinned by
//! the caller, never learned from a transport address or public resolver.
//! The TLS exporter binds application authorization to this handshake.
use iroh::{
    dns::DnsResolver,
    endpoint::{presets, Connection, PortmapperConfig},
    Endpoint, EndpointAddr, EndpointId, NetReportConfig, RelayMode, SecretKey,
};
use std::{
    net::{IpAddr, SocketAddr},
    time::Duration,
};
use tokio::runtime::{Builder, Runtime};

const HANDSHAKE: Duration = Duration::from_secs(5);
const EXPORTER: &[u8] = b"EXPORTER-dreggference-market-v1";

/// Share this runtime across connections. Keep inference off the network threads.
pub fn runtime() -> Result<Runtime, String> {
    Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .map_err(|e| format!("market runtime: {e}"))
}

fn private(addr: SocketAddr) -> bool {
    match addr.ip() {
        IpAddr::V4(ip) => ip.is_loopback() || ip.is_private(),
        IpAddr::V6(ip) => ip.is_loopback() || ip.is_unique_local(),
    }
}

/// Pick an ephemeral source on the same private route. UDP connect asks
/// the kernel for a routing decision without transmitting a datagram.
pub fn local_addr(dest: SocketAddr) -> Result<SocketAddr, String> {
    if !private(dest) {
        return Err("expected a private market destination".into());
    }
    if dest.ip().is_loopback() {
        return Ok(SocketAddr::new(dest.ip(), 0));
    }
    let wildcard = if dest.is_ipv4() {
        "0.0.0.0:0"
    } else {
        "[::]:0"
    };
    let socket = std::net::UdpSocket::bind(wildcard).map_err(|e| e.to_string())?;
    socket.connect(dest).map_err(|e| e.to_string())?;
    let source = SocketAddr::new(socket.local_addr().map_err(|e| e.to_string())?.ip(), 0);
    if !private(source) {
        return Err("no private source address for market peer".into());
    }
    Ok(source)
}

fn protocol(alpn: &[u8]) -> Result<(), String> {
    if !(1..=255).contains(&alpn.len()) {
        return Err("expected a nonempty market ALPN of at most 255 bytes".into());
    }
    Ok(())
}

pub async fn bind(
    addr: SocketAddr,
    secret: Option<[u8; 32]>,
    alpn: &[u8],
) -> Result<Endpoint, String> {
    protocol(alpn)?;
    if !private(addr) {
        return Err("market endpoint requires a private or loopback address".into());
    }
    // Minimal chooses the crypto provider. Explicitly remove the builder's
    // wildcard sockets and disable gateway discovery and all DNS sources.
    let mut builder = Endpoint::builder(presets::Minimal)
        .clear_ip_transports()
        .clear_address_lookup()
        .relay_mode(RelayMode::Disabled)
        .portmapper_config(PortmapperConfig::Disabled)
        .net_report_config(NetReportConfig::minimal())
        .dns_resolver(DnsResolver::builder().disable_fallback().build())
        .bind_addr(addr)
        .map_err(|e| format!("invalid market address: {e}"))?
        .alpns(vec![alpn.to_vec()]);
    if let Some(bytes) = secret {
        builder = builder.secret_key(SecretKey::from_bytes(&bytes));
    }
    let ep = builder
        .bind()
        .await
        .map_err(|e| format!("bind market peer: {e}"))?;
    let actual = ep.bound_sockets();
    if !matches!(actual.as_slice(), [bound] if bound.ip()==addr.ip() && bound.port()!=0 && (addr.port()==0 || bound.port()==addr.port()))
    {
        ep.close().await;
        return Err("iroh did not bind the requested private socket".into());
    }
    Ok(ep)
}

/// Advertise the exact bound socket, including an assigned ephemeral port.
pub fn descriptor(ep: &Endpoint) -> Result<String, String> {
    let bound = ep.bound_sockets();
    let [addr] = bound.as_slice() else {
        return Err("expected one bound iroh socket".into());
    };
    if !private(*addr) || addr.port() == 0 || ep.is_closed() {
        return Err("no active private iroh socket".into());
    }
    Ok(format!("iroh://{}@{addr}", ep.id()))
}

pub fn parse(s: &str) -> Result<EndpointAddr, String> {
    let (id, addr) = s
        .strip_prefix("iroh://")
        .and_then(|s| s.split_once('@'))
        .ok_or("expected iroh://ENDPOINT_ID@IP:PORT")?;
    let id: EndpointId = id.parse().map_err(|_| "invalid iroh endpoint ID")?;
    let addr: SocketAddr = addr
        .parse()
        .map_err(|_| "expected a numeric iroh address")?;
    if !private(addr) || addr.port() == 0 {
        return Err("expected a private unicast iroh socket with a nonzero port".into());
    }
    Ok(EndpointAddr::new(id).with_ip_addr(addr))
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
    let connection = tokio::time::timeout(HANDSHAKE, async {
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

#[cfg(test)]
mod tests {
    use super::*;

    const ALPN: &[u8] = b"dreggference/test/peer/1";

    #[test]
    fn descriptor_requires_an_id_and_a_private_numeric_socket() {
        let id = SecretKey::from_bytes(&[23; 32]).public();
        for addr in [
            "127.0.0.1:7011",
            "10.0.0.2:7012",
            "172.16.0.1:443",
            "192.168.99.1:8001",
            "[::1]:9002",
            "[fd00::1]:4001",
        ] {
            let parsed = parse(&format!("iroh://{id}@{addr}")).unwrap();
            assert_eq!(parsed.id, id);
            assert_eq!(
                parsed.ip_addrs().copied().collect::<Vec<_>>(),
                vec![addr.parse::<SocketAddr>().unwrap()]
            );
            assert_eq!(parsed.relay_urls().count(), 0);
        }
        for bad in [
            "0.0.0.0:6000",
            "[::]:6000",
            "example.invalid:7001",
            "127.0.0.1:0",
            "127.0.0.1:4000/path",
            "198.51.100.9:1234",
            "[2001:db8::1]:8877",
            "[::ffff:198.51.100.1]:5678",
            "127.0.0.1:4000@127.0.0.1:4000",
        ] {
            assert!(parse(&format!("iroh://{id}@{bad}")).is_err(), "{bad}");
        }
        assert!(parse("iroh://x@127.0.0.1:4040").is_err());
        assert!(parse(&format!("tcp://{id}@127.0.0.1:4001")).is_err());
    }

    #[test]
    fn direct_loopback_binds_peer_identity_and_each_handshake() {
        runtime().unwrap().block_on(async {
            tokio::time::timeout(Duration::from_secs(15), async {
                let local: SocketAddr = "127.0.0.1:0".parse().unwrap();
                assert!(bind("0.0.0.0:0".parse().unwrap(), None, ALPN)
                    .await
                    .is_err());
                let seed = [33; 32];
                let server = bind(local, Some(seed), ALPN).await.unwrap();
                let address = descriptor(&server).unwrap();
                let client = bind(local, None, ALPN).await.unwrap();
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
                client.close().await;
                server.close().await;
            })
            .await
            .expect("direct private peer liveness");
        });
    }
}
