//! Single funded R1 session. A pinned iroh peer carries two independent
//! streams. The first carries funding and cumulative credit. The second
//! connects one local buyer to one local DPW process. Neither endpoint
//! accepts a forwarding address from the other side.
use super::{peer, r1};
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use iroh::{
    endpoint::{Connection, RecvStream, SendStream},
    Endpoint, EndpointId, SecretKey,
};
use std::{net::SocketAddr, path::Path, time::Duration};
use tokio::{
    net::{TcpListener, TcpStream},
    runtime::Runtime,
    time::timeout,
};
use zeroize::Zeroizing;

const ALPN: &[u8] = b"/dreggference/private-r1/1";
const IO: Duration = Duration::from_secs(300);
const MAX: usize = 8 << 20;
type Result<T> = std::result::Result<T, String>;

fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}

pub fn identity(file: &Path) -> Result<EndpointId> {
    let key = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "missing entropy")?);
    r1::immutable(file, key.as_ref())?;
    Ok(SecretKey::from_bytes(&key).public())
}

fn key(file: &Path) -> Result<[u8; 32]> {
    let bytes = Zeroizing::new(r1::read(file, 32)?);
    bytes
        .as_slice()
        .try_into()
        .map_err(|_| "wrong R1 identity".into())
}

pub struct Link {
    rt: Runtime,
    _endpoint: Endpoint,
    conn: Connection,
    tx: SendStream,
    rx: RecvStream,
}

impl Link {
    pub fn connect(remote: &str, identity: &Path) -> Result<Self> {
        let address = peer::parse(remote)?;
        let source = peer::local_addr(*address.ip_addrs().next().ok_or("missing R1 address")?)?;
        let rt = peer::runtime()?;
        let endpoint = rt.block_on(peer::bind(source, Some(key(identity)?), ALPN))?;
        let conn = rt.block_on(peer::connect_with(
            &endpoint,
            remote,
            ALPN,
            peer::session_options(Duration::from_secs(2)),
        ))?;
        let (tx, rx) = rt.block_on(conn.open_bi()).map_err(err)?;
        let mut link = Self {
            rt,
            _endpoint: endpoint,
            conn,
            tx,
            rx,
        };
        // Authenticate the pinned caller before sending even the opening.
        let binding = peer::binding(&link.conn)?;
        link.send(&binding)?;
        if link.read_with_budget(32, Duration::from_secs(5))? != binding {
            return Err("wrong R1 session".into());
        }
        Ok(link)
    }

    pub fn accept(addr: SocketAddr, identity: &Path, allowed: &str, ready: &Path) -> Result<Self> {
        let allowed: EndpointId = allowed.parse().map_err(|_| "invalid R1 caller")?;
        let rt = peer::runtime()?;
        let endpoint = rt.block_on(peer::bind(addr, Some(key(identity)?), ALPN))?;
        r1::immutable(ready, peer::descriptor(&endpoint)?.as_bytes())?;
        let (conn, tx, rx) = rt.block_on(async {
            timeout(IO, async {
                let conn = endpoint
                    .accept()
                    .await
                    .ok_or("closed R1 endpoint")?
                    .await
                    .map_err(err)?;
                if conn.remote_id() != allowed || conn.alpn() != ALPN {
                    conn.close(1u32.into(), b"unexpected R1 caller");
                    endpoint.close().await;
                    return Err("unexpected R1 caller".to_string());
                }
                let (tx, rx) = conn.accept_bi().await.map_err(err)?;
                Ok((conn, tx, rx))
            })
            .await
            .map_err(|_| "R1 admission timeout")?
        })?;
        let mut link = Self {
            rt,
            _endpoint: endpoint,
            conn,
            tx,
            rx,
        };
        let binding = peer::binding(&link.conn)?;
        if link.read(32)? != binding {
            return Err("wrong R1 session".into());
        }
        link.send(&binding)?;
        Ok(link)
    }

    pub fn send(&mut self, data: &[u8]) -> Result<()> {
        if data.is_empty() || data.len() > MAX {
            return Err("invalid R1 record".into());
        }
        self.rt.block_on(async {
            timeout(IO, async {
                self.tx
                    .write_all(&(data.len() as u32).to_le_bytes())
                    .await
                    .map_err(err)?;
                self.tx.write_all(data).await.map_err(err)
            })
            .await
            .map_err(|_| "R1 send timeout")?
        })
    }

    pub fn read(&mut self, max: usize) -> Result<Vec<u8>> {
        self.read_with_budget(max, IO)
    }
    fn read_with_budget(&mut self, max: usize, budget: Duration) -> Result<Vec<u8>> {
        self.rt.block_on(async {
            timeout(budget, async {
                let mut n = [0; 4];
                self.rx.read_exact(&mut n).await.map_err(err)?;
                let n = u32::from_le_bytes(n) as usize;
                if n == 0 || n > max.min(MAX) {
                    return Err("invalid R1 record length".to_string());
                }
                let mut data = vec![0; n];
                self.rx.read_exact(&mut data).await.map_err(err)?;
                Ok(data)
            })
            .await
            .map_err(|_| "R1 read timeout")?
        })
    }

    pub fn buyer_port(&self) -> Result<u16> {
        let listener = self
            .rt
            .block_on(TcpListener::bind(("127.0.0.1", 0)))
            .map_err(err)?;
        let port = listener.local_addr().map_err(err)?.port();
        let conn = self.conn.clone();
        self.rt.spawn(async move {
            if let Ok((socket, _)) = listener.accept().await {
                if let Ok(streams) = conn.open_bi().await {
                    bridge(socket, streams).await;
                }
            }
        });
        Ok(port)
    }

    pub fn worker_port(&self, port: u16) {
        let conn = self.conn.clone();
        self.rt.spawn(async move {
            if let Ok(streams) = conn.accept_bi().await {
                if let Ok(socket) = TcpStream::connect(("127.0.0.1", port)).await {
                    bridge(socket, streams).await;
                }
            }
        });
    }

    pub fn close(&self) {
        self.conn.close(0u32.into(), b"session closed");
        self.rt.block_on(self._endpoint.close());
    }

    pub fn finish(&mut self) -> Result<()> {
        self.tx.finish().map_err(err)?;
        self.rt.block_on(async {
            match timeout(Duration::from_secs(10), self.tx.stopped()).await {
                Ok(Ok(None)) => Ok(()),
                _ => Err("incomplete R1 control stream".into()),
            }
        })
    }
}

async fn bridge(socket: TcpStream, (tx, rx): (SendStream, RecvStream)) {
    let mut remote = tokio::io::join(rx, tx);
    let mut socket = socket;
    let _ = tokio::io::copy_bidirectional(&mut socket, &mut remote).await;
}
