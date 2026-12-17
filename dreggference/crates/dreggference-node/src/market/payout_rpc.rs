//! One signed collection per pinned private QUIC connection. An interrupted
//! reply may follow a committed payment. Retry the same claim with a fresh
//! exporter signature; the ledger host owns idempotence.
use super::{close, payout::HostMode, resident};
use dreggference_node::paid_service::peer;
use dreggference_sdk::dreggfi_router::ledger::MAX_LEDGER_BYTES;
use iroh::{endpoint::Connection, Endpoint};
use irpc::{channel::oneshot, rpc::read_request, rpc_requests, Client};
use serde::{Deserialize, Serialize};
use std::{
    fmt,
    fs::{self, File},
    io::Read,
    net::SocketAddr,
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};
use tokio::{sync::Semaphore, time::timeout};
const ALPN: &[u8] = b"/dreggference/payout/1";
const REQUEST: usize = 2 << 20;
const RESPONSE: usize = MAX_LEDGER_BYTES + 8192;
const EXCHANGE: Duration = Duration::from_secs(60);

// irpc 1.0 has a fixed 16 MiB frame ceiling. Limit readers before
// read_request and check borrowed byte strings before copying.
struct Packet<const MAX: usize>(Vec<u8>);
impl<const MAX: usize> Packet<MAX> {
    fn checked(bytes: Vec<u8>) -> Result<Self, &'static str> {
        if !(1..=MAX).contains(&bytes.len()) {
            return Err("invalid payout packet size");
        }
        Ok(Self(bytes))
    }
}
impl<const MAX: usize> fmt::Debug for Packet<MAX> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PayoutBytes").field(&self.0.len()).finish()
    }
}
impl<const MAX: usize> Serialize for Packet<MAX> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(&self.0)
    }
}
impl<'de, const MAX: usize> Deserialize<'de> for Packet<MAX> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let bytes: &'de [u8] = Deserialize::deserialize(d)?;
        if !(1..=MAX).contains(&bytes.len()) {
            return Err(serde::de::Error::custom("invalid payout packet size"));
        }
        Ok(Self(bytes.to_vec()))
    }
}

/// Unavailable includes lost replies; reconnect and sign the original claim.
/// Refused deliberately hides validation and local ledger details.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
pub(super) enum PayoutError {
    Unavailable,
    Refused,
}
impl fmt::Display for PayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Unavailable => "payout unavailable, retry the same claim",
            Self::Refused => "payout refused",
        })
    }
}
impl std::error::Error for PayoutError {}
type Reply = Result<Packet<RESPONSE>, PayoutError>;
type Submit = Packet<REQUEST>;
#[rpc_requests(message=PayoutMessage)]
#[derive(Serialize, Deserialize, Debug)]
enum PayoutProtocol {
    #[rpc(tx=oneshot::Sender<Reply>)]
    Submit(Submit),
}
fn descriptor(path: &Path) -> super::Result<(String, SocketAddr)> {
    let file = File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    if !file.metadata()?.is_file() {
        return Err("expected regular payout descriptor".into());
    }
    let mut text = String::new();
    file.take(513).read_to_string(&mut text)?;
    if text.len() > 512 {
        return Err("oversized payout descriptor".into());
    }
    let remote = text.trim_end();
    let addr = peer::parse(remote)?
        .ip_addrs()
        .next()
        .copied()
        .ok_or("missing payout route")?;
    Ok((remote.to_owned(), addr))
}

pub(super) fn call(
    provider: &Path,
    sign: impl FnOnce([u8; 32]) -> super::Result<Vec<u8>>,
) -> super::Result<Vec<u8>> {
    let (remote, addr) = descriptor(provider)?;
    let rt = peer::runtime()?;
    rt.block_on(async {
        let endpoint = peer::bind(peer::local_addr(addr)?, None, ALPN).await?;
        let result: super::Result<_> = async {
            let conn = peer::connect_with(
                &endpoint,
                &remote,
                ALPN,
                super::rpc_start::session_options(Duration::from_secs(2)),
            )
            .await
            .map_err(|e| -> Box<dyn std::error::Error> {
                if e == peer::INTERRUPTED {
                    PayoutError::Unavailable.into()
                } else {
                    e.into()
                }
            })?;
            let request = Submit::checked(sign(peer::binding(&conn)?)?)?;
            let client = Client::<PayoutProtocol>::boxed(conn.clone());
            let reply: Reply = timeout(EXCHANGE, client.rpc(request))
                .await
                .map_err(|_| PayoutError::Unavailable)?
                .map_err(|_| PayoutError::Unavailable)?;
            conn.close(0u32.into(), b"done");
            Ok(reply?.0)
        }
        .await;
        endpoint.close().await;
        result
    })
}

async fn exchange(
    conn: Connection,
    root: Arc<PathBuf>,
    workers: Arc<Semaphore>,
    compact: HostMode,
) {
    let Ok(Ok(Some(PayoutMessage::Submit(request)))) = timeout(
        Duration::from_secs(10),
        read_request::<PayoutProtocol>(&conn),
    )
    .await
    else {
        return;
    };
    let Ok(binding) = peer::binding(&conn) else {
        return;
    };
    let reply = match workers.try_acquire_owned() {
        Ok(permit) => {
            let bytes = request.inner.0;
            // Keep the permit until the operation actually exits, even if
            // the client has disconnected in the meantime.
            tokio::task::spawn_blocking(move || {
                let _permit = permit;
                super::payout::handle(&root, binding, &bytes, compact)
                    .map_err(|_| PayoutError::Refused)
                    .and_then(|data| {
                        Packet::<RESPONSE>::checked(data).map_err(|_| PayoutError::Unavailable)
                    })
            })
            .await
            .unwrap_or(Err(PayoutError::Unavailable))
        }
        Err(_) => Err(PayoutError::Unavailable),
    };
    if matches!(timeout(EXCHANGE, request.tx.send(reply)).await, Ok(Ok(()))) {
        // A sent frame may still be buffered in QUIC until the client closes.
        let _ = timeout(Duration::from_secs(10), conn.closed()).await;
    }
}
async fn open(listen: &str, state: &Path, compact: HostMode) -> super::Result<(File, Endpoint)> {
    let mut addr: SocketAddr = listen.parse()?;
    if !state.try_exists()? {
        fs::DirBuilder::new().mode(0o700).create(state)?
    }
    let meta = state.symlink_metadata()?;
    if !meta.is_dir() || meta.mode() & 0o077 != 0 {
        return Err("expected private payout directory".into());
    }
    let lock = File::open(state)?;
    lock.try_lock()?;
    let provider = state.join("provider");
    // Do not silently reopen a compact endpoint with greater disclosure.
    let mode = match compact {
        HostMode::Compact => b"paths",
        HostMode::Full => b"whole",
        HostMode::Retain => b"notes",
    };
    let marker = state.join("disclosure");
    if marker.try_exists()? {
        if close::read(&marker, mode.len())? != mode {
            return Err("payout disclosure mode changed".into());
        }
    } else {
        if provider.try_exists()? || state.join("payout.iroh").try_exists()? {
            return Err("missing payout disclosure mode".into());
        }
        close::retain(state, "disclosure", mode)?;
    }
    let prior = if provider.try_exists()? {
        let (remote, old) = descriptor(&provider)?;
        if old.ip() != addr.ip() || (addr.port() != 0 && addr != old) {
            return Err("payout address differs from retained endpoint".into());
        }
        addr = old;
        Some(remote)
    } else {
        None
    };
    let key = resident::secret(
        state,
        "payout.iroh",
        prior.is_some() || state.join("payout.iroh").try_exists()?,
    )?;
    let endpoint = peer::bind(addr, Some(*key), ALPN).await?;
    let remote = peer::descriptor(&endpoint)?;
    match prior {
        Some(expected) if expected != remote => {
            return Err("payout endpoint identity changed".into())
        }
        Some(_) => (),
        None => close::retain(state, "provider", format!("{remote}\n").as_bytes())?,
    }
    Ok((lock, endpoint))
}

pub(super) fn serve(
    listen: &str,
    state: &Path,
    root: &Path,
    compact: HostMode,
) -> super::Result<()> {
    let rt = peer::runtime()?;
    let (_lock, endpoint) = rt.block_on(open(listen, state, compact))?;
    eprintln!(
        "Payout peer ready on {} (descriptor {})",
        peer::descriptor(&endpoint)?,
        state.join("provider").display()
    );
    let root = Arc::new(root.to_owned());
    let slots = Arc::new(Semaphore::new(4));
    let workers = Arc::new(Semaphore::new(2));
    rt.block_on(async {
        while let Some(incoming) = endpoint.accept().await {
            let Ok(slot) = slots.clone().try_acquire_owned() else {
                incoming.refuse();
                continue;
            };
            let root = root.clone();
            let workers = workers.clone();
            tokio::spawn(async move {
                let _slot = slot;
                if let Ok(Ok(conn)) = timeout(Duration::from_secs(5), incoming).await {
                    if conn.alpn() == ALPN {
                        exchange(conn, root, workers, compact).await;
                    }
                }
            });
        }
    });
    Err("payout endpoint stopped".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restart_keeps_route_but_rekeys_each_attempt() -> super::super::Result<()> {
        let dir = tempfile::tempdir()?;
        let state = dir.path().join("payout");
        let provider = state.join("provider");
        let mut prior = None;
        for (concurrency, error) in [(0, PayoutError::Unavailable), (1, PayoutError::Refused)] {
            let rt = peer::runtime()?;
            let (_lock, endpoint) = rt.block_on(open("127.0.0.1:0", &state, HostMode::Full))?;
            let remote = peer::descriptor(&endpoint)?;
            let root = Arc::new(dir.path().join("absent-ledger"));
            let server = rt.spawn(async move {
                let conn = endpoint.accept().await.unwrap().await.unwrap();
                let binding = peer::binding(&conn).unwrap();
                exchange(
                    conn,
                    root,
                    Arc::new(Semaphore::new(concurrency)),
                    HostMode::Full,
                )
                .await;
                endpoint.close().await;
                binding
            });
            let mut signed = None;
            let refusal = call(&provider, |binding| {
                signed = Some(binding);
                Ok(vec![0; 32]) // malformed claim must never touch the ledger
            })
            .unwrap_err();
            assert_eq!(refusal.downcast_ref::<PayoutError>(), Some(&error));
            let binding = rt.block_on(server)?;
            assert_eq!(signed, Some(binding));
            if let Some((last, key)) = prior {
                assert_eq!(remote, last);
                assert_ne!(binding, key);
            }
            prior = Some((remote, binding));
        }
        assert!(!dir.path().join("absent-ledger").exists());
        assert!(peer::runtime()?
            .block_on(open("127.0.0.1:0", &state, HostMode::Compact))
            .is_err());
        fs::remove_file(state.join("payout.iroh"))?;
        assert!(peer::runtime()?
            .block_on(open("127.0.0.1:0", &state, HostMode::Full))
            .is_err());
        assert!(!state.join("payout.iroh").exists());
        Ok(())
    }

    #[test]
    fn borrowed_packet_is_checked_before_copying() {
        for n in [0, 1, 8, 9] {
            let encoded = bincode::serialize(&Packet::<9>(vec![7; n])).unwrap();
            assert_eq!(
                bincode::deserialize::<Packet<8>>(&encoded).is_ok(),
                (1..=8).contains(&n)
            );
        }
    }
}
