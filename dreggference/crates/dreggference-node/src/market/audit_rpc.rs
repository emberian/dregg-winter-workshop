//! Private distribution of consented OWP1 archives. The allowlist grants
//! access to all opened activations. A fetch authenticates the archive bytes
//! only. Each auditor independently verifies the projections and its context.
mod archive;
use super::{close, resident, Result};
use archive::{private_file, read_block, Pending, COUNT};
use dreggference_node::paid_service::peer;
use dreggference_wire::receipt::sha256;
use iroh::{endpoint::Connection, EndpointId, SecretKey};
use irpc::{channel::mpsc, rpc::read_request, rpc_requests, Client};
use serde::{Deserialize, Serialize};
use std::{
    fs::{self, File},
    io::{Seek, SeekFrom, Write},
    net::SocketAddr,
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};
use tokio::{sync::Semaphore, time::timeout};

const ALPN: &[u8] = b"/dreggference/owp1-audit/1";
// Part of the OWP1 manifest and prefix hashes, independent of paid RPC framing.
pub(super) const BLOCK: usize = 128 * 1024;
const READER: &str = "reader.iroh";
const HOLDER: &str = "holder.iroh";
const LEGACY: &str = "audit.iroh";
// A large archive over a slow route can take more than two minutes.
// Bound inactivity separately from the outer slot lifetime.
const PROGRESS: Duration = Duration::from_secs(30);
const TRANSFER: Duration = Duration::from_secs(30 * 60);
type Word = [u8; 32];

#[derive(Serialize, Deserialize, Debug, Copy, Clone)]
struct Fetch {
    pin: Word,
    start: u32,
    prefix: Word,
}

#[derive(Serialize, Deserialize, Clone)]
struct Manifest {
    len: u64,
    #[serde(with = "hashes")]
    hashes: Vec<Word>,
}

#[derive(Serialize, Deserialize)]
enum Part {
    Manifest(Manifest),
    Block(#[serde(with = "block")] Vec<u8>),
    End { len: u64, pin: Word },
}

// Use postcard's borrowed bytes and reject oversized blocks before making
// an owned copy. irpc itself has a fixed 16 MiB frame ceiling.
mod block {
    use super::*;
    pub fn serialize<S: serde::Serializer>(
        bytes: &[u8],
        s: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        s.serialize_bytes(bytes)
    }
    pub fn deserialize<'de, D: serde::Deserializer<'de>>(
        d: D,
    ) -> std::result::Result<Vec<u8>, D::Error> {
        let bytes: &'de [u8] = Deserialize::deserialize(d)?;
        if !(1..=BLOCK).contains(&bytes.len()) {
            return Err(serde::de::Error::custom("invalid audit block length"));
        }
        Ok(bytes.to_vec())
    }
}

// At most 768 block digests. Check the count before copying.
mod hashes {
    use super::*;
    pub fn serialize<S: serde::Serializer>(
        words: &[Word],
        s: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        s.serialize_bytes(words.as_flattened())
    }
    pub fn deserialize<'de, D: serde::Deserializer<'de>>(
        d: D,
    ) -> std::result::Result<Vec<Word>, D::Error> {
        let bytes: &'de [u8] = Deserialize::deserialize(d)?;
        let (words, extra) = bytes.as_chunks::<32>();
        if !extra.is_empty() || words.is_empty() || words.len() > (96usize << 20).div_ceil(BLOCK) {
            return Err(serde::de::Error::custom("invalid audit hash table"));
        }
        Ok(words.to_vec())
    }
}

#[rpc_requests(message=AuditMessage)]
#[derive(Serialize, Deserialize, Debug, Copy, Clone)]
enum AuditProtocol {
    #[rpc(tx=mpsc::Sender<Part>)]
    Fetch(Fetch),
}

#[derive(Clone, Copy)]
enum Role {
    Reader,
    Holder,
}

// A new identity may only be created with a new state directory. A missing
// key in an existing directory must never silently replace an enrolled ID.
fn identity(path: &Path, role: Role, create: bool) -> Result<(File, zeroize::Zeroizing<Word>)> {
    let fresh = create && !path.try_exists()?;
    if fresh {
        fs::DirBuilder::new().mode(0o700).create(path)?;
        File::open(archive::parent(path))?.sync_all()?;
    }
    let meta = path.symlink_metadata()?;
    if !meta.is_dir() || meta.mode() & 0o077 != 0 {
        return Err("expected private audit state directory".into());
    }
    let lock = File::open(path)?;
    lock.try_lock()?;
    let reader = path.join(READER).try_exists()?;
    let holder = path.join(HOLDER).try_exists()?;
    let legacy = path.join(LEGACY).try_exists()?;
    let provider = path.join("provider").try_exists()?;
    // Old versions persisted a shared filename before the server could
    // bind. Only a published provider disambiguates that legacy role.
    // serve() also checks the descriptor against the actual endpoint.
    let name = match (role, reader, holder, legacy, provider) {
        (Role::Reader, _, false, false, false) => READER,
        (Role::Holder, false, _, false, _) => HOLDER,
        (Role::Holder, false, false, true, true) => LEGACY,
        (_, false, false, true, false) => {
            return Err("ambiguous legacy audit identity, enroll a new directory".into())
        }
        _ => return Err("expected separate audit reader and holder state".into()),
    };
    let seed = resident::secret(path, name, !fresh)?;
    Ok((lock, seed))
}

fn descriptor(path: &Path) -> Result<(String, SocketAddr)> {
    let text = String::from_utf8(close::read(path, 512)?)?;
    let remote = text.trim_end();
    let addr = peer::parse(remote)?
        .ip_addrs()
        .next()
        .copied()
        .ok_or("missing auditor address")?;
    Ok((remote.to_owned(), addr))
}

struct Source {
    file: File,
    manifest: Manifest,
    pin: Word,
    readers: Vec<EndpointId>,
}

async fn send(conn: Connection, source: Arc<Source>) -> std::result::Result<(), String> {
    if conn.alpn() != ALPN || !source.readers.contains(&conn.remote_id()) {
        conn.close(1u32.into(), b"audit access denied");
        return Err("unlisted auditor".into());
    }
    let Some(AuditMessage::Fetch(msg)) =
        timeout(Duration::from_secs(5), read_request::<AuditProtocol>(&conn))
            .await
            .map_err(|_| "audit request expired")?
            .map_err(|_| "invalid audit request")?
    else {
        return Err("missing request".into());
    };
    let start = msg.inner.start as usize;
    let m = &source.manifest;
    if msg.inner.pin != source.pin || m.prefix(start) != Some(msg.inner.prefix) {
        conn.close(1u32.into(), b"audit pin or prefix mismatch");
        return Err("wrong audit pin or prefix".into());
    }
    let tx = msg.tx;
    timeout(PROGRESS, tx.send(Part::Manifest(m.clone())))
        .await
        .map_err(|_| "manifest stalled")?
        .map_err(|_| "manifest lost")?;
    for i in start..m.hashes.len() {
        // File clones share offsets. Positional reads let independent slow
        // auditors drain at their own pace without holding up network I/O.
        let src = source.clone();
        let bytes = tokio::task::spawn_blocking(move || read_block(&src.file, src.manifest.len, i))
            .await
            .map_err(|_| "archive reader stopped")?
            .map_err(|_| "archive read failed")?;
        if !m.check(i, &bytes) {
            return Err("archive changed after publication".into());
        }
        timeout(PROGRESS, tx.send(Part::Block(bytes)))
            .await
            .map_err(|_| "audit reader stalled")?
            .map_err(|_| "audit interrupted")?;
    }
    timeout(
        PROGRESS,
        tx.send(Part::End {
            len: m.len,
            pin: source.pin,
        }),
    )
    .await
    .map_err(|_| "audit end stalled")?
    .map_err(|_| "lost audit end")?;
    drop(tx);
    let _ = timeout(Duration::from_secs(5), conn.closed()).await;
    Ok(())
}

fn serve(listen: &str, state: &Path, path: &Path, list: &Path) -> Result<()> {
    let mut readers = Vec::new();
    for line in String::from_utf8(close::read(list, 64 * 1024)?)?.lines() {
        let id: EndpointId = line
            .parse()
            .map_err(|_| "expected one auditor ID per line")?;
        if readers.len() == 256 || readers.contains(&id) {
            return Err("duplicate or excessive auditor IDs".into());
        }
        readers.push(id);
    }
    if readers.is_empty() {
        return Err("no authorized auditors".into());
    }
    let file = private_file(path, false)?;
    let manifest = Manifest::index(&file)?;
    let pin = manifest.pin();
    let source = Arc::new(Source {
        file,
        manifest,
        pin,
        readers,
    });
    let (_lock, seed) = identity(state, Role::Holder, true)?;
    let mut addr: SocketAddr = listen.parse()?;
    let provider = state.join("provider");
    let prior = if provider.try_exists()? {
        let (remote, old) = descriptor(&provider)?;
        if addr.port() == 0 {
            addr.set_port(old.port());
        }
        if addr != old {
            return Err("audit endpoint changed".into());
        }
        Some(remote)
    } else {
        None
    };
    let rt = peer::runtime()?;
    let endpoint = rt.block_on(peer::bind(addr, Some(*seed), ALPN))?;
    let remote = peer::descriptor(&endpoint)?;
    match prior {
        Some(expected) if expected != remote => {
            return Err("audit endpoint identity changed".into())
        }
        Some(_) => (),
        None => close::retain(state, "provider", format!("{remote}\n").as_bytes())?,
    }
    println!("{}", bs58::encode(pin).into_string());
    std::io::stdout().flush()?;
    let slots = Arc::new(Semaphore::new(8));
    rt.block_on(async {
        while let Some(incoming) = endpoint.accept().await {
            let Ok(slot) = slots.clone().try_acquire_owned() else {
                incoming.refuse();
                continue;
            };
            let source = source.clone();
            tokio::spawn(async move {
                let _slot = slot;
                if let Ok(Ok(conn)) = timeout(Duration::from_secs(5), incoming).await {
                    let _ = timeout(TRANSFER, send(conn, source)).await;
                }
            });
        }
    });
    Err("audit listener stopped".into())
}

impl std::fmt::Debug for Part {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Block(_) => "AuditBlock",
            Self::Manifest(_) => "AuditManifest",
            Self::End { .. } => "AuditEnd",
        })
    }
}

async fn next(rx: &mut mpsc::Receiver<Part>, idle: Duration) -> Result<Option<Part>> {
    Ok(timeout(idle, rx.recv())
        .await
        .map_err(|_| "audit transfer stalled")?
        .map_err(|_| "audit transfer interrupted")?)
}

async fn receive(
    mut rx: mpsc::Receiver<Part>,
    request: Fetch,
    existing: Option<Pending>,
    output: &Path,
    cut: Option<usize>,
    idle: Duration,
) -> Result<u64> {
    let Some(Part::Manifest(m)) = next(&mut rx, idle).await? else {
        return Err("missing audit manifest".into());
    };
    m.validate(request.pin)?;
    let start = request.start as usize;
    if m.prefix(start) != Some(request.prefix) {
        return Err("audit prefix differs from manifest".into());
    }
    let mut pending = match existing {
        Some(p) => p,
        None => Pending::open(output)?,
    };
    if pending.start != start || pending.prefix != request.prefix {
        return Err("audit destination changed".into());
    }
    for i in start..m.hashes.len() {
        let Some(Part::Block(data)) = next(&mut rx, idle).await? else {
            return Err("incomplete audit archive".into());
        };
        if !m.check(i, &data) {
            return Err("corrupt or reordered audit block".into());
        }
        pending.append(&data)?;
        if cut == Some(i + 1) {
            pending.sync()?;
            std::process::exit(76)
        }
    }
    match next(&mut rx, idle).await? {
        Some(Part::End { len, pin }) if len == m.len && pin == request.pin => (),
        _ => return Err("missing canonical audit end".into()),
    }
    if next(&mut rx, idle).await?.is_some() {
        return Err("trailing audit message".into());
    }
    pending.publish(output, request.pin)?;
    Ok(m.len)
}

pub(super) fn manifest_pin(len: u64, hashes: Vec<Word>) -> Word {
    Manifest { len, hashes }.pin()
}

fn report(pin: Word, len: u64, resumed: u64) {
    println!(
        "{}",
        serde_json::json!({
            "pin":bs58::encode(pin).into_string(),"frames":COUNT,
            "archive_bytes":len,"resumed_bytes":resumed,"received_bytes":len-resumed,
        })
    );
}
fn fetch(state: &Path, provider: &Path, text: &str, output: &Path) -> Result<()> {
    let pin: Word = bs58::decode(text)
        .into_vec()?
        .try_into()
        .map_err(|_| "expected base58 audit manifest pin")?;
    let (_lock, key) = identity(state, Role::Reader, false)?;
    if output.try_exists()? {
        let prior = Manifest::index(&private_file(output, false)?)?;
        prior.validate(pin)?;
        report(pin, prior.len, prior.len);
        return Ok(());
    }
    let cut = match std::env::var("DREGG_CUT_AUDIT_BLOCK") {
        Ok(n) => Some(n.parse::<usize>()?),
        Err(std::env::VarError::NotPresent) => None,
        Err(e) => return Err(e.into()),
    };
    let existing = if Pending::path(output).try_exists()? {
        Some(Pending::open(output)?)
    } else {
        None
    };
    let (start, prefix) = existing
        .as_ref()
        .map(|p| (p.start as u32, p.prefix))
        .unwrap_or((0, sha256(&[&[]])));
    let (remote, dest) = descriptor(provider)?;
    let rt = peer::runtime()?;
    let endpoint = rt.block_on(peer::bind(peer::local_addr(dest)?, Some(*key), ALPN))?;
    let transfer = async {
        let conn = peer::connect(&endpoint, &remote, ALPN).await?;
        let client = Client::<AuditProtocol>::boxed(conn.clone());
        let request = Fetch { pin, start, prefix };
        let stream = client
            .server_streaming(request, 2)
            .await
            .map_err(|_| "audit request failed")?;
        let result = receive(stream, request, existing, output, cut, PROGRESS).await;
        conn.close(0u32.into(), b"done");
        result
    };
    let result = rt.block_on(async { timeout(TRANSFER, transfer).await });
    rt.block_on(endpoint.close());
    report(pin, result??, u64::from(start) * BLOCK as u64);
    Ok(())
}

pub(super) fn run(args: &[String]) -> Result<()> {
    match args {
        [cmd, state] if cmd == "--audit-identity" => {
            let path = Path::new(state);
            let (_lock, key) = identity(path, Role::Reader, true)?;
            println!("{}",SecretKey::from_bytes(&key).public());
            Ok(())
        }
        [cmd, listen, state, path, list] if cmd == "--audit-serve" => {
            serve(listen,Path::new(state),Path::new(path),Path::new(list))
        }
        [cmd, state, provider, pin, path] if cmd == "--audit-fetch" => {
            fetch(Path::new(state),Path::new(provider),pin,Path::new(path))
        }
        _ => Err("expected audit-identity READER_STATE, audit-serve LISTEN STATE ARCHIVE ALLOWLIST, or audit-fetch STATE PROVIDER PIN NEW_ARCHIVE".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn audit_state_preserves_roles_across_lost_identity_output() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let reader = dir.path().join("reader");
        let holder = dir.path().join("holder");
        assert!(identity(&reader, Role::Reader, false).is_err());
        assert!(!reader.exists());
        let public = |path: &Path, role| -> Result<EndpointId> {
            let (_lock, seed) = identity(path, role, true)?;
            Ok(SecretKey::from_bytes(&seed).public())
        };
        let id = public(&reader, Role::Reader)?;
        assert_eq!(public(&reader, Role::Reader)?, id);
        assert!(public(&reader, Role::Holder).is_err());
        let host = public(&holder, Role::Holder)?;
        assert!(public(&holder, Role::Reader).is_err());
        assert_eq!(public(&holder, Role::Holder)?, host);
        fs::rename(reader.join(READER), reader.join("offline"))?;
        assert!(public(&reader, Role::Reader).is_err());
        assert!(!reader.join(READER).exists());
        fs::rename(holder.join(HOLDER), holder.join(LEGACY))?;
        assert!(public(&holder, Role::Reader).is_err());
        assert!(public(&holder, Role::Holder).is_err());
        close::retain(
            &holder,
            "provider",
            format!("iroh://{host}@127.0.0.1:8000\n").as_bytes(),
        )?;
        assert_eq!(public(&holder, Role::Holder)?, host);
        assert!(public(&holder, Role::Reader).is_err());
        Ok(())
    }

    #[test]
    fn audit_prefix_rechecks_torn_block_and_requires_end_then_eof() -> Result<()> {
        // Only test outer transfer framing. Projection verification runs
        // separately against the pinned model and captured proof stream.
        let dir = tempfile::tempdir()?;
        let output = dir.path().join("capture");
        let mut bytes = Vec::new();
        for i in 0..COUNT {
            let len = if i == 0 { BLOCK } else { 4 };
            bytes.extend((len as u32).to_le_bytes());
            bytes.extend(b"OWP1");
            bytes.resize(bytes.len() + len - 4, 0);
        }
        let mut source = tempfile::tempfile()?;
        source.write_all(&bytes)?;
        let manifest = Manifest::index(&source)?;
        let pin = manifest.pin();
        source.write_all(b"x")?;
        assert!(Manifest::index(&source).is_err());
        let request = Fetch {
            pin,
            start: 1,
            prefix: manifest.prefix(1).unwrap(),
        };
        let mut partial = Pending::open(&output)?;
        partial.append(&bytes[..BLOCK + 3])?;
        drop(partial);
        let rt = peer::runtime()?;
        let pending = Pending::open(&output)?;
        rt.block_on(async {
            let (tx, rx) = mpsc::channel(2);
            tx.send(Part::Manifest(manifest.clone())).await.unwrap();
            let err = receive(
                rx,
                request,
                Some(pending),
                &output,
                None,
                Duration::from_millis(20),
            )
            .await
            .unwrap_err();
            assert!(err.to_string().contains("stalled"));
            drop(tx);
        });
        assert!(!output.exists());
        assert!(fs::read(Pending::path(&output))? == bytes[..BLOCK + 3]);
        for ends in [0, 2, 1] {
            let pending = Pending::open(&output)?;
            assert_eq!(pending.prefix, request.prefix);
            let result = rt.block_on(async {
                let (tx, rx) = mpsc::channel(4);
                tx.send(Part::Manifest(manifest.clone())).await.unwrap();
                tx.send(Part::Block(bytes[BLOCK..].to_vec())).await.unwrap();
                for _ in 0..ends {
                    tx.send(Part::End {
                        len: manifest.len,
                        pin,
                    })
                    .await
                    .unwrap();
                }
                drop(tx);
                receive(rx, request, Some(pending), &output, None, PROGRESS).await
            });
            assert_eq!(result.is_ok(), ends == 1);
            assert_eq!(output.try_exists()?, ends == 1);
        }
        assert_eq!(fs::read(&output)?, bytes);
        assert!(!Pending::path(&output).try_exists()?);
        Ok(())
    }
}
