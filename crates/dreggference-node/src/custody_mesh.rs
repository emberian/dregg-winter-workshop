// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Transport adapter for the three independent plastic-memory custodians. Every
//! role has a private Unix socket directory. Network connections use Noise KK
//! with both static keys pinned to the job and fresh ephemeral keys per session.

use std::{
    io::{self, Read, Write},
    net::{Shutdown, SocketAddr, TcpListener, TcpStream},
    os::unix::{
        fs::PermissionsExt,
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    sync::Arc,
    thread,
    time::{Duration, Instant},
};

use crate::crypto::{ed25519_pk_to_montgomery, keypair_to_signing_key, keypair_to_x25519_secret};
use dark_pcg_custody::verifiable_unlearn::{
    Fault, IngestPayload, PlasticCustodian, PlasticCustodianState, PlasticOwner, DK,
};
use dreggference_wire::erasure::{settled_commits_root, ErasureReceipt, ErasureScope};
use snow::{Builder, StatelessTransportState};
use solana_keypair::Keypair;
use solana_signer::Signer;
use tempfile::TempDir;

const OWNER: usize = 3;
const RECORD: usize = 16 * 1024;
const MAX_FRAME: usize = 64 * 1024 * 1024;
fn private_directory() -> io::Result<TempDir> {
    tempfile::Builder::new()
        .permissions(std::fs::Permissions::from_mode(0o700))
        .tempdir()
}
fn invalid(e: impl std::fmt::Display) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, e.to_string())
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Placement {
    pub program: [u8; 32],
    pub job_id: u64,
    pub committee: [[u8; 32]; 3],
    pub owner: [u8; 32],
    pub endpoints: [SocketAddr; 3],
}

impl Placement {
    fn key(&self, id: usize) -> [u8; 32] {
        if id == OWNER {
            self.owner
        } else {
            self.committee[id]
        }
    }
    fn channel(&self, a: usize, b: usize) -> Vec<u8> {
        let mut p = b"dreggference/plastic-transport/v1".to_vec();
        p.extend(self.program);
        p.extend(self.job_id.to_le_bytes());
        for pk in self.committee {
            p.extend(pk);
        }
        p.extend(self.owner);
        p.extend([a as u8, b as u8]);
        p
    }
    fn check(&self, id: usize, kp: &Keypair) -> io::Result<()> {
        if id > OWNER || self.key(id) != kp.pubkey().to_bytes() {
            return Err(invalid("unexpected placement identity"));
        }
        for (i, pk) in self.committee.iter().enumerate() {
            if self.committee[..i].contains(pk) {
                return Err(invalid("duplicate committee member"));
            }
        }
        Ok(())
    }
}

fn put_record(stream: &mut TcpStream, bytes: &[u8]) -> io::Result<()> {
    let size = u16::try_from(bytes.len()).map_err(invalid)?;
    stream.write_all(&size.to_le_bytes())?;
    stream.write_all(bytes)
}
fn record(stream: &mut TcpStream, buf: &mut [u8]) -> io::Result<usize> {
    let mut size = [0; 2];
    stream.read_exact(&mut size)?;
    let size = usize::from(u16::from_le_bytes(size));
    if size == 0 || size > buf.len() {
        return Err(invalid("invalid transport record size"));
    }
    stream.read_exact(&mut buf[..size])?;
    Ok(size)
}

fn handshake(
    net: &mut TcpStream,
    layout: &Placement,
    kp: &Keypair,
    local: usize,
    remote: usize,
    initiator: bool,
) -> io::Result<StatelessTransportState> {
    let peer = ed25519_pk_to_montgomery(&layout.key(remote)).map_err(invalid)?;
    let sk = keypair_to_x25519_secret(kp);
    let (source, dest) = if initiator {
        (local, remote)
    } else {
        (remote, local)
    };
    let context = layout.channel(source, dest);
    let builder = Builder::new(
        "Noise_KK_25519_ChaChaPoly_BLAKE2s"
            .parse()
            .map_err(invalid)?,
    )
    .local_private_key(&sk)
    .remote_public_key(peer.as_bytes())
    .prologue(&context);
    let mut state = if initiator {
        builder.build_initiator()
    } else {
        builder.build_responder()
    }
    .map_err(invalid)?;
    let mut buf = [0; 128];
    let mut empty = [];
    if initiator {
        net.write_all(&[local as u8])?;
        let n = state.write_message(&[], &mut buf).map_err(invalid)?;
        put_record(net, &buf[..n])?;
        let n = record(net, &mut buf)?;
        state.read_message(&buf[..n], &mut empty).map_err(invalid)?;
    } else {
        let n = record(net, &mut buf)?;
        state.read_message(&buf[..n], &mut empty).map_err(invalid)?;
        let n = state.write_message(&[], &mut buf).map_err(invalid)?;
        put_record(net, &buf[..n])?;
    }
    state.into_stateless_transport_mode().map_err(invalid)
}

fn tunnel(
    mut net: TcpStream,
    mut local: UnixStream,
    channel: StatelessTransportState,
    peer_hello: Option<usize>,
) -> io::Result<()> {
    let mut outbound = net.try_clone()?;
    let mut source = local.try_clone()?;
    let channel = Arc::new(channel);
    let tx = channel.clone();
    // Preserve each upstream frame boundary. The first record of a frame is
    // its authenticated length. Successive records contain only frame data.
    thread::spawn(move || -> io::Result<()> {
        let mut nonce = 0u64;
        let mut buf = [0; RECORD];
        let mut ciphertext = [0; RECORD + 16];
        let res = (|| loop {
            let mut header = [0; 4];
            source.read_exact(&mut header)?;
            let mut rem = u32::from_le_bytes(header) as usize;
            if rem > MAX_FRAME {
                return Err(invalid("oversize local frame"));
            }
            let n = tx
                .write_message(nonce, &header, &mut ciphertext)
                .map_err(invalid)?;
            nonce += 1;
            put_record(&mut outbound, &ciphertext[..n])?;
            while rem > 0 {
                let count = RECORD.min(rem);
                source.read_exact(&mut buf[..count])?;
                let n = tx
                    .write_message(nonce, &buf[..count], &mut ciphertext)
                    .map_err(invalid)?;
                nonce += 1;
                put_record(&mut outbound, &ciphertext[..n])?;
                rem -= count;
            }
        })();
        let _ = outbound.shutdown(Shutdown::Write);
        res
    });
    let mut nonce = 0u64;
    let mut ciphertext = [0; RECORD + 16];
    let mut clear = [0; RECORD];
    let mut expected_hello = peer_hello;
    let mut read = |out: &mut [u8]| -> io::Result<usize> {
        let n = record(&mut net, &mut ciphertext)?;
        let size = channel
            .read_message(nonce, &ciphertext[..n], out)
            .map_err(invalid)?;
        nonce += 1;
        Ok(size)
    };
    let res = (|| loop {
        let mut header = [0; 4];
        if read(&mut header)? != 4 {
            return Err(invalid("frame header"));
        }
        let mut rem = u32::from_le_bytes(header) as usize;
        if rem > MAX_FRAME {
            return Err(invalid("oversize network frame"));
        }
        if let Some(id) = expected_hello.take() {
            if rem != 1 || read(&mut clear)? != 1 || clear[0] != id as u8 {
                return Err(invalid("peer identity mismatch"));
            }
            local.write_all(&header)?;
            local.write_all(&[id as u8])?;
            continue;
        }
        local.write_all(&header)?;
        while rem > 0 {
            let size = read(&mut clear)?;
            if size == 0 || size > rem {
                return Err(invalid("invalid frame chunk"));
            }
            local.write_all(&clear[..size])?;
            rem -= size;
        }
    })();
    let _ = local.shutdown(Shutdown::Both);
    res
}

fn retry<T>(mut f: impl FnMut() -> io::Result<T>) -> io::Result<T> {
    let start = Instant::now();
    loop {
        match f() {
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::ConnectionRefused |
                    io::ErrorKind::ConnectionReset | io::ErrorKind::UnexpectedEof |
                    io::ErrorKind::BrokenPipe | io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
                ) && start.elapsed() < Duration::from_secs(15) =>
            {
                thread::sleep(Duration::from_millis(25))
            }
            r => return r,
        }
    }
}
fn dialer(path: PathBuf, p: Placement, key: Keypair, from: usize, to: usize) -> io::Result<()> {
    let listener = UnixListener::bind(path)?;
    thread::spawn(move || -> io::Result<()> {
        let (unix, _) = listener.accept()?;
        let (net, channel) = retry(|| {
            let mut net = TcpStream::connect_timeout(&p.endpoints[to], Duration::from_secs(2))?;
            net.set_nodelay(true)?;
            net.set_read_timeout(Some(Duration::from_secs(3)))?;
            net.set_write_timeout(Some(Duration::from_secs(3)))?;
            let channel = handshake(&mut net, &p, &key, from, to, true)?;
            net.set_read_timeout(None)?;
            net.set_write_timeout(None)?;
            Ok((net, channel))
        })?;
        tunnel(net, unix, channel, None)
    });
    Ok(())
}

/// Head observed on the private socket from this custodian's own engine.
pub type LocalHead = Arc<std::sync::Mutex<Option<[u8; 32]>>>;

fn upstream_frame(stream: &mut UnixStream) -> io::Result<Vec<u8>> {
    let mut header = [0; 4];
    stream.read_exact(&mut header)?;
    let size = u32::from_le_bytes(header) as usize;
    if size > MAX_FRAME {
        return Err(invalid("custody frame too large"));
    }
    let mut data = vec![0; size];
    stream.read_exact(&mut data)?;
    Ok(data)
}
fn send_upstream(stream: &mut UnixStream, data: &[u8]) -> io::Result<()> {
    stream.write_all(&(data.len() as u32).to_le_bytes())?;
    stream.write_all(data)
}
fn observe_owner(
    mut link: UnixStream,
    mut engine: UnixStream,
    job: u64,
    head: LocalHead,
) -> io::Result<()> {
    use dark_pcg_custody::verifiable_unlearn::cmd;
    let mut setup = false;
    loop {
        let request = upstream_frame(&mut link)?;
        let tag = *request
            .first()
            .ok_or_else(|| invalid("missing custody command"))?;
        match tag {
            cmd::SHUTDOWN if request.len() == 1 => {}
            cmd::SETUP if !setup && request.get(1..) == Some(&job.to_le_bytes()) => {
                setup = true;
            }
            cmd::INGEST_MASK | cmd::INGEST_COMMIT | cmd::REVOKE
                if setup
                    && request.get(1..9) == Some(&job.to_le_bytes())
                    && request.get(9..17) == Some(&job.to_le_bytes()) => {}
            _ => return Err(invalid("out-of-scope custody command")),
        }
        if tag == cmd::INGEST_COMMIT && head.lock().unwrap().is_some() {
            return Err(invalid("episode already ingested"));
        }
        send_upstream(&mut engine, &request)?;
        let reply = upstream_frame(&mut engine)?;
        if tag == cmd::INGEST_COMMIT && reply.first() == Some(&0) {
            let mut fields = dark_pcg_custody::wire::R::new(&reply);
            let _verdict = fields.u8()?;
            let _batch = fields.u64()?;
            let _epsilon: &[u8; 32] = fields.bytes()?.try_into().map_err(invalid)?;
            let _seed: &[u8; 32] = fields.bytes()?.try_into().map_err(invalid)?;
            let own: [u8; 32] = fields.bytes()?.try_into().map_err(invalid)?;
            *head.lock().unwrap() = Some(own);
        }
        send_upstream(&mut link, &reply)?;
        if tag == cmd::SHUTDOWN {
            return Ok(());
        }
    }
}
pub fn serve(p: Placement, member: usize, key: Keypair, listener: TcpListener) -> io::Result<()> {
    p.check(member, &key)?;
    let state = realm_state(
        &p.program,
        p.job_id,
        &p.owner,
        &p.committee,
        member,
        [0; 32],
    )?;
    serve_with_head(p, member, key, listener, LocalHead::default(), state)
}

pub type OperatorRealm = Arc<std::sync::Mutex<PlasticCustodianState>>;

fn realm_context(
    program: &[u8; 32],
    job: u64,
    owner: &[u8; 32],
    committee: &[[u8; 32]; 3],
) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    hash.update(b"dreggference/operator-realm/v1");
    hash.update(program);
    hash.update(job.to_le_bytes());
    hash.update(owner);
    for member in committee {
        hash.update(member);
    }
    hash.finalize().into()
}

pub fn realm_state(
    program: &[u8; 32],
    job: u64,
    owner: &[u8; 32],
    committee: &[[u8; 32]; 3],
    member: usize,
    checkpoint: [u8; 32],
) -> io::Result<OperatorRealm> {
    let operator = committee
        .get(member)
        .ok_or_else(|| invalid("custodian index"))?;
    Ok(Arc::new(std::sync::Mutex::new(PlasticCustodianState::new(
        *operator,
        member,
        job,
        realm_context(program, job, owner, committee),
        checkpoint,
    ))))
}

pub fn serve_with_head(
    p: Placement,
    member: usize,
    key: Keypair,
    listener: TcpListener,
    head: LocalHead,
    state: OperatorRealm,
) -> io::Result<()> {
    if member >= 3 {
        return Err(invalid("custodian index"));
    }
    p.check(member, &key)?;
    let directory = private_directory()?;
    for j in 0..member {
        dialer(
            directory.path().join(format!("pm-peer{j}.sock")),
            p.clone(),
            key.insecure_clone(),
            member,
            j,
        )?;
    }
    let dir = directory.path().to_owned();
    let context = realm_context(&p.program, p.job_id, &p.owner, &p.committee);
    let signing = keypair_to_signing_key(&key);
    let (finished, acknowledged) = std::sync::mpsc::channel();
    thread::spawn(move || {
        let accepted = Arc::new(std::sync::Mutex::new([false; 4]));
        let slots = &crate::connections::NOISE_HANDSHAKES;
        let key = Arc::new(key);
        let p = Arc::new(p);
        if listener.set_nonblocking(true).is_err() {
            return;
        }
        loop {
            if (member + 1..=OWNER).all(|i| accepted.lock().unwrap()[i]) {
                break;
            }
            let (mut net, peer) = match listener.accept() {
                Ok(pair) => pair,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                    continue;
                }
                Err(_) => break,
            };
            let Some(permit) = slots.acquire(peer.ip(), &net) else {
                continue;
            };
            let (accepted, dir, p, key) = (accepted.clone(), dir.clone(), p.clone(), key.clone());
            let (head, finished) = (head.clone(), finished.clone());
            thread::spawn(move || {
                let auth = (|| -> io::Result<_> {
                    net.set_nonblocking(false)?;
                    net.set_nodelay(true)?;
                    net.set_write_timeout(Some(Duration::from_secs(3)))?;
                    net.set_read_timeout(Some(Duration::from_secs(3)))?;
                    let mut b = [0];
                    net.read_exact(&mut b)?;
                    let from = b[0] as usize;
                    if from <= member || from > OWNER || accepted.lock().unwrap()[from] {
                        return Err(invalid("unexpected peer"));
                    }
                    let channel = handshake(&mut net, &p, &key, member, from, false)?;
                    net.set_read_timeout(None)?;
                    net.set_write_timeout(None)?;
                    Ok((from, channel))
                })();
                if let Ok((from, channel)) = auth {
                    let path = if from == OWNER {
                        format!("pm-owner{member}.sock")
                    } else {
                        format!("pm-peer{member}.sock")
                    };
                    let socket = dir.join(path);
                    if std::mem::replace(&mut accepted.lock().unwrap()[from], true) {
                        return;
                    }
                    drop(permit);
                    let job = p.job_id;
                    let _ = (|| -> io::Result<()> {
                        let unix = retry(|| UnixStream::connect(socket.as_path()))?;
                        if from == OWNER {
                            let (outer, inner) = UnixStream::pair()?;
                            thread::spawn(move || observe_owner(inner, unix, job, head));
                            let result = tunnel(net, outer, channel, None);
                            let _ = finished.send(());
                            result
                        } else {
                            tunnel(net, unix, channel, Some(from))
                        }
                    })();
                }
            });
        }
    });
    PlasticCustodian::start_with_key_and_fault(member, directory.path(), signing, Fault::Honest)?
        .serve_with_state(&mut *state.lock().map_err(invalid)?, context)?;
    // The private engine exits after writing the last ACK to its Unix socket.
    // Keep this process alive until the owner has received it and closed the tunnel.
    let _ = acknowledged.recv_timeout(Duration::from_secs(5));
    Ok(())
}

pub struct OwnerSession {
    prepared: Option<ErasureReceipt>,
    owner: PlasticOwner,
    job: Placement,
    _directory: TempDir,
}
impl OwnerSession {
    pub fn connect(job: Placement, key: &Keypair) -> io::Result<Self> {
        job.check(OWNER, key)?;
        let directory = private_directory()?;
        for j in 0..3 {
            dialer(
                directory.path().join(format!("pm-owner{j}.sock")),
                job.clone(),
                key.insecure_clone(),
                OWNER,
                j,
            )?;
        }
        let mut owner = PlasticOwner::connect_pinned(directory.path(), job.committee)?;
        owner.setup(job.job_id)?;
        if owner.custodian_pks() != job.committee {
            return Err(invalid("setup returned a different committee"));
        }
        Ok(Self {
            owner,
            prepared: None,
            job,
            _directory: directory,
        })
    }
    pub fn ingest(&mut self, x: &[i64], t: &[i64]) -> io::Result<[[u8; 32]; 3]> {
        if x.len() != DK || t.len() != DK || x.iter().chain(t).any(|v| !(-128..128).contains(v)) {
            return Err(invalid(
                "expected two signed-byte activation vectors of length 256",
            ));
        }
        self.owner
            .ingest(
                self.job.job_id,
                self.job.job_id,
                &IngestPayload::honest(x, t),
            )?
            .verdict
            .map_err(|e| invalid(format!("{e:?}")))?;
        self.owner
            .realm_state_commits(self.job.job_id)
            .ok_or_else(|| invalid("missing custody state"))
    }
    pub fn prepare_retirement(&mut self) -> io::Result<ErasureReceipt> {
        if let Some(r) = &self.prepared {
            return Ok(r.clone());
        }
        let heads = self
            .owner
            .realm_state_commits(self.job.job_id)
            .ok_or_else(|| invalid("missing custody state"))?;
        let scope = ErasureScope {
            program: self.job.program,
            job_id: self.job.job_id,
        };
        let result = self
            .owner
            .revoke_episode(self.job.job_id, self.job.job_id, &scope)?;
        let receipt = ErasureReceipt::from_bytes(&result.receipt.to_bytes())
            .map_err(|e| invalid(format!("{e:?}")))?;
        receipt
            .verify_settlement(&scope, &self.job.committee, &heads)
            .map_err(|e| invalid(format!("{e:?}")))?;
        self.prepared = Some(receipt.clone());
        Ok(receipt)
    }
    pub fn settlement_receipt(
        &mut self,
        bus: &impl crate::custodian::PeerShareBus,
        expected: [u8; 32],
    ) -> io::Result<ErasureReceipt> {
        use crate::custodian::PublicShare;
        let core = self.prepare_retirement()?.to_core_bytes();
        let scope = ErasureScope {
            program: self.job.program,
            job_id: self.job.job_id,
        };
        for notice in bus.load_shares(self.job.job_id).map_err(invalid)? {
            if let PublicShare::SettlementCertificate(bytes) = notice.value {
                if let Ok(r) = ErasureReceipt::from_bytes(&bytes) {
                    if r.to_core_bytes() == core
                        && r.custodian_pks == self.job.committee
                        && r.attestation_digest(&scope) == expected
                        && r.signatures.iter().zip(&r.custodian_pks).all(|(sig, pk)| {
                            dreggference_wire::ed25519_strict::verify_ed25519_strict(
                                pk, &expected, sig,
                            )
                            .is_ok()
                        })
                    {
                        return Ok(r);
                    }
                }
            }
        }
        Err(invalid(
            "missing settlement certificate for the attested retirement",
        ))
    }
    pub fn revoke(&mut self, expected: [u8; 32]) -> io::Result<ErasureReceipt> {
        let r = self.prepare_retirement()?;
        let scope = ErasureScope {
            program: self.job.program,
            job_id: self.job.job_id,
        };
        if r.attestation_digest(&scope) != expected
            && settled_commits_root(&r.prev_commits) != expected
        {
            return Err(invalid("retirement certificate differs from commitment"));
        }
        Ok(r)
    }
    pub fn shutdown(mut self) -> io::Result<()> {
        self.owner.shutdown()
    }
}

pub fn read_placement(path: &Path) -> io::Result<Placement> {
    serde_json::from_slice(&std::fs::read(path)?).map_err(invalid)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn peer_with_unregistered_static_key_cannot_open_refresh_channel() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let keys = [Keypair::new(), Keypair::new(), Keypair::new()];
        let p = Placement {
            program: [1; 32],
            job_id: 4,
            committee: keys.each_ref().map(|k| k.pubkey().to_bytes()),
            owner: Keypair::new().pubkey().to_bytes(),
            endpoints: [addr; 3],
        };
        thread::scope(|scope| {
            scope.spawn(|| {
                let (mut net, _) = listener.accept().unwrap();
                let mut role = [0];
                net.read_exact(&mut role).unwrap();
                assert!(handshake(&mut net, &p, &keys[0], 0, 1, false).is_err());
            });
            let mut net = TcpStream::connect(addr).unwrap();
            assert!(handshake(&mut net, &p, &Keypair::new(), 1, 0, true).is_err());
        });
    }
}
