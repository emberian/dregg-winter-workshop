//! Read-only observations from a separately pinned D12 host. A remote
//! operator derives leaf, amount and nullifier from the actual opening.
//! Only public inputs reach the observer. Its signature attests local
//! ordered history at the slot of the host's network clock, which travels in
//! the signed report. An operator accepts a report only within the stated skew
//! of its own clock. The host's rollback assumptions are unchanged.
use crate::paid_service::peer;
use crate::market_network::{self, Deployment, MarketClock};
use crate::{paid_service::LiveLease, receipt_pq::ReceiptPqKey};
use dreggference_sdk::dreggfi_router::{draw_os_bytes, local_market::LocalMarket};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN},
    pool5::POOL5_QUAD_DEPTH,
    pool5_payword::Pool5PayWordChannelTerms as Terms,
    receipt::sha256,
};
use iroh::{
    endpoint::Connection,
    protocol::{AcceptError, ProtocolHandler, Router},
};
use irpc::{channel::oneshot, rpc::read_request, rpc_requests, Client, WithChannels};
use serde::{Deserialize, Serialize};
use std::sync::Arc;
use std::{
    fs::{self, File},
    io::{Read, Write},
    net::SocketAddr,
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    time::Duration,
};
use zeroize::Zeroizing;
type Word = [u8; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const DOMAIN: &[u8] = b"dreggference/funding-observation/v1";
const ABANDONED: &[u8] = b"dreggference/funding-abandoned/v1";
const ALPN: &[u8] = b"/dreggference/funding/1";
const TIMEOUT: Duration = Duration::from_secs(15);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Observation {
    pub pin: Word,
    pub scope: Word,
    pub asset: Word,
    pub leaf: Word,
    pub index: u64,
    pub nf: Word,
    pub amount: u64,
}

fn status(root: &Path, q: &Observation) -> Result<(Word, bool)> {
    // Opening an absent LocalMarket would initialize it. Never create a
    // ledger in response to a network request.
    if !root.join("market-head").is_file() {
        return Err("missing ordered ledger".into());
    }
    checked_status(&LocalMarket::open(root)?, q)
}
fn checked_status(host: &LocalMarket, q: &Observation) -> Result<(Word, bool)> {
    if q.amount == 0 || q.index >= 1 << 24 || q.nf == [0; 32] || q.leaf == [0; 32] {
        return Err("invalid funding request".into());
    }
    let head = host.pin().ok_or("empty ledger")?;
    let current = host.pool().ok_or("missing ordered head")?;
    let snapshot;
    let initial = if q.pin == head {
        current
    } else {
        snapshot = host.snapshot(q.pin)?;
        &snapshot
    };
    if initial.depth() != POOL5_QUAD_DEPTH
        || current.depth() != POOL5_QUAD_DEPTH
        || initial.pool_scope() != q.scope
        || current.pool_scope() != q.scope
        || initial.leaf_commitment(q.index) != Some(q.leaf)
        || current.leaf_commitment(q.index) != Some(q.leaf)
        || initial.is_nullifier_spent(&q.nf)
        || initial.vault_balance(&q.asset) < q.amount
    {
        return Err("unknown funded channel".into());
    }
    let spent = current.is_nullifier_spent(&q.nf);
    if !spent && current.vault_balance(&q.asset) < q.amount {
        return Err("insufficient current reserves".into());
    }
    Ok((head, spent))
}

/// A guard is created before reserve and held until commit. Never infer
/// abandonment from a missing guard, lost connection, or unavailable ledger.
fn abandonment(root: &Path, leaf: Word) -> Result<(Option<Word>, bool)> {
    use std::os::unix::fs::OpenOptionsExt;
    if leaf == [0; 32] || !root.join("market-head").is_file() {
        return Err("missing ordered ledger or funding leaf".into());
    }
    let id = bs58::encode(leaf).into_string();
    let path = root.join(format!("funding-{id}"));
    let guard = match File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(&path)
    {
        Ok(file) => match file.try_lock() {
            Ok(()) => Some(file),
            Err(std::fs::TryLockError::WouldBlock) => None,
            Err(e) => return Err(e.into()),
        },
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.into()),
    };
    let host = LocalMarket::open(root)?;
    let head = host.pin();
    let Some(held) = guard else {
        return Ok((head, false));
    };
    let file = held.metadata()?;
    let current = path.symlink_metadata()?;
    if !file.is_file()
        || file.nlink() != 1
        || file.dev() != current.dev()
        || file.ino() != current.ino()
    {
        return Err("invalid funding guard".into());
    }
    let Some(pool) = host.pool() else {
        return Ok((head, true));
    };
    if !(0..pool.tree().len()).any(|n| pool.leaf_commitment(n.into()) == Some(leaf)) {
        return Ok((head, true));
    }
    // A buyer may time out after funding but before the first activation.
    // Only the host writes this typed public locator. Check the commitment
    // and spend against ordered history; a locator alone never retires work.
    let path = root.join(format!("observed-{id}"));
    if !path.try_exists()? {
        return Ok((head, false));
    }
    let mut bytes = Vec::new();
    File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?
        .take(257)
        .read_to_end(&mut bytes)?;
    let q: Observation = bincode::deserialize(&bytes)?;
    if q.leaf != leaf || bincode::serialize(&q)? != bytes {
        return Err("wrong funding locator".into());
    }
    let (_, spent) = checked_status(&host, &q)?;
    Ok((head, spent))
}

#[derive(Serialize, Deserialize, Debug, Clone, Copy)]
enum Question {
    Spent(Observation),
    Abandoned(Word),
}

#[derive(Serialize, Deserialize, Debug, Clone, Copy)]
struct Inspect {
    nonce: Word,
    query: Question,
}

#[derive(Serialize, Deserialize, Debug)]
struct Report {
    head: Option<Word>,
    value: bool,
    /// The host's network slot, read after the ledger it describes.
    slot: u64,
    public_key: Vec<u8>,
    signature: Vec<u8>,
}

#[rpc_requests(message=FundingMessage)]
#[derive(Serialize, Deserialize, Debug)]
enum FundingProtocol {
    #[rpc(tx=oneshot::Sender<Option<Report>>)]
    Inspect(Inspect),
}

fn statement(
    request: &Inspect,
    head: Option<Word>,
    value: bool,
    slot: u64,
) -> Result<(&'static [u8], Word)> {
    let flag = [u8::from(value)];
    let slot = slot.to_le_bytes();
    Ok(match request.query {
        Question::Spent(q) => (
            DOMAIN,
            sha256(&[
                DOMAIN,
                &request.nonce,
                &q.pin,
                &q.scope,
                &q.asset,
                &q.leaf,
                &q.index.to_le_bytes(),
                &q.nf,
                &q.amount.to_le_bytes(),
                &head.ok_or("missing funded head")?,
                &flag,
                &slot,
            ]),
        ),
        Question::Abandoned(leaf) => (
            ABANDONED,
            sha256(&[
                ABANDONED,
                &request.nonce,
                &leaf,
                &[u8::from(head.is_some())],
                &head.unwrap_or_default(),
                &flag,
                &slot,
            ]),
        ),
    })
}

fn answer(
    root: &Path,
    key: &ReceiptPqKey,
    request: &Inspect,
    clock: &MarketClock,
) -> Result<Report> {
    if request.nonce == [0; 32] {
        return Err("missing funding nonce".into());
    }
    // Release the ordered ledger lock before signing or sending anything.
    let (head, value) = match request.query {
        Question::Spent(q) => {
            let (head, spent) = status(root, &q)?;
            (Some(head), spent)
        }
        Question::Abandoned(leaf) => abandonment(root, leaf)?,
    };
    // Read the clock after the ledger: the head is at least this old.
    let slot = clock.now();
    let (domain, digest) = statement(request, head, value, slot)?;
    let signature = key
        .sign_message(&digest, domain)
        .ok_or("cannot sign funding observation")?;
    Ok(Report {
        head,
        value,
        slot,
        public_key: key.pk().to_vec(),
        signature: signature.to_vec(),
    })
}

/// The answer and the host slot it was signed at.
fn verify(pk_hash: Word, request: &Inspect, report: &Report) -> Result<(bool, u64)> {
    let (domain, digest) = statement(request, report.head, report.value, report.slot)?;
    if report.public_key.len() != MLDSA44_PK_LEN
        || report.signature.len() != MLDSA44_SIG_LEN
        || sha256(&[&report.public_key]) != pk_hash
        || !mldsa44_verify(&report.public_key, &digest, domain, &report.signature)
    {
        return Err("funding response differs from pinned signer or challenge".into());
    }
    Ok((report.value, report.slot))
}

struct Observer {
    root: Arc<PathBuf>,
    key: Arc<ReceiptPqKey>,
    net: &'static Deployment,
    permits: Arc<tokio::sync::Semaphore>,
}
impl std::fmt::Debug for Observer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("FundingObserver")
    }
}
impl ProtocolHandler for Observer {
    async fn accept(&self, conn: Connection) -> std::result::Result<(), AcceptError> {
        let Ok(Ok(Some(FundingMessage::Inspect(WithChannels { inner, tx, .. })))) =
            tokio::time::timeout(TIMEOUT, read_request::<FundingProtocol>(&conn)).await
        else {
            return Ok(());
        };
        let root = self.root.clone();
        let key = self.key.clone();
        let net = self.net;
        let permit = self.permits.clone().try_acquire_owned().ok();
        let reply = if let Some(permit) = permit {
            tokio::task::spawn_blocking(move || {
                let _permit = permit;
                answer(&root, &key, &inner, net.clock().ok()?).ok()
            })
            .await
            .ok()
            .flatten()
        } else {
            None
        };
        let _ = tx.send(reply).await;
        // Keep this single-call connection alive until the client receives
        // the QUIC stream. Returning immediately would discard buffered data.
        let _ = tokio::time::timeout(TIMEOUT, conn.closed()).await;
        Ok(())
    }
}

fn descriptor(file: &Path) -> Result<(String, Word)> {
    let mut data = String::new();
    File::open(file)?.take(513).read_to_string(&mut data)?;
    if data.len() > 512 {
        return Err("oversized funding descriptor".into());
    }
    let (remote, pin) = data
        .trim_end()
        .split_once(' ')
        .ok_or("missing funding pin")?;
    peer::parse(remote)?;
    let key: Word = bs58::decode(pin)
        .into_vec()?
        .try_into()
        .map_err(|_| "invalid funding key hash")?;
    if key == [0; 32] {
        return Err("invalid funding descriptor".into());
    }
    Ok((remote.to_owned(), key))
}

async fn exchange(remote: &str, pk_hash: Word, query: Question) -> Result<(bool, u64)> {
    let endpoint = peer::bind(peer::source(&peer::parse(remote)?), None, ALPN).await?;
    let conn = peer::connect(&endpoint, remote, ALPN).await?;
    let client = Client::<FundingProtocol>::boxed(conn);
    let request = Inspect {
        nonce: draw_os_bytes().map_err(|_| "funding nonce unavailable")?,
        query,
    };
    let result: Option<Report> = client.rpc(request).await.map_err(|e| e.to_string())?;
    drop(client);
    endpoint.close().await;
    verify(
        pk_hash,
        &request,
        &result.ok_or("funding observation refused")?,
    )
}

fn query(file: &Path, q: Question) -> Result<(bool, u64)> {
    let (remote, pin) = descriptor(file)?;
    let rt = peer::runtime()?;
    // A relayed query first joins a relay, then crosses it.
    let budget = if peer::reach()?.relayed() {
        3 * TIMEOUT
    } else {
        TIMEOUT
    };
    rt.block_on(async { tokio::time::timeout(budget, exchange(&remote, pin, q)).await? })
}

/// Use an independently provisioned descriptor and an observation retained
/// at admission. True indicates that this exact nullifier is spent.
pub fn observe(peer: &Path, observation: &Observation) -> std::result::Result<bool, String> {
    ask(peer, Question::Spent(*observation)).map(|(spent, _)| spent)
}

/// An unactivated reservation can clear after authoritative proof of
/// abandonment before funding, or of consumption after funding.
pub fn abandoned(peer: &Path, leaf: Word) -> std::result::Result<bool, String> {
    ask(peer, Question::Abandoned(leaf)).map(|(released, _)| released)
}

fn ask(peer: &Path, question: Question) -> std::result::Result<(bool, u64), String> {
    let read = || query(peer, question).map_err(|e| e.to_string());
    if tokio::runtime::Handle::try_current().is_ok() {
        std::thread::scope(|s| {
            s.spawn(read)
                .join()
                .map_err(|_| "funding observer thread failed")?
        })
    } else {
        read()
    }
}

/// Admit only an observation bound to the privately reconstructed opening.
/// The host signs its network slot with the head. The operator reads its own
/// clock after the answer arrives and requires the two to agree within the
/// stated skew and to precede the channel expiry. The lease is observed at the
/// earliest slot either clock allows. Reobserve on every reconnection.
pub fn admit(
    net: &Deployment,
    peer: &Path,
    obs: &Observation,
    terms: Terms,
    secret: Word,
    salt: [u8; 24],
) -> std::result::Result<LiveLease, String> {
    LiveLease::admit_confirmed(
        obs.scope,
        obs.asset,
        obs.index,
        terms,
        secret,
        salt,
        |leaf, nf, amount| {
            if (leaf, nf, amount) != (obs.leaf, obs.nf, obs.amount) {
                return Err("ledger query differs from funded opening".into());
            }
            let (spent, slot) = ask(peer, Question::Spent(*obs))?;
            if spent {
                return Err("channel already spent".into());
            }
            let now = net.fresh()?;
            net.schedule.peer_slot(now, slot)?;
            if slot.max(now) >= terms.expiry_slot {
                return Err("lease expired at the funding host".into());
            }
            Ok(net.schedule.earliest(slot.min(now)))
        },
    )
    .map(|(lease, _)| lease)
}

fn save(state: &Path, name: &str, data: &[u8]) -> Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(state)?;
    tmp.write_all(data)?;
    tmp.as_file().sync_all()?;
    tmp.persist_noclobber(state.join(name))?;
    File::open(state)?.sync_all()?;
    Ok(())
}

fn load_seed(state: &Path, name: &str) -> Result<Zeroizing<Word>> {
    let path = state.join(name);
    let mut seed = Zeroizing::new([0u8; 32]);
    if path.try_exists()? {
        let meta = path.symlink_metadata()?;
        if !meta.is_file() || meta.nlink() != 1 || meta.mode() & 0o077 != 0 || meta.len() != 32 {
            return Err("invalid private funding key record".into());
        }
        File::open(path)?.read_exact(&mut seed[..])?;
    } else {
        if state.join("provider").try_exists()? {
            return Err("lost funding authority key".into());
        }
        *seed = draw_os_bytes().map_err(|_| "funding identity entropy unavailable")?;
        save(state, name, &seed[..])?;
    }
    Ok(seed)
}
/// Start a read-only funding responder on an explicitly configured private
/// interface. Distribute STATE_DIR/provider independently to each operator.
pub fn run(args: &[String]) -> std::result::Result<(), String> {
    listen(args).map_err(|e| e.to_string())
}

fn listen(args: &[String]) -> Result<()> {
    let [_, addr, state] = args else {
        return Err("usage: --funding-peer IP:PORT PRIVATE_STATE_DIR".into());
    };
    let net = market_network::current()?;
    let root = net.ledger_root().ok_or("missing DREGG_MARKET_ROOT")?;
    // Open the clock before serving: a chain clock checks its cluster here.
    net.clock()?;
    let state = Path::new(state);
    let mut addr: SocketAddr = addr.parse()?;

    if !state.try_exists()? {
        fs::DirBuilder::new().mode(0o700).create(state)?;
    }
    let meta = state.symlink_metadata()?;
    if !meta.is_dir() || meta.mode() & 0o077 != 0 {
        return Err("expected private funding directory".into());
    }
    let lock = File::open(state)?;
    lock.try_lock()?;
    let key = ReceiptPqKey::from_xi(&*load_seed(state, "funding.key")?);
    let transport_key = load_seed(state, "endpoint.key")?;
    let provider = state.join("provider");
    let expected = if provider.try_exists()? {
        let (remote, pin) = descriptor(&provider)?;
        let differs = || "funding endpoint or key differs from retained authority";
        if key.pk_hash() != pin {
            return Err(differs().into());
        }
        addr = peer::rebind(&remote, addr).map_err(|_| differs())?;
        Some(remote)
    } else {
        None
    };
    let runtime = peer::runtime()?;
    runtime.block_on(async {
        let endpoint = peer::bind(addr, Some(*transport_key), ALPN).await?;
        let remote = peer::descriptor(&endpoint)?;
        let pin = bs58::encode(key.pk_hash()).into_string();
        let service = Observer {
            root: Arc::new(root),
            key: Arc::new(key),
            net,
            permits: Arc::new(tokio::sync::Semaphore::new(2)),
        };
        let _router = Router::builder(endpoint).accept(ALPN, service).spawn();
        if let Some(expected) = expected {
            if expected != remote {
                return Err("funding endpoint differs from pinned identity".into());
            }
        } else {
            save(state, "provider", format!("{remote} {pin}\n").as_bytes())?;
        }
        eprintln!("Funding observer ready on authenticated iroh transport");
        std::future::pending::<Result<()>>().await
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::dreggfi_router::{ChainDomain, ChainShieldedPool};
    use dreggference_wire::pool5::{pool5_nullifier, DrgPool5Note, Pool5SpendPublic};

    #[test]
    fn abandoned_requires_existing_unlocked_guard_and_authoritative_head() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let key = ReceiptPqKey::from_xi(&[18; 32]);
        let leaf = [33; 32];
        let request = Inspect {
            nonce: [21; 32],
            query: Question::Abandoned(leaf),
        };
        let clock = MarketClock::manual(20);
        assert!(answer(root, &key, &request, &clock).is_err());
        assert!(!root.join("market-head").exists());
        drop(LocalMarket::open(root)?);
        let check = || -> Result<bool> {
            Ok(verify(key.pk_hash(), &request, &answer(root, &key, &request, &clock)?)?.0)
        };
        assert!(!check()?);
        let guard =
            File::create_new(root.join(format!("funding-{}", bs58::encode(leaf).into_string())))?;
        guard.try_lock()?;
        assert!(!check()?);
        drop(guard);
        let mut fresh = answer(root, &key, &request, &clock)?;
        assert!(fresh.head.is_none());
        assert_eq!(verify(key.pk_hash(), &request, &fresh)?, (true, 20));
        // The slot is part of the signed statement, not an annotation beside it.
        fresh.slot = 21;
        assert!(verify(key.pk_hash(), &request, &fresh).is_err());
        fresh.slot = 20;
        assert!(verify(
            key.pk_hash(),
            &Inspect {
                nonce: [22; 32],
                ..request
            },
            &fresh
        )
        .is_err());
        assert!(verify(
            key.pk_hash(),
            &Inspect {
                query: Question::Abandoned([34; 32]),
                ..request
            },
            &fresh
        )
        .is_err());
        fresh.head = Some([0; 32]);
        assert!(verify(key.pk_hash(), &request, &fresh).is_err());
        Ok(())
    }

    #[test]
    fn pinned_observation_requires_fresh_challenge_and_current_unspent_history() -> Result<()> {
        let authority = tempfile::tempdir()?;
        let dir = authority.path();
        let key = ReceiptPqKey::from_xi(&*load_seed(dir, "funding.key")?);
        let restored = ReceiptPqKey::from_xi(&*load_seed(dir, "funding.key")?);
        assert_eq!(restored.pk_hash(), key.pk_hash());
        let domain = ChainDomain::Solana {
            program_id: [1; 32],
            pool_id: [3; 32],
            cluster_genesis: [2; 32],
        };
        let mut pool = ChainShieldedPool::new(domain, POOL5_QUAD_DEPTH).unwrap();
        let scope = pool.pool_scope();
        let asset = [9; 32];
        let terms = Terms::open_registered(&[51; 32], 3, 4, 500, [43; 32], [42; 32]).unwrap();
        let secret = [6; 32];
        let salt = [8; 24];
        let amount = terms.registered_amount().unwrap();
        let note = terms.channel_note(asset, amount, &secret, salt);
        let leaf = note.commitment();
        let index = u64::from(pool.deposit_note(note).unwrap().0);
        let nf = pool5_nullifier(&terms.channel_key(&secret), &leaf, index, &scope);
        let pin = LocalMarket::open(dir)?.commit(pool.clone())?;
        let q = Observation {
            pin,
            scope,
            asset,
            leaf,
            index,
            nf,
            amount,
        };
        // The host and the operator each read their own clock of one network.
        let network = || -> &'static Deployment {
            let mut net = Deployment::workshop();
            net.schedule.activation_slots = 8;
            net.schedule.skew_slots = 4;
            Box::leak(Box::new(net))
        };
        let (host, operator) = (network(), network());
        // A separate runtime uses the same public descriptor and typed
        // RPC as a process with no access to the ledger.
        let rt = peer::runtime()?;
        let router = rt.block_on(async {
            let ep = peer::bind("127.0.0.1:0".parse()?, None, ALPN).await?;
            let record = format!(
                "{} {}\n",
                peer::descriptor(&ep)?,
                bs58::encode(key.pk_hash()).into_string()
            );
            save(dir, "provider", record.as_bytes())?;
            let service = Observer {
                root: Arc::new(dir.to_path_buf()),
                key: Arc::new(ReceiptPqKey::from_xi(&*load_seed(dir, "funding.key")?)),
                net: host,
                permits: Arc::new(tokio::sync::Semaphore::new(2)),
            };
            Ok::<_, Box<dyn std::error::Error>>(Router::builder(ep).accept(ALPN, service).spawn())
        })?;
        let peer_file = dir.join("provider");
        let guard_name = |leaf: Word| format!("funding-{}", bs58::encode(leaf).into_string());
        let abandoned_leaf = [96; 32];
        assert!(!abandoned(&peer_file, abandoned_leaf)?);
        let guard = File::create_new(dir.join(guard_name(abandoned_leaf)))?;
        guard.try_lock()?;
        assert!(!abandoned(&peer_file, abandoned_leaf)?);
        drop(guard);
        assert!(abandoned(&peer_file, abandoned_leaf)?);
        drop(File::create_new(dir.join(guard_name(leaf)))?);
        assert!(!abandoned(&peer_file, leaf)?);
        let observed = dir.join(format!("observed-{}", bs58::encode(leaf).into_string()));
        fs::write(&observed, bincode::serialize(&q)?)?;
        assert!(!abandoned(&peer_file, leaf)?);

        let admitted = |q: &Observation| admit(operator, &peer_file, q, terms, secret, salt);
        let observed_at = |q: &Observation| admitted(q).map(|lease| lease.reservation_binding().4);
        // Both clocks at 20: the lease counts as observed from 16, the
        // earliest slot a buyer within the stated skew of four can name.
        assert_eq!(observed_at(&q)?, 16);
        assert!(admitted(&Observation { nf: [7; 32], ..q }).is_err());
        // The host's slot travels with the head. Within the stated skew the
        // lease is observed at the earliest slot either clock allows.
        host.clock()?.tell(27)?;
        assert!(admitted(&q).is_err(), "host seven slots ahead of the operator");
        operator.clock()?.tell(24)?;
        assert_eq!(observed_at(&q)?, 20);
        operator.clock()?.tell(32)?;
        assert!(admitted(&q).is_err(), "operator five slots ahead of the host");
        host.clock()?.tell(30)?;
        assert_eq!(observed_at(&q)?, 26);
        let request = |nonce: u8, q: &Observation| Inspect {
            nonce: [nonce; 32],
            query: Question::Spent(*q),
        };
        let before = request(1, &q);
        let clock = host.clock()?;
        let reply = answer(dir, &key, &before, clock)?;
        assert_eq!(verify(key.pk_hash(), &before, &reply)?, (false, 30));
        assert!(verify([3; 32], &before, &reply).is_err());
        let mut changed = answer(dir, &key, &before, clock)?;
        changed.value = true;
        assert!(verify(key.pk_hash(), &before, &changed).is_err());
        assert!(verify(key.pk_hash(), &request(2, &q), &reply).is_err());
        assert!(verify(
            key.pk_hash(),
            &request(1, &Observation { nf: [7; 32], ..q }),
            &reply
        )
        .is_err());
        for bad in [
            Observation {
                scope: [1; 32],
                ..q
            },
            Observation { pin: [2; 32], ..q },
            Observation {
                index: index + 1,
                ..q
            },
            Observation { leaf: [9; 32], ..q },
            Observation {
                asset: [4; 32],
                ..q
            },
            Observation {
                amount: amount + 1,
                ..q
            },
        ] {
            assert!(answer(dir, &key, &request(1, &bad), clock).is_err());
        }
        // The committed public history is the input to this reader test.
        // The observer never synthesizes, accepts or verifies a spend proof.
        pool.deposit_note(DrgPool5Note::standard(asset, 1, [31; 32], [5; 24]))
            .unwrap();
        LocalMarket::open(dir)?.commit(pool.clone())?;
        assert!(!observe(&peer_file, &q)?);
        pool.apply_spend_transition(&Pool5SpendPublic {
            pool_root: pool.current_root(),
            pool_scope: scope,
            nf0: nf,
            nf1: [87; 32],
            cm_out: [[61; 32], [62; 32], [63; 32]],
            pub_asset: asset,
            pub_out: amount,
            binding: [73; 32],
        })
        .unwrap();
        let spent = LocalMarket::open(dir)?.commit(pool)?;
        let next = request(2, &q);
        let reply = answer(dir, &restored, &next, clock)?;
        assert!(verify(key.pk_hash(), &next, &reply)?.0);
        assert_eq!(reply.head, Some(spent));
        assert!(observe(&peer_file, &q)?);
        assert!(abandoned(&peer_file, leaf)?);
        fs::write(
            &observed,
            bincode::serialize(&Observation {
                index: index + 1,
                ..q
            })?,
        )?;
        assert!(abandoned(&peer_file, leaf).is_err());
        assert!(admitted(&q).is_err());
        rt.block_on(router.shutdown()).map_err(|e| e.to_string())?;
        assert!(status(dir, &Observation { pin: spent, ..q }).is_err());
        Ok(())
    }

    #[test]
    fn descriptor_keeps_its_route_across_a_restart() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let key = ReceiptPqKey::from_xi(&*load_seed(dir.path(), "funding.key")?);
        let line = format!(
            "iroh://{}@127.0.0.1:4321 {}\n",
            iroh::SecretKey::from_bytes(&[23; 32]).public(),
            bs58::encode(key.pk_hash()).into_string()
        );
        save(dir.path(), "provider", line.as_bytes())?;
        let (route, identity) = descriptor(&dir.path().join("provider"))?;
        assert_eq!(identity, key.pk_hash());
        let retained = "127.0.0.1:4321".parse::<SocketAddr>()?;
        assert_eq!(peer::rebind(&route, "127.0.0.1:0".parse()?)?, retained);
        assert_eq!(peer::rebind(&route, retained)?, retained);
        for moved in ["127.0.0.1:4322", "10.0.0.1:4321", "10.0.0.1:0"] {
            assert!(peer::rebind(&route, moved.parse()?).is_err());
        }
        Ok(())
    }
}
