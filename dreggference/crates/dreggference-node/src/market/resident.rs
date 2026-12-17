//! Serial Unix or private iroh provider. Admit funding independently before
//! signing each session. Never use a buyer-supplied head as proof of ordering.
use super::{
    close, directory, frontier, remote,
    transport::{connect, recv, send},
    LiveLease, PaidModel, PaidWorker, ReceiptPqKey, ReservationRequest, Result, SessionChallenge,
};
use dreggference_node::paid_service::peer;
use dreggference_node::paid_service::session::{SessionResponse, VerifiedSession};
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use std::{
    fs,
    io::Read,
    net::{IpAddr, SocketAddr},
    os::unix::{
        fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
const START: u8 = 3;
const PROMPT: u8 = 4;
const MAX_PROMPT: usize = 4096;
type Word = [u8; 32];

fn name(name: &str) -> Result<&str> {
    if name.is_empty()
        || name.len() > 100
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
    {
        return Err("use an alphanumeric job name with optional - or _".into());
    }
    Ok(name)
}

pub fn start(
    socket: &Path,
    dir: &Path,
    reservation: &ReservationRequest,
    challenge: SessionChallenge,
    lease: &LiveLease,
    prompt: &[u32],
    temp: u32,
) -> Result<(remote::Remote, VerifiedSession)> {
    let record = name(
        dir.file_name()
            .and_then(|s| s.to_str())
            .ok_or("missing order name")?,
    )?;
    // Only retry connection establishment. Authorization failures and
    // malformed replies must be returned to the caller.
    let deadline = Instant::now() + Duration::from_secs(30);
    let mut stream = loop {
        match connect(socket) {
            Ok(s) => break s,
            Err(_) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(200)),
            Err(e) => return Err(e.into()),
        }
    };
    let bytes = reservation.to_bytes()?;
    let mut request = challenge.wire().to_vec();
    request.push(record.len() as u8);
    request.extend_from_slice(record.as_bytes());
    request.extend_from_slice(&bytes);
    send(&mut stream, START, &request)?;
    let (tag, signature) = recv(&mut stream, 4096)?;
    if tag != START {
        return Err("expected pre-prompt authentication".into());
    }
    let verified = challenge.verify(&SessionResponse::from_bytes(&signature)?, 20)?;
    verified.check_lease(lease, reservation.plan.request.model_plan, 20)?;
    super::access::authenticate(&mut stream, dir, reservation, verified.digest())?;
    let mut job = temp.to_le_bytes().to_vec();
    for token in prompt {
        job.extend_from_slice(&token.to_le_bytes());
    }
    send(&mut stream, PROMPT, &job)?;
    let (tag, reply) = recv(&mut stream, 64)?;
    if tag != PROMPT || !reply.is_empty() {
        return Err("prompt admission failed".into());
    }
    Ok((
        remote::Remote::new(stream).with_observer(|m| {
            eprintln!(
                "Buyer phase={} elapsed_ms={} proof_bytes={} success={}",
                m.phase,
                m.elapsed.as_millis(),
                m.proof_bytes,
                m.success
            )
        }),
        verified,
    ))
}

pub(super) struct Provider {
    pub(super) model: PaidModel,
    pub(super) plan: Word,
    pub(super) state: PathBuf,
    pub(super) ledger: PathBuf,
    pub(super) key: ReceiptPqKey,
    pub(super) seed: zeroize::Zeroizing<Word>,
    pub(super) price: u64,
    pub(super) capacity: u32,
    pub(super) holds: super::capacity::Capacity,
    pub(super) drop_once: bool,
    pub(super) drop_payment: bool,
}

impl Provider {
    fn connection(&mut self, stream: &mut UnixStream, remaining: usize) -> Result<bool> {
        stream.set_read_timeout(Some(Duration::from_secs(60)))?;
        stream.set_write_timeout(Some(Duration::from_secs(1800)))?;
        let (tag, bytes) = recv(stream, ReservationRequest::MAX_LEN + 141)?;
        if tag == 1 && !self.holds.available() {
            self.holds.reconcile(&self.ledger)?;
            self.holds.check_jobs(remaining)?;
        }
        if tag == 1 || tag == 2 {
            directory::answer(
                stream,
                tag,
                &bytes,
                &self.key,
                self.price,
                self.capacity,
                &mut self.holds,
            )?;
            return Ok(false);
        }
        if tag != START || bytes.len() < 42 {
            return Err("expected activation".into());
        }
        let n = bytes[40] as usize;
        let (id, body) = bytes[41..].split_at_checked(n).ok_or("short activation")?;
        let id = name(std::str::from_utf8(id)?)?;
        let r = ReservationRequest::from_bytes(body)?;
        if r.plan.request.model_plan != self.plan {
            return Err("different registered plan".into());
        }
        let acceptance = directory::accepted(&r, &self.key, self.price, self.capacity)?;
        let (lease, observation, secret, salt) = super::funding::local(&self.ledger, id, &r)?;
        let pin = observation.pin;
        let terms = r.terms;
        let challenge = SessionChallenge::from_wire(&bytes[..40], &r, &acceptance, &lease, 20, 20)?;
        send(stream, START, challenge.answer(&self.key)?.to_bytes())?;
        super::access::authorize_then(stream, &r, challenge.digest(), || {
            self.holds.activate_funded(&r, observation)
        })?;
        let (tag, job) = recv(stream, 4 + MAX_PROMPT * 4)?;
        if tag != PROMPT || job.len() < 8 || job.len() % 4 != 0 {
            return Err("invalid prompt frame".into());
        }
        let temp = u32::from_le_bytes(job[..4].try_into()?);
        let prompt: Vec<_> = job[4..]
            .chunks_exact(4)
            .map(|p| u32::from_le_bytes(p.try_into().unwrap()))
            .collect();
        let path = self
            .state
            .join("jobs")
            .join(bs58::encode(r.leaf).into_string());
        let file = path.join("worker");
        if !path.try_exists()? {
            fs::DirBuilder::new().mode(0o700).create(&path)?;
            fs::File::open(self.state.join("jobs"))?.sync_all()?;
        }
        super::operator_claim::retain(&path, &r, &secret, &salt)?;
        let job_digest =
            dreggference_wire::receipt::sha256(&[b"registered-resident-job/v1", &pin, body, &job]);
        let journal = frontier::reopen(
            &file,
            &lease,
            terms.payee_owner_root,
            self.price,
            job_digest,
        )?;
        let worker = PaidWorker::open(
            &self.model,
            &lease,
            terms.payee_owner_root,
            self.price,
            &prompt,
            temp,
            journal,
            &self.state.join("rows"),
        )?
        .with_session_key(ReceiptPqKey::from_xi(&self.seed));
        let mut worker = super::serving_profile(worker);
        send(stream, PROMPT, &[])?;
        stream.set_read_timeout(Some(Duration::from_secs(1800)))?;
        let start = Instant::now();
        let mut interrupted = false;
        let mut finished = false;
        let outcome = remote::serve(
            stream,
            &mut worker,
            &r,
            &acceptance,
            &lease,
            &file,
            20,
            || 20,
            |m| {
                eprintln!(
                    "Operator phase={} elapsed_ms={} proof_bytes={} success={}",
                    m.phase,
                    m.elapsed.as_millis(),
                    m.proof_bytes,
                    m.success
                );
                if m.success && m.phase == "finish" {
                    self.holds.finish(&r)?;
                    finished = true;
                }
                if m.success && m.phase == "response" && self.drop_once {
                    self.drop_once = false;
                    if std::env::var_os("DREGG_STOP_AFTER_RESPONSE").is_some() {
                        eprintln!("operator cut after response checkpoint");
                        std::process::exit(75);
                    }
                    interrupted = true;
                } else if m.success && m.phase == "payment" && self.drop_payment {
                    self.drop_payment = false;
                    interrupted = true;
                }
                if interrupted {
                    Err(format!("interrupted after {}", m.phase))
                } else {
                    Ok(())
                }
            },
        );
        eprintln!(
            "operator pid={} acknowledged={} elapsed_ms={}",
            std::process::id(),
            worker.voucher().tick,
            start.elapsed().as_millis()
        );
        // serve records FINISH before writing its reply. A lost final ACK
        // cannot turn a durably retired job back into an outstanding one.
        if finished {
            if outcome.is_err() {
                eprintln!("Retired paid job before FINISH reply was lost");
            }
            return Ok(true);
        }
        if interrupted {
            return Ok(false);
        }
        outcome?;
        Err("operator connection ended without a recorded finish".into())
    }
}

// The public endpoint pins key and payout identity. Changing the quote or
// model on restart could strand a reservation signed under the prior terms.
fn pin_terms(
    state: &Path,
    restart: bool,
    price: u64,
    capacity: u32,
    plan: Word,
    policy: Word,
) -> Result<()> {
    let bytes = [
        b"DRGOPR01".as_slice(),
        &price.to_le_bytes(),
        &capacity.to_le_bytes(),
        &plan,
        &policy,
    ]
    .concat();
    if restart {
        let mut held = Vec::new();
        fs::File::open(state.join("operator.terms"))?
            .take(bytes.len() as u64 + 1)
            .read_to_end(&mut held)?;
        if held != bytes {
            return Err(
                "resume with the original operator price, capacity, model and policy".into(),
            );
        }
    } else {
        close::retain(state, "operator.terms", &bytes)?;
    }
    Ok(())
}

pub fn run(args: &[String]) -> Result<()> {
    let [_, model, state, root, price, capacity, jobs] = args else {
        return Err(
            "usage: --operator MODEL NEW_OPERATOR_DIR TRUSTED_LEDGER_ROOT PRICE CAPACITY JOBS"
                .into(),
        );
    };
    let state = PathBuf::from(state);
    let ledger = match std::env::var_os("DREGG_FUNDING_PEER") {
        Some(path) => PathBuf::from(path),
        None => fs::canonicalize(root)?,
    };
    let (price, capacity, jobs) = (
        price.parse::<u64>()?,
        capacity.parse::<u32>()?,
        jobs.parse::<usize>()?,
    );
    if price == 0 || !(1..=16).contains(&capacity) || jobs == 0 {
        return Err("invalid operator limits".into());
    }
    let limit = dreggference_node::worker_discovery::full_pass::queue::RETAINED_PER_SLOT;
    if jobs > limit {
        return Err(format!("operator replay capacity permits at most {limit} jobs").into());
    }
    let restart = args[0] == "--resume-operator";
    let previous = if restart {
        Some(fs::read_to_string(state.join("provider"))?)
    } else {
        None
    };
    if optional_env("DREGG_ADVERTISE")?.is_some() {
        return Err("iroh endpoints advertise their own authenticated route".into());
    }
    let listen = bind_address(
        optional_env("DREGG_LISTEN")?.as_deref(),
        previous.as_deref(),
    )?;
    if listen.is_some() != std::env::var_os("DREGG_FUNDING_PEER").is_some() {
        return Err("iroh service requires the independent funding peer".into());
    }
    let model = PaidModel::load(Path::new(model))?;
    let plan = model.verifier()?.plan_digest();
    if plan != super::workshop::BONSAI_PLAN {
        return Err("operator model differs from registered quote plan".into());
    }
    if !restart {
        fs::DirBuilder::new().mode(0o700).create(&state)?;
    }
    let _owner = close::lock(&state)?;
    if !restart {
        fs::create_dir(state.join("jobs"))?;
    }
    let seed = secret(&state, "operator.key", restart)?;
    let key = ReceiptPqKey::from_xi(&seed);
    pin_terms(
        &state,
        restart,
        price,
        capacity,
        plan,
        super::policy_digest(),
    )?;
    let holds = super::capacity::Capacity::open(&state, key.pk_hash(), restart)?;
    holds.check_jobs(jobs)?;
    eprintln!(
        "operator replay capacity={} requested_jobs={} available_now={}",
        holds.remaining_jobs(),
        jobs,
        holds.available()
    );
    let mut provider = Provider {
        holds,
        model,
        plan,
        state,
        ledger,
        key,
        seed,
        price,
        capacity,
        drop_once: std::env::var_os("DREGG_DROP_FIRST_RESPONSE").is_some(),
        drop_payment: std::env::var_os("DREGG_DROP_FIRST_PAYMENT").is_some(),
    };
    eprintln!(
        "operator pid={} registered model loaded",
        std::process::id()
    );
    if let Some(addr) = listen {
        let transport_key = secret(&provider.state, "operator.iroh", restart)?;
        let runtime = peer::runtime()?;
        let endpoint =
            runtime.block_on(peer::bind(addr, Some(*transport_key), super::rpc::ALPN))?;
        let entry = peer::descriptor(&endpoint)?;
        publish(&provider, &entry, previous.as_deref())?;
        let outcome = super::rpc::listen(&mut provider, &runtime, &endpoint, jobs);
        runtime.block_on(endpoint.close());
        return Ok(outcome?);
    }
    let socket = fs::canonicalize(&provider.state)?.join("service.sock");
    if restart && socket.try_exists()? {
        use std::os::unix::fs::FileTypeExt;
        if !socket.symlink_metadata()?.file_type().is_socket() {
            return Err("expected stale operator socket".into());
        }
        fs::remove_file(&socket)?;
    }
    let listener = UnixListener::bind(&socket)?;
    publish(
        &provider,
        socket.to_str().ok_or("invalid socket name")?,
        previous.as_deref(),
    )?;
    let mut done = 0;
    for connection in listener.incoming() {
        let mut stream = connection?;
        match provider.connection(&mut stream, jobs - done) {
            Ok(true) => {
                done += 1;
                if done == jobs {
                    break;
                }
            }
            Ok(false) => (),
            Err(e) => {
                // Report a refusal without disclosing private processing errors.
                // EOF alone is reserved for lost connections and interrupted work.
                let _ = send(&mut stream, 255, &[]);
                eprintln!("operator session ended: {e}");
            }
        }
        // A lost activation or an abandoned hold may consume the last
        // replay slot without a corresponding FINISH.
        if let Err(e) = provider.holds.check_jobs(jobs - done) {
            fs::remove_file(socket)?;
            return Err(e.into());
        }
    }
    fs::remove_file(socket)?;
    Ok(())
}

pub fn validate_dir(dir: &Path) -> Result<()> {
    name(
        dir.file_name()
            .and_then(|s| s.to_str())
            .ok_or("missing job name")?,
    )?;
    Ok(())
}
fn optional_env(key: &str) -> Result<Option<String>> {
    match std::env::var(key) {
        Ok(v) if !v.is_empty() => Ok(Some(v)),
        Err(std::env::VarError::NotPresent) => Ok(None),
        _ => Err(format!("invalid {key}").into()),
    }
}

fn publish(provider: &Provider, endpoint: &str, previous: Option<&str>) -> Result<()> {
    let entry = format!(
        "{} {} {}\n",
        endpoint,
        bs58::encode(provider.key.pk_hash()).into_string(),
        bs58::encode(super::escrow::worker_root()?).into_string()
    );
    match previous {
        Some(expected) if expected != entry => Err("operator endpoint or identity changed".into()),
        Some(_) => Ok(()),
        None => close::retain(&provider.state, "provider", entry.as_bytes()),
    }
}

/// Separate persistent transport and receipt keys share no seed material.
pub(super) fn secret(state: &Path, name: &str, restart: bool) -> Result<zeroize::Zeroizing<Word>> {
    if !restart {
        let bytes = zeroize::Zeroizing::new(draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?);
        close::retain(state, name, &bytes[..])?;
        return Ok(bytes);
    }
    let mut source = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(state.join(name))?;
    let meta = source.metadata()?;
    if !meta.is_file() || meta.mode() & 0o077 != 0 || meta.nlink() != 1 || meta.len() != 32 {
        return Err("invalid private operator key record".into());
    }
    let mut bytes = zeroize::Zeroizing::new([0; 32]);
    source.read_exact(&mut bytes[..])?;
    Ok(bytes)
}

fn address(raw: &str) -> Result<SocketAddr> {
    let addr: SocketAddr = raw.parse()?;
    let local = match addr.ip() {
        IpAddr::V4(ip) => ip.is_loopback() || ip.is_private(),
        IpAddr::V6(ip) => ip.is_loopback() || ip.is_unique_local(),
    };
    if !local {
        return Err("expected a private or loopback IP address".into());
    }
    Ok(addr)
}

fn bind_address(requested: Option<&str>, previous: Option<&str>) -> Result<Option<SocketAddr>> {
    let Some(previous) = previous else {
        return requested.map(address).transpose();
    };
    match (previous.starts_with("iroh://"), requested) {
        (false, None) => Ok(None),
        (true, Some(value)) => {
            let endpoint = peer::parse(
                previous
                    .split_whitespace()
                    .next()
                    .ok_or("missing retained iroh endpoint")?,
            )?;
            let prior = *endpoint
                .ip_addrs()
                .next()
                .ok_or("missing retained iroh address")?;
            let mut requested = address(value)?;
            if requested.port() == 0 {
                requested.set_port(prior.port());
            }
            if prior.port() == 0 || requested != prior {
                return Err("operator address changed".into());
            }
            Ok(Some(prior))
        }
        _ => Err("operator transport changed".into()),
    }
}
#[cfg(test)]
mod listener_tests {
    use super::*;
    #[test]
    fn restart_preserves_the_signed_service_terms() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let check = |price, capacity, plan, policy| {
            pin_terms(dir.path(), true, price, capacity, plan, policy)
        };
        assert!(check(3, 5, [1; 32], [2; 32]).is_err());
        pin_terms(dir.path(), false, 3, 5, [1; 32], [2; 32])?;
        assert!(check(4, 5, [1; 32], [2; 32]).is_err());
        assert!(check(3, 4, [1; 32], [2; 32]).is_err());
        assert!(check(3, 5, [7; 32], [2; 32]).is_err());
        assert!(check(3, 5, [1; 32], [7; 32]).is_err());
        check(3, 5, [1; 32], [2; 32])
    }

    #[test]
    fn iroh_restart_preserves_separate_keys_and_ephemeral_route() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let receipt = secret(dir.path(), "operator.key", false)?;
        let transport = secret(dir.path(), "operator.iroh", false)?;
        assert!(*receipt != *transport);
        assert!(*receipt == *secret(dir.path(), "operator.key", true)?);
        assert!(*transport == *secret(dir.path(), "operator.iroh", true)?);
        let runtime = peer::runtime()?;
        let first = runtime.block_on(peer::bind(
            "127.0.0.1:0".parse()?,
            Some(*transport),
            super::super::rpc::ALPN,
        ))?;
        let entry = peer::descriptor(&first)?;
        let provider = format!("{entry} key payee");
        let record = Some(provider.as_str());
        let prior = bind_address(Some("127.0.0.1:0"), record)?.unwrap();
        assert_ne!(prior.port(), 0);
        let changed = if prior.port() == 1 {
            "127.0.0.1:2"
        } else {
            "127.0.0.1:1"
        };
        assert!(bind_address(Some(changed), record).is_err());
        runtime.block_on(first.close());
        drop(first);
        let restored = secret(dir.path(), "operator.iroh", true)?;
        let next = runtime.block_on(peer::bind(prior, Some(*restored), super::super::rpc::ALPN))?;
        assert_eq!(peer::descriptor(&next)?, entry);
        runtime.block_on(next.close());
        assert!(bind_address(Some("127.0.0.2:0"), record).is_err());
        assert!(bind_address(None, record).is_err());
        assert!(bind_address(Some("127.0.0.1:0"), Some("/old/unix provider wallet")).is_err());
        Ok(())
    }

    #[test]
    fn operator_requires_private_explicit_addresses() {
        for bad in [
            "0.0.0.0:0",
            "[::]:0",
            "192.0.2.1:1",
            "[2001:db8::1]:1",
            "example.com:80",
        ] {
            assert!(address(bad).is_err());
        }
        for good in ["127.0.0.1:0", "[::1]:0", "10.0.0.2:8000", "[fd00::1]:1234"] {
            assert!(address(good).is_ok());
        }
    }
}
