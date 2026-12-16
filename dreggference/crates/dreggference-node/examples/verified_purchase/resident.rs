//! Serial operator in a private local workshop. Only the ordered host publishes
//! funding checkpoints under the configured ledger root. A socket peer names
//! that record but never chooses the authority for it.
use super::{
    close, codec, directory, frontier, remote,
    transport::{connect, recv, send},
    LiveLease, PaidModel, PaidWorker, ReceiptPqKey, ReservationRequest, Result, SessionChallenge,
    QUOTE,
};
use dreggference_node::paid_service::session::{SessionResponse, VerifiedSession};
use dreggference_sdk::dreggfi_router::{
    draw_os_bytes, ledger::MAX_LEDGER_BYTES, ChainShieldedPool,
};
use std::{
    fs,
    io::Read,
    os::unix::{
        fs::DirBuilderExt,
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

struct Provider {
    model: PaidModel,
    plan: Word,
    state: PathBuf,
    ledger: PathBuf,
    key: ReceiptPqKey,
    seed: zeroize::Zeroizing<Word>,
    price: u64,
    capacity: u32,
    holds: super::capacity::Capacity,
    drop_once: bool,
    drop_payment: bool,
}

impl Provider {
    fn connection(&mut self, stream: &mut UnixStream) -> Result<bool> {
        stream.set_read_timeout(Some(Duration::from_secs(60)))?;
        stream.set_write_timeout(Some(Duration::from_secs(1800)))?;
        let (tag, bytes) = recv(stream, ReservationRequest::MAX_LEN + 141)?;
        if tag == 1 && !self.holds.available() {
            self.holds.reconcile(&self.ledger)?;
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
        let dir = self.ledger.join(name(std::str::from_utf8(id)?)?);
        let r = ReservationRequest::from_bytes(body)?;
        if r.plan.request.model_plan != self.plan {
            return Err("different registered plan".into());
        }
        let acceptance = directory::accepted(&r, &self.key, self.price, self.capacity)?;
        let mut pin = [0; 32];
        let mut source = fs::File::open(dir.join("funded.pin"))?;
        source.read_exact(&mut pin)?;
        if source.read(&mut [0])? != 0 {
            return Err("invalid ledger head".into());
        }
        let mut ledger = Vec::new();
        fs::File::open(dir.join("funded.bin"))?
            .take(MAX_LEDGER_BYTES as u64 + 1)
            .read_to_end(&mut ledger)?;
        let pool = ChainShieldedPool::reopen_ledger(&ledger, pin)?;
        let (o, terms) = codec::read_opening(
            &dir,
            r.terms.max_ticks,
            r.terms.unit_price,
            r.terms.expiry_slot,
        )?;
        if terms != r.terms
            || o.root != pool.current_root()
            || dir.join("timeout-claim.bin").try_exists()?
            || dir.join("exit/claim.bin").try_exists()?
        {
            return Err("wrong or closed funding".into());
        }
        super::check_head(pin, &pool, o.index.into(), terms, o.secret, o.salt)?;
        let lease = LiveLease::admit_local(
            &pool,
            o.scope,
            QUOTE,
            o.index.into(),
            terms,
            o.secret,
            o.salt,
            20,
        )?;
        let challenge = SessionChallenge::from_wire(&bytes[..40], &r, &acceptance, &lease, 20, 20)?;
        send(stream, START, challenge.answer(&self.key)?.to_bytes())?;
        super::access::authorize(stream, &r, challenge.digest())?;
        self.holds.activate(&r)?;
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
        let job_digest =
            dreggference_wire::receipt::sha256(&[b"registered-resident-job/v1", &pin, body, &job]);
        let journal = frontier::reopen(
            &file,
            &lease,
            terms.payee_owner_root,
            self.price,
            job_digest,
        )?;
        let mut worker = PaidWorker::open(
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
        send(stream, PROMPT, &[])?;
        stream.set_read_timeout(Some(Duration::from_secs(1800)))?;
        let start = Instant::now();
        let mut interrupted = false;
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
        if interrupted {
            return Ok(false);
        }
        outcome?;
        Ok(true)
    }
}

pub fn run(args: &[String]) -> Result<()> {
    let [_, model, state, root, price, capacity, jobs] = args else {
        return Err(
            "usage: --operator MODEL NEW_OPERATOR_DIR TRUSTED_LEDGER_ROOT PRICE CAPACITY JOBS"
                .into(),
        );
    };
    let state = PathBuf::from(state);
    let ledger = fs::canonicalize(root)?;
    let (price, capacity, jobs) = (
        price.parse::<u64>()?,
        capacity.parse::<u32>()?,
        jobs.parse::<usize>()?,
    );
    if price == 0 || !(1..=16).contains(&capacity) || jobs == 0 {
        return Err("invalid operator limits".into());
    }
    let restart = args[0] == "--resume-operator";
    if !restart {
        fs::DirBuilder::new().mode(0o700).create(&state)?;
    }
    let _owner = close::lock(&state)?;
    let seed: zeroize::Zeroizing<Word> = if restart {
        let mut seed = zeroize::Zeroizing::new([0; 32]);
        let mut source = fs::File::open(state.join("operator.key"))?;
        if source.metadata()?.len() != 32 {
            return Err("invalid operator key record".into());
        }
        source.read_exact(&mut seed[..])?;
        seed
    } else {
        fs::create_dir(state.join("jobs"))?;
        let seed = zeroize::Zeroizing::new(draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?);
        close::retain(&state, "operator.key", &seed[..])?;
        seed
    };
    let key = ReceiptPqKey::from_xi(&seed);
    let model = PaidModel::load(Path::new(model))?;
    let plan = model.verifier()?.plan_digest();
    let socket = fs::canonicalize(&state)?.join("service.sock");

    let entry = format!(
        "{} {} {}\n",
        socket.display(),
        bs58::encode(key.pk_hash()).into_string(),
        bs58::encode(super::escrow::worker_root()?).into_string()
    );
    if restart {
        use std::os::unix::fs::FileTypeExt;
        if fs::read(state.join("provider"))? != entry.as_bytes() {
            return Err("operator endpoint or identity changed".into());
        }
        if socket.try_exists()? {
            if !socket.symlink_metadata()?.file_type().is_socket() {
                return Err("expected stale operator socket".into());
            }
            fs::remove_file(&socket)?;
        }
    }
    let listener = UnixListener::bind(&socket)?;
    if !restart {
        close::retain(&state, "provider", entry.as_bytes())?;
    }
    let holds = super::capacity::Capacity::open(&state, key.pk_hash(), restart)?;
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
    let mut done = 0;
    for connection in listener.incoming() {
        let mut stream = connection?;
        match provider.connection(&mut stream) {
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
