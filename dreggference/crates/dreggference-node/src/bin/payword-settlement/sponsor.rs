//! `payword-settlement sponsor`: pay the network costs of a worker's
//! verified PayWord collections, one claim at a time.
//!
//! Run beside the Devnet fee payer, outside any web service, with one
//! durable sponsor book (`payword-settlement init`) and a private state
//! directory that survives restarts. The worker host never receives a
//! signing key or the book. This process asks the worker's supervisor for
//! prepared claims over HTTP, signing every request with the fee payer's
//! key (the supervisor pins its public key; see `supervisor/solana.rs` in
//! dreggference-lease for the routes and what each side checks).
//!
//! Before any key signs a transaction the package must be a worker
//! collection in the deployment of its network description ([`Deployment`]) paying the
//! pinned worker owner, never a timeout refund, with the deliveries such a
//! collection carries. The submitter then verifies the proof and the job
//! driver checks memo binding, deployment, genesis, live root and nullifier
//! before the first packet.
//!
//! State directory: `book.json` (the fee book), one `<claim>.package` per
//! accepted claim, `<claim>.confirmed` once its spend is confirmed, and an
//! optional `<claim>.prefix` an operator may add to rescue a root evicted
//! during upload. A claim is named by the SHA-256 of its package. At most one
//! claim is unresolved at a time. Once a package is saved the claim finishes
//! even while the worker host is unreachable, and its report is repeated
//! until the supervisor has read the transaction itself.
//!
//! Capacity: each idle poll states whether this sponsor can take another
//! claim. It cannot once it holds `--max-tabs` claims over its lifetime or
//! fewer than [`RESERVE`] lamports of the book's signature-fee budget remain
//! uncommitted. The supervisor then reports `sponsor_waiting` within a
//! minute, and this process exits.
use super::wire::{self, claim_id, transaction_signature, word, CHALLENGE, CLAIMS, SETTLED};
use dreggference_node::{
    chain::{
        load_keypair_file,
        payword::{Action, Progress, SponsorBook},
        RpcChainClient,
    },
    inference_funding::Deployment,
    paid_service::SettlementPackage,
};
use serde_json::{json, Value};
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{Read, Write},
    num::NonZeroUsize,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    time::Duration,
};

/// Uncommitted signature-fee lamports below which no new claim is taken.
/// A conservative admission threshold, not a rent estimate.
pub const RESERVE: u64 = 800_000;
const PAUSE: Duration = Duration::from_secs(20);

pub const USAGE: &str = "payword-settlement sponsor --worker URL --state DIR --max-tabs N --fee-limit LAMPORTS \
--worker-owner HEX --devnet-payer KEYPAIR [--helius | --rpc-url URL] [--check]
The Solana deployment comes from the network description named by DREGG_NETWORK.";

/// Why a step stopped. `Retry` keeps the same durable attempt for the next
/// pass: the worker host or the chain did not answer. `Stop` ends the process.
#[derive(Debug, PartialEq, Eq)]
pub enum Fault {
    Retry(String),
    Stop(String),
}
type Step<T> = Result<T, Fault>;

fn stop(error: impl ToString) -> Fault {
    Fault::Stop(error.to_string())
}

/// The worker supervisor's sponsor routes.
pub trait Worker {
    /// Prepared claims, stating whether this sponsor can take another.
    fn poll(&self, capacity: bool) -> Step<Vec<String>>;
    fn fetch(&self, claim: &str) -> Step<Vec<u8>>;
    /// Whether the supervisor has now read the claim's transaction itself.
    fn report(&self, claim: &str, signature: &str) -> Step<bool>;
}

/// The signed submission of one saved package with the fee book.
pub trait Submit {
    /// The confirmed consuming transaction and its slot.
    fn settle(&self, package: &Path, book: &Path, prefix: Option<&Path>) -> Step<(String, u64)>;
}

/// Refuse every package but a worker collection for `owner` in
/// `deployment`, before any key is opened.
pub fn validate(
    data: &[u8],
    deployment: &Deployment,
    owner: &[u8; 32],
) -> Result<SettlementPackage, String> {
    let package = SettlementPackage::parse(data)?;
    package
        .job
        .worker_collection(&deployment.pool, &deployment.vk, owner, &package.envelopes)
        .map_err(|e| e.to_string())?;
    Ok(package)
}

fn private(path: &Path, directory: bool) -> Step<()> {
    let meta = path.symlink_metadata().map_err(stop)?;
    let kind = if directory {
        meta.is_dir()
    } else {
        meta.is_file()
    };
    if meta.uid() != unsafe { libc::getuid() } || !kind || meta.mode() & 0o077 != 0 {
        return Err(stop(format!(
            "use private, owned files and directory: {}",
            path.display()
        )));
    }
    Ok(())
}

fn persist(path: &Path, data: &[u8]) -> Step<()> {
    let write = || -> std::io::Result<()> {
        let dir = path.parent().unwrap_or(Path::new("."));
        let mut temp = tempfile::NamedTempFile::new_in(dir)?;
        temp.write_all(data)?;
        temp.as_file().sync_all()?;
        temp.persist(path)?;
        File::open(dir)?.sync_all()
    };
    write().map_err(stop)
}

/// A claim this sponsor accepted: where its package is and, once its spend
/// is confirmed, the consuming signature.
#[derive(Debug, PartialEq, Eq)]
pub struct Retained {
    pub stem: String,
    pub confirmed: Option<String>,
}

/// Every retained claim by name. Packages are named by their hash, and a
/// package an earlier sponsor saved under another 64-digit name is still
/// recognized by its contents.
pub fn inventory(state: &Path) -> Step<BTreeMap<String, Retained>> {
    let mut claims = BTreeMap::new();
    for entry in state.read_dir().map_err(stop)? {
        let path = entry.map_err(stop)?.path();
        if path.extension().and_then(|e| e.to_str()) != Some("package") {
            continue;
        }
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| word(s))
            .ok_or_else(|| stop("invalid sponsored claim name"))?
            .to_owned();
        private(&path, false)?;
        let confirmed = state.join(format!("{stem}.confirmed"));
        let confirmed = match fs::read_to_string(&confirmed) {
            Ok(text) => {
                let signature = text.trim();
                if !transaction_signature(signature) {
                    return Err(stop("bad retained signature"));
                }
                Some(signature.to_owned())
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(stop(e)),
        };
        let id = claim_id(&fs::read(&path).map_err(stop)?);
        claims.insert(id, Retained { stem, confirmed });
    }
    Ok(claims)
}

pub struct Options {
    pub deployment: Deployment,
    pub state: PathBuf,
    pub owner: [u8; 32],
    pub max_tabs: usize,
    pub fee_limit: u64,
    pub check: bool,
}

/// One pass. Returns whether to continue after a pause.
pub fn step(o: &Options, worker: &impl Worker, chain: &impl Submit) -> Step<bool> {
    let book_path = o.state.join("book.json");
    private(&book_path, false)?;
    let book = SponsorBook::read(&book_path).map_err(stop)?;
    if book.budget() > o.fee_limit {
        return Err(stop("book budget above configured ceiling"));
    }
    let remaining = book
        .budget()
        .saturating_sub(book.committed() + book.cleanup_reserve());
    let jobs = inventory(&o.state)?;
    let pending: Vec<&String> = jobs
        .iter()
        .filter(|(_, job)| job.confirmed.is_none())
        .map(|(id, _)| id)
        .collect();
    if pending.len() > 1 {
        return Err(stop("more than one unresolved sponsor job"));
    }
    let capacity =
        pending.is_empty() && jobs.len() < o.max_tabs && remaining >= RESERVE && !o.check;
    // A saved claim is self-contained. Worker downtime must not consume
    // its remaining settlement window. A lost report is repeated once
    // the worker answers again.
    let queue = if pending.is_empty() || o.check {
        worker.poll(capacity)?
    } else {
        vec![]
    };
    if queue.iter().any(|id| !word(id)) {
        return Err(stop("bad worker queue"));
    }
    if o.check {
        println!(
            "{} retained claims, {} unresolved, {} awaiting delivery, {remaining} uncharged signature lamports",
            jobs.len(),
            pending.len(),
            queue.len()
        );
        return Ok(false);
    }
    // Repeat the report of a confirmed claim the supervisor still lists,
    // without settling again.
    for id in &queue {
        if let Some(signature) = jobs.get(id).and_then(|job| job.confirmed.as_deref()) {
            worker.report(id, signature)?;
        }
    }
    let fresh = queue.iter().find(|id| !jobs.contains_key(*id));
    let (id, stem) = match (pending.first(), fresh) {
        (Some(id), _) => ((*id).clone(), jobs[*id].stem.clone()),
        (None, _) if !capacity => {
            println!("No further sponsor capacity. Readiness will expire.");
            return Ok(false);
        }
        (None, None) => return Ok(true),
        (None, Some(id)) => (id.clone(), id.clone()),
    };
    let package = o.state.join(format!("{stem}.package"));
    if pending.is_empty() {
        let data = worker.fetch(&id)?;
        if claim_id(&data) != id {
            return Err(stop("worker served a package under another name"));
        }
        validate(&data, &o.deployment, &o.owner).map_err(stop)?;
        persist(&package, &data)?;
    } else {
        validate(&fs::read(&package).map_err(stop)?, &o.deployment, &o.owner).map_err(stop)?;
    }
    // Keep one package and book for every retry, including an interrupted
    // consume. A fresh public prefix can rescue a root evicted during upload.
    let prefix = o.state.join(format!("{stem}.prefix"));
    let prefix = prefix.exists().then_some(prefix.as_path());
    let (signature, slot) = chain.settle(&package, &book_path, prefix)?;
    if !transaction_signature(&signature) {
        return Err(stop("expected a confirmed spend signature"));
    }
    persist(
        &o.state.join(format!("{stem}.confirmed")),
        format!("{signature}\n").as_bytes(),
    )?;
    println!("Confirmed worker collection {signature} in slot {slot}");
    worker.report(&id, &signature)?;
    Ok(true)
}

/// The supervisor's routes over HTTP, each request signed by the fee payer.
pub struct Http {
    pub base: String,
    pub agent: ureq::Agent,
    pub key: Keypair,
    pub owner: String,
}

impl Http {
    pub fn new(base: &str, key: Keypair, owner: [u8; 32]) -> Result<Self, String> {
        let base = base.trim_end_matches('/');
        if !base.starts_with("http://") && !base.starts_with("https://") {
            return Err("expected an http(s) worker URL".into());
        }
        Ok(Self {
            base: base.into(),
            agent: ureq::AgentBuilder::new()
                .timeout_connect(Duration::from_secs(12))
                .timeout(Duration::from_secs(90))
                .redirects(0)
                .build(),
            key,
            owner: wire::hex(&owner),
        })
    }

    fn read(&self, response: Result<ureq::Response, ureq::Error>) -> Step<Vec<u8>> {
        match response {
            Ok(r) => {
                let mut body = Vec::new();
                r.into_reader()
                    .take(wire::PACKAGE_LIMIT as u64 + 1)
                    .read_to_end(&mut body)
                    .map_err(|e| Fault::Retry(e.to_string()))?;
                if body.len() > wire::PACKAGE_LIMIT {
                    return Err(stop("oversized worker reply"));
                }
                Ok(body)
            }
            // The supervisor refuses this key or this address. Waiting
            // would only repeat the refusal.
            Err(ureq::Error::Status(code @ (401 | 403), _)) => Err(stop(format!(
                "worker refused the sponsor (HTTP {code}); check sponsor_key and sponsor_peer"
            ))),
            Err(ureq::Error::Status(code, _)) => Err(Fault::Retry(format!("worker HTTP {code}"))),
            Err(ureq::Error::Transport(e)) => Err(Fault::Retry(format!("worker {:?}", e.kind()))),
        }
    }

    fn signed(&self, route: &str, mut fields: Value) -> Step<Vec<u8>> {
        let challenge = self.read(self.agent.get(&format!("{}{CHALLENGE}", self.base)).call())?;
        let nonce = serde_json::from_slice::<Value>(&challenge)
            .ok()
            .and_then(|v| v["nonce"].as_str().filter(|n| word(n)).map(str::to_owned))
            .ok_or_else(|| stop("invalid worker challenge"))?;
        fields["nonce"] = json!(nonce);
        fields["worker_owner"] = json!(self.owner);
        let body = fields.to_string().into_bytes();
        let signature = self.key.sign_message(&wire::signing_bytes(route, &body));
        let request = self
            .agent
            .post(&format!("{}{route}", self.base))
            .set("Content-Type", "application/json")
            .set(wire::SIGNATURE_HEADER, &wire::hex(signature.as_ref()));
        self.read(request.send_bytes(&body))
    }

    fn json(&self, route: &str, fields: Value) -> Step<Value> {
        serde_json::from_slice(&self.signed(route, fields)?).map_err(|_| stop("invalid worker reply"))
    }
}

impl Worker for Http {
    fn poll(&self, capacity: bool) -> Step<Vec<String>> {
        let reply = self.json(CLAIMS, json!({"capacity":capacity,"fetch":null}))?;
        serde_json::from_value(reply["pending"].clone()).map_err(|_| stop("invalid worker queue"))
    }
    fn fetch(&self, claim: &str) -> Step<Vec<u8>> {
        self.signed(CLAIMS, json!({"capacity":false,"fetch":claim}))
    }
    fn report(&self, claim: &str, signature: &str) -> Step<bool> {
        let reply = self.json(SETTLED, json!({"claim":claim,"signature":signature}))?;
        reply["settled"]
            .as_bool()
            .ok_or_else(|| stop("invalid worker reply"))
    }
}

/// The real submission: verify the saved proof, then drive the job with the
/// book until its consuming transaction is confirmed.
pub struct Rpc {
    pub client: RpcChainClient,
    pub payer: Keypair,
}

impl Submit for Rpc {
    fn settle(&self, package: &Path, book: &Path, prefix: Option<&Path>) -> Step<(String, u64)> {
        let mut job = SettlementPackage::load(package).map_err(stop)?.job;
        job.verify().map_err(stop)?;
        if let Some(prefix) = prefix {
            job.attach_prefix(super::read_prefix(prefix).map_err(stop)?);
        }
        let polls = NonZeroUsize::new(1000).unwrap();
        let mut client = self.client.clone();
        let progress = job
            .run_until(&mut client, &self.payer, book, Action::Settle, polls, None, |p| {
                eprintln!("{p:?}")
            })
            .map_err(|e| Fault::Retry(e.to_string()))?;
        match progress {
            Progress::Confirmed { signature, slot } => Ok((signature, slot)),
            other => Err(Fault::Retry(format!("{other:?}"))),
        }
    }
}

pub fn main(args: &[String]) -> Result<(), String> {
    let (mut worker, mut state, mut max_tabs, mut fee_limit) = (None, None, None, None);
    let (mut owner, mut payer, mut rpc) = (None, None, None);
    let (mut helius, mut check) = (false, false);
    let mut args = args.iter();
    while let Some(flag) = args.next() {
        let mut value = || args.next().cloned().ok_or(USAGE);
        match flag.as_str() {
            "--worker" => worker = Some(value()?),
            "--state" => state = Some(PathBuf::from(value()?)),
            "--max-tabs" => max_tabs = Some(value()?.parse::<usize>().map_err(|_| USAGE)?),
            "--fee-limit" => fee_limit = Some(value()?.parse::<u64>().map_err(|_| USAGE)?),
            "--worker-owner" => owner = Some(value()?),
            "--devnet-payer" => payer = Some(PathBuf::from(value()?)),
            "--rpc-url" => rpc = Some(value()?),
            "--helius" => helius = true,
            "--check" => check = true,
            _ => return Err(USAGE.into()),
        }
    }
    let (Some(worker), Some(state), Some(max_tabs), Some(fee_limit), Some(owner), Some(payer)) =
        (worker, state, max_tabs, fee_limit, owner, payer)
    else {
        return Err(USAGE.into());
    };
    if helius && rpc.is_some() {
        return Err(USAGE.into());
    }
    let owner = wire::unhex::<32>(&owner)
        .filter(|o| *o != [0; 32])
        .ok_or("bad owner pin")?;
    if !(1..=32).contains(&max_tabs)
        || !(RESERVE..=max_tabs as u64 * RESERVE).contains(&fee_limit)
    {
        return Err("invalid lifetime tab or signature-fee ceiling".into());
    }
    unsafe {
        libc::umask(0o077);
        let none = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        if libc::setrlimit(libc::RLIMIT_CORE, &none) != 0 {
            return Err("cannot disable core dumps".into());
        }
    }
    let fault = |f: Fault| match f {
        Fault::Retry(m) | Fault::Stop(m) => m,
    };
    private(&state, true).map_err(fault)?;
    private(&payer, false).map_err(fault)?;
    let key = load_keypair_file(&payer).map_err(|e| e.to_string())?;
    println!("Fee payer key {}", wire::hex(&key.pubkey().to_bytes()));
    let lock = File::options()
        .create(true)
        .append(true)
        .open(state.join("sponsor.lock"))
        .map_err(|e| e.to_string())?;
    lock.try_lock().map_err(|_| "sponsor already running")?;
    let deployment = Deployment::from_env()?;
    let url = if helius {
        dreggference_node::helius::helius_endpoint()?
    } else {
        rpc.unwrap_or_else(|| deployment.rpc.clone())
    };
    let chain = Rpc {
        client: RpcChainClient::new(url).map_err(|_| "invalid RPC endpoint")?,
        payer: key.insecure_clone(),
    };
    let worker = Http::new(&worker, key, owner)?;
    let options = Options {
        deployment,
        state,
        owner,
        max_tabs,
        fee_limit,
        check,
    };
    loop {
        match step(&options, &worker, &chain) {
            Ok(true) => {}
            Ok(false) => return Ok(()),
            Err(Fault::Retry(m)) if !options.check => {
                println!("Waiting for transport or settlement recovery ({m})")
            }
            Err(f) => return Err(fault(f)),
        }
        std::thread::sleep(PAUSE);
    }
}

#[cfg(test)]
#[path = "sponsor_tests.rs"]
mod tests;
