//! The wallet alone opens the grant, checks the live leaf, verifies each
//! PayWord and publishes credit. This adapter manages the transport and
//! waits for an independent sponsor after settlement.
//!
//! The operator's `deployment.json` names that sponsor in two fields beside
//! the worker terms:
//!
//! * `sponsor_key`: the sponsor fee payer's Ed25519 public key, 64 lowercase
//!   hexadecimal digits (`payword-settlement sponsor --check` prints it).
//!   Every request on a sponsor route must be signed by it.
//! * `sponsor_peer`: the IPv4 address the sponsor connects from. With
//!   `--tailnet` the private listener serves the sponsor routes to that
//!   address and to no other. Loopback callers reach them as well.
//!
//! The [desk](dreggference_lease::sponsor) lists prepared claims and accepts
//! the sponsor's report of a submitted one. A report is a request to look:
//! this adapter runs `inference-tab inspect` on the lease, which reads the
//! lease's nullifier marker and the marker's transaction history from the
//! wallet's own RPC at `confirmed` commitment. The lease is recorded in
//! `settled.signature` only when that history holds an executed worker
//! collection (`paid` or `partial`) whose signature is the reported one.
//! A confirmed bank can still roll back. The sponsor's liveness is the last
//! signed capacity statement the desk accepted, and must follow the last
//! recorded settlement.
use super::*;
use dreggference_lease::sponsor::{transaction_signature, unhex, Desk, Reply, Step};
use dreggference_wire::service_offer::Settlement;
use serde::Deserialize;
use std::{collections::HashSet, io::Read};

pub(super) const POOL_ID: &str = "5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a";

#[derive(Deserialize)]
struct Deployment {
    worker_owner: String,
    unit_price: u64,
    pool_id: String,
    max_ticks: u8,
    sponsor_key: String,
    sponsor_peer: Ipv4Addr,
}

pub struct Backend {
    root: PathBuf,
    binary: PathBuf,
    config: Deployment,
    outstanding: Mutex<HashSet<PathBuf>>,
    pub(super) desk: Desk,
    // One chain read at a time, and only for an authenticated report.
    reading: tokio::sync::Mutex<()>,
}

fn settlement(path: &Path) -> Result<()> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path.join("settled.signature"))?;
    let meta = file.metadata()?;
    private(&meta)?;
    ensure!(meta.is_file() && meta.len() <= 100, "invalid record");
    let mut bytes = Vec::new();
    Read::take(file, 101).read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 == meta.len(), "incomplete record");
    ensure!(bytes.pop() == Some(b'\n'), "missing record terminator");
    ensure!(
        std::str::from_utf8(&bytes).is_ok_and(transaction_signature),
        "invalid settlement record"
    );
    Ok(())
}

/// The signature `inference-tab inspect` reports for an executed worker
/// collection. A refund, an unspent lease and a marker without readable
/// history all yield nothing.
pub(super) fn executed_claim(inspection: &[u8]) -> Option<String> {
    #[derive(Deserialize)]
    struct Status {
        status: String,
        signature: Option<String>,
    }
    let found: Status = serde_json::from_slice(inspection).ok()?;
    matches!(found.status.as_str(), "paid" | "partial")
        .then_some(found.signature)
        .flatten()
        .filter(|s| transaction_signature(s))
}

impl Backend {
    pub fn open(root: PathBuf) -> Result<Self> {
        let config: Deployment = serde_json::from_slice(&fs::read(root.join("deployment.json"))?)?;
        ensure!(
            channel(&config.worker_owner)
                && config.pool_id == POOL_ID
                && config.unit_price == 1
                && TICK_CAPS.contains(&config.max_ticks),
            "wrong deployment"
        );
        private_file(&root.join("owner.prf"), 32)?;
        let key = unhex::<32>(&config.sponsor_key).context("invalid sponsor key")?;
        let desk = Desk::new(root.clone(), key, &config.worker_owner, rand::random())
            .map_err(anyhow::Error::msg)?;
        Ok(Self {
            binary: root
                .parent()
                .context("missing bin path")?
                .join("bin/inference-tab"),
            root,
            config,
            outstanding: Mutex::default(),
            desk,
            reading: tokio::sync::Mutex::new(()),
        })
    }
    pub fn terms(&self) -> Result<super::offer::BankTerms> {
        Ok(super::offer::BankTerms {
            settlement: Settlement::SolanaPool5 { pool: unhex(POOL_ID).context("pool id")?, asset: [0; 32] },
            payee_owner: unhex(&self.config.worker_owner).context("worker_owner")?,
            unit_price: self.config.unit_price.into(),
            max_ticks: self.config.max_ticks.into(),
        })
    }
    pub fn status(&self) -> &'static str {
        let mut pending = self.outstanding.lock().unwrap();
        if pending.iter().any(|dir| settlement(dir).is_err()) {
            return "settlement_pending";
        }
        if !self.desk.live() {
            return "sponsor_waiting";
        }
        pending.clear();
        "ready"
    }
    pub fn sponsor_peer(&self) -> Ipv4Addr {
        self.config.sponsor_peer
    }
    /// One request on a sponsor route, including the chain read a report asks for.
    pub async fn sponsor(
        &self,
        method: &str,
        route: &str,
        signature: Option<&str>,
        body: &[u8],
    ) -> Reply {
        match self.desk.request(method, route, signature, body) {
            Step::Reply(reply) => reply,
            Step::Read { lease, signature } => {
                let _one = self.reading.lock().await;
                let inspection = self.tab("inspect", &lease, &[]).await;
                let executed = inspection.ok().and_then(|out| executed_claim(&out));
                self.desk.observed(&lease, &signature, executed.as_deref())
            }
        }
    }
    async fn tab(&self, action: &str, dir: &Path, input: &[u8]) -> Result<Vec<u8>> {
        let duration = if action == "collect" {
            180 * SEC
        } else {
            45 * SEC
        };
        // The wallet answers admission and delivery with one byte and an
        // inspection with one short JSON object.
        let limit = match action {
            "admit" | "deliver" => 1,
            "inspect" => 1024,
            _ => 0,
        };
        timeout(duration, async {
            let mut child = Command::new(&self.binary)
                .arg(action)
                .arg(dir)
                .stdin(Stdio::piped())
                .stdout(if limit > 0 {
                    Stdio::piped()
                } else {
                    Stdio::null()
                })
                .stderr(Stdio::null())
                .kill_on_drop(true)
                .spawn()?;
            child
                .stdin
                .take()
                .context("missing input")?
                .write_all(input)
                .await?;
            let mut ack = Vec::new();
            if let Some(out) = child.stdout.take() {
                out.take(limit + 1).read_to_end(&mut ack).await?;
                ensure!(ack.len() as u64 <= limit, "oversized wallet reply");
            }
            ensure!(child.wait().await?.success(), "wallet refused");
            Ok(ack)
        })
        .await?
    }
    pub async fn check(&self) -> Result<()> {
        self.tab("check", &self.root, &[]).await?;
        Ok(())
    }
    pub async fn stage(&self, grant: &[u8], staging: &Path) -> Result<(String, u8)> {
        #[derive(Deserialize)]
        struct Request {
            commitment: String,
            max_ticks: String,
        }
        #[derive(Deserialize)]
        struct Grant {
            request: Request,
        }
        let Grant {
            request: Request {
                commitment,
                max_ticks,
            },
        } = serde_json::from_slice(grant)?;
        ensure!(channel(&commitment), "invalid commitment");
        let ticks = max_ticks.parse::<u8>()?;
        ensure!(
            ticks.to_string() == max_ticks
                && TICK_CAPS.contains(&ticks)
                && ticks <= self.config.max_ticks,
            "invalid limit"
        );
        ensure!(
            !self.root.join("leases").join(&commitment).try_exists()?,
            "already admitted"
        );
        let dir = staging.join(&commitment);
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        fs::copy(
            self.root.join("deployment.json"),
            dir.join("deployment.json"),
        )?;
        File::open(dir.join("deployment.json"))?.sync_all()?;
        fs::hard_link(self.root.join("owner.prf"), dir.join("owner.prf"))?;
        ensure!(
            self.tab("admit", &dir, grant).await? == [0],
            "invalid wallet admission"
        );
        Ok((commitment, ticks))
    }
    pub async fn deliver(&self, dir: &Path, voucher: &[u8], tick: u8) -> Result<()> {
        ensure!(
            self.tab("deliver", dir, voucher).await? == [tick],
            "invalid tick"
        );
        Ok(())
    }
    pub async fn collect(&self, dir: &Path) -> Result<()> {
        let package = dir.join("settlement.json");
        if dir.join("earned").try_exists()? && !package.try_exists()? {
            self.tab("collect", dir, &[]).await?;
            ensure!(package.is_file(), "missing settlement");
        }
        if package.try_exists()? {
            ensure!(package.symlink_metadata()?.is_file(), "invalid settlement");
            self.outstanding.lock().unwrap().insert(dir.to_path_buf());
        }
        Ok(())
    }
}
