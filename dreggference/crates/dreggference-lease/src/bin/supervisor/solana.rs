//! The wallet alone opens the grant, checks the live leaf, verifies each
//! PayWord and publishes credit. This adapter manages the transport and
//! waits for an independent sponsor after settlement.
use super::*;
use serde::Deserialize;
use std::{collections::HashSet, io::Read};

const POOL: &str = "BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc";
pub(super) const POOL_ID: &str = "5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a";

#[derive(Deserialize)]
struct Deployment {
    worker_owner: String,
    unit_price: u64,
    pool_id: String,
    max_ticks: u8,
}

pub struct Backend {
    root: PathBuf,
    binary: PathBuf,
    config: Deployment,
    outstanding: Mutex<HashSet<PathBuf>>,
}

fn record(path: &Path) -> Result<(Vec<u8>, SystemTime)> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    let meta = file.metadata()?;
    private(&meta)?;
    ensure!(meta.is_file() && meta.len() <= 100, "invalid record");
    let mut bytes = Vec::new();
    Read::take(file, 101).read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 == meta.len(), "incomplete record");
    ensure!(bytes.pop() == Some(b'\n'), "missing record terminator");
    Ok((bytes, meta.modified()?))
}

fn settlement(path: &Path) -> Result<SystemTime> {
    let (receipt, observed) = record(&path.join("settled.signature"))?;
    ensure!(
        (80..=88).contains(&receipt.len())
            && receipt
                .iter()
                .all(|c| b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".contains(c)),
        "invalid sponsor receipt"
    );
    Ok(observed)
}

fn heartbeat(path: &Path, latest: SystemTime) -> Result<()> {
    let (stamp, mtime) = record(&path.join("sponsor.ready"))?;
    ensure!(
        mtime > latest && stamp.len() == 10 && stamp.iter().all(u8::is_ascii_digit),
        "invalid sponsor record"
    );
    let timestamp = std::str::from_utf8(&stamp)?.parse::<u64>()?;
    ensure!(
        now().checked_sub(timestamp).is_some_and(|s| s < 60),
        "stale sponsor heartbeat"
    );
    Ok(())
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
        Ok(Self {
            binary: root
                .parent()
                .context("missing bin path")?
                .join("bin/inference-tab"),
            root,
            config,
            outstanding: Mutex::default(),
        })
    }
    pub fn fields(&self) -> Value {
        json!({"worker_owner":self.config.worker_owner,"unit_price":self.config.unit_price.to_string(),
            "max_ticks":self.config.max_ticks,"ticks_per_token":TICKS_PER_TOKEN,
            "asset":hex::encode([0u8;32]),"network":"solana-devnet","pool":POOL,
            "endpoint":"wss://fi-demo.dregg.pro/bonsai"})
    }
    pub fn status(&self) -> &'static str {
        let mut pending = self.outstanding.lock().unwrap();
        let mut latest = UNIX_EPOCH;
        for dir in pending.iter() {
            let Ok(time) = settlement(dir) else {
                return "settlement_pending";
            };
            latest = latest.max(time);
        }
        if heartbeat(&self.root, latest).is_err() {
            return "sponsor_waiting";
        }
        pending.clear();
        "ready"
    }
    async fn tab(&self, action: &str, dir: &Path, input: &[u8]) -> Result<Vec<u8>> {
        let duration = if action == "collect" {
            180 * SEC
        } else {
            45 * SEC
        };
        timeout(duration, async {
            let mut child = Command::new(&self.binary)
                .arg(action)
                .arg(dir)
                .stdin(Stdio::piped())
                .stdout(if matches!(action, "admit" | "deliver") {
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
                out.take(2).read_to_end(&mut ack).await?;
                ensure!(ack.len() <= 1, "oversized wallet acknowledgement");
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
