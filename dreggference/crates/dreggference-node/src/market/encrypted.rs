//! Durable one-token local purchase. The order directory is the idempotency
//! key. Helpers may fail after publishing a checkpoint, so recover from the
//! checkpoint and ordered ledger, never from stderr or a process ID.
#[path = "private_prompt.rs"]
mod prompt;
use dreggference_sdk::dreggfi_router::{draw_os_bytes, local_market::LocalMarket};
use std::{
    env,
    fs::{self, File},
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn exact<const N: usize>(path: &Path) -> Result<[u8; N]> {
    let mut f = File::open(path)?;
    let mut data = [0; N];
    f.read_exact(&mut data)?;
    if f.read(&mut [0])? != 0 {
        return Err(format!("trailing data in {}", path.display()).into());
    }
    Ok(data)
}
fn private(path: &Path) -> Result<()> {
    let m = path.symlink_metadata()?;
    // SAFETY: geteuid takes no arguments.
    if !m.is_dir() || m.uid() != unsafe { libc::geteuid() } || m.permissions().mode() & 0o077 != 0 {
        return Err("order must be a private directory".into());
    }
    Ok(())
}
fn create(path: &Path) -> Result<()> {
    fs::DirBuilder::new().mode(0o700).create(path)?;
    File::open(path.parent().ok_or("invalid order path")?)?.sync_all()?;
    Ok(())
}
fn program(name: &str) -> Result<PathBuf> {
    let path = PathBuf::from(env::var_os(name).ok_or_else(|| format!("missing {name}"))?)
        .canonicalize()?;
    if !path.is_file() || path.metadata()?.permissions().mode() & 0o111 == 0 {
        return Err(format!("expected executable {name}").into());
    }
    Ok(path)
}

// Never keep the order locked forever waiting for a dead helper. Keep
// stdout off the heap until the process exits, and limit proof/ACK reads.
pub(super) trait Bounded {
    fn bounded(&mut self, max: usize) -> std::io::Result<std::process::Output> {
        self.bounded_for(max, 600)
    }
    fn bounded_for(&mut self, max: usize, seconds: u64) -> std::io::Result<std::process::Output>;
}
impl Bounded for Command {
    fn bounded_for(&mut self, max: usize, seconds: u64) -> std::io::Result<std::process::Output> {
        use std::io::{Error, Seek};
        use std::time::{Duration, Instant};
        let mut file = tempfile::tempfile()?;
        use std::os::unix::process::CommandExt;
        let mut child = self.process_group(0).stdout(file.try_clone()?).spawn()?;
        let start = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if start.elapsed() > Duration::from_secs(seconds) || file.metadata()?.len() > max as u64
            {
                // All helper commands lead a fresh process group. The child
                // has not been reaped, so its PID cannot have been reused.
                unsafe {
                    libc::kill(-(child.id() as i32), libc::SIGKILL);
                }
                child.wait()?;
                return Err(Error::other("helper deadline or output limit exceeded"));
            }
            std::thread::sleep(Duration::from_millis(20));
        };
        file.rewind()?;
        let mut stdout = Vec::new();
        file.take(max as u64 + 1).read_to_end(&mut stdout)?;
        if stdout.len() > max {
            return Err(Error::other("oversized helper output"));
        }
        Ok(std::process::Output {
            status,
            stdout,
            stderr: Vec::new(),
        })
    }
}

struct Order {
    root: PathBuf,
    remote: bool,
    controller: PathBuf,
    buyer: PathBuf,
    wallet: Option<PathBuf>,
    compact: bool,
    retaining: bool,
    worker: Option<PathBuf>,
    model: PathBuf,
    sketches: PathBuf,
    tag: Option<String>,
}
// A private checkpoint remembers an observed wallet terminal. It grants
// nothing on its own. Require the same first spend on the ordered ledger.
fn settled_pin(dir: &Path, terminal: &[u8]) -> Result<[u8; 32]> {
    Ok(dreggference_wire::receipt::sha256(&[
        b"private-order/settled/v1",
        terminal,
        &exact::<72>(&dir.join("pin"))?,
        &fs::read(dir.join("state"))?,
        &exact::<108>(&dir.join("buyer/authorized"))?,
    ]))
}
fn retain(dir: &Path, name: &str, data: &[u8]) -> Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(data)?;
    tmp.as_file().sync_all()?;
    tmp.persist_noclobber(dir.join(name))?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

struct Lease {
    dir: PathBuf,
    worker: u8,
    ticks: u8,
    leaf: [u8; 32],
    evidence: PathBuf,
    settled: bool,
}
impl Order {
    fn command(&self, bin: &Path) -> Command {
        let mut cmd = Command::new(bin);
        if bin != self.controller {
            cmd.env_remove("DREGG_R1_PROVIDER")
                .env_remove("DREGG_R1_IDENTITY");
        }
        for key in [
            "DREGG_LOCAL_BUYER",
            "DREGG_LOCAL_WORKER",
            "DREGG_EXIT_PIN",
            "DREGG_PREFIX_JOB",
            "BUYER_RESULT_PIN",
            "POOL5_PURCHASE",
            "DREGG_BUYER_REQUEST",
            "DREGG_BUYER_TAG",
        ] {
            cmd.env_remove(key);
        }
        if let Some(tag) = &self.tag {
            if self.wallet.as_deref() != Some(bin) {
                cmd.env("DREGG_BUYER_TAG", tag)
                    .env("DREGG_BUYER_REQUEST", self.root.join("request.bin"));
            }
        }
        if let Some(worker) = &self.worker {
            cmd.env("DPW_LIVE_WORKER_BIN", worker);
        }
        cmd.current_dir(&self.root)
            .env("DREGG_R1_RETAIN", if self.retaining { "1" } else { "0" })
            .env("DREGG_MANAGED_ORDER", "1")
            .env("DREGG_MARKET_ROOT", self.root.join("market"))
            .env("PRIVATE_BUYER", &self.buyer)
            .env("DREGG_BONSAI_2B_GGUF", &self.model)
            .env("PRIVATE_SKETCH_DIR", &self.sketches)
            .stdin(Stdio::null())
            .stdout(Stdio::null());
        cmd
    }

    fn roster(&self) -> Result<Option<[u8; 32]>> {
        let Some(path) = env::var_os("DREGG_TENDER_DIR") else {
            return Ok(None);
        };
        let dir = PathBuf::from(path);
        private(&dir)?;
        if !dir.is_absolute() {
            return Err("absolute signer directory required".into());
        }
        if let Some(wallet) = crate::market::escrow::operator_wallet::configure()? {
            return Ok(Some(dreggference_wire::receipt::sha256(&[
                b"private-order/roster-with-wallet/v1",
                &exact::<89>(&dir.join("43.pin"))?,
                &exact::<89>(&dir.join("45.pin"))?,
                &wallet,
            ])));
        }
        Ok(Some(dreggference_wire::receipt::sha256(&[
            b"private-order/roster/v1",
            &exact::<89>(&dir.join("43.pin"))?,
            &exact::<89>(&dir.join("45.pin"))?,
        ])))
    }

    fn start(&self, prior: Option<&Lease>) -> Result<Lease> {
        let dir = self.root.join(if prior.is_some() {
            "replacement"
        } else {
            "initial"
        });
        if !dir.try_exists()? {
            if self.remote && (prior.is_some() || env::var_os("DREGG_R1_PROVIDER").is_none()) {
                return Err("remote order requires the pinned primary, no local fallback".into());
            }
            // A directory is a durable start intent. Never launch a second
            // funding attempt when the first outcome is still ambiguous.
            if self.root.join("complete.json").try_exists()? {
                return Err("missing lease in completed order".into());
            }
            create(&dir)?;
            if let Some(roster) = self.roster()? {
                retain(&dir, "roster.pin", &roster)?;
            }
            let mut cmd = self.command(&self.controller);
            cmd.current_dir(&dir).env("DREGG_EXIT_PIN", dir.join("pin"));
            if self.worker.is_none() && !self.remote {
                cmd.env("DPW_LIVE_WORKER_BIN", program("DPW_LIVE_WORKER_BIN")?);
            }
            if let Some(p) = prior {
                cmd.arg("suffix")
                    .env("DREGG_PREFIX_JOB", p.dir.join("buyer"))
                    .stdin(File::open(p.dir.join("pin"))?);
            } else {
                cmd.arg("managed");
            }
            let status = cmd.bounded(0)?.status;
            if !status.success() && !dir.join("buyer/result.bin").try_exists()? {
                return Err(
                    format!("lease stopped ({status}); retaining {}", dir.display()).into(),
                );
            }
        }
        private(&dir)?;
        let roster = dir.join("roster.pin");
        let saved = if roster.try_exists()? {
            Some(exact::<32>(&roster)?)
        } else {
            None
        };
        if saved != self.roster()? {
            return Err("operator roster changed".into());
        }
        if self.remote {
            let worker = dir.join("worker");
            if exact::<89>(&worker.join("remote.pin"))?
                != exact::<89>(&worker.join("operator.pin"))?
            {
                return Err("remote operator changed".into());
            }
            // A synchronized buyer voucher is not an operator ACK. Let the
            // cold operator claim independently. A later buyer can discover
            // that first spend without the provider's private wallet files.
            if !dir.join("settled.pin").try_exists()?
                && (!dir.join("state").try_exists()? || !worker.join("claim.bin").try_exists()?)
            {
                let reply = self
                    .command(&self.controller)
                    .current_dir(&dir)
                    .arg("reconcile-final")
                    .bounded(32)?;
                if !reply.status.success() {
                    return Err("remote final delivery is unconfirmed".into());
                }
                if reply.stdout.len() != 32 {
                    return Err("awaiting independent R1 operator collection".into());
                }
                retain(&dir, "settled.pin", &settled_pin(&dir, &reply.stdout)?)?;
            }
        }
        if self.compact
            && !dir.join("state").try_exists()?
            && dir.join("buyer/authorized").try_exists()?
        {
            // The R1 grant and exact terminal authorization can outlive the
            // local summary. Recover from them before considering redelivery.
            let _status = self
                .command(&self.controller)
                .current_dir(&dir)
                .arg("restore-summary")
                .bounded(0)?
                .status;
        }
        if !dir.join("state").try_exists()? {
            // The controller may have died after publication, on either
            // side of voucher delivery. Never turn an answer alone into pay.
            let buyer = dir.join("buyer");
            if !buyer.join("authorized").try_exists()?
                || !buyer.join("result.bin").try_exists()?
                || !self
                    .command(&self.controller)
                    .current_dir(&dir)
                    .arg("reconcile-final")
                    .bounded(0)?
                    .status
                    .success()
            {
                return Err(format!(
                    "no confirmed lease checkpoint in {}, refusing another debit",
                    dir.display()
                )
                .into());
            }
        }
        let mut record = File::open(dir.join("state"))?;
        let mut state = [0; 34];
        record.read_exact(&mut state)?;
        if let Some(expected) = &self.tag {
            let mut tag = [0; 64];
            record.read_exact(&mut tag)?;
            if tag != expected.as_bytes() {
                return Err("lease belongs to another private request".into());
            }
        }
        if record.read(&mut [0])? != 0 {
            return Err("unexpected lease state length".into());
        }
        let (worker, ticks) = (state[0], state[1]);
        let leaf = state[2..].try_into()?;
        let pin = exact::<72>(&dir.join("pin"))?;
        let base = prior.map_or(0, |p| p.ticks);
        if !matches!(worker, 43 | 45)
            || (prior.is_none() && worker != 43)
            || !(1..=4).contains(&ticks)
            || base + ticks > 4
            || pin[64..] != (u64::from(ticks) * 2).to_le_bytes()
        {
            return Err("unexpected lease state".into());
        }
        let mut settled = dir.join("settled.pin").try_exists()?;
        let evidence = if self.compact || dir.join("buyer/claim.pin").try_exists()? {
            dir.join("buyer")
        } else {
            dir.join("worker")
        };
        if pin[..32] != exact::<32>(&evidence.join("claim.pin"))? {
            return Err("wrong funding pin".into());
        }
        if let Some(p) = prior {
            let status = self
                .command(&self.controller)
                .arg("audit")
                .arg(&evidence)
                .env("DREGG_PREFIX_JOB", p.dir.join("buyer"))
                .stdin(File::open(p.dir.join("pin"))?)
                .bounded(0)?
                .status;
            if !status.success() {
                return Err("successor authorization failed".into());
            }
        }
        if self.compact {
            // A compact operator can have committed without returning its
            // receipt. Authenticate the buyer grant even for a live lease.
            let receipt = self
                .command(&self.controller)
                .arg("confirm")
                .arg(&evidence)
                .stdin(File::open(dir.join("pin"))?)
                .bounded(32)?;
            if !receipt.status.success() {
                return Err("operator payout confirmation failed".into());
            }
            match receipt.stdout.len() {
                0 if !settled && !self.root.join("complete.json").try_exists()? => (),
                32 => {
                    let digest = settled_pin(&dir, &receipt.stdout)?;
                    if settled {
                        if exact::<32>(&dir.join("settled.pin"))? != digest {
                            return Err("operator payout differs from retained terminal".into());
                        }
                    } else {
                        retain(&dir, "settled.pin", &digest)?;
                        settled = true;
                    }
                }
                _ => return Err("missing or invalid operator payout receipt".into()),
            }
        } else if settled {
            let ledger = LocalMarket::open(&self.root.join("market"))?;
            let terminal = ledger
                .first_spend(pin[32..64].try_into()?)?
                .ok_or("missing accepted payment")?;
            if settled_pin(&dir, &terminal)? != exact::<32>(&dir.join("settled.pin"))? {
                return Err("payment differs from retained terminal".into());
            }
        } else {
            let permit = exact::<33>(&dir.join("worker/credit"))?;
            if permit[..32] != state[2..]
                || (permit[32] != ticks
                    && !(prior.is_some()
                        && permit[32] == 4
                        && base + ticks == 4
                        && evidence == dir.join("worker")))
                || exact::<108>(&dir.join("buyer/authorized"))?
                    != exact::<108>(&dir.join("worker/earned"))?
            {
                return Err("lease and durable payment records disagree".into());
            }
        }
        Ok(Lease {
            dir,
            worker,
            ticks,
            leaf,
            evidence,
            settled,
        })
    }

    fn settle(&self, lease: &Lease) -> Result<()> {
        if lease.settled && !self.retaining {
            return Ok(());
        }
        // The wallet recovers an existing terminal by nullifier after a lost
        // acknowledgement. Never issue a fresh channel to repair an exit.
        let pin = exact::<72>(&lease.dir.join("pin"))?;
        let worker = lease.dir.join("worker");
        let claim = worker.join("claim.bin");
        if !lease.settled && !claim.try_exists()? {
            if self.remote {
                return Err("missing R1 provider proof".into());
            }
            let proof = self
                .command(&self.controller)
                .arg("prove")
                .arg(&worker)
                .env("DREGG_LOCAL_WORKER", lease.worker.to_string())
                .bounded(16 << 20)?;
            if !proof.status.success() || proof.stdout.is_empty() {
                return Err("cannot prove earned voucher".into());
            }
            let mut tmp = tempfile::NamedTempFile::new_in(&worker)?;
            tmp.write_all(&proof.stdout)?;
            tmp.as_file().sync_all()?;
            tmp.persist_noclobber(&claim)?;
            File::open(&worker)?.sync_all()?;
        }
        if self.retaining {
            let terminal = crate::market::r1_report::collect(&self.root, &lease.dir)?;
            if !lease.settled {
                retain(
                    &lease.dir,
                    "settled.pin",
                    &settled_pin(&lease.dir, &terminal)?,
                )?;
            }
            return Ok(());
        }
        let wallet = self.wallet.as_deref().ok_or("awaiting operator payout")?;
        let withdraw = || -> std::io::Result<std::process::Output> {
            self.command(wallet)
                .arg("--withdraw")
                .arg(lease.dir.join("worker"))
                .env("DREGG_LOCAL_WORKER", lease.worker.to_string())
                .stdin(File::open(lease.dir.join("pin"))?)
                .bounded(32)
        };
        let mut reply = withdraw();
        let market = self.root.join("market");
        let nf = pin[32..64].try_into()?;
        if !matches!(&reply, Ok(out) if out.status.success() && out.stdout.len()==32)
            && LocalMarket::open(&market)?.first_spend(nf)?.is_some()
        {
            // The ledger advanced despite a lost wallet reply. Drop the
            // market lock before asking the wallet to recover that spend.
            eprintln!("recovering committed withdrawal");
            reply = withdraw();
        }
        let output = reply?;
        if !output.status.success() || output.stdout.len() != 32 {
            return Err("withdrawal unconfirmed; retry this order".into());
        }
        let head = LocalMarket::open(&self.root.join("market"))?;
        if head
            .first_spend(pin[32..64].try_into()?)?
            .as_ref()
            .map(|p| p.as_slice())
            != Some(output.stdout.as_slice())
        {
            return Err("withdrawal is outside ordered history".into());
        }
        retain(
            &lease.dir,
            "settled.pin",
            &settled_pin(&lease.dir, &output.stdout)?,
        )
    }

    fn complete(&self) -> Result<Outcome> {
        let first = self.start(None)?;
        // Compact payout runs independently. The original funding change
        // can pay for a successor before either operator has withdrawn.
        if !self.compact {
            self.settle(&first)?;
        }
        let mut payments = vec![(first.worker, first.ticks * 2)];
        let second = if first.ticks < 4 {
            let next = self.start(Some(&first))?;
            if !self.compact {
                self.settle(&next)?;
            }
            if !self.compact && first.ticks + next.ticks != 4 {
                return Err(format!(
                    "replacement interrupted; settled {} groups, no third lease",
                    first.ticks + next.ticks
                )
                .into());
            }
            payments.push((next.worker, next.ticks * 2));
            Some(next)
        } else {
            None
        };
        if self.compact && (!first.settled || second.as_ref().is_some_and(|next| !next.settled)) {
            return Ok(Outcome::AwaitingPayout);
        }
        let mut balance = self.command(&self.controller);
        balance.arg("balance").arg(&first.evidence);
        if let Some(next) = &second {
            balance.arg(&next.evidence);
        }
        if !balance.bounded(0)?.status.success() {
            return Err("settled balances disagree".into());
        }
        let paid = first.ticks + second.as_ref().map_or(0, |next| next.ticks);
        if paid != 4 {
            return Err(
                format!("replacement interrupted; settled {paid} groups, no third lease").into(),
            );
        }
        let last = second.as_ref().unwrap_or(&first);
        let data = last.dir.join("buyer/result.bin");
        let record = exact::<144>(&data)?;
        let verified = self
            .command(&self.buyer)
            .arg("verify")
            .arg(&data)
            .arg(last.dir.join("buyer/result.pin"))
            .bounded(4096)?;
        if record[8..40] != last.leaf || !verified.status.success() {
            return Err("continuation replay or funded leaf check failed".into());
        }
        let tokens = [
            u32::from_le_bytes(record[136..140].try_into()?),
            u32::from_le_bytes(record[140..].try_into()?),
        ];
        let mut result = serde_json::json!({"tokens":tokens,"worker_quote":payments,"result":data});
        if self.retaining {
            result["settlement"] = "local_worker_retained".into();
        }
        if self.tag.is_some() {
            // A token can end in a partial UTF-8 sequence. Keep exact bytes.
            let bytes: Vec<u8> = serde_json::from_slice(&verified.stdout)?;
            let pin = dreggference_wire::receipt::sha256(&[&record]);
            result["result_sha256"] = pin
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
                .into();
            result["text"] = serde_json::json!(std::str::from_utf8(&bytes).ok());
            result["bytes"] = serde_json::json!(bytes);
        }
        let result = serde_json::to_vec(&result)?;
        let path = self.root.join("complete.json");
        if path.try_exists()? {
            if fs::read(&path)? != result {
                return Err("saved completion differs".into());
            }
        } else {
            let mut tmp = tempfile::NamedTempFile::new_in(&self.root)?;
            tmp.write_all(&result)?;
            tmp.as_file().sync_all()?;
            tmp.persist_noclobber(&path)?;
        }
        File::open(&self.root)?.sync_all()?;
        println!("{}", std::str::from_utf8(&result)?);
        Ok(Outcome::Delivered)
    }
}

pub(super) enum Outcome {
    AwaitingPayout,
    Delivered,
    Refunded,
}

// Hold the order lock on entry. A surviving controller owns the initial
// directory lock; never race its dispatch or its voucher pipeline.
fn refund_if_idle(root: &Path) -> Result<bool> {
    let initial = root.join("initial");
    let buyer = initial.join("buyer");
    if !buyer.join("r1-mandate-1").try_exists()?
        || root.join("replacement").try_exists()?
        || root.join("complete.json").try_exists()?
        || !matches!(exact::<1>(&root.join("settlement.mode"))?, [0] | [2] | [3])
    {
        return Ok(false);
    }
    private(&initial)?;
    private(&buyer)?;
    let controller = File::open(&initial)?;
    controller
        .try_lock()
        .map_err(|_| "funding controller is still active")?;
    for path in [
        "state",
        "settled.pin",
        "buyer/authorized",
        "buyer/result.bin",
        "worker/earned",
    ] {
        if initial.join(path).try_exists()? {
            return Ok(false);
        }
    }
    crate::market::refund_idle_r1(&initial, &root.join("market"))?;
    Ok(true)
}

pub(super) fn run(args: &[String]) -> Result<Outcome> {
    let (name, input) = match args {
        [name] => (name, None),
        [name, flag] if matches!(flag.as_str(), "--prompt-stdin" | "--ids-stdin") => {
            (name, Some((None, flag == "--ids-stdin")))
        }
        [name, flag, file] if matches!(flag.as_str(), "--prompt" | "--ids") => {
            (name, Some((Some(Path::new(file)), flag == "--ids")))
        }
        _ => return Err("expected buy-encrypted ORDER [--prompt FILE | --ids FILE]".into()),
    };
    let root = std::path::absolute(name)?;
    let compact = match env::var("DREGG_COMPACT_ORDER") {
        Err(env::VarError::NotPresent) => false,
        Ok(value) if value == "0" => false,
        Ok(value) if value == "1" => true,
        _ => return Err("expected DREGG_COMPACT_ORDER=1 or 0".into()),
    };
    if env::var_os("DREGG_OPERATOR_WALLET").is_some()
        || (!compact && env::var_os("DREGG_WALLET_ROSTER").is_some())
    {
        return Err("the buyer accepts only public operator wallets in compact mode".into());
    }
    if compact {
        match env::var("DREGG_AUCTION_TIER").as_deref() {
            Ok("Everyday80") | Err(env::VarError::NotPresent) => (),
            _ => return Err("compact encrypted orders require Everyday80".into()),
        }
    }
    // A cold owner can reopen a stopped order with only its private
    // directory, wallet and ordered ledger. No worker or model required.
    if !compact && input.is_none() && root.join("initial").try_exists()? {
        private(&root)?;
        let lock = File::open(&root)?;
        lock.try_lock()
            .map_err(|_| "another process owns this order")?;
        if refund_if_idle(&root)? {
            return Ok(Outcome::Refunded);
        }
    }
    let remote = env::var_os("DREGG_R1_PROVIDER").is_some()
        || (root.join("settlement.mode").try_exists()?
            && exact::<1>(&root.join("settlement.mode"))? == [2]);
    if remote && (compact || env::var_os("DREGG_TENDER_DIR").is_some()) {
        return Err("R1 peer requires the noncompact primary".into());
    }
    let retaining = match env::var("DREGG_R1_RETAIN").as_deref() {
        Ok("1") => true,
        Ok("0") => false,
        Err(env::VarError::NotPresent) => {
            root.join("settlement.mode").try_exists()?
                && exact::<1>(&root.join("settlement.mode"))? == [3]
        }
        _ => return Err("expected DREGG_R1_RETAIN=1 or 0".into()),
    };
    if retaining
        && (compact
            || remote
            || env::var_os("DREGG_TENDER_DIR").is_some()
            || !matches!(
                env::var("DREGG_AUCTION_TIER").as_deref(),
                Ok("Everyday80") | Err(env::VarError::NotPresent)
            ))
    {
        return Err("R1 retention requires local Everyday80 fixture operators".into());
    }
    let transport = if retaining {
        3
    } else if remote {
        2
    } else {
        u8::from(compact)
    };
    let mut order = Order {
        remote,
        compact,
        retaining,
        tag: None,
        controller: program("PRIVATE_PURCHASE")?,
        buyer: program("PRIVATE_BUYER")?,
        wallet: if compact || retaining {
            None
        } else {
            Some(program("EARNED_EXIT")?)
        },
        worker: if compact || remote {
            None
        } else {
            Some(program("DPW_LIVE_WORKER_BIN")?)
        },
        model: PathBuf::from(env::var_os("DREGG_BONSAI_2B_GGUF").ok_or("missing model")?)
            .canonicalize()?,
        sketches: PathBuf::from(
            env::var_os("PRIVATE_SKETCH_DIR").ok_or("missing sketch directory")?,
        )
        .canonicalize()?,
        root,
    };
    if !order.model.is_file() || !order.sketches.is_dir() {
        return Err("missing local model or sketches".into());
    }
    if compact && order.roster()?.is_none() {
        return Err("compact order requires DREGG_TENDER_DIR".into());
    }
    let new_order = !order.root.try_exists()?;
    if new_order {
        create(&order.root)?;
    }
    private(&order.root)?;
    order.root = order.root.canonicalize()?;
    let lock = File::open(&order.root)?;
    lock.try_lock()
        .map_err(|_| "another process owns this order")?;
    let request = order.root.join("request.bin");
    let fresh = !order.root.join("initial").try_exists()?;
    let mode = order.root.join("settlement.mode");
    if mode.try_exists()? {
        if exact::<1>(&mode)? != [transport] {
            return Err("settlement mode differs from retained order".into());
        }
    } else if !fresh {
        return Err("missing settlement mode".into());
    }
    if fresh && !new_order && input.is_none() && !request.try_exists()? && !mode.try_exists()? {
        return Err("existing directory has no saved request; supply explicit input".into());
    }
    if fresh {
        for entry in fs::read_dir(&order.root)? {
            let path = entry?.path();
            if path != request && path != mode {
                return Err("refusing an unrelated or incomplete order directory".into());
            }
        }
    }
    if fresh || input.is_some() || request.try_exists()? {
        // Validate the exact model and input before starting either lease.
        let model = dreggference_node::paid_service::PaidModel::load(&order.model)?.into_weights();
        let supplied = input
            .map(|(path, ids)| match path {
                Some(path) => prompt::prompt(&model, path, ids),
                None => prompt::read_prompt(&model, std::io::stdin().lock(), ids),
            })
            .transpose()?;
        if request.try_exists()? {
            let (saved, tag) = prompt::reopen(&model, &request)?;
            if supplied.is_some_and(|tokens| tokens != saved) {
                return Err("prompt differs from the original order".into());
            }
            order.tag = Some(tag);
        } else if let Some(tokens) = supplied {
            if !fresh {
                return Err("cannot replace an existing order's prompt".into());
            }
            let wire = prompt::encode(&tokens, draw_os_bytes().map_err(|_| "request entropy")?);
            let mut tmp = tempfile::NamedTempFile::new_in(&order.root)?;
            tmp.write_all(&wire)?;
            tmp.as_file().sync_all()?;
            tmp.persist_noclobber(&request)?;
            File::open(&order.root)?.sync_all()?;
            order.tag = Some(prompt::tag(&wire));
        }
    }
    if fresh && !mode.try_exists()? {
        retain(&order.root, "settlement.mode", &[transport])?;
    }
    match order.complete() {
        Err(error) if !compact && refund_if_idle(&order.root)? => {
            eprintln!("encrypted service stopped ({error}); owner recovered the reservation");
            Ok(Outcome::Refunded)
        }
        result => result,
    }
}
