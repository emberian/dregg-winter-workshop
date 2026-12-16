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
trait Bounded {
    fn bounded(&mut self, max: usize) -> std::io::Result<std::process::Output>;
}
impl Bounded for Command {
    fn bounded(&mut self, max: usize) -> std::io::Result<std::process::Output> {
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
            if start.elapsed() > Duration::from_secs(600) || file.metadata()?.len() > max as u64 {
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
    controller: PathBuf,
    buyer: PathBuf,
    wallet: PathBuf,
    worker: PathBuf,
    model: PathBuf,
    sketches: PathBuf,
    tag: Option<String>,
}
struct Lease {
    dir: PathBuf,
    worker: u8,
    ticks: u8,
    leaf: [u8; 32],
}
impl Order {
    fn command(&self, bin: &Path) -> Command {
        let mut cmd = Command::new(bin);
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
            if bin != self.wallet {
                cmd.env("DREGG_BUYER_TAG", tag)
                    .env("DREGG_BUYER_REQUEST", self.root.join("request.bin"));
            }
        }
        cmd.current_dir(&self.root)
            .env("DREGG_MANAGED_ORDER", "1")
            .env("DREGG_MARKET_ROOT", self.root.join("market"))
            .env("PRIVATE_BUYER", &self.buyer)
            .env("DPW_LIVE_WORKER_BIN", &self.worker)
            .env("DREGG_BONSAI_2B_GGUF", &self.model)
            .env("PRIVATE_SKETCH_DIR", &self.sketches)
            .stdin(Stdio::null())
            .stdout(Stdio::null());
        cmd
    }

    fn start(&self, prior: Option<&Lease>) -> Result<Lease> {
        let dir = self.root.join(if prior.is_some() {
            "replacement"
        } else {
            "initial"
        });
        if !dir.try_exists()? {
            // A directory is a durable start intent. Never launch a second
            // funding attempt when the first outcome is still ambiguous.
            if self.root.join("complete.json").try_exists()? {
                return Err("missing lease in completed order".into());
            }
            create(&dir)?;
            let mut cmd = self.command(&self.controller);
            cmd.current_dir(&dir).env("DREGG_EXIT_PIN", dir.join("pin"));
            if let Some(p) = prior {
                cmd.arg("suffix")
                    .env("DREGG_PREFIX_JOB", p.dir.join("buyer"))
                    .stdin(File::open(p.dir.join("pin"))?);
            } else {
                cmd.arg("managed");
            }
            let status = cmd.bounded(0)?.status;
            if !status.success() {
                return Err(
                    format!("lease stopped ({status}); retaining {}", dir.display()).into(),
                );
            }
        }
        private(&dir)?;
        if !dir.join("state").try_exists()? {
            return Err(format!(
                "no confirmed lease checkpoint in {}, refusing another debit",
                dir.display()
            )
            .into());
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
        let permit = exact::<33>(&dir.join("worker/credit"))?;
        let base = prior.map_or(0, |p| p.ticks);
        if !matches!(worker, 43 | 45)
            || (prior.is_none() && worker != 43)
            || !(1..=4).contains(&ticks)
            || base + ticks > 4
            || (prior.is_some() && base + ticks != 4)
            || pin[64..] != (u64::from(ticks) * 2).to_le_bytes()
            || pin[..32] != exact::<32>(&dir.join("worker/claim.pin"))?
            || permit[..32] != state[2..]
            || permit[32] != base + ticks
            || exact::<108>(&dir.join("buyer/authorized"))?
                != exact::<108>(&dir.join("worker/earned"))?
        {
            return Err("lease and durable payment records disagree".into());
        }
        if let Some(p) = prior {
            let status = self
                .command(&self.controller)
                .arg("audit")
                .arg(dir.join("worker"))
                .env("DREGG_PREFIX_JOB", p.dir.join("buyer"))
                .stdin(File::open(p.dir.join("pin"))?)
                .bounded(0)?
                .status;
            if !status.success() {
                return Err("successor authorization failed".into());
            }
        }
        Ok(Lease {
            dir,
            worker,
            ticks,
            leaf,
        })
    }

    fn settle(&self, lease: &Lease) -> Result<()> {
        // The wallet recovers an existing terminal by nullifier after a lost
        // acknowledgement. Never issue a fresh channel to repair an exit.
        let pin = exact::<72>(&lease.dir.join("pin"))?;
        let worker = lease.dir.join("worker");
        let claim = worker.join("claim.bin");
        if !claim.try_exists()? {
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
        let withdraw = || -> std::io::Result<std::process::Output> {
            self.command(&self.wallet)
                .arg("--withdraw")
                .arg(lease.dir.join("worker"))
                .env("DREGG_LOCAL_WORKER", lease.worker.to_string())
                .stdin(File::open(lease.dir.join("pin"))?)
                .bounded(32)
        };
        let mut output = withdraw()?;
        let market = self.root.join("market");
        let nf = pin[32..64].try_into()?;
        if (!output.status.success() || output.stdout.len() != 32)
            && LocalMarket::open(&market)?.first_spend(nf)?.is_some()
        {
            // The ledger advanced despite a lost wallet reply. Drop the
            // market lock before asking the wallet to recover that spend.
            eprintln!("recovering committed withdrawal");
            output = withdraw()?;
        }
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
        Ok(())
    }

    fn complete(&self) -> Result<()> {
        let first = self.start(None)?;
        self.settle(&first)?;
        let mut payments = vec![(first.worker, first.ticks * 2)];
        let second = if first.ticks < 4 {
            let next = self.start(Some(&first))?;
            self.settle(&next)?;
            payments.push((next.worker, next.ticks * 2));
            Some(next)
        } else {
            None
        };
        let mut balance = self.command(&self.controller);
        balance.arg("balance").arg(first.dir.join("worker"));
        if let Some(next) = &second {
            balance.arg(next.dir.join("worker"));
        }
        if !balance.bounded(0)?.status.success() {
            return Err("settled balances disagree".into());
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
        Ok(())
    }
}

pub(super) fn run(args: &[String]) -> Result<()> {
    let (name, input) = match args {
        [name] => (name, None),
        [name, flag, file] if matches!(flag.as_str(), "--prompt" | "--ids") => {
            (name, Some((Path::new(file), flag == "--ids")))
        }
        _ => return Err("expected buy-encrypted ORDER [--prompt FILE | --ids FILE]".into()),
    };
    let root = std::path::absolute(name)?;
    let mut order = Order {
        tag: None,
        controller: program("PRIVATE_PURCHASE")?,
        buyer: program("PRIVATE_BUYER")?,
        wallet: program("EARNED_EXIT")?,
        worker: program("DPW_LIVE_WORKER_BIN")?,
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
    if !order.root.try_exists()? {
        create(&order.root)?;
    }
    private(&order.root)?;
    order.root = order.root.canonicalize()?;
    let lock = File::open(&order.root)?;
    lock.try_lock()
        .map_err(|_| "another process owns this order")?;
    let request = order.root.join("request.bin");
    let fresh = !order.root.join("initial").try_exists()?;
    if fresh {
        for entry in fs::read_dir(&order.root)? {
            if entry?.path() != request {
                return Err("refusing an unrelated or incomplete order directory".into());
            }
        }
    }
    if fresh || input.is_some() || request.try_exists()? {
        // Validate the exact model and input before starting either lease.
        let model = dreggference_node::paid_service::PaidModel::load(&order.model)?.into_weights();
        let supplied = input
            .map(|(path, ids)| prompt::prompt(&model, path, ids))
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
    order.complete()
}
