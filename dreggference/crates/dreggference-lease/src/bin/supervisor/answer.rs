//! One private, opt-in copy of the last worker answer. Capture binds
//! the expanded receipt to the actual QAUTH, channel, response and KSK.
//! The owner's reader must check both signatures and open the exact
//! query. A new export is a candidate under PrivateContinuation.detached_reply.
//! An independently pinned reply also supports selection_exact. Saving
//! bytes does not count as delivery. No owner capsule reaches the worker.
use super::*;
use std::io::Write;

pub(super) const DRAIN: Duration = Duration::from_secs(10);
const LAST: u64 = 96;
const FILE: &str = "answer-96";
const MAGIC: &[u8; 8] = b"DRGANS01";
const RECEIPT: usize = 4135;
type Pin = [u8; 32];

pub(super) struct Custody {
    path: PathBuf,
    channel: Pin,
    capture: Capture,
    request: Option<Pin>,
}

impl Custody {
    pub(super) fn new(dir: &Path) -> Result<Self> {
        private_dir(dir)?;
        let name = dir
            .file_name()
            .and_then(|s| s.to_str())
            .context("bad channel")?;
        ensure!(channel(name), "invalid channel");
        let mut id = [0; 32];
        hex::decode_to_slice(name, &mut id)?;
        Ok(Self {
            path: dir.join(FILE),
            channel: id,
            capture: Capture::new(),
            request: None,
        })
    }

    pub(super) fn in_flight(&self) -> bool {
        self.request.is_some()
    }

    pub(super) fn request(&mut self, frame: &Frame, answered: u32) -> Result<()> {
        ensure!(
            self.request.is_none(),
            "another request follows the final query"
        );
        if let Some(query) = self.capture.request(frame)? {
            ensure!(query.channel()? == self.channel, "wrong funded channel");
            if query.seq == LAST {
                ensure!(answered == 95, "missing delivery prefix");
                self.request = Some(query.digest()?);
            }
        }
        Ok(())
    }

    pub(super) fn reply(&mut self, frame: &Frame) -> Result<()> {
        if let Some(answer) = self.capture.reply(frame)? {
            if answer.seq == LAST {
                let pin = self.request.take().context("missing final query")?;
                let receipt = hex::decode(&answer.receipt_wire_hex)?;
                ensure!(receipt.len() == RECEIPT, "wrong receipt length");
                let wire = [MAGIC.as_slice(), &receipt, &answer.response()?].concat();
                publish(&self.path, &self.channel, &pin, &wire)?;
            }
        }
        Ok(())
    }
}

fn create(path: &Path, bytes: &[u8]) -> Result<()> {
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    private_dir(dir)?;
    let mut staged = tempfile::NamedTempFile::new_in(dir)?;
    staged.write_all(bytes)?;
    staged.as_file().sync_all()?;
    staged.persist_noclobber(path)?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

// Committing the request identity and the answer together means a cold
// export never has to infer which of two records belongs to this channel.
fn publish(path: &Path, id: &Pin, pin: &Pin, wire: &[u8]) -> Result<()> {
    validate(id, wire)?;
    let digest = Sha256::digest(wire);
    create(path, &[pin.as_slice(), &digest, wire].concat())
}

fn validate(id: &Pin, wire: &[u8]) -> Result<()> {
    ensure!(
        wire.len() > MAGIC.len() + RECEIPT && wire.len() <= WS_LIMIT && wire.starts_with(MAGIC),
        "wrong answer framing"
    );
    let receipt = &wire[MAGIC.len()..];
    ensure!(
        receipt[..32] == *id && receipt[105..113] == LAST.to_le_bytes(),
        "different answer"
    );
    Ok(())
}

fn read(root: &Path, id: &Pin, pin: &Pin) -> Result<Vec<u8>> {
    let leases = root.join("leases");
    let dir = leases.join(hex::encode(id));
    for path in [root, &leases, &dir] {
        private_dir(path)?;
    }
    let file = dir.join(FILE);
    let len = file.symlink_metadata()?.len();
    ensure!(
        (64..=64 + WS_LIMIT as u64).contains(&len),
        "invalid stored answer"
    );
    private_file(&file, len)?;
    let bytes = fs::read(file)?;
    let (header, wire) = bytes
        .split_at_checked(64)
        .context("missing answer binding")?;
    ensure!(
        bool::from(header[..32].ct_eq(pin)) && header[32..] == Sha256::digest(wire)[..],
        "answer does not match the request pin"
    );
    validate(id, wire)?;
    Ok(wire.to_vec())
}

/// No operator lock, wallet, worker, model, or RPC. Read the complete
/// immutable envelope even while the service is running. The caller
/// must already have read access to the operator's private files.
pub(super) fn export(args: impl Iterator<Item = String>) -> Result<()> {
    let (mut root, mut id, mut pin, mut output) = (None, None, None, None);
    let mut flags = args;
    while let Some(flag) = flags.next() {
        let value = flags.next().context(USAGE)?;
        match flag.as_str() {
            "--root" if root.is_none() => root = Some(PathBuf::from(value)),
            "--output" if output.is_none() => output = Some(PathBuf::from(value)),
            "--request" | "--channel" if channel(&value) => {
                let mut digest = [0; 32];
                hex::decode_to_slice(value, &mut digest)?;
                let field = if flag == "--request" {
                    &mut pin
                } else {
                    &mut id
                };
                ensure!(field.replace(digest).is_none(), USAGE);
            }
            _ => bail!(USAGE),
        }
    }
    let bytes = read(
        &root.context(USAGE)?,
        &id.context(USAGE)?,
        &pin.context(USAGE)?,
    )?;
    create(&output.context(USAGE)?, &bytes)?;
    println!(
        "{}",
        json!({"bytes":bytes.len(),"reply_pin":hex::encode(Sha256::digest(&bytes))})
    );
    Ok(())
}
