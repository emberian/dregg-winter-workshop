//! Relay one opaque paid-result record through two local Dragon's Breath replicas.
//! market_courier --delay 3 PRIVATE_INPUT OUTPUT < trusted-sha256.bin
//! Supply 32 raw bytes from an independently trusted receipt. Delay counts
//! additional rollovers after publication. Four evicts the object. This
//! checks delivery integrity only. A retry with the same trusted digest and
//! existing private output reconciles locally, even without the original input.
//! This acknowledges possession of those bytes, never a new pickup or payment.
//! Verifying work and settlement remains
//! the job of the consumer. Use owner-controlled directories on Unix.
use dragons_breath_condenser::{
    dead_drop::{os_rng, Board, EpochBoardManager, SLOT_HEADER},
    dead_drop_net::{
        pickup_dpf_tcp, rollover_replicated_at, submit, unseal, Replica, ReplicaTokens, Ticket,
        SEAL_OVERHEAD,
    },
};
use dreggference_sdk::dreggfi_router::{
    draw_os_bytes, DreggFiClientWallet, WalletPublicDescriptor,
};
use dreggference_wire::receipt::sha256;
use panzk_passkey::prf_custody::{seal_note_discovery, FaceIdPrfCustody, NoteDiscoveryEnvelope};
use std::{
    env,
    fs::{self, File},
    io::{self, Read, Write},
    net::{SocketAddr, TcpListener},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::Arc,
    thread,
};
use zeroize::Zeroizing;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Peers = [SocketAddr; 2];
type Word = [u8; 32];
const EPOCH: u64 = 7;
const SLOT: usize = 4352;
const BODY: usize = SLOT - SLOT_HEADER - SEAL_OVERHEAD;
const MAGIC: &[u8; 8] = b"DRGBILL1";
pub(crate) const MAX_RECORD: usize = 4272;

fn fixed<const N: usize>(r: &mut impl Read) -> Result<[u8; N]> {
    let mut b = [0; N];
    r.read_exact(&mut b)?;
    Ok(b)
}
fn done(r: &mut impl Read) -> Result<()> {
    if r.read(&mut [0])? != 0 {
        return Err("unexpected trailing data".into());
    }
    Ok(())
}
fn random() -> Result<Word> {
    Ok(draw_os_bytes().map_err(|_| "local entropy unavailable")?)
}

// An opaque private ticket travels in a recipient-specific envelope. The
// courier controls neither the expected hash nor a recipient's spend keys.
pub(crate) fn publish(
    peers: Peers,
    recipient: &WalletPublicDescriptor,
    record: &[u8],
) -> Result<Vec<u8>> {
    recipient
        .verify()
        .map_err(|_| "invalid recipient descriptor")?;
    if record.is_empty() || record.len() > MAX_RECORD {
        return Err("receipt must contain 1 to 4272 bytes".into());
    }
    let mut body = Zeroizing::new([0; BODY]);
    body[..8].copy_from_slice(MAGIC);
    body[8..12].copy_from_slice(&(record.len() as u32).to_le_bytes());
    body[12..12 + record.len()].copy_from_slice(record);
    let ticket = submit(peers, &body[..])?;
    if ticket.receipt.epoch != EPOCH {
        return Err("unexpected posting epoch".into());
    }
    let mut message = Zeroizing::new(Vec::with_capacity(40 + Ticket::BYTES));
    message.extend_from_slice(MAGIC);
    message.extend_from_slice(&sha256(&[record]));
    message.extend_from_slice(&ticket.to_bytes());
    Ok(
        seal_note_discovery(&recipient.ek_1024, &recipient.dir_id, &message)
            .and_then(|e| e.encode())
            .map_err(|_| "cannot seal private ticket")?,
    )
}

pub(crate) fn receive(
    peers: Peers,
    receiver: &FaceIdPrfCustody,
    expected: Word,
    envelope: &[u8],
) -> Result<Zeroizing<Vec<u8>>> {
    if envelope.len() != NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES {
        return Err("invalid ticket length".into());
    }
    let note = NoteDiscoveryEnvelope::decode(envelope).map_err(|_| "invalid ticket frame")?;
    let message = receiver
        .open_note_discovery(&note)
        .map_err(|_| "wrong recipient or damaged ticket")?;
    if message.len() != 40 + Ticket::BYTES || &message[..8] != MAGIC || message[8..40] != expected {
        return Err("ticket differs from expected receipt".into());
    }
    let ticket = Ticket::from_bytes(&message[40..]).ok_or("invalid courier ticket")?;
    if ticket.receipt.epoch != EPOCH {
        return Err("wrong delivery epoch".into());
    }
    let ciphertext = pickup_dpf_tcp(peers, &ticket.receipt, &mut os_rng())?;
    let body = Zeroizing::new(unseal(&ticket.key, EPOCH, &ciphertext)?);
    if body.len() != BODY || &body[..8] != MAGIC {
        return Err("wrong receipt frame".into());
    }
    let len = u32::from_le_bytes(body[8..12].try_into()?) as usize;
    if !(1..=MAX_RECORD).contains(&len) || body[12 + len..].iter().any(|&b| b != 0) {
        return Err("noncanonical receipt frame".into());
    }
    let record = &body[12..12 + len];
    if sha256(&[record]) != expected {
        return Err("receipt digest mismatch".into());
    }
    Ok(Zeroizing::new(record.to_vec()))
}

pub(crate) struct PrivateDir(pub(crate) PathBuf);
impl PrivateDir {
    pub(crate) fn new(base: &Path) -> Result<Self> {
        let path = base.join(format!(
            ".market-courier-{:032x}",
            u128::from_le_bytes(random()?[..16].try_into()?)
        ));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        Ok(Self(path))
    }
}
impl Drop for PrivateDir {
    fn drop(&mut self) {
        for name in ["recipient", "result"] {
            let _ = fs::remove_file(self.0.join(name));
        }
        let _ = fs::remove_dir(&self.0);
    }
}
pub(crate) fn write_private(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut file = File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(())
}

fn parent(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

// The fresh private directory identifies the effective owner without relying
// on environment variables. Paths are within an owner-controlled directory.
// A crash after hard_link can leave more than one link to the same inode.
fn delivered(path: &Path, expected: Word, owner: &PrivateDir) -> Result<bool> {
    let entry = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e.into()),
    };
    let uid = owner.0.metadata()?.uid();
    let private = |m: &fs::Metadata| {
        m.is_file()
            && m.mode() & 0o077 == 0
            && m.uid() == uid
            && (1..=MAX_RECORD as u64).contains(&m.len())
    };
    if !private(&entry) {
        return Err("existing receipt must be a private, owned regular file".into());
    }
    let file = File::open(path)?;
    let opened = file.metadata()?;
    let same = |m: &fs::Metadata| {
        private(m) && (m.dev(), m.ino(), m.len()) == (entry.dev(), entry.ino(), entry.len())
    };
    if !same(&opened) {
        return Err("receipt changed during recovery".into());
    }
    let mut bytes = Zeroizing::new(Vec::new());
    file.take(MAX_RECORD as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != opened.len()
        || sha256(&[&bytes]) != expected
        || !same(&fs::symlink_metadata(path)?)
    {
        return Err("existing output does not match the trusted receipt".into());
    }
    File::open(parent(path))?.sync_all()?;
    Ok(true)
}

fn commit(out: &Path, record: &[u8], expected: Word) -> Result<()> {
    let dir = parent(out);
    let stage = PrivateDir::new(dir)?;
    let result = stage.0.join("result");
    write_private(&result, record)?;
    match fs::hard_link(&result, out) {
        Ok(()) => File::open(dir)?.sync_all()?,
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
            if !delivered(out, expected, &stage)? {
                return Err(e.into());
            }
        }
        Err(e) => return Err(e.into()),
    }
    Ok(())
}

fn descriptor(src: &mut impl Read) -> Result<WalletPublicDescriptor> {
    let d = WalletPublicDescriptor {
        pk_prf: fixed(src)?,
        guardian_policy_root: fixed(src)?,
        owner_root: fixed(src)?,
        dir_id: fixed(src)?,
        ek_1024: fixed(src)?,
    };
    done(src)?;
    Ok(d)
}

fn child(args: &[&str], input: &[u8]) -> Result<Vec<u8>> {
    let mut proc = Command::new(env::current_exe()?)
        .args(args)
        .env_clear()
        .env("DSIG_THREADS", "2")
        .env("RAYON_NUM_THREADS", "2")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let sent = proc
        .stdin
        .take()
        .ok_or("child input unavailable")?
        .write_all(input);
    let response = proc.wait_with_output()?;
    sent?;
    if !response.status.success() {
        return Err(format!("{} failed", args[0]).into());
    }
    Ok(response.stdout)
}
fn peers(a: &str, b: &str) -> Result<Peers> {
    let peers: Peers = [a.parse()?, b.parse()?];
    if peers[0] == peers[1] || !peers.iter().all(|a| a.ip().is_loopback()) {
        return Err("expected two distinct loopback replicas".into());
    }
    Ok(peers)
}
fn serve(t: ReplicaTokens) -> Result<SocketAddr> {
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let addr = listener.local_addr()?;
    let server =
        Replica::new(Board::new(EPOCH, 64, SLOT)?, None).with_admin_tokens(t.admin, t.sync)?;
    thread::spawn(move || {
        let _ = Arc::new(server).serve(listener);
    });
    Ok(addr)
}
fn relay(input: &str, out: &str, delay: usize, stdin: &mut impl Read) -> Result<()> {
    if delay > EpochBoardManager::DEFAULT_RETAINED_EPOCHS {
        return Err("delay exceeds test horizon".into());
    }
    let expected: Word = fixed(stdin)?;
    done(stdin)?;
    let path = Path::new(out);
    let private = PrivateDir::new(&env::temp_dir())?;
    if delivered(path, expected, &private)? {
        eprintln!("Existing private receipt matched. No network requests sent.");
        return Ok(());
    }
    let authority = private.0.join("recipient");
    let authority = authority.to_str().ok_or("invalid temporary directory")?;
    let public = child(&["--enroll", authority], &[])?;
    let operator = || -> Result<ReplicaTokens> {
        Ok(ReplicaTokens {
            admin: random()?,
            sync: random()?,
        })
    };
    let ops = [operator()?, operator()?];
    let endpoints = [serve(ops[0])?, serve(ops[1])?];
    let [a, b] = endpoints.map(|v| v.to_string());
    // Only the recipient's public descriptor crosses into the sender.
    let envelope = child(&["--publish", input, &a, &b], &public)?;
    if envelope.len() != NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES {
        return Err("wrong envelope size".into());
    }
    for offset in 0..=delay {
        rollover_replicated_at(endpoints, &ops, EPOCH + offset as u64)?;
    }
    eprintln!("Publisher offline. Recipient returning after {delay} additional rollovers.");
    let handoff = [&expected[..], &envelope[..]].concat();
    let ack = child(&["--receive", authority, out, &a, &b], &handoff)?;
    if ack != b"OK" {
        return Err("missing pickup acknowledgement".into());
    }
    eprintln!(
        "Receipt matched. One {SLOT} B slot per replica, {} B sealed ticket.",
        envelope.len()
    );
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let mut input = io::stdin().lock();
    match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["--enroll", path] => {
            let secret = Zeroizing::new(random()?);
            let wallet = DreggFiClientWallet::from_webauthn_prf(*secret, None)
                .map_err(|_| "cannot create local recipient")?
                .descriptor();
            write_private(Path::new(path), &secret[..])?;
            let mut out = io::stdout().lock();
            for field in [
                &wallet.pk_prf[..],
                &wallet.guardian_policy_root,
                &wallet.owner_root,
                &wallet.dir_id,
                &wallet.ek_1024,
            ] {
                out.write_all(field)?;
            }
        }
        ["--publish", path, a, b] => {
            let recipient = descriptor(&mut input)?;
            let mut data = Zeroizing::new(Vec::new());
            File::open(path)?
                .take(MAX_RECORD as u64 + 1)
                .read_to_end(&mut data)?;
            io::stdout().write_all(&publish(peers(a, b)?, &recipient, &data)?)?;
        }
        ["--receive", path, out, a, b] => {
            let expected = fixed(&mut input)?;
            let envelope: [u8; NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES] =
                fixed(&mut input)?;
            done(&mut input)?;
            let mut file = File::open(path)?;
            let key = Zeroizing::new(fixed::<32>(&mut file)?);
            done(&mut file)?;
            let custody =
                FaceIdPrfCustody::from_prf_secret(*key).map_err(|_| "invalid local recipient")?;
            let record = receive(peers(a, b)?, &custody, expected, &envelope)?;
            commit(Path::new(out), &record, expected)?;
            io::stdout().write_all(b"OK")?;
        }
        ["--delay", n, src, out] => relay(src, out, n.parse()?, &mut input)?,
        _ => {
            return Err(
                "market_courier --delay 0..4 INPUT OUTPUT < sha256.bin (32 raw trusted bytes)"
                    .into(),
            )
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{symlink, PermissionsExt};

    #[test]
    fn courier_lost_ack_recovers_locally_without_reposting() {
        let scratch = PrivateDir::new(&env::temp_dir()).unwrap();
        let out = scratch.0.join("result");
        let staged = PrivateDir::new(&scratch.0).unwrap();
        let before = staged.0.join("result");
        let record = b"private paid-result receipt";
        let digest = sha256(&[record]);
        write_private(&before, record).unwrap();
        // Stop at the actual publication boundary, before syncing the parent
        // directory or sending the ACK. Keep the extra hard link until exit.
        fs::hard_link(&before, &out).unwrap();
        let inode = out.metadata().unwrap().ino();
        let retry = |pin: &[u8]| relay("absent-source", out.to_str().unwrap(), 4, &mut &pin[..]);
        retry(&digest).unwrap();
        assert!(retry(&[0; 32]).is_err());
        assert!(retry(&[&digest[..], &[1]].concat()).is_err());
        commit(&out, record, digest).unwrap();
        assert!(commit(&out, b"different", sha256(&[b"different"])).is_err());
        assert_eq!(out.metadata().unwrap().ino(), inode);
        assert_eq!(fs::read(&out).unwrap(), record);
        fs::set_permissions(&out, fs::Permissions::from_mode(0o644)).unwrap();
        assert!(retry(&digest).is_err());
        fs::remove_file(&out).unwrap();
        fs::set_permissions(&before, fs::Permissions::from_mode(0o600)).unwrap();
        symlink(&before, &out).unwrap();
        assert!(retry(&digest).is_err());
        fs::remove_file(&out).unwrap();
        write_private(&out, &[9; MAX_RECORD + 1]).unwrap();
        assert!(retry(&sha256(&[&[9; MAX_RECORD + 1]])).is_err());
    }
}
