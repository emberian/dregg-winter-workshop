//! The signer and buyer pin public descriptors. Only the offline payout
//! process receives a private PRF. IDs route offers, not secret derivation.
use super::{descriptor, draw_os_bytes, WalletPublicDescriptor};
use dreggference_wire::receipt::sha256;
use std::{
    env,
    fs::{self, File},
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::Path,
    sync::OnceLock,
};
use zeroize::Zeroizing;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Word = [u8; 32];
const PUBLIC: &[u8; 8] = b"R1WAL001";
const SECRET: &[u8; 8] = b"R1PRF001";
static PAYEES: OnceLock<[WalletPublicDescriptor; 2]> = OnceLock::new();

fn slot(id: u8) -> Option<usize> {
    match id {
        43 => Some(0),
        45 => Some(1),
        _ => None,
    }
}

pub(crate) fn payee(id: u8) -> Option<&'static WalletPublicDescriptor> {
    Some(&PAYEES.get()?[slot(id)?])
}

fn private(path: &Path) -> Result<()> {
    let m = path.symlink_metadata()?;
    if !path.is_absolute() || !m.is_dir() || m.permissions().mode() & 0o077 != 0 {
        return Err("expected private absolute wallet directory".into());
    }
    Ok(())
}

// The directory and its ancestors are independently provisioned and trusted.
fn regular(path: &Path, secret: bool) -> Result<File> {
    let m = path.symlink_metadata()?;
    if !m.is_file() || m.nlink() != 1 || (secret && m.mode() & 0o077 != 0) {
        return Err("invalid wallet file".into());
    }
    let f = File::open(path)?;
    let opened = f.metadata()?;
    if opened.ino() != m.ino() || opened.dev() != m.dev() {
        return Err("wallet changed during open".into());
    }
    Ok(f)
}

fn encode(id: u8, d: &WalletPublicDescriptor) -> Vec<u8> {
    [
        PUBLIC.as_slice(),
        &[id],
        &d.pk_prf,
        &d.guardian_policy_root,
        &d.owner_root,
        &d.dir_id,
        &d.ek_1024,
    ]
    .concat()
}

fn read<const N: usize>(src: &mut File) -> Result<[u8; N]> {
    let mut b = [0; N];
    src.read_exact(&mut b)?;
    Ok(b)
}

fn public(dir: &Path, id: u8) -> Result<WalletPublicDescriptor> {
    let mut src = regular(&dir.join(format!("{id}.wallet")), false)?;
    if read::<8>(&mut src)? != *PUBLIC || read::<1>(&mut src)? != [id] {
        return Err("wrong R1 wallet version or operator".into());
    }
    let d = WalletPublicDescriptor {
        pk_prf: read(&mut src)?,
        guardian_policy_root: read(&mut src)?,
        owner_root: read(&mut src)?,
        dir_id: read(&mut src)?,
        ek_1024: read(&mut src)?,
    };
    if src.read(&mut [0])? != 0 || d.guardian_policy_root != [0; 32] {
        return Err("wrong R1 wallet shape".into());
    }
    d.verify().map_err(|_| "invalid R1 wallet descriptor")?;
    for fixture in [42, 43, 44, 45] {
        if d.owner_root == descriptor([fixture; 32])?.owner_root {
            return Err("fixture payout identity in independent roster".into());
        }
    }
    Ok(d)
}

/// Set once at process startup. Signing, funding and recovery use the same
/// verified descriptors. Losing the roster changes the retained order pin.
pub(crate) fn configure() -> Result<Option<Word>> {
    if env::var_os("DREGG_OPERATOR_WALLET").is_some() {
        return Err("private wallet input belongs only on encrypted-payout".into());
    }
    let Some(dir) = env::var_os("DREGG_WALLET_ROSTER") else {
        return Ok(None);
    };
    if env::var("DREGG_COMPACT_ORDER").as_deref() != Ok("1") {
        return Err("operator wallets require compact encrypted orders".into());
    }
    let dir = Path::new(&dir);
    private(dir)?;
    let recipients = [public(dir, 43)?, public(dir, 45)?];
    if recipients[0].owner_root == recipients[1].owner_root
        || recipients[0].dir_id == recipients[1].dir_id
    {
        return Err("operators share a payout wallet".into());
    }
    let digest = sha256(&[
        b"r1/independent-payees/v1",
        &encode(43, &recipients[0]),
        &encode(45, &recipients[1]),
    ]);
    if let Err(other) = PAYEES.set(recipients) {
        if PAYEES.get() != Some(&other) {
            return Err("payout roster changed".into());
        }
    }
    Ok(Some(digest))
}

pub(crate) fn init(id: u8, dir: &Path) -> Result<()> {
    slot(id).ok_or("expected operator 43 or 45")?;
    if !dir.is_absolute() {
        return Err("expected absolute new wallet directory".into());
    }
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    let key = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "wallet entropy unavailable")?);
    let d = descriptor(*key)?;
    let mut f = File::options()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(dir.join("prf"))?;
    f.write_all(SECRET)?;
    f.write_all(&[id])?;
    f.write_all(&*key)?;
    f.sync_all()?;
    File::open(dir)?.sync_all()?;
    File::open(dir.parent().ok_or("missing wallet parent")?)?.sync_all()?;
    // Re-read the synced credential before publishing its descriptor.
    if descriptor(*open(&dir.join("prf"), id)?)? != d {
        return Err("persisted key does not match payout wallet".into());
    }
    std::io::stdout().lock().write_all(&encode(id, &d))?;
    Ok(())
}

/// Recover after a lost initialization reply without rotating ownership.
pub(crate) fn export(id: u8, dir: &Path) -> Result<()> {
    slot(id).ok_or("expected operator 43 or 45")?;
    let key = open(&dir.join("prf"), id)?;
    std::io::stdout()
        .lock()
        .write_all(&encode(id, &descriptor(*key)?))?;
    Ok(())
}

fn open(path: &Path, id: u8) -> Result<Zeroizing<Word>> {
    private(path.parent().ok_or("missing wallet parent")?)?;
    let mut f = regular(path, true)?;
    if read::<8>(&mut f)? != *SECRET || read::<1>(&mut f)? != [id] {
        return Err("wrong R1 payout key version or operator".into());
    }
    let mut key = Zeroizing::new([0; 32]);
    f.read_exact(&mut *key)?;
    if f.read(&mut [0])? != 0 || *key == [0; 32] {
        return Err("invalid R1 payout key".into());
    }
    Ok(key)
}

/// Once a payment has been funded, only the exact PRF whose descriptor
/// matches its signed terms can spend it. Registered fixture flows retain
/// their original key selection.
pub(crate) fn for_payout(id: u8) -> Result<Zeroizing<Word>> {
    if super::worker_prf()?[0] != id {
        return Err("wrong operator selection".into());
    }
    match env::var_os("DREGG_OPERATOR_WALLET") {
        Some(path) => open(Path::new(&path), id),
        None => Ok(Zeroizing::new(super::worker_prf()?)),
    }
}
