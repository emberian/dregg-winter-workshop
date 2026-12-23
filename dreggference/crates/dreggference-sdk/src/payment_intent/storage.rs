// SPDX-License-Identifier: AGPL-3.0-or-later
//! The guard is an independently retained, authoritative encrypted backup.
//! A writer locks its header, syncs the guard record first, then updates the
//! working copy. A crash or a stale working snapshot can only omit a record.
//! Repair omissions on demand. Never infer absence from the working copy.

use super::{sha256, ApprovedInvoice, AuthorizedPayment, Error, Outcome, Word};
use crate::dreggfi_router::draw_os_bytes;
use dsig_realcrypto::sha256::hmac_sha256;
use panzk_passkey::prf_custody::{
    open_audit_note_opening, seal_audit_note_opening, AUDIT_NONCE_BYTES, AUDIT_OPENING_MAGIC,
};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
};
use zeroize::Zeroizing;

const HEADER: &str = "book-v1";
const OVERHEAD: usize = AUDIT_OPENING_MAGIC.len() + AUDIT_NONCE_BYTES + 32;
const GUARD: Word = [0; 32];
const WORKING: Word = [1; 32];

pub struct PaymentBook {
    dir: PathBuf,
    guard: PathBuf,
    key: Zeroizing<Word>,
}

#[derive(Clone, Copy)]
#[repr(u8)]
pub(super) enum Slot {
    Approval = 1,
    Funded = 2,
    Result = 3,
}

impl Slot {
    fn size(self) -> usize {
        match self {
            Self::Approval => AuthorizedPayment::LEN + ApprovedInvoice::MAX_SNAPSHOT_LEN,
            Self::Funded => 32,
            Self::Result => Outcome::LEN + 32,
        }
    }
}

pub(super) struct Records<'a> {
    book: &'a PaymentBook,
    _lock: File,
}

fn paths(dir: &Path, guard: &Path) -> Result<(PathBuf, PathBuf), Error> {
    let dir = dir.canonicalize()?;
    let guard = guard.canonicalize()?;
    if dir.starts_with(&guard) || guard.starts_with(&dir) {
        return Err(io::Error::other("payment book needs independent guard storage").into());
    }
    Ok((dir, guard))
}

fn derive(secret: &Word, salt: &[u8]) -> Result<Zeroizing<Word>, Error> {
    if *secret == [0; 32] || salt.len() != 32 {
        return Err(Error::Corrupt);
    }
    let scope = sha256(&[b"DRG/PaymentBook/v1", salt]);
    Ok(Zeroizing::new(hmac_sha256(secret, &scope)))
}

fn seal(key: &Word, context: &Word, bytes: &[u8]) -> Result<Vec<u8>, Error> {
    seal_audit_note_opening(key, context, bytes)
        .map_err(|_| io::Error::other("missing wallet entropy").into())
}

impl PaymentBook {
    /// Enroll a **new** wallet once. Supply two existing empty private
    /// directories and a high-entropy 32-byte wallet secret or passkey PRF
    /// output held separately. Preserve the guard across all restores.
    /// Never initialize to recover an existing wallet or replace a lost guard.
    pub fn initialize(
        dir: impl AsRef<Path>,
        guard: impl AsRef<Path>,
        wallet_secret: &Word,
    ) -> Result<Self, Error> {
        let (dir, guard) = paths(dir.as_ref(), guard.as_ref())?;
        for path in [&dir, &guard] {
            if fs::read_dir(path)?.next().is_some() {
                return Err(io::Error::from(io::ErrorKind::AlreadyExists).into());
            }
        }
        let salt = draw_os_bytes::<32>().map_err(|_| io::Error::other("missing wallet entropy"))?;
        let key = derive(wallet_secret, &salt)?;
        let header = [salt.as_slice(), &seal(&key, &GUARD, &salt)?].concat();
        create(&guard.join(HEADER), &header)?;
        File::open(&guard)?.sync_all()?;
        create(&dir.join(HEADER), &seal(&key, &WORKING, &salt)?)?;
        File::open(&dir)?.sync_all()?;
        Self::open(dir, guard, wallet_secret)
    }

    /// Authenticate both headers, even for an empty book. A missing header,
    /// wrong unlock or unrelated backup cannot start a fresh payment history.
    pub fn open(
        dir: impl AsRef<Path>,
        guard: impl AsRef<Path>,
        wallet_secret: &Word,
    ) -> Result<Self, Error> {
        let (dir, guard) = paths(dir.as_ref(), guard.as_ref())?;
        let header = read(&guard.join(HEADER), 64 + OVERHEAD)?.ok_or(Error::Corrupt)?;
        let salt = header.get(..32).ok_or(Error::Corrupt)?;
        let key = derive(wallet_secret, salt)?;
        let book = Self { dir, guard, key };
        book.records()?;
        Ok(book)
    }

    pub(super) fn records(&self) -> Result<Records<'_>, Error> {
        // Independent handles coordinate threads, processes, and restored
        // working directories using the same guard. Drop releases the lock.
        let lock = regular(&self.guard.join(HEADER))?.ok_or(Error::Corrupt)?;
        lock.lock()?;
        let header = bounded(&lock, 64 + OVERHEAD)?;
        let (salt, sealed) = header.split_at_checked(32).ok_or(Error::Corrupt)?;
        let working = read(&self.dir.join(HEADER), 32 + OVERHEAD)?.ok_or(Error::Corrupt)?;
        for (context, bytes) in [(&GUARD, sealed), (&WORKING, working.as_slice())] {
            let saved =
                open_audit_note_opening(&self.key, context, bytes).map_err(|_| Error::Corrupt)?;
            if saved.as_slice() != salt {
                return Err(Error::Corrupt);
            }
        }
        Ok(Records {
            book: self,
            _lock: lock,
        })
    }
}

impl Records<'_> {
    fn location(&self, invoice: Word, slot: Slot) -> (Word, String) {
        let context = sha256(&[b"DRG/PaymentSlot/v1", &[slot as u8], &invoice]);
        let name = hmac_sha256(&self.book.key[..], &context);
        (
            context,
            format!("payment-{}", solana_address::Address::new_from_array(name)),
        )
    }

    pub(super) fn get(
        &self,
        invoice: Word,
        slot: Slot,
    ) -> Result<Option<Zeroizing<Vec<u8>>>, Error> {
        let (context, name) = self.location(invoice, slot);
        let bound = OVERHEAD + 4 + slot.size();
        let local = read(&self.book.dir.join(&name), bound)?;
        let Some(saved) = read(&self.book.guard.join(&name), bound)? else {
            return if local.is_none() {
                Ok(None)
            } else {
                Err(Error::Corrupt)
            };
        };
        if saved.len() != bound || local.as_ref().is_some_and(|v| v != &saved) {
            return Err(Error::Corrupt);
        }
        let mut bytes = open_audit_note_opening(&self.book.key, &context, &saved)
            .map_err(|_| Error::Corrupt)?;
        let len = u32::from_le_bytes(bytes[slot.size()..].try_into().unwrap()) as usize;
        if len > slot.size() || bytes[len..slot.size()].iter().any(|&b| b != 0) {
            return Err(Error::Corrupt);
        }
        bytes.truncate(len);
        if local.is_none() {
            // Also covers a crash between the two publications. Sync the
            // guard before repairing even if the original writer died.
            File::open(&self.book.guard)?.sync_all()?;
            publish(&self.book.dir, &name, &saved)?;
        }
        Ok(Some(bytes))
    }

    pub(super) fn put(&self, invoice: Word, slot: Slot, bytes: &[u8]) -> Result<(), Error> {
        if bytes.len() > slot.size() {
            return Err(Error::Corrupt);
        }
        if let Some(old) = self.get(invoice, slot)? {
            return if bytes == old.as_slice() {
                Ok(())
            } else {
                Err(Error::Conflict)
            };
        }
        // Fixed-size padding hides the length of the wallet's local alias.
        let mut padded = Zeroizing::new(vec![0; slot.size()]);
        padded[..bytes.len()].copy_from_slice(bytes);
        padded.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
        let (context, name) = self.location(invoice, slot);
        let saved = seal(&self.book.key, &context, &padded)?;
        publish(&self.book.guard, &name, &saved)?;
        publish(&self.book.dir, &name, &saved)
    }
}

fn regular(path: &Path) -> Result<Option<File>, Error> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.is_file() => Ok(Some(File::open(path)?)),
        Ok(_) => Err(Error::Corrupt),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.into()),
    }
}

fn bounded(file: &File, max: usize) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::new();
    file.take(max as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > max {
        return Err(Error::Corrupt);
    }
    Ok(bytes)
}

fn read(path: &Path, max: usize) -> Result<Option<Vec<u8>>, Error> {
    regular(path)?.map(|f| bounded(&f, max)).transpose()
}

fn create(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut opts = OpenOptions::new();
    opts.create_new(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut file = opts.open(path)?;
    file.write_all(bytes)?;
    file.sync_all()
}

// Called only under the exclusive guard lock and only for absent entries.
// Stage on the same filesystem, so a crash never publishes a partial record.
fn publish(dir: &Path, name: &str, bytes: &[u8]) -> Result<(), Error> {
    let random = draw_os_bytes::<32>().map_err(|_| io::Error::other("missing wallet entropy"))?;
    let tmp = dir.join(format!(
        ".pending-{}",
        solana_address::Address::new_from_array(random)
    ));
    create(&tmp, bytes)?;
    fs::rename(&tmp, dir.join(name))?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{sync::Barrier, thread};

    const SECRET: Word = [7; 32];
    const INVOICE: Word = [9; 32];

    struct Wallet {
        root: PathBuf,
        dir: PathBuf,
        guard: PathBuf,
    }

    impl Wallet {
        fn new() -> Self {
            let root = std::env::temp_dir().join(format!(
                "payment-{}",
                solana_address::Address::new_from_array(draw_os_bytes().unwrap())
            ));
            let dir = root.join("local");
            let guard = root.join("guard");
            for path in [&root, &dir, &guard] {
                fs::create_dir(path).unwrap();
            }
            PaymentBook::initialize(&dir, &guard, &SECRET).unwrap();
            Self { root, dir, guard }
        }

        fn open(&self) -> PaymentBook {
            PaymentBook::open(&self.dir, &self.guard, &SECRET).unwrap()
        }

        fn old_copy(&self) -> PaymentBook {
            let old = self.root.join("old");
            fs::create_dir(&old).unwrap();
            fs::copy(self.dir.join(HEADER), old.join(HEADER)).unwrap();
            PaymentBook::open(old, &self.guard, &SECRET).unwrap()
        }
    }

    impl Drop for Wallet {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.root).unwrap();
        }
    }

    #[test]
    fn wrong_unlock_guard_or_missing_history_fails_closed() {
        let wallet = Wallet::new();
        let other = Wallet::new();
        assert!(PaymentBook::open(&wallet.dir, &wallet.guard, &[8; 32]).is_err());
        assert!(PaymentBook::open(&wallet.dir, &other.guard, &SECRET).is_err());
        assert!(PaymentBook::initialize(&wallet.dir, &wallet.guard, &SECRET).is_err());
        assert!(PaymentBook::open(&wallet.dir, &wallet.dir, &SECRET).is_err());
        let active = wallet.open();
        let slot = Slot::Funded;
        let (_, name) = {
            let records = active.records().unwrap();
            records.put(INVOICE, slot, &[1; 32]).unwrap();
            records.location(INVOICE, slot)
        };
        fs::remove_file(wallet.guard.join(name)).unwrap();
        assert!(matches!(
            active.records().unwrap().get(INVOICE, slot),
            Err(Error::Corrupt)
        ));
        fs::remove_file(wallet.guard.join(HEADER)).unwrap();
        assert!(active.records().is_err());
        assert!(PaymentBook::open(&wallet.dir, &wallet.guard, &SECRET).is_err());
    }

    #[test]
    fn encrypted_approval_is_bound_to_invoice_and_book() {
        let wallet = Wallet::new();
        let book = wallet.open();
        let records = book.records().unwrap();
        let private = b"a private invoice with the payer's local alias";
        let slot = Slot::Approval;
        records.put(INVOICE, slot, private).unwrap();
        let (_, name) = records.location(INVOICE, slot);
        let (_, other_name) = records.location([1; 32], slot);
        let mut bytes = fs::read(wallet.dir.join(&name)).unwrap();
        assert!(!bytes.windows(private.len()).any(|v| v == private));
        assert!(!bytes.windows(32).any(|v| v == SECRET));
        assert_eq!(bytes.len(), OVERHEAD + 4 + slot.size());
        for dir in [&wallet.dir, &wallet.guard] {
            fs::write(dir.join(&other_name), &bytes).unwrap();
        }
        assert!(matches!(records.get([1; 32], slot), Err(Error::Corrupt)));
        let second = Wallet::new();
        let other = second.open();
        let other_records = other.records().unwrap();
        let (_, other_name) = other_records.location(INVOICE, slot);
        for dir in [&second.dir, &second.guard] {
            fs::write(dir.join(&other_name), &bytes).unwrap();
        }
        assert!(matches!(
            other_records.get(INVOICE, slot),
            Err(Error::Corrupt)
        ));
        bytes[32] ^= 1;
        for dir in [&wallet.dir, &wallet.guard] {
            fs::write(dir.join(&name), &bytes).unwrap();
        }
        assert!(matches!(records.get(INVOICE, slot), Err(Error::Corrupt)));
    }

    #[test]
    fn restored_devices_share_one_choice_and_recover_later_observations() {
        let wallet = Wallet::new();
        let a = wallet.open();
        let b = wallet.old_copy();
        let barrier = Barrier::new(2);
        let compete = |book: &PaymentBook, value| {
            barrier.wait();
            book.records()
                .unwrap()
                .put(INVOICE, Slot::Approval, &[value])
        };
        let pair = thread::scope(|scope| {
            let first = scope.spawn(|| compete(&a, 1));
            let second = compete(&b, 2);
            (first.join().unwrap(), second)
        });
        let winner = match pair {
            (Ok(()), Err(Error::Conflict)) => 1,
            (Err(Error::Conflict), Ok(())) => 2,
            _ => panic!("one approval must win"),
        };
        for book in [&a, &b] {
            assert_eq!(
                book.records()
                    .unwrap()
                    .get(INVOICE, Slot::Approval)
                    .unwrap()
                    .unwrap()
                    .as_slice(),
                &[winner]
            );
        }
        for slot in [Slot::Funded, Slot::Result] {
            let bytes = vec![3; slot.size()];
            a.records().unwrap().put(INVOICE, slot, &bytes).unwrap();
            let (_, name) = b.records().unwrap().location(INVOICE, slot);
            assert!(!b.dir.join(&name).exists());
            let recovered = PaymentBook::open(&b.dir, &wallet.guard, &SECRET).unwrap();
            assert_eq!(
                recovered
                    .records()
                    .unwrap()
                    .get(INVOICE, slot)
                    .unwrap()
                    .unwrap()
                    .as_slice(),
                bytes
            );
            assert_eq!(
                fs::read(b.dir.join(&name)).unwrap(),
                fs::read(wallet.guard.join(name)).unwrap()
            );
        }
    }
}
