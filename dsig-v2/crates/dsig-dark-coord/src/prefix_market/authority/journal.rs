//! Durable replay of signed market decisions under one local writer.
//!
//! The owner supplies the original enrollment and an independently retained
//! prefix pin. A successful open may recover a later publication whose reply
//! was lost. Reopening verifies the signed reservations, proofs and claims
//! with the live ledger rules. No serialized balances or spent flags are
//! accepted as evidence. Offers alone reserve nothing.
//!
//! Keep the directory private: redemption records include the claim openings.
//! Requires an honest local clock, atomic same-directory rename, durable sync,
//! and no deletion/replacement of committed records by the host. A pin can
//! detect loss of its own history, but cannot arbitrate forks beyond it.
use super::{Approval, Ledger, Offer};
use crate::{
    Error,
    pq_adaptor_sig::PqPublicKey,
    prefix_market::{Accounts, Claim, Leg, MAX_LEGS, Receipt, wire::take},
};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
};

const RESERVE: u8 = 1;
const POST: u8 = 2;
const COLLECT: u8 = 3;
const EXPIRE: u8 = 4;
const HEADER: usize = 1 + 8 + 8;
const ORIGIN: &str = "origin";
const STAGING: &str = "pending";

/// Public checkpoint. Sequence numbers count committed events, independently
/// of the book serial (which advances only on reservation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pin {
    pub seq: u64,
    pub digest: [u8; 32],
}

impl Pin {
    fn origin(
        domain: [u8; 32],
        assets: [[u8; 32]; 2],
        keys: &[PqPublicKey; 3],
        balances: Accounts,
    ) -> Self {
        let mut h = blake3::Hasher::new_derive_key("prefix-market/journal/origin/v1");
        h.update(&domain);
        for asset in assets {
            h.update(&asset);
        }
        for key in keys {
            let bytes = key.to_bytes();
            h.update(&(bytes.len() as u64).to_le_bytes()).update(&bytes);
        }
        for x in balances.into_iter().flatten() {
            h.update(&x.to_le_bytes());
        }
        Self {
            seq: 0,
            digest: h.finalize().into(),
        }
    }

    fn advance(self, body: &[u8]) -> Result<Self, Error> {
        if body.len() > HEADER + Receipt::MAX_BYTES {
            return Err(Error::Shape);
        }
        let seq = self.seq.checked_add(1).ok_or(Error::Shape)?;
        let mut h = blake3::Hasher::new_derive_key("prefix-market/journal/step/v1");
        h.update(&self.digest)
            .update(&seq.to_le_bytes())
            .update(body);
        Ok(Self {
            seq,
            digest: h.finalize().into(),
        })
    }
}

pub struct Journal {
    path: PathBuf,
    directory: File,
    // The origin inode is never replaced during the lifetime of this ledger.
    _lock: File,
    pin: Pin,
    ledger: Option<Ledger>,
}

// Keep I/O failures separate from rejected authorizations.
fn storage(_: io::Error) -> Error {
    Error::Channel
}

fn event(tag: u8, now: u64, serial: u64) -> Vec<u8> {
    let mut bytes = vec![tag];
    bytes.extend(now.to_le_bytes());
    bytes.extend(serial.to_le_bytes());
    bytes
}

fn approval(cursor: &mut &[u8]) -> Result<Approval, Error> {
    let n = u32::from_le_bytes(take(cursor)?) as usize;
    let (bytes, rest) = cursor.split_at_checked(n).ok_or(Error::Encoding)?;
    *cursor = rest;
    Approval::from_bytes(bytes)
}

fn replay(ledger: &mut Ledger, mut cursor: &[u8]) -> Result<(), Error> {
    let [tag] = take(&mut cursor)?;
    let now = u64::from_le_bytes(take(&mut cursor)?);
    let serial = u64::from_le_bytes(take(&mut cursor)?);
    match tag {
        RESERVE => {
            if serial != ledger.serial() {
                return Err(Error::Admission);
            }
            let deadline = u64::from_le_bytes(take(&mut cursor)?);
            let maturity = u64::from_le_bytes(take(&mut cursor)?);
            let [count] = take(&mut cursor)?;
            if count as usize > MAX_LEGS {
                return Err(Error::Encoding);
            }
            let mut legs = Vec::with_capacity(count as usize);
            for _ in 0..count {
                let [payer, payee, asset, selector, lo, hi] = take(&mut cursor)?;
                legs.push(Leg {
                    payer,
                    payee,
                    asset,
                    selector,
                    clauses: [lo, hi].map(|v| (v != u8::MAX).then_some(v)),
                });
            }
            let offer = ledger.offer(deadline, maturity, &legs)?;
            let votes = [
                approval(&mut cursor)?,
                approval(&mut cursor)?,
                approval(&mut cursor)?,
            ];
            if !cursor.is_empty() {
                return Err(Error::Encoding);
            }
            ledger.reserve(now, &offer, votes.each_ref())?;
            Ok(())
        }
        POST => ledger.post(now, serial, &Receipt::from_bytes(cursor)?),
        COLLECT => ledger.collect(now, serial, &Claim::from_bytes(cursor)?),
        EXPIRE if cursor.is_empty() => ledger.expire(now, serial),
        _ => Err(Error::Encoding),
    }
}

impl Journal {
    /// Issue a new local ledger only in a new directory. Its parent must
    /// already exist. The caller is responsible for genuine starting funds.
    pub fn create(
        path: impl AsRef<Path>,
        domain: [u8; 32],
        assets: [[u8; 32]; 2],
        keys: [PqPublicKey; 3],
        balances: Accounts,
    ) -> Result<Self, Error> {
        let pin = Pin::origin(domain, assets, &keys, balances);
        let ledger = Ledger::new(domain, assets, keys, balances)?;
        let path = path.as_ref().to_path_buf();
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut dir = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut dir, 0o700);
        dir.create(&path).map_err(storage)?;
        let directory = File::open(&path).map_err(storage)?;
        let mut lock = File::create_new(path.join(ORIGIN)).map_err(storage)?;
        lock.try_lock().map_err(|_| Error::Channel)?;
        lock.write_all(&pin.digest).map_err(storage)?;
        lock.sync_all().map_err(storage)?;
        directory.sync_all().map_err(storage)?;
        File::open(parent)
            .and_then(|p| p.sync_all())
            .map_err(storage)?;
        Ok(Self {
            path,
            directory,
            _lock: lock,
            pin,
            ledger: Some(ledger),
        })
    }

    /// Never creates a missing ledger. The supplied pin must appear exactly
    /// at its sequence. Accept a durable suffix to cover a lost reply.
    pub fn open(
        path: impl AsRef<Path>,
        domain: [u8; 32],
        assets: [[u8; 32]; 2],
        keys: [PqPublicKey; 3],
        balances: Accounts,
        known: Pin,
    ) -> Result<Self, Error> {
        let path = path.as_ref().to_path_buf();
        let directory = File::open(&path).map_err(storage)?;
        let mut lock = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path.join(ORIGIN))
            .map_err(storage)?;
        lock.try_lock().map_err(|_| Error::Channel)?;
        let mut pin = Pin::origin(domain, assets, &keys, balances);
        let mut digest = [0; 32];
        lock.read_exact(&mut digest).map_err(storage)?;
        if digest != pin.digest || lock.metadata().map_err(storage)?.len() != 32 {
            return Err(Error::Admission);
        }
        let mut ledger = Ledger::new(domain, assets, keys, balances)?;
        let mut length = 0u64;
        for entry in fs::read_dir(&path).map_err(storage)? {
            let entry = entry.map_err(storage)?;
            if entry.file_name() == ORIGIN || entry.file_name() == STAGING {
                continue;
            }
            // Read each canonical consecutive path below. Counting all
            // records first also detects internal gaps or stray files.
            length = length.checked_add(1).ok_or(Error::Shape)?;
        }
        let mut seen = pin == known;
        for seq in 1..=length {
            let file = File::open(path.join(format!("{seq:020}"))).map_err(storage)?;
            let len = usize::try_from(file.metadata().map_err(storage)?.len())
                .map_err(|_| Error::Shape)?;
            if !(HEADER + 32..=HEADER + Receipt::MAX_BYTES + 32).contains(&len) {
                return Err(Error::Encoding);
            }
            let mut body = vec![0; len - 32];
            let mut file = file;
            file.read_exact(&mut body).map_err(storage)?;
            file.read_exact(&mut digest).map_err(storage)?;
            pin = pin.advance(&body)?;
            if pin.digest != digest {
                return Err(Error::Encoding);
            }
            replay(&mut ledger, &body)?;
            seen |= pin == known;
        }
        if !seen {
            return Err(Error::Admission);
        }
        // A prior writer may have dropped between rename and directory sync.
        directory.sync_all().map_err(storage)?;
        Ok(Self {
            path,
            directory,
            _lock: lock,
            pin,
            ledger: Some(ledger),
        })
    }

    pub fn pin(&self) -> Pin {
        self.pin
    }

    pub fn ledger(&self) -> Result<&Ledger, Error> {
        self.ledger.as_ref().ok_or(Error::Channel)
    }

    /// The private staging name is never replayed. If writing or syncing
    /// fails, only a new open may resolve whether the event was published.
    fn append<T>(
        &mut self,
        bytes: Vec<u8>,
        apply: impl FnOnce(&mut Ledger) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let next = self.pin.advance(&bytes)?;
        let mut ledger = self.ledger.take().ok_or(Error::Channel)?;
        let answer = match apply(&mut ledger) {
            Ok(answer) => answer,
            Err(e) => {
                self.ledger = Some(ledger);
                return Err(e);
            }
        };
        let pending = self.path.join(STAGING);
        let mut file = File::create(&pending).map_err(storage)?;
        file.write_all(&bytes).map_err(storage)?;
        file.write_all(&next.digest).map_err(storage)?;
        file.sync_all().map_err(storage)?;
        fs::rename(pending, self.path.join(format!("{:020}", next.seq))).map_err(storage)?;
        self.directory.sync_all().map_err(storage)?;
        self.pin = next;
        self.ledger = Some(ledger);
        Ok(answer)
    }

    pub fn reserve(
        &mut self,
        now: u64,
        offer: &Offer,
        votes: [&Approval; 3],
    ) -> Result<u64, Error> {
        let mut bytes = event(RESERVE, now, offer.serial());
        bytes.extend(offer.deadline().to_le_bytes());
        bytes.extend(offer.maturity().to_le_bytes());
        let legs = offer.program().legs();
        bytes.push(u8::try_from(legs.len()).map_err(|_| Error::Shape)?);
        for leg in legs {
            bytes.extend([leg.payer, leg.payee, leg.asset, leg.selector]);
            bytes.extend(leg.clauses.map(|c| c.unwrap_or(u8::MAX)));
        }
        for vote in votes {
            let frame = vote.to_bytes();
            bytes.extend(
                u32::try_from(frame.len())
                    .map_err(|_| Error::Shape)?
                    .to_le_bytes(),
            );
            bytes.extend(frame);
        }
        self.append(bytes, |ledger| ledger.reserve(now, offer, votes))
    }

    pub fn post(&mut self, now: u64, serial: u64, receipt: &Receipt) -> Result<(), Error> {
        let mut bytes = event(POST, now, serial);
        bytes.extend(receipt.to_bytes());
        self.append(bytes, |ledger| ledger.post(now, serial, receipt))
    }

    pub fn collect(&mut self, now: u64, serial: u64, claim: &Claim) -> Result<(), Error> {
        let mut bytes = event(COLLECT, now, serial);
        bytes.extend(claim.to_bytes());
        self.append(bytes, |ledger| ledger.collect(now, serial, claim))
    }

    pub fn expire(&mut self, now: u64, serial: u64) -> Result<(), Error> {
        self.append(event(EXPIRE, now, serial), |ledger| {
            ledger.expire(now, serial)
        })
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use crate::{pq_adaptor_sig::PqSecretKey, prefix_market::authority::Consent};
    use std::{array, env, process::Command, time::SystemTime};

    const DOMAIN: [u8; 32] = [24; 32];
    const ASSETS: [[u8; 32]; 2] = [[1; 32], [2; 32]];
    const START: Accounts = [[128, 0], [0, 128], [0, 0]];
    const CHILD: &str = "DWW_PREFIX_RESERVING_CHILD";

    // Each signer lives only in the issuing process. The parent keeps the
    // public registry and first acknowledged prefix outside ledger storage.
    fn issue(home: &Path) {
        let signers: [_; 3] = array::from_fn(|_| PqSecretKey::keygen_default().unwrap().1);
        let keys = signers.each_ref().map(|s| s.pk.clone());
        for (i, k) in keys.iter().enumerate() {
            fs::write(home.join(format!("key-{i}")), k.to_bytes()).unwrap();
        }
        let mut journal =
            Journal::create(home.join("events"), DOMAIN, ASSETS, keys, START).unwrap();
        let legs = [
            Leg {
                payer: 0,
                payee: 1,
                asset: 0,
                selector: 0,
                clauses: [Some(0), Some(2)],
            },
            Leg {
                payer: 1,
                payee: 2,
                asset: 1,
                selector: 1,
                clauses: [Some(1), None],
            },
        ];
        for (index, deadline) in [7, 5].into_iter().enumerate() {
            let offer = journal
                .ledger()
                .unwrap()
                .offer(deadline, 12, &legs)
                .unwrap();
            let entries: [_; 3] =
                array::from_fn(|i| offer.program().submit(i, [123, 456]).unwrap());
            let roots = entries.each_ref().map(|e| e.1);
            let votes = array::from_fn(|i| {
                let scope = if i == 1 {
                    Consent::Roster(roots)
                } else {
                    Consent::Own
                };
                entries[i].0.authorize(&offer, &signers[i], scope).unwrap()
            });
            let serial = journal.reserve(1, &offer, votes.each_ref()).unwrap();
            assert_eq!(serial, index as u64);
            if index == 0 {
                fs::write(home.join("first-pin"), journal.pin().digest).unwrap();
            }
        }
        // Deliberately omit a reply on the second book and skip Rust Drop.
        std::process::exit(0);
    }

    #[test]
    fn recover_overlapping_books_and_expire_in_deadline_order() {
        if let Some(home) = env::var_os(CHILD) {
            return issue(Path::new(&home));
        }
        let nanos = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let home = env::temp_dir().join(format!("prefix-books-{}-{nanos}", std::process::id()));
        fs::create_dir(&home).unwrap();
        let status = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                concat!(
                    module_path!(),
                    "::recover_overlapping_books_and_expire_in_deadline_order"
                )
                .split_once("::")
                .unwrap()
                .1,
            ])
            .env(CHILD, &home)
            .status()
            .unwrap();
        assert!(status.success());

        let keys: [_; 3] = array::from_fn(|i| {
            let bytes = fs::read(home.join(format!("key-{i}"))).unwrap();
            PqPublicKey::from_bytes(&bytes).unwrap()
        });
        let first = Pin {
            seq: 1,
            digest: fs::read(home.join("first-pin"))
                .unwrap()
                .try_into()
                .unwrap(),
        };
        let open = |pin| {
            Journal::open(
                home.join("events"),
                DOMAIN,
                ASSETS,
                keys.clone(),
                START,
                pin,
            )
            .unwrap()
        };
        let mut journal = open(first);
        assert_eq!(journal.pin().seq, 2);
        assert_eq!(journal.ledger().unwrap().serial(), 2);
        assert_eq!(journal.ledger().unwrap().available(), [[0, 0]; 3]);
        journal.expire(5, 1).unwrap();
        let released = journal.pin();
        drop(journal);
        let mut journal = open(released);
        assert_eq!(
            journal.ledger().unwrap().available(),
            [[64, 0], [0, 64], [0, 0]]
        );
        assert_eq!(journal.ledger().unwrap().book(0).unwrap().deadline(), 7);
        assert!(journal.ledger().unwrap().book(1).is_none());
        journal.expire(7, 0).unwrap();
        drop(journal);
        let settled = open(first);
        assert_eq!(settled.pin().seq, 4);
        assert_eq!(settled.ledger().unwrap().available(), START);
        assert_eq!(settled.ledger().unwrap().serial(), 2);
        drop(settled);
        fs::remove_dir_all(home).unwrap();
    }
}
