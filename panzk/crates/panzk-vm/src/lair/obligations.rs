//! A parent Lair's ordered index of independent child obligations.
//!
//! The owner admits a child commitment and its designated finisher. Only
//! that finisher can attach a terminal commitment, once. These are signed
//! metadata assertions. The child consumer still checks the original
//! request, external receipt and authority for any economic action.
//!
//! Use one trusted publication directory for all replicas. Keep the parent
//! signer distinct from child signers. Replacing a controller does not
//! require the owner's key. Rotating the parent signing key is out of scope.
use super::continuation::archive;
use super::*;
use crate::wire::{WireError, WireReader, WireWriter};
use dsig_field::keccak::keccak256;
use std::path::Path;

type Key = [u8; MLDSA44_PK_LEN];
type Id = [u8; 32];
type Signature = [u8; MLDSA44_SIG_LEN];
type Result<T> = std::result::Result<T, WireError>;
const MAGIC: &[u8; 8] = b"LAIRJOB1";
const ACT: &[u8] = b"lair/obligation/v1";
const MAX_EVENTS: usize = 2048; // Even all-admission snapshots fit MAX_WIRE_BYTES.
const MAX_ROW: usize = 1 + 32 + MLDSA44_PK_LEN + MLDSA44_SIG_LEN;

#[derive(Clone)]
pub struct Authority {
    pub lair_id: LairId,
    pub owner: Key,
    pub executor: Key,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation {
    pub delegate: Key,
    pub terminal: Option<Id>,
}

pub struct Book {
    authority: Authority,
    latch: BeltLatch,
    rows: Vec<Vec<u8>>,
    entries: BTreeMap<Id, Obligation>,
}

/// Use exactly the same publication namespace as a dedicated order.
/// EquivocationProof compares the signing key, Lair ID and sequence,
/// regardless of child ID, application kernel, owner or previous head.
pub fn portal() -> Result<AnchorPortalHost> {
    AnchorPortalHost::new(keccak256(b"LSOLEVM1/latch"), 1, 6, false).map_err(WireError::nested)
}

fn slot(key: &Key, lair: LairId, seq: u64) -> Id {
    digest50(
        BELT_LATCH_MLDSA_CTX,
        &[key, &lair.to_le_bytes(), &seq.to_le_bytes()],
    )[..32]
        .try_into()
        .unwrap()
}

fn require(ok: bool, error: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(WireError::Invalid(error))
    }
}

// The actor signs a typed event bound to the previous authenticated head.
// The executor signs the BeltLatch entry over that event AND actor signature.
fn actor_message(head: &Digest50, event: &[u8]) -> Digest50 {
    digest50(ACT, &[head, event])
}

fn check_row(
    authority: &Authority,
    entries: &BTreeMap<Id, Obligation>,
    head: &Digest50,
    row: &[u8],
) -> Result<(Id, Obligation)> {
    let mut r = WireReader::new(row)?;
    let finish = r.flag()?;
    let id: Id = r.arr()?;
    require(id != [0; 32], "empty child commitment")?;
    let (actor, next) = if finish {
        let old = entries
            .get(&id)
            .ok_or(WireError::Invalid("unknown obligation"))?;
        let terminal: Id = r.arr()?;
        require(
            old.terminal.is_none() && terminal != [0; 32],
            "invalid completion",
        )?;
        (
            &old.delegate,
            Obligation {
                delegate: old.delegate,
                terminal: Some(terminal),
            },
        )
    } else {
        // Every admitted child must retain room for its completion.
        require(entries.len() < MAX_EVENTS / 2, "parent admission capacity")?;
        let delegate: Key = r.arr()?;
        require(
            !entries.contains_key(&id) && delegate != [0; MLDSA44_PK_LEN],
            "invalid admission",
        )?;
        (
            &authority.owner,
            Obligation {
                delegate,
                terminal: None,
            },
        )
    };
    let sig = r.take(MLDSA44_SIG_LEN)?;
    r.end()?;
    let event = &row[..row.len() - MLDSA44_SIG_LEN];
    require(
        mldsa44_verify(actor, &actor_message(head, event), ACT, sig),
        "wrong actor",
    )?;
    Ok((id, next))
}

impl Book {
    pub fn new(authority: Authority) -> Self {
        let head = digest50(
            b"lair/obligations/genesis/v1",
            &[
                &authority.lair_id.to_le_bytes(),
                &authority.owner,
                &authority.executor,
            ],
        );
        Self {
            latch: BeltLatch::new(authority.lair_id, head),
            authority,
            rows: Vec::new(),
            entries: BTreeMap::new(),
        }
    }

    pub fn entries(&self) -> &BTreeMap<Id, Obligation> {
        &self.entries
    }
    pub fn tip(&self) -> (u64, Digest50) {
        (self.latch.next_seq(), self.latch.head())
    }

    fn key(&self, seq: u64) -> Id {
        slot(&self.authority.executor, self.authority.lair_id, seq)
    }

    fn check_prefix(&self, p: &AnchorPortalHost, dir: &Path) -> Result<()> {
        require(
            p.vk_kernel() == keccak256(b"LSOLEVM1/latch"),
            "wrong publication namespace",
        )?;
        if let Some(entry) = self.latch.history().last() {
            let selected = archive::head(p, dir, self.key(entry.seq))?
                .ok_or(WireError::Invalid("missing parent decision"))?;
            require(
                archive::read(dir, selected)? == self.rows[entry.seq as usize],
                "parent history mismatch",
            )?;
            let receipt = archive::head(p, dir, selected)?
                .ok_or(WireError::Invalid("missing parent signature"))?;
            require(
                archive::read(dir, receipt)? == entry.signature,
                "parent signature mismatch",
            )?;
        }
        Ok(())
    }

    /// Call after restore and before reporting a current view. A pending
    /// signature also makes the old prefix stale. Use catch_up to reconcile.
    pub fn check_current(&self, p: &AnchorPortalHost, dir: &Path) -> Result<()> {
        self.check_prefix(p, dir)?;
        require(
            archive::head(p, dir, self.key(self.latch.next_seq()))?.is_none(),
            "stale parent tip",
        )
    }

    pub fn admit(
        &mut self,
        p: &AnchorPortalHost,
        dir: &Path,
        child: Id,
        delegate: Key,
        owner: &dyn WormholeSigner,
        executor: &dyn WormholeSigner,
    ) -> Result<bool> {
        require(owner.public_key() == self.authority.owner, "wrong owner")?;
        if let Some(old) = self.entries.get(&child) {
            self.check_current(p, dir)?;
            require(old.delegate == delegate, "different delegate")?;
            return Ok(false);
        }
        self.append(
            p,
            dir,
            [&[0][..], &child, &delegate].concat(),
            owner,
            executor,
        )
    }

    /// Supply a terminal ID only after the child-specific verifier accepts
    /// its binding to this exact admitted child.
    pub fn finish(
        &mut self,
        p: &AnchorPortalHost,
        dir: &Path,
        child: Id,
        terminal: Id,
        delegate: &dyn WormholeSigner,
        executor: &dyn WormholeSigner,
    ) -> Result<bool> {
        let old = self
            .entries
            .get(&child)
            .ok_or(WireError::Invalid("unknown obligation"))?;
        require(delegate.public_key() == old.delegate, "wrong delegate")?;
        if let Some(previous) = old.terminal {
            self.check_current(p, dir)?;
            require(previous == terminal, "conflicting terminal")?;
            return Ok(false);
        }
        self.append(
            p,
            dir,
            [&[1][..], &child, &terminal].concat(),
            delegate,
            executor,
        )
    }

    fn append(
        &mut self,
        p: &AnchorPortalHost,
        dir: &Path,
        mut row: Vec<u8>,
        actor: &dyn WormholeSigner,
        executor: &dyn WormholeSigner,
    ) -> Result<bool> {
        self.check_current(p, dir)?;
        require(self.rows.len() < MAX_EVENTS, "parent history capacity")?;
        require(
            executor.public_key() == self.authority.executor,
            "wrong executor",
        )?;
        let approval = actor
            .sign(&actor_message(&self.latch.head(), &row), ACT)
            .map_err(WireError::nested)?;
        row.extend(approval);
        let checked = check_row(&self.authority, &self.entries, &self.latch.head(), &row)?;
        // No executor signature before the complete signed actor decision
        // is durable. A rival draft for this sequence loses here.
        let draft = archive::commit(p, dir, self.key(self.latch.next_seq()), &row)?;
        self.install(p, dir, draft, row, checked, executor)?;
        Ok(true)
    }

    fn install(
        &mut self,
        p: &AnchorPortalHost,
        dir: &Path,
        draft: Id,
        row: Vec<u8>,
        (id, next): (Id, Obligation),
        executor: &dyn WormholeSigner,
    ) -> Result<()> {
        let _lock = archive::signing_lock(dir, draft)?;
        let saved = archive::head(p, dir, draft)?
            .map(|v| archive::read(dir, v))
            .transpose()?;
        let signer = Recorded {
            p,
            dir,
            draft,
            saved,
            executor,
            key: &self.authority.executor,
        };
        self.latch
            .emit(&signer, digest50(ACT, &[&row]))
            .map_err(WireError::nested)?;
        self.entries.insert(id, next);
        self.rows.push(row);
        Ok(())
    }

    /// Replay published events, including a selected row interrupted before
    /// its executor signature. No owner or child signing keys are needed.
    pub fn catch_up(
        &mut self,
        p: &AnchorPortalHost,
        dir: &Path,
        executor: &dyn WormholeSigner,
    ) -> Result<usize> {
        self.check_prefix(p, dir)?;
        let before = self.rows.len();
        while let Some(draft) = archive::head(p, dir, self.key(self.latch.next_seq()))? {
            require(self.rows.len() < MAX_EVENTS, "parent history capacity")?;
            let row = archive::read(dir, draft)?;
            let checked = check_row(&self.authority, &self.entries, &self.latch.head(), &row)?;
            self.install(p, dir, draft, row, checked, executor)?;
        }
        Ok(self.rows.len() - before)
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut w = WireWriter::new();
        w.raw(MAGIC);
        w.u32(self.rows.len() as u32);
        for (row, entry) in self.rows.iter().zip(self.latch.history()) {
            w.blob(row);
            w.raw(&entry.signature);
        }
        w.finish()
    }

    /// Authenticate a snapshot at the independently retained tip. This
    /// validates a prefix only; check_current also detects later decisions.
    pub fn restore(authority: Authority, bytes: &[u8], tip: (u64, Digest50)) -> Result<Self> {
        let mut r = WireReader::new(bytes)?;
        require(r.take(8)? == MAGIC, "parent version")?;
        let count = r.count(MLDSA44_SIG_LEN * 2 + 69, MAX_EVENTS)?;
        let mut book = Self::new(authority);
        let genesis = book.latch.head();
        let mut head = genesis;
        let mut history = Vec::with_capacity(count);
        for seq in 0..count {
            let row = r.blob(MAX_ROW)?;
            let (id, next) = check_row(&book.authority, &book.entries, &head, row)?;
            let payload = digest50(ACT, &[row]);
            let lair_id = book.authority.lair_id;
            let next_head = BeltLatchEntry::compute_next_head(lair_id, seq as u64, &head, &payload);
            history.push(BeltLatchEntry {
                lair_id,
                seq: seq as u64,
                prev_head: head,
                payload_digest: payload,
                next_head,
                signer_pk: book.authority.executor,
                signature: r.arr()?,
            });
            book.rows.push(row.to_vec());
            book.entries.insert(id, next);
            head = next_head;
        }
        r.end()?;
        book.latch = BeltLatch::from_signed_history(
            book.authority.lair_id,
            genesis,
            tip,
            &book.authority.executor,
            history,
        )
        .map_err(WireError::nested)?;
        Ok(book)
    }
}

// BeltLatch::emit invokes this before advancing its head. Verify the
// executor and publish its signature before exposing a committed row.
struct Recorded<'a> {
    p: &'a AnchorPortalHost,
    dir: &'a Path,
    draft: Id,
    saved: Option<Vec<u8>>,
    executor: &'a dyn WormholeSigner,
    key: &'a Key,
}
impl WormholeSigner for Recorded<'_> {
    fn public_key(&self) -> Key {
        *self.key
    }
    fn sign(&self, msg: &[u8], ctx: &[u8]) -> std::result::Result<Signature, CapTpError> {
        let sig: Signature = if let Some(bytes) = &self.saved {
            bytes
                .as_slice()
                .try_into()
                .map_err(|_| CapTpError::SigningFailed)?
        } else {
            self.executor.sign(msg, ctx)?
        };
        if !mldsa44_verify(self.key, msg, ctx, &sig) {
            return Err(CapTpError::SigningFailed);
        }
        if self.saved.is_none() {
            archive::commit(self.p, self.dir, self.draft, &sig)
                .map_err(|_| CapTpError::SigningFailed)?;
        }
        Ok(sig)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::captp_vat::MlDsa44VatSigner as Signer;
    use std::fs;

    struct LostAck<'a>(&'a Signer);
    impl WormholeSigner for LostAck<'_> {
        fn public_key(&self) -> Key {
            self.0.public_key()
        }
        fn sign(&self, msg: &[u8], ctx: &[u8]) -> std::result::Result<Signature, CapTpError> {
            let _lost = self.0.sign(msg, ctx)?;
            Err(CapTpError::SigningFailed)
        }
    }

    #[test]
    fn one_lair_finishes_out_of_order_after_departure() {
        let dir = std::env::temp_dir().join(format!(
            "lair-book-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        let p = portal().unwrap();
        let [owner, executor, alice, bob] = [1, 2, 3, 4].map(|seed| Signer::from_seed([seed; 32]));
        let authority = Authority {
            lair_id: 42,
            owner: owner.public_key(),
            executor: executor.public_key(),
        };
        let mut book = Book::new(authority.clone());
        let (a, b) = ([5; 32], [6; 32]);
        assert!(
            book.admit(&p, &dir, a, alice.public_key(), &owner, &executor)
                .unwrap()
        );
        assert!(
            book.admit(&p, &dir, b, bob.public_key(), &owner, &executor)
                .unwrap()
        );
        assert!(
            !book
                .admit(&p, &dir, a, alice.public_key(), &owner, &executor)
                .unwrap()
        );
        assert!(
            book.admit(&p, &dir, b, alice.public_key(), &owner, &executor)
                .is_err()
        );
        drop(owner);
        let snapshot = book.encode();
        let pin = book.tip();
        let stale = || Book::restore(authority.clone(), &snapshot, pin).unwrap();
        assert!(
            book.admit(&p, &dir, [9; 32], alice.public_key(), &alice, &executor)
                .is_err()
        );
        assert!(
            book.finish(&p, &dir, b, [7; 32], &alice, &executor)
                .is_err()
        );
        assert_eq!(book.tip(), pin);
        assert!(
            book.finish(&p, &dir, b, [7; 32], &bob, &LostAck(&executor))
                .is_err()
        );
        assert_eq!(book.tip(), pin);
        assert!(stale().check_current(&p, &dir).is_err());
        // Even another valid actor cannot reuse the reserved latch sequence.
        assert!(
            stale()
                .finish(&p, &dir, a, [8; 32], &alice, &executor)
                .is_err()
        );
        let mut other = stale();
        drop(bob);
        assert_eq!(other.catch_up(&p, &dir, &executor).unwrap(), 1);
        assert_eq!(other.entries()[&a].terminal, None);
        assert_eq!(other.entries()[&b].terminal, Some([7; 32]));
        assert!(
            other
                .finish(&p, &dir, a, [8; 32], &alice, &executor)
                .unwrap()
        );
        assert!(
            !other
                .finish(&p, &dir, a, [8; 32], &alice, &executor)
                .unwrap()
        );
        assert!(
            other
                .finish(&p, &dir, a, [9; 32], &alice, &executor)
                .is_err()
        );
        assert_eq!(other.tip().0, 4);
        assert!(Book::restore(authority.clone(), &snapshot, other.tip()).is_err());
        let mut corrupt = other.encode();
        *corrupt.last_mut().unwrap() ^= 1;
        assert!(Book::restore(authority.clone(), &corrupt, other.tip()).is_err());
        let mut cold = Book::new(authority);
        assert_eq!(cold.catch_up(&p, &dir, &LostAck(&executor)).unwrap(), 4);
        cold.check_current(&p, &dir).unwrap();
        assert_eq!(cold.encode(), other.encode());
        assert_eq!(cold.entries(), other.entries());
        fs::remove_dir_all(dir).unwrap();
    }
}
