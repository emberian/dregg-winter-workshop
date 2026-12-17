//! A single ordered D12 ledger for funding, collection and timeout.
//!
//! The host protects this private directory against replacement and rollback.
//! A copy can fork. Clients retain pins and consult the same authoritative host.
//! The caller verifies each transition before committing. The adapter serializes
//! writers and preserves prior commitments and consumption records.
//! Drop handles before inference or any call that opens this directory again.
use super::{draw_os_bytes, ledger::MAX_LEDGER_BYTES, ChainShieldedPool};
use dreggference_wire::receipt::sha256;
use std::{
    collections::HashSet,
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};

#[path = "retained.rs"]
mod retained;
#[path = "ordered_funding.rs"]
mod ordered_funding;
#[cfg(test)]
#[path = "retained_tests.rs"]
mod retained_tests;
pub use ordered_funding::FundingAward;
pub use retained::{
    circulation_binding, circulation_digest, private_payment_binding, reserved_exit_digest,
    retain_effect, RetainTerms, CIRCULATION_CONTEXT, RESERVED_EXIT_CONTEXT, RETAIN_CONTEXT,
};

type Pin = [u8; 32];
const HEAD: &str = "market-head";
const PREFIX: &str = "market-ledger-";
const DOMAIN: &[u8] = b"DREGGFI/LOCAL-MARKET/HEAD/v1";
// One initial pool plus at most one checkpoint per added leaf.
const MAX_PINS: usize = 8193;

fn io_error(e: io::Error) -> String {
    e.to_string()
}

fn read(path: &Path, max: usize) -> Result<Vec<u8>, String> {
    let meta = path.symlink_metadata().map_err(io_error)?;
    if !meta.is_file() || meta.len() > max as u64 {
        return Err("invalid market checkpoint file".into());
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    File::open(path)
        .map_err(io_error)?
        .take(max as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(io_error)?;
    if bytes.len() as u64 != meta.len() {
        return Err("market checkpoint changed during read".into());
    }
    Ok(bytes)
}

fn snapshot_path(root: &Path, pin: Pin) -> PathBuf {
    root.join(format!(
        "{PREFIX}{}",
        solana_address::Address::new_from_array(pin)
    ))
}

fn head_bytes(pins: &[Pin]) -> Vec<u8> {
    let mut bytes = pins.concat();
    let checksum = sha256(&[DOMAIN, &bytes]);
    bytes.extend(checksum);
    bytes
}

fn load_head(path: &Path) -> Result<Vec<Pin>, String> {
    let bytes = read(path, (MAX_PINS + 1) * 32)?;
    let (raw, tag) = bytes.split_at(bytes.len().checked_sub(32).ok_or("truncated market head")?);
    if raw.len() % 32 != 0 || tag != sha256(&[DOMAIN, raw]) {
        return Err("invalid market head".into());
    }
    let pins: Vec<Pin> = raw
        .chunks_exact(32)
        .map(|p| p.try_into().unwrap())
        .collect();
    if pins.iter().collect::<HashSet<_>>().len() != pins.len() {
        return Err("duplicate market history entry".into());
    }
    Ok(pins)
}

// The immutable snapshot becomes durable before its pin can appear in HEAD.
// An orphan left by a crash is harmless and can be adopted by an exact retry.
fn publish(dir: &File, path: &Path, bytes: &[u8], replace: bool) -> Result<(), String> {
    let nonce = draw_os_bytes::<16>().map_err(|_| "market staging entropy unavailable")?;
    let tmp = path.with_file_name(format!(".market-{:032x}", u128::from_le_bytes(nonce)));
    let mut file = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(&tmp)
        .map_err(io_error)?;
    let result = (|| -> Result<(), String> {
        file.write_all(bytes).map_err(io_error)?;
        file.sync_all().map_err(io_error)?;
        if replace {
            fs::rename(&tmp, path).map_err(io_error)?;
        } else {
            match fs::hard_link(&tmp, path) {
                Ok(()) => (),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                    if read(path, bytes.len())? != bytes {
                        return Err("conflicting immutable market checkpoint".into());
                    }
                }
                Err(e) => return Err(io_error(e)),
            }
        }
        dir.sync_all().map_err(io_error)
    })();
    if !replace || result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}

#[cfg(test)]
thread_local! {
    static FULL_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static MARKER_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub struct LocalMarket {
    root: PathBuf,
    directory: File,
    history: Vec<Pin>,
    pool: Option<ChainShieldedPool>,
    uncertain: bool,
}

/// A wallet can reconstruct this effect without unrelated ledger entries.
/// Both the channel and spend statements must already have been verified.
/// The checkpoint covers all predecessor state. The new root covers the
/// ordered receipt, optional refund, and three withdrawal commitments.
pub fn payout_effect(
    base: Pin,
    root: Pin,
    channel: Pin,
    mut spent: [Pin; 2],
    asset: Pin,
    due: u64,
    deliveries: &[Vec<u8>],
) -> Pin {
    use dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash;
    spent.sort_unstable();
    let memo = pool5_joinsplit_memo_hash(&deliveries.iter().map(Vec::as_slice).collect::<Vec<_>>());
    sha256(&[
        b"DREGGFI/PAYOUT-EFFECT/v1",
        &base,
        &root,
        &channel,
        &spent[0],
        &spent[1],
        &asset,
        &due.to_le_bytes(),
        &memo,
    ])
}

impl ChainShieldedPool {
    /// Identify one atomic PayWord payout in a verified append-only history.
    /// Used both before publication and when reconstructing a lost reply.
    /// This is a comparison of effects, never proof verification.
    pub fn payout_effect_since(
        &self,
        before: &Self,
        base: Pin,
        channel: Pin,
        asset: Pin,
        due: u64,
    ) -> Result<Pin, String> {
        let invalid = || "not an isolated PayWord claim and withdrawal".to_string();
        let start = before.published_memos.len();
        let added = self.published_memos.get(start..).ok_or_else(invalid)?;
        let first = before.tree.len();
        let refund = match added.len() {
            1 => None,
            2 => Some((first + 1, start + 1)),
            _ => return Err(invalid()),
        };
        if due == 0
            || self.pool_scope != before.pool_scope
            || before.vault_balance(&asset).checked_sub(due) != Some(self.vault_balance(&asset))
            || self.tree.len() != first + added.len() as u32 + 3
            || self.payword_refunds.get(&channel) != Some(&refund)
            || self.payword_refunds.len() != before.payword_refunds.len() + 1
            || before.is_nullifier_spent(&channel)
            || !self.is_nullifier_spent(&channel)
            || self.spent_nullifier_count() != before.spent_nullifier_count() + 3
        {
            return Err(invalid());
        }
        let mut new = self
            .spent_nullifiers
            .difference(&before.spent_nullifiers)
            .copied()
            .filter(|nf| *nf != channel);
        let spent = [
            new.next().ok_or_else(invalid)?,
            new.next().ok_or_else(invalid)?,
        ];
        if new.next().is_some() {
            return Err(invalid());
        }
        Ok(payout_effect(
            base,
            self.current_root(),
            channel,
            spent,
            asset,
            due,
            added,
        ))
    }
}

impl LocalMarket {
    /// Opens or creates a private market directory. The exclusive lock blocks
    /// competing opens until drop and survives replacement of the head file.
    pub fn open(root: &Path) -> Result<Self, String> {
        match fs::DirBuilder::new().mode(0o700).create(root) {
            Ok(()) => {
                let parent = root
                    .parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .unwrap_or(Path::new("."));
                File::open(parent)
                    .and_then(|d| d.sync_all())
                    .map_err(io_error)?;
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
            Err(e) => return Err(io_error(e)),
        }
        if !root.symlink_metadata().map_err(io_error)?.is_dir() {
            return Err("market root must be a directory".into());
        }
        let root = root.canonicalize().map_err(io_error)?;
        let directory = File::open(&root).map_err(io_error)?;
        directory.lock().map_err(io_error)?;
        let head = root.join(HEAD);
        if !head.try_exists().map_err(io_error)? {
            for entry in root.read_dir().map_err(io_error)? {
                if entry
                    .map_err(io_error)?
                    .file_name()
                    .as_encoded_bytes()
                    .starts_with(PREFIX.as_bytes())
                {
                    return Err("market history missing, restore the protected head".into());
                }
            }
            publish(&directory, &head, &head_bytes(&[]), false)?;
        }
        let history = load_head(&head)?;
        let mut market = Self {
            root,
            directory,
            history,
            pool: None,
            uncertain: false,
        };
        if let Some(pin) = market.pin() {
            market.pool = Some(market.snapshot(pin)?);
        }
        market.finish_interrupted_funding()?;
        market.directory.sync_all().map_err(io_error)?;
        Ok(market)
    }

    pub fn pool(&self) -> Option<&ChainShieldedPool> {
        self.pool.as_ref()
    }
    pub fn pin(&self) -> Option<Pin> {
        self.history.last().copied()
    }

    pub fn contains(&self, pin: Pin) -> Result<bool, String> {
        if self.uncertain {
            return Err("reopen market after uncertain publication".into());
        }
        Ok(self.history.contains(&pin))
    }

    /// Returns None for the initial committed snapshot. Unknown pins fail.
    pub fn predecessor(&self, pin: Pin) -> Result<Option<Pin>, String> {
        if !self.contains(pin)? {
            return Err("unknown market pin".into());
        }
        let index = self.history.iter().position(|p| *p == pin).unwrap();
        Ok(index.checked_sub(1).map(|i| self.history[i]))
    }

    fn read_snapshot(&self, pin: Pin) -> Result<ChainShieldedPool, String> {
        let bytes = read(&snapshot_path(&self.root, pin), MAX_LEDGER_BYTES)?;
        #[cfg(test)]
        FULL_READS.with(|n| n.set(n.get() + 1));
        ChainShieldedPool::reopen_ledger(&bytes, pin)
    }

    pub fn snapshot(&self, pin: Pin) -> Result<ChainShieldedPool, String> {
        if !self.contains(pin)? {
            return Err("uncommitted market checkpoint".into());
        }
        self.read_snapshot(pin)
    }

    /// Locate the first accepted checkpoint containing a spent nullifier.
    /// Commit preserves old spends, so recovery needs logarithmic reads.
    pub fn first_spend(&self, nf: Pin) -> Result<Option<Pin>, String> {
        if self.uncertain {
            return Err("reopen market after uncertain publication".into());
        }
        if nf == [0; 32] {
            return Err("invalid nullifier query".into());
        }
        let Some(head) = self.pool() else {
            return Ok(None);
        };
        if !head.is_nullifier_spent(&nf) {
            return Ok(None);
        }
        let (mut left, mut right) = (0, self.history.len() - 1);
        while left < right {
            let mid = left + (right - left) / 2;
            // Use only pins from the locked history. Authenticate the entire
            // file, but never rebuild the D12 tree to answer a marker query.
            let pin = self.history[mid];
            let bytes = read(&snapshot_path(&self.root, pin), MAX_LEDGER_BYTES)?;
            #[cfg(test)]
            MARKER_READS.with(|n| n.set(n.get() + 1));
            if head.committed_spend(&bytes, pin, nf)? {
                right = mid;
            } else {
                left = mid + 1;
            }
        }
        Ok(Some(self.history[left]))
    }

    /// Commit an already verified append, or acknowledge an identical tip.
    /// Reopen after any storage error to resolve which publication won.
    pub fn commit(&mut self, pool: ChainShieldedPool) -> Result<Pin, String> {
        self.preserve_tickets(&pool)?;
        self.commit_ordered(pool)
    }

    fn preserve_tickets(&self, pool: &ChainShieldedPool) -> Result<(), String> {
        if self.pool().map_or(!pool.retained_exits.is_empty(), |old| {
            old.retained_exits != pool.retained_exits
        }) {
            return Err("ordinary commit changed reserved exit capacity".into());
        }
        Ok(())
    }

    fn commit_ordered(&mut self, pool: ChainShieldedPool) -> Result<Pin, String> {
        self.commit_inner(pool, None, None)
    }

    fn commit_inner(
        &mut self,
        pool: ChainShieldedPool,
        award: Option<FundingAward>,
        expected: Option<Pin>,
    ) -> Result<Pin, String> {
        if self.uncertain {
            return Err("reopen market after uncertain publication".into());
        }
        let held = self.directory.metadata().map_err(io_error)?;
        let current = self.root.symlink_metadata().map_err(io_error)?;
        if held.dev() != current.dev()
            || held.ino() != current.ino()
            || load_head(&self.root.join(HEAD))? != self.history
        {
            return Err("market directory or head changed during update".into());
        }
        let (bytes, pin) = pool.export_ledger()?;
        if expected.is_some_and(|required| required != pin) {
            return Err("funding checkpoint differs from approved order".into());
        }
        if self.pin() == Some(pin) {
            if award.is_some() {
                return Err("funding must advance the ledger".into());
            }
            if read(&snapshot_path(&self.root, pin), MAX_LEDGER_BYTES)? != bytes {
                return Err("changed committed market checkpoint".into());
            }
            return Ok(pin);
        }
        if self.history.len() >= MAX_PINS {
            return Err("market history full".into());
        }
        if let Some(old) = self.pool() {
            if old.chain() != pool.chain()
                || pool.leaf_commitments.len() <= old.leaf_commitments.len()
                || !pool.leaf_commitments.starts_with(&old.leaf_commitments)
                || !pool.published_memos.starts_with(&old.published_memos)
                || !old.spent_nullifiers.is_subset(&pool.spent_nullifiers)
                || !old
                    .consumed_auction_locks
                    .is_subset(&pool.consumed_auction_locks)
                || old
                    .payword_refunds
                    .iter()
                    .any(|(nf, p)| pool.payword_refunds.get(nf) != Some(p))
                || old
                    .vault_balances
                    .keys()
                    .any(|asset| !pool.vault_balances.contains_key(asset))
            {
                return Err("market update would replace accepted history".into());
            }
        }
        publish(
            &self.directory,
            &snapshot_path(&self.root, pin),
            &bytes,
            false,
        )?;
        let mut next = self.history.clone();
        next.push(pin);
        self.uncertain = true;
        if let Some(award) = award {
            self.select_funding(award, pin)?;
        }
        publish(
            &self.directory,
            &self.root.join(HEAD),
            &head_bytes(&next),
            true,
        )?;
        if award.is_some() {
            #[cfg(feature = "test-funding-interruption")]
            ordered_funding::interrupt("committed");
            self.clear_funding_record()?;
        }
        self.pool = Some(pool);
        self.history = next;
        self.uncertain = false;
        Ok(pin)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{ChainDomain, DrgPool5Note};
    use super::*;
    use std::sync::Barrier;
    struct TestDir(PathBuf);
    impl TestDir {
        fn new() -> Self {
            let root = std::env::temp_dir().join(format!(
                "local-market-{}",
                solana_address::Address::new_from_array(draw_os_bytes().unwrap())
            ));
            fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
            Self(root)
        }
        fn open(&self) -> LocalMarket {
            LocalMarket::open(&self.0).unwrap()
        }
    }
    impl Drop for TestDir {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
    fn funded() -> ChainShieldedPool {
        let chain = ChainDomain::Solana {
            program_id: [1; 32],
            pool_id: [2; 32],
            cluster_genesis: [3; 32],
        };
        let mut p = ChainShieldedPool::new(chain, 12).unwrap();
        add(&mut p, 10);
        p
    }
    fn add(p: &mut ChainShieldedPool, id: u8) {
        p.deposit_note(DrgPool5Note::standard(
            [4; 32],
            id.into(),
            [5; 32],
            [id; 24],
        ))
        .unwrap();
    }

    #[test]
    fn competing_writers_serialize_at_the_current_head() {
        let d = TestDir::new();
        let genesis = d.open().commit(funded()).unwrap();
        let gate = Barrier::new(2);
        std::thread::scope(|scope| {
            for id in [1, 2] {
                let d = &d;
                let gate = &gate;
                scope.spawn(move || {
                    gate.wait();
                    let mut host = d.open();
                    assert!(File::open(&d.0).unwrap().try_lock().is_err());
                    let mut p = host.pool().cloned().unwrap();
                    add(&mut p, id);
                    host.commit(p).unwrap();
                });
            }
        });
        let mut host = d.open();
        assert_eq!(host.pool().unwrap().vault_balance(&[4; 32]), 13);
        assert_eq!(host.history.len(), 3);
        let mut stale = host.snapshot(genesis).unwrap();
        for id in 31..36 {
            add(&mut stale, id);
        }
        assert!(host.commit(stale).is_err());
        assert_eq!(host.pool().unwrap().vault_balance(&[4; 32]), 13);
    }

    #[test]
    fn interrupted_publication_and_late_retry_preserve_first_spend() {
        let d = TestDir::new();
        let mut p = funded();
        let prior = d.open().commit(p.clone()).unwrap();
        let nf = [7; 32];
        p.apply_verified_outputs(
            crate::dreggfi_router::ledger::Kind::Spend,
            p.pool_scope(),
            p.current_root(),
            &[nf],
            [4; 32],
            3,
            &[[8; 32]],
            None,
        )
        .unwrap();
        let (bytes, spent) = p.export_ledger().unwrap();
        // Simulate loss between the immutable record and the head switch.
        let file = snapshot_path(&d.0, spent);
        fs::write(&file, &bytes).unwrap();
        let mut host = d.open();
        assert_eq!(host.pin(), Some(prior));
        assert!(!host.contains(spent).unwrap());
        assert!(host.snapshot(spent).is_err());
        assert_eq!(host.first_spend(nf).unwrap(), None);
        assert_eq!(host.commit(p.clone()).unwrap(), spent);
        drop(host);
        let mut next = d.open();
        assert_eq!(next.commit(p.clone()).unwrap(), spent);
        let mut fork = p.clone();
        add(&mut fork, 3);
        fork.spent_nullifiers.remove(&nf);
        assert!(next.commit(fork).is_err());
        for id in 10..14 {
            add(&mut p, id);
            next.commit(p.clone()).unwrap();
        }
        assert_eq!(next.first_spend(nf).unwrap(), Some(spent));
        assert_eq!(next.predecessor(spent).unwrap(), Some(prior));
        assert_eq!(next.snapshot(spent).unwrap().vault_balance(&[4; 32]), 7);
        assert_eq!(next.snapshot(prior).unwrap().vault_balance(&[4; 32]), 10);
        fs::write(file, b"bad").unwrap();
        assert!(next.snapshot(spent).is_err());
    }

    #[test]
    fn late_spend_lookup_authenticates_midpoints_without_rebuilding_trees() {
        let d = TestDir::new();
        let mut host = d.open();
        let mut pool = funded();
        let mut pins = vec![host.commit(pool.clone()).unwrap()];
        for n in 1..=209u8 {
            pool.apply_verified_outputs(
                crate::dreggfi_router::ledger::Kind::Spend,
                pool.pool_scope(),
                pool.current_root(),
                &[[n; 32]],
                [4; 32],
                0,
                &[[n; 32]],
                None,
            )
            .unwrap();
            pins.push(host.commit(pool.clone()).unwrap());
        }
        drop(host);
        let host = d.open();
        let prior = FULL_READS.with(|n| n.get());
        for n in [1, 2, 33, 104, 105, 106, 209] {
            MARKER_READS.with(|n| n.set(0));
            assert_eq!(host.first_spend([n; 32]).unwrap(), Some(pins[n as usize]));
            assert!((1..=8).contains(&MARKER_READS.with(|n| n.get())));
        }
        assert_eq!(host.first_spend([210; 32]).unwrap(), None);
        assert!(host.first_spend([0; 32]).is_err());
        assert_eq!(FULL_READS.with(|n| n.get()), prior);
        // A genuine, correctly framed neighbouring snapshot is still wrong
        // at the first midpoint. A corrupt file cannot mean "not spent".
        let file = snapshot_path(&d.0, pins[104]);
        fs::write(file, fs::read(snapshot_path(&d.0, pins[103])).unwrap()).unwrap();
        assert!(host.first_spend([105; 32]).is_err());
        assert!(host.snapshot(pins[104]).is_err());
    }

    #[test]
    fn lost_or_damaged_head_cannot_reinitialize_an_existing_pool() {
        let d = TestDir::new();
        d.open().commit(funded()).unwrap();
        let head = d.0.join(HEAD);
        fs::write(&head, [0; 32]).unwrap();
        assert!(LocalMarket::open(&d.0).is_err());
        fs::remove_file(head).unwrap();
        assert!(LocalMarket::open(&d.0).is_err());
    }
}
