// SPDX-License-Identifier: AGPL-3.0-or-later
//! The files of a producer's key.
//!
//! A producer's key forgets the slots behind it (`panzk_zkvm::solana_squared::samasika_keys`). Three files hold it:
//!
//! * `<name>.key`: the seeds still kept, as the two records of a [`Store`] at fixed places of one private file. A record is
//!   written whole over the older one and made durable before the other is touched, so the file never holds a seed once the call
//!   that erased it has returned. One process has the file at a time.
//! * `<name>.tree`: which span of epochs the key is for and the digests of the chunks of its tree, written when the key is made.
//!   Nothing in it is secret.
//! * `<name>.chunk`: the leaves of the chunk the clock is in, written before the first place of the chunk is erased: the places
//!   after an erased one still need its leaf as a sibling, and it cannot be made again.
//!
//! [`ProducerKey::take`] is a slot the producer leads, and [`ProducerKey::pass`] one that is over without a block. Both erase on
//! the disk before they return, so a crash can lose a slot and cannot lead one twice. A slot is only behind the key once one of
//! them has been called for it or for a later one: a node passes every slot it does not lead as the clock moves, and when it
//! starts it passes the last slot that is over before it does anything else. **The key file is never copied**: a backup of it
//! is the erased seeds.

use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use panzk_zkvm::solana_squared::samasika::span::SlotKey;
use panzk_zkvm::solana_squared::samasika_keys::{Disk, Kept, KeyTree, RECORD, SlotSeed, Store};
use panzk_zkvm::solana_squared::step::Root;

fn refused(why: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, why)
}

/// The two records of a key in one private file that this process alone has open.
pub struct FileDisk {
    file: File,
}

impl FileDisk {
    fn locked(file: File) -> io::Result<Self> {
        if file.metadata()?.mode() & 0o077 != 0 {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "a key's file is its owner's alone"));
        }
        file.try_lock().map_err(|_| io::Error::new(io::ErrorKind::WouldBlock, "the key is open in another process"))?;
        Ok(FileDisk { file })
    }

    /// A new file. Fails when one is there.
    pub fn create(path: &Path) -> io::Result<Self> {
        Self::locked(OpenOptions::new().read(true).write(true).create_new(true).mode(0o600).open(path)?)
    }

    pub fn open(path: &Path) -> io::Result<Self> {
        Self::locked(OpenOptions::new().read(true).write(true).open(path)?)
    }
}

impl Disk for FileDisk {
    fn read(&mut self, record: usize) -> io::Result<Vec<u8>> {
        let mut bytes = vec![0; RECORD];
        match self.file.read_exact_at(&mut bytes, (record * RECORD) as u64) {
            Ok(()) => Ok(bytes),
            // A record never written, or cut short by a crash while the file was first made.
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Ok(Vec::new()),
            Err(e) => Err(e),
        }
    }

    fn write(&mut self, record: usize, bytes: &[u8]) -> io::Result<()> {
        self.file.write_all_at(bytes, (record * RECORD) as u64)
    }

    fn sync(&mut self) -> io::Result<()> {
        self.file.sync_all()
    }
}

/// Replace a public file: a temporary beside it, made durable, renamed over it, and the directory made durable.
fn replace(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let tmp = path.with_extension("tmp");
    let mut f = File::create(&tmp)?;
    io::Write::write_all(&mut f, bytes)?;
    f.sync_all()?;
    fs::rename(&tmp, path)?;
    File::open(path.parent().ok_or_else(|| refused("a file with no directory"))?)?.sync_all()
}

fn roots_of(bytes: &[u8]) -> Option<Vec<Root>> {
    (bytes.len() % 32 == 0).then(|| bytes.chunks(32).map(|c| std::array::from_fn(|i| u64::from_le_bytes(c[8 * i..8 * i + 8].try_into().expect("8 bytes")))).collect())
}

fn bytes_of(roots: &[Root]) -> Vec<u8> {
    roots.iter().flatten().flat_map(|w| w.to_le_bytes()).collect()
}

/// A producer's key on a disk: what it keeps of its seeds, and the digests of its tree.
pub struct ProducerKey {
    store: Store<FileDisk>,
    tree: KeyTree,
    period: u64,
    chunk_file: PathBuf,
}

impl ProducerKey {
    fn paths(dir: &Path, name: &str) -> [PathBuf; 3] {
        ["key", "tree", "chunk"].map(|ext| dir.join(format!("{name}.{ext}")))
    }

    /// Make a key of `2^depth` places for the span of epochs `period`, in chunks of `2^chunk`, from a uniform seed: every leaf of
    /// its tree is made here, on all the cores there are. Fails when `dir` has a key of that name.
    pub fn create(dir: &Path, name: &str, depth: u32, chunk: u32, period: u64, seed: Root) -> io::Result<Self> {
        let [key_file, tree_file, chunk_file] = Self::paths(dir, name);
        let kept = Kept::new(depth, seed).filter(|_| chunk <= depth).ok_or_else(|| refused("a key of no such size"))?;
        let disk = FileDisk::create(&key_file)?;
        let mut digests = vec![[0u64; 4]; 1 << (depth - chunk)];
        let each = digests.len().div_ceil(std::thread::available_parallelism().map_or(1, |n| n.get()));
        std::thread::scope(|s| {
            for (part, out) in digests.chunks_mut(each).enumerate() {
                let kept = &kept;
                s.spawn(move || {
                    for (i, d) in out.iter_mut().enumerate() {
                        *d = KeyTree::chunk_digest(kept, chunk, (part * each + i) as u64).expect("nothing is erased");
                    }
                });
            }
        });
        replace(&tree_file, &[&depth.to_le_bytes()[..], &chunk.to_le_bytes(), &period.to_le_bytes(), &bytes_of(&digests)].concat())?;
        let tree = KeyTree::from_chunks(depth, chunk, digests).ok_or_else(|| refused("a key of no such size"))?;
        Ok(ProducerKey { store: Store::create(disk, kept)?, tree, period, chunk_file })
    }

    /// The key of that name in `dir`, as its last erasure left it.
    pub fn open(dir: &Path, name: &str) -> io::Result<Self> {
        let [key_file, tree_file, chunk_file] = Self::paths(dir, name);
        let store = Store::open(FileDisk::open(&key_file)?)?;
        let raw = fs::read(&tree_file)?;
        let (head, digests) = raw.split_at_checked(16).ok_or_else(|| refused("the key's tree is cut short"))?;
        let (depth, chunk) = (u32::from_le_bytes(head[..4].try_into().expect("4 bytes")), u32::from_le_bytes(head[4..8].try_into().expect("4 bytes")));
        let period = u64::from_le_bytes(head[8..].try_into().expect("8 bytes"));
        let mut tree: KeyTree = roots_of(digests).and_then(|d| KeyTree::from_chunks(depth, chunk, d)).filter(|_| depth == store.kept().depth()).ok_or_else(|| refused("the tree is not this key's"))?;
        if let Ok(raw) = fs::read(&chunk_file) {
            let held = raw.split_at_checked(8).and_then(|(i, l)| Some((u64::from_le_bytes(i.try_into().ok()?), roots_of(l)?)));
            if !held.is_some_and(|(index, leaves)| tree.put(index, leaves)) {
                return Err(refused("the chunk's leaves are not this key's"));
            }
        }
        // The last chunk is whole until the clock is in it: its digest ties the seeds to the tree.
        let last = (1u64 << (depth - chunk)) - 1;
        if KeyTree::chunk_digest(store.kept(), chunk, last).is_some_and(|d| d != tree.chunks()[last as usize]) {
            return Err(refused("the tree is not this key's"));
        }
        let next = store.kept().next();
        if next & ((1 << chunk) - 1) != 0 && tree.held() != Some(next >> chunk) {
            return Err(refused("the leaves of the clock's chunk are lost: the key leads again from the next chunk"));
        }
        Ok(ProducerKey { store, tree, period, chunk_file })
    }

    /// What the stake table commits of the key, under the tag of its span of epochs.
    pub fn root(&self) -> Root {
        self.tree.root()
    }

    /// The first place that is not erased.
    pub fn next(&self) -> u64 {
        self.store.kept().next()
    }

    /// The secret of a place that is not erased, to see ahead whether its slot is won.
    pub fn rho(&self, place: u64) -> Option<Root> {
        self.store.kept().seed_of(place).map(|s| s.rho())
    }

    /// Hold the chunk of `place`, its leaves on the disk before any of its places is erased.
    fn hold(&mut self, place: u64) -> io::Result<bool> {
        if self.tree.held() == Some(place >> self.tree.chunk()) {
            return Ok(true);
        }
        if !self.tree.hold(self.store.kept(), place) {
            return Ok(false);
        }
        let (index, leaves) = self.tree.held_leaves().expect("a chunk is held");
        replace(&self.chunk_file, &[&index.to_le_bytes()[..], &bytes_of(leaves)].concat())?;
        Ok(true)
    }

    /// Lead the slot of `place`: its seed and its siblings in the key's tree, handed out once the disk can remake neither that
    /// seed nor the seed of any place before it. `None` for a place already erased, or outside the key.
    pub fn take(&mut self, place: u64) -> io::Result<Option<(SlotSeed, Vec<Root>)>> {
        if !self.hold(place)? {
            return Ok(None);
        }
        let siblings = self.tree.siblings(place).expect("the place's chunk is held");
        Ok(self.store.take(place)?.map(|seed| (seed, siblings)))
    }

    /// The slot of `place` is over without a block of ours: erase it and every place before it.
    pub fn pass(&mut self, place: u64) -> io::Result<()> {
        let n = place + 1;
        if n <= self.next() {
            return Ok(());
        }
        // Erasing into the middle of a chunk: its leaves first.
        if n & ((1 << self.tree.chunk()) - 1) != 0 && n >> self.tree.depth() == 0 && !self.hold(n)? {
            return Err(refused("the leaves of the clock's chunk are lost"));
        }
        self.store.advance(n)
    }
}

impl SlotKey for ProducerKey {
    fn period(&self) -> u64 {
        self.period
    }

    fn root(&self) -> Root {
        ProducerKey::root(self)
    }

    fn rho(&self, place: u64) -> Option<Root> {
        ProducerKey::rho(self, place)
    }

    fn take(&mut self, place: u64) -> io::Result<Option<(SlotSeed, Vec<Root>)>> {
        ProducerKey::take(self, place)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::samasika_keys::{Turbo, climb};

    const SEED: Root = [5, 6, 7, 8];

    fn opens(key: &mut ProducerKey, place: u64) -> bool {
        let root = key.root();
        key.take(place).unwrap().is_some_and(|(seed, siblings)| climb::<Turbo>(&siblings, place, seed.leaf()) == root)
    }

    /// A key leads, passes and is opened again by another process's worth of state: it goes on from where the disk says, an
    /// erased place stays erased, and the places after a passed one still open to the root.
    #[test]
    fn a_key_outlives_its_process() {
        let dir = tempfile::tempdir().unwrap();
        let mut key = ProducerKey::create(dir.path(), "p0", 8, 3, 0, SEED).unwrap();
        let root = key.root();
        assert!(ProducerKey::create(dir.path(), "p0", 8, 3, 0, SEED).is_err());
        assert!(ProducerKey::open(dir.path(), "p0").is_err(), "one process has a key");
        assert!(opens(&mut key, 0) && opens(&mut key, 3) && opens(&mut key, 9) && key.next() == 10);
        assert!(key.take(9).unwrap().is_none() && key.take(256).unwrap().is_none() && key.rho(9).is_none() && key.rho(10).is_some());
        drop(key);

        let mut key = ProducerKey::open(dir.path(), "p0").unwrap();
        assert!(key.root() == root && key.next() == 10 && key.take(9).unwrap().is_none() && SlotKey::period(&key) == 0);
        // The chunk of place 10 was held before place 9 was erased: its leaves come from the disk.
        assert!(opens(&mut key, 10));
        // A slot that is over in the middle of a later chunk, and the places after it in that chunk.
        key.pass(20).unwrap();
        key.pass(5).unwrap();
        assert!(key.next() == 21 && key.take(20).unwrap().is_none() && opens(&mut key, 21) && opens(&mut key, 23) && opens(&mut key, 24));
        drop(key);
        let mut key = ProducerKey::open(dir.path(), "p0").unwrap();
        assert!(key.next() == 25 && opens(&mut key, 255) && key.next() == 256);
        key.pass(300).unwrap();
        drop(key);
        assert!(ProducerKey::open(dir.path(), "p0").unwrap().take(255).unwrap().is_none());
    }

    /// The key's file is two records and private, and after a slot it holds no seed from which the slot could be led again.
    #[test]
    fn the_file_forgets() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("p1.key");
        let mut key = ProducerKey::create(dir.path(), "p1", 8, 3, 0, SEED).unwrap();
        let seeds = |n: u64| -> Vec<Vec<u8>> {
            let mut k = Kept::<Turbo>::new(8, SEED).unwrap();
            k.advance(n);
            let bytes = k.to_bytes();
            bytes[16..].chunks(44).map(|node| node[12..].to_vec()).collect()
        };
        let on_disk = |s: &[u8]| fs::read(&path).unwrap().windows(32).any(|w| w == s);
        assert!(fs::metadata(&path).unwrap().len() == 2 * RECORD as u64 && fs::metadata(&path).unwrap().mode() & 0o777 == 0o600);
        assert!(seeds(0).iter().all(|s| on_disk(s)));
        assert!(opens(&mut key, 37));
        // What was kept at any place up to the slot's and is not kept after it is nowhere in the file.
        let after = seeds(38);
        let gone: Vec<Vec<u8>> = (0..=37).flat_map(seeds).filter(|s| !after.contains(s)).collect();
        assert!(gone.len() > 8 && gone.iter().all(|s| !on_disk(s)) && after.iter().all(|s| on_disk(s)));
        // Another key's tree, or a chunk of another key's leaves, is refused.
        drop(key);
        let other = tempfile::tempdir().unwrap();
        drop(ProducerKey::create(other.path(), "p1", 8, 3, 0, [9, 9, 9, 9]).unwrap());
        fs::copy(other.path().join("p1.tree"), dir.path().join("p1.tree")).unwrap();
        assert!(ProducerKey::open(dir.path(), "p1").is_err());
    }
}
