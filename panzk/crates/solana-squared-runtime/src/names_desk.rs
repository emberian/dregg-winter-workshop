// SPDX-License-Identifier: AGPL-3.0-or-later
//! Looking a name up without saying which: what a light client answers under `/names`.
//!
//! * `GET /names`: the directory's root, and the ledger's account whose state it is, with what shows that account under a certified header;
//! * `GET /names/whole`: the directory. Whoever has it all has said nothing. While names are few this is also the cheapest way ([`remote::cheaper_whole`]);
//! * `GET /names/tables`, `POST /names/key`, `POST /names/ask`: private information retrieval, in two queries a lookup ([`oblivious_naming::remote`]);
//! * `GET /names/letters/<from>`: the letters, every one of them to everybody, since only their payee can tell whose they are.
//!
//! Nothing here is believed by whoever asks: a row opens under the root, and the root under the header. The tables are made when somebody first asks for them after
//! the directory changed, one at a time, and so is what a reader's key becomes for them, which is seconds of work. So readers are few, and the one that asked
//! longest ago goes first.

pub mod v2;

use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::Instant;

use dsig_field::keccak::digest50_framed;
use oblivious_naming::ledger::DEPTH;
use oblivious_naming::remote::{self, ReaderKey, Server, Staged};
use oblivious_naming::{DirectoryRoot, WholeDirectory};

/// Readers with a key here. Each takes some megabytes for as long as the directory does not change.
const READERS: usize = 32;
/// Largest bodies of `/names/key` and `/names/ask`: a query has 58 bits for each row of its table.
pub const MOST_KEY: usize = remote::KEY_BYTES;
pub const MOST_ASK: usize = 8 << 20;
/// Queries that a reader's key is good for: two a look-up.
const QUERIES: usize = 2 * remote::LOOKUPS;

/// What a reader's key goes by. Whoever sent the key knows it, and nobody else has seen the key.
fn id_of(root: &[u8; 32], key: &[u8]) -> [u8; 16] {
    digest50_framed(b"solana-squared.names-reader/v1", &[root, key])[..16].try_into().expect("16 bytes")
}

struct Epoch {
    root: [u8; 32],
    server: Server,
    /// [`Server::describe`]: some megabytes, the same for everybody.
    described: Vec<u8>,
    readers: Mutex<HashMap<[u8; 16], Seat>>,
}

struct Seat {
    asked: Instant,
    queries: usize,
    staged: Arc<Staged>,
}

/// The tables of the directory's present epoch, once somebody wants them.
#[derive(Default)]
pub struct Desk {
    epoch: Mutex<Option<Arc<Epoch>>>,
    /// Held by whoever does what takes seconds.
    work: Mutex<()>,
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Why a query has no answer.
#[derive(Debug, PartialEq, Eq)]
pub enum No {
    /// The directory has changed, or the reader's key is no longer here: begin again.
    Again,
    Bad(String),
}

/// Whether readers here should ask privately, or take the whole directory: by its size alone, which everybody sees.
pub fn private(names: usize, from: Option<usize>) -> bool {
    from.map_or_else(|| !remote::cheaper_whole(names, first_lookup()), |n| names >= n)
}

/// Bytes a reader moves for its first lookup: its key, and the tables' masks by the widths of their rows.
fn first_lookup() -> usize {
    // A bucket has two or three gaps on average and some have several; a record has its entry and its path.
    let gaps = 4 + 8 * (108 + 50 * DEPTH);
    let record = 1 + oblivious_naming::SEALED_ENTRY_WIRE_BYTES + 50 * DEPTH;
    let mask = |row: usize| row * 8 / 7 / remote::CONFIG.d_feat * remote::CONFIG.n * 58 / 8;
    remote::KEY_BYTES + mask(gaps) + mask(record)
}

impl Desk {
    fn now(&self, root: &[u8; 32]) -> Option<Arc<Epoch>> {
        lock(&self.epoch).clone().filter(|e| e.root == *root)
    }

    /// The tables of the directory `whole` ([`ObliviousDirectory::published`](oblivious_naming::ObliviousDirectory::published)), whose root is `root`. This
    /// takes seconds where they are new.
    fn epoch(&self, root: &DirectoryRoot, whole: impl FnOnce() -> Result<Vec<u8>, String>) -> Result<Arc<Epoch>, String> {
        if let Some(e) = self.now(&root.root_digest) {
            return Ok(e);
        }
        let _one = lock(&self.work);
        if let Some(e) = self.now(&root.root_digest) {
            return Ok(e);
        }
        let dir = WholeDirectory::read(&whole()?, root).map_err(|e| format!("{e:?}"))?;
        let server = Server::new(dir.directory(), root).map_err(|e| format!("{e:?}"))?;
        let e = Arc::new(Epoch { root: root.root_digest, described: server.describe(), server, readers: Mutex::default() });
        *lock(&self.epoch) = Some(e.clone());
        Ok(e)
    }

    /// `/names/tables`, where they are made.
    pub fn made(&self, root: &DirectoryRoot) -> Option<Vec<u8>> {
        self.now(&root.root_digest).map(|e| e.described.clone())
    }

    /// `/names/tables`.
    pub fn tables(&self, root: &DirectoryRoot, whole: impl FnOnce() -> Result<Vec<u8>, String>) -> Result<Vec<u8>, String> {
        Ok(self.epoch(root, whole)?.described.clone())
    }

    /// `/names/key`: take a reader's key, and give what it goes by here.
    pub fn key(&self, body: &[u8]) -> Result<[u8; 16], No> {
        let e = lock(&self.epoch).clone().ok_or(No::Again)?;
        let id = id_of(&e.root, body);
        if lock(&e.readers).contains_key(&id) {
            return Ok(id);
        }
        let key = ReaderKey::from_bytes(body).ok_or_else(|| No::Bad("not a reader's key".into()))?;
        let _one = lock(&self.work);
        let staged = Arc::new(e.server.stage(&key).map_err(|e| No::Bad(format!("{e:?}")))?);
        let mut r = lock(&e.readers);
        if r.len() >= READERS && let Some(oldest) = r.iter().min_by_key(|x| x.1.asked).map(|x| *x.0) {
            r.remove(&oldest);
        }
        r.insert(id, Seat { asked: Instant::now(), queries: 0, staged });
        Ok(id)
    }

    /// `/names/ask`: `reader ‖ table ‖ query`.
    pub fn ask(&self, body: &[u8]) -> Result<Vec<u8>, No> {
        let (id, rest) = body.split_first_chunk::<16>().filter(|_| body.len() <= MOST_ASK).ok_or_else(|| No::Bad("not a query".into()))?;
        let (table, query) = rest.split_first().ok_or_else(|| No::Bad("not a query".into()))?;
        let e = lock(&self.epoch).clone().ok_or(No::Again)?;
        let staged = {
            let mut r = lock(&e.readers);
            let r = r.get_mut(id).ok_or(No::Again)?;
            if r.queries == QUERIES {
                return Err(No::Bad("this key has made all its look-ups".into()));
            }
            (r.asked, r.queries) = (Instant::now(), r.queries + 1);
            r.staged.clone()
        };
        e.server.answer(&staged, *table as usize, query).map_err(|e| No::Bad(format!("{e:?}")))
    }
}
