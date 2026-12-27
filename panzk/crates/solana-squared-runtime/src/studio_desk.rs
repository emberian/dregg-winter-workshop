// SPDX-License-Identifier: AGPL-3.0-or-later
//! The studio as a node shows it: its pieces (`GET /studio`, `/studio/whole`), an archive on disk of the pieces whose pictures are shown
//! (`<data_dir>/studio/<id>.bin` and `index.json`), their pictures as PNG and the head of their pages for `solana-squared front`, and the proofs of
//! the mints that were handed in here (`GET /studio/proof/<process>`), for whoever wants to check a piece without the committee's word.
//!
//! **What is kept of a piece that is not shown: nothing.** Its record and its canvas, which is the picture encrypted, are in the ledger's book
//! (`/studio/whole`), where the holder's wallet reads them and anybody checks them against the state. This archive has neither, `GET /studio/piece/<id>`
//! answers that there is no such piece, no PNG is made of it, and its page says that it is private and nothing else of it: not its kind, and its
//! number only to whoever asked by the number.
//!
//! **A piece's name is of all that it is.** [`content_id_of`] is a digest of the process, every field of the record and the canvas, so a piece that
//! changed hands, or a file that was changed, has another name. The archive keeps every version it saw, and a later look at an older book takes
//! nothing away: the version of a piece that it answers with is the one that moved most.

use std::collections::{HashMap, HashSet};
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicU64, Ordering};

use bytes::Bytes;
use panzk_zkvm::solana_squared::collection::{self, Book, CANVAS_WORDS, Given, RECORD_BYTES, Record};
use serde::{Deserialize, Serialize};

use crate::wire::MempoolAction;

const PIECE_MAGIC: &[u8; 8] = b"SSQSTUD2";
const PIECE_BYTES: usize = 8 + 16 + 50 + RECORD_BYTES + 8 * CANVAS_WORDS + 32;
const SIDE: usize = 128;
pub const PNG_SCALE: u32 = 4;
pub const KIND_NAMES: [&str; 3] = ["Agate", "Bloom", "Weave"];
const MAX_CACHED_PIECES: usize = 256;
const INDEX: &str = "index.json";
const LOCK: &str = ".lock";

struct CachedBook {
    book: Arc<Book>,
    /// Current public versions by piece number, distinct from the archive's history.
    current: Arc<[Option<String>]>,
    listed: Vec<StudioPieceMeta>,
    showcase_json: Bytes,
    whole: Option<Bytes>,
    pieces_by_cid: HashMap<String, Bytes>,
}

pub struct Proofs {
    dir: PathBuf,
    store: StudioStore,
    /// The digest of the book that was archived last, so the same book is not gone through again.
    synced: Mutex<Option<[u8; 32]>>,
    /// Serialize archive updates without blocking snapshot cache hits.
    syncing: Mutex<()>,
    /// Snapshot cache keyed by `Arc<Book>` pointer identity for O(1) zero-copy studio reads.
    cache: Mutex<Option<CachedBook>>,
}

/// The archive of shown pieces: `<dir>/<content_id>.bin` for each version, and `<dir>/index.json` of them all.
pub struct StudioStore {
    dir: PathBuf,
    /// One writer in this process. Between processes it is the file `<dir>/.lock`.
    write_lock: Mutex<()>,
    /// The files this process has read whole and found to be what their names say.
    checked: Mutex<HashSet<String>>,
}

/// One version of a shown piece, as `<studio_dir>/index.json` lists it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StudioPieceMeta {
    pub content_id: String,
    pub number: u64,
    pub kind: u8,
    pub shown: bool,
    pub moves: u64,
    pub process_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub art_hex: Option<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
struct StudioIndexFile {
    pieces: Vec<StudioPieceMeta>,
}

/// A piece as the book has it, or as a file of the archive does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredPiece<C = Box<[u64; CANVAS_WORDS]>> {
    pub content_id: String,
    pub number: u64,
    pub process: [u8; 50],
    pub record: Record,
    pub canvas: C,
}

impl<C: std::ops::Deref<Target = [u64; CANVAS_WORDS]>> StoredPiece<C> {
    /// The piece of these parts, under the name that they have.
    pub fn new(number: u64, process: [u8; 50], record: Record, canvas: C) -> Self {
        StoredPiece { content_id: content_id_of(&process, &record, &canvas), number, process, record, canvas }
    }

    pub fn kind_name(&self) -> &'static str {
        KIND_NAMES.get(usize::from(self.record.kind)).copied().unwrap_or("Piece")
    }

    pub fn meta(&self) -> StudioPieceMeta {
        StudioPieceMeta {
            content_id: self.content_id.clone(),
            number: self.number,
            kind: self.record.kind,
            shown: self.record.shown,
            moves: self.record.moves,
            process_hex: hex::encode(self.process),
            art_hex: self.record.shown.then(|| hex::encode(self.record.art)),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(PIECE_BYTES);
        b.extend_from_slice(PIECE_MAGIC);
        b.extend_from_slice(&self.number.to_le_bytes());
        b.extend_from_slice(&self.record.moves.to_le_bytes());
        b.extend_from_slice(&self.process);
        self.record.write(&mut b);
        for w in self.canvas.iter() {
            b.extend_from_slice(&w.to_le_bytes());
        }
        let sum = blake3::hash(&b);
        b.extend_from_slice(sum.as_bytes());
        b
    }
}

impl StoredPiece {
    /// `None` unless the bytes are one piece's, whole. Its name is computed from them, and is not read.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != PIECE_BYTES {
            return None;
        }
        let (body, sum) = b.split_last_chunk::<32>()?;
        if blake3::hash(body).as_bytes() != sum {
            return None;
        }
        let rest = body.strip_prefix(PIECE_MAGIC)?;
        let number = u64::from_le_bytes(rest[..8].try_into().ok()?);
        let moves = u64::from_le_bytes(rest[8..16].try_into().ok()?);
        let process: [u8; 50] = rest[16..66].try_into().ok()?;
        let rec_bytes: &[u8; RECORD_BYTES] = rest[66..66 + RECORD_BYTES].try_into().ok()?;
        let mut record = Record::from_bytes(rec_bytes)?;
        record.moves = moves;
        let canvas_slice = &rest[66 + RECORD_BYTES..];
        let mut canvas = Box::new([0u64; CANVAS_WORDS]);
        for (i, w) in canvas.iter_mut().enumerate() {
            *w = u64::from_le_bytes(canvas_slice[8 * i..8 * (i + 1)].try_into().ok()?);
        }
        Some(StoredPiece::new(number, process, record, canvas))
    }
}

#[cfg(test)]
thread_local! {
    static ID_HASHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The name of a piece, 64 hexadecimal digits: of its process, of every field of its record, and of its canvas. Two pieces that differ in any of
/// them have two names, so a name can be kept for as long as anybody likes.
pub fn content_id_of(process: &[u8; 50], record: &Record, canvas: &[u64; CANVAS_WORDS]) -> String {
    #[cfg(test)]
    ID_HASHES.set(ID_HASHES.get() + 1);
    let mut pixels = blake3::Hasher::new();
    for w in canvas.iter() {
        pixels.update(&w.to_le_bytes());
    }
    let mut h = blake3::Hasher::new();
    h.update(b"solana-squared.studio.piece/v2");
    h.update(&[record.kind, u8::from(record.shown)]);
    h.update(process);
    h.update(&record.art);
    h.update(&record.traits);
    h.update(&record.cipher);
    h.update(&record.content);
    h.update(&record.holder);
    h.update(&record.moves.to_le_bytes());
    h.update(pixels.finalize().as_bytes());
    hex::encode(h.finalize().as_bytes())
}

/// Whether `text` can name a process: its digest in hex.
pub fn is_process(text: &str) -> bool {
    text.len() == 100 && is_hex(text)
}

fn is_hex(text: &str) -> bool {
    text.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

/// The number that `id` is, where it is one as this writes them: at most seven digits, and no zero before another.
fn number_of(id: &str) -> Option<u64> {
    (!id.is_empty() && id.len() <= 7 && id.bytes().all(|c| c.is_ascii_digit()) && (id == "0" || !id.starts_with('0'))).then(|| id.parse().ok()).flatten()
}

/// Whether `id` can name a piece in `/studio/<id>`: its number, or 16 to 100 hexadecimal digits that a digest of it begins with.
pub fn is_studio_id(id: &str) -> bool {
    number_of(id).is_some() || ((16..=100).contains(&id.len()) && is_hex(id))
}

/// How `id` names what `m` lists, if it does: by its number, by the beginning of its own name, or by the beginning of the digest of its process
/// or of its picture.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Named {
    Number,
    Version,
    Piece,
}

fn named(m: &StudioPieceMeta, id: &str) -> Option<Named> {
    if let Some(n) = number_of(id) {
        return (m.number == n).then_some(Named::Number);
    }
    if !((16..=100).contains(&id.len()) && is_hex(id)) {
        return None;
    }
    if m.content_id.starts_with(id) {
        Some(Named::Version)
    } else if m.process_hex.starts_with(id) || m.art_hex.as_ref().is_some_and(|art| art.starts_with(id)) {
        Some(Named::Piece)
    } else {
        None
    }
}

/// Whether `id` names `piece`: what an answer from elsewhere is held to.
pub fn names(piece: &StoredPiece, id: &str) -> bool {
    named(&piece.meta(), id).is_some()
}

/// The one version among `all` that `id` names. A number names the piece that was listed last under it. Digits of a digest name a piece only
/// when they name no other, and then its version of that name, or else the one that moved most. Two pieces that begin alike are neither.
fn choose<'a>(all: &'a [StudioPieceMeta], id: &str) -> Option<&'a StudioPieceMeta> {
    let hits: Vec<(&StudioPieceMeta, Named)> = all.iter().filter_map(|m| Some((m, named(m, id)?))).collect();
    let process = match hits.last()? {
        (m, Named::Number) => &m.process_hex,
        (m, _) if hits.iter().all(|(o, _)| o.process_hex == m.process_hex) => &m.process_hex,
        _ => return None,
    };
    let versions: Vec<&StudioPieceMeta> = hits.iter().filter(|(_, how)| *how == Named::Version).map(|(m, _)| *m).collect();
    match versions.as_slice() {
        [one] => Some(*one),
        [] => hits.iter().map(|(m, _)| *m).filter(|m| &m.process_hex == process).max_by_key(|m| m.moves),
        _ => None,
    }
}

type BorrowedPiece<'a> = StoredPiece<&'a [u64; CANVAS_WORDS]>;

/// A shared canvas, process and record pin every input of the content ID.
/// Keep the previous book alive during comparison, even on a fork or rollback.
fn version<'a>(book: &'a Book, i: usize, previous: Option<(&Book, &[Option<String>])>) -> Option<BorrowedPiece<'a>> {
    let number = i as u64;
    let (record, process, canvas) = (book.records.get(i)?, book.process(number)?, book.canvases.get(i)?);
    let cached = previous.and_then(|(old, ids)| {
        let id = ids.get(i)?.as_ref()?;
        (std::ptr::eq(old.records.get(i)?, record)
            && std::ptr::eq(old.process(number)?, process)
            && std::ptr::eq(old.canvases.get(i)?, canvas)).then_some(id)
    });
    let content_id = cached.cloned().unwrap_or_else(|| content_id_of(process, record, canvas));
    Some(StoredPiece { content_id, number, process: *process, record: *record, canvas: canvas.as_ref() })
}

fn shown_versions<'a>(book: &'a Book, previous: Option<(&Book, &[Option<String>])>) -> Vec<BorrowedPiece<'a>> {
    book.records.iter().enumerate().filter(|(_, r)| r.shown).filter_map(|(i, _)| version(book, i, previous)).collect()
}

fn owned(p: BorrowedPiece<'_>) -> StoredPiece {
    let StoredPiece { content_id, number, process, record, canvas } = p;
    StoredPiece { content_id, number, process, record, canvas: Box::new(*canvas) }
}

/// Every piece of a book, with an owned copy of each picture.
pub fn pieces_of_book(book: &Book) -> Vec<StoredPiece> {
    (0..book.records.len()).filter_map(|i| version(book, i, None)).map(owned).collect()
}

/// The piece of a book that `id` names, shown or not: whoever calls decides what to say of one that is not.
pub fn resolve_in_book(book: &Book, id: &str) -> Option<StoredPiece> {
    if !is_studio_id(id) {
        return None;
    }
    if let Some(number) = number_of(id) {
        return Some(owned(version(book, number as usize, None)?));
    }
    let metas: Vec<_> = (0..book.records.len()).filter_map(|i| version(book, i, None)).map(|p| p.meta()).collect();
    let hit = choose(&metas, id)?;
    let i = hit.number as usize;
    Some(StoredPiece {
        content_id: hit.content_id.clone(),
        number: hit.number,
        process: *book.process(hit.number)?,
        record: *book.records.get(i)?,
        canvas: book.canvases.get(i)?.clone(),
    })
}

/// The pieces of a book whose pictures are shown.
pub fn showcase_of_book(book: &Book) -> Vec<StudioPieceMeta> {
    shown_versions(book, None).iter().map(StoredPiece::meta).collect()
}

/// The archive is one process's at a time: `<dir>/.lock`, which another waits for, held until this is dropped.
struct Held(#[allow(dead_code)] File);

impl Held {
    fn of(dir: &Path) -> Result<Self, String> {
        let at = dir.join(LOCK);
        let file = OpenOptions::new().create(true).truncate(false).write(true).open(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        file.lock().map_err(|e| format!("{}: {e}", at.display()))?;
        Ok(Held(file))
    }
}

static WRITES: AtomicU64 = AtomicU64::new(0);

impl StudioStore {
    pub fn new(dir: PathBuf) -> Self {
        StudioStore { dir, write_lock: Mutex::new(()), checked: Mutex::default() }
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Put a file there whole or not at all, by way of a name beside it that no other write has: this process's number and a count.
    fn write(&self, name: &str, bytes: &[u8]) -> Result<(), String> {
        let at = self.dir.join(name);
        let new = self.dir.join(format!("{}-{}.tmp", std::process::id(), WRITES.fetch_add(1, Ordering::Relaxed)));
        crate::durable::replace(&at, &new, bytes).map_err(|e| {
            let _ = fs::remove_file(&new);
            format!("{}: {e}", at.display())
        })
    }

    fn try_index(&self) -> Result<Vec<StudioPieceMeta>, String> {
        let path = self.dir.join(INDEX);
        match fs::read(&path) {
            Ok(bytes) => serde_json::from_slice::<StudioIndexFile>(&bytes).map(|f| f.pieces).map_err(|e| format!("{}: {e}", path.display())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(vec![]),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }

    fn read_index(&self) -> Vec<StudioPieceMeta> {
        self.try_index().unwrap_or_default()
    }

    fn file_of(&self, content_id: &str) -> PathBuf {
        self.dir.join(format!("{content_id}.bin"))
    }

    /// The piece in the file of that name, if the file is whole and is that piece.
    fn read_piece(&self, content_id: &str) -> Option<StoredPiece> {
        let piece = fs::read(self.file_of(content_id)).ok().and_then(|b| StoredPiece::from_bytes(&b)).filter(|p| p.content_id == content_id && p.record.shown);
        if piece.is_none() {
            // The next book that has it writes it again.
            self.checked.lock().unwrap_or_else(|e| e.into_inner()).remove(content_id);
        }
        piece
    }

    /// Take these pieces into the archive, and say what it lists then. Under both locks.
    ///
    /// A piece that is not shown is left out, and one that an earlier version of this kept is taken out again. Nothing else is ever taken out:
    /// what the archive lists and these pieces do not have stays. A file that is not what its name says is written again from a piece that has it.
    fn merge<C: std::ops::Deref<Target = [u64; CANVAS_WORDS]>>(&self, pieces: &[StoredPiece<C>]) -> Result<Vec<StudioPieceMeta>, String> {
        fs::create_dir_all(&self.dir).map_err(|e| format!("{}: {e}", self.dir.display()))?;
        let _held = Held::of(&self.dir)?;
        let before = self.try_index()?;
        let mut listed: Vec<StudioPieceMeta> = Vec::with_capacity(before.len() + pieces.len());
        for m in &before {
            if m.shown {
                listed.push(m.clone());
            } else {
                crate::durable::forget(&self.file_of(&m.content_id)).map_err(|e| format!("{}: {e}", self.file_of(&m.content_id).display()))?;
            }
        }
        // A line whose file is not the piece it names, and that none of these pieces can write again, is not a piece this has.
        let coming: HashSet<&str> = pieces.iter().filter(|p| p.record.shown).map(|p| p.content_id.as_str()).collect();
        let mut kept = Vec::with_capacity(listed.len());
        for m in listed {
            let known = self.checked.lock().unwrap_or_else(|e| e.into_inner()).contains(&m.content_id);
            if coming.contains(m.content_id.as_str()) {
                kept.push(m);
            } else if known || self.read_piece(&m.content_id).is_some() {
                self.checked.lock().unwrap_or_else(|e| e.into_inner()).insert(m.content_id.clone());
                kept.push(m);
            } else {
                let _ = fs::remove_file(self.file_of(&m.content_id));
            }
        }
        let mut listed = kept;
        let mut at: HashMap<String, usize> = listed.iter().enumerate().map(|(i, m)| (m.content_id.clone(), i)).collect();
        for piece in pieces.iter().filter(|p| p.record.shown) {
            // Asked in two steps: the file is read, and what it is found to be noted, with the set let go.
            let known = self.checked.lock().unwrap_or_else(|e| e.into_inner()).contains(&piece.content_id);
            if !known && self.read_piece(&piece.content_id).is_none() {
                self.write(&format!("{}.bin", piece.content_id), &piece.to_bytes())?;
            }
            self.checked.lock().unwrap_or_else(|e| e.into_inner()).insert(piece.content_id.clone());
            match at.get(&piece.content_id) {
                Some(&i) => listed[i] = piece.meta(),
                None => {
                    at.insert(piece.content_id.clone(), listed.len());
                    listed.push(piece.meta());
                }
            }
        }
        if listed != before {
            self.write(INDEX, &serde_json::to_vec(&StudioIndexFile { pieces: listed.clone() }).map_err(|e| e.to_string())?)?;
        }
        Ok(listed)
    }

    /// Keep one piece: its file, and its line in the list. One that is not shown is not kept.
    pub fn put_piece(&self, piece: &StoredPiece) -> Result<(), String> {
        let _guard = self.write_lock.lock().unwrap_or_else(|e| e.into_inner());
        self.merge(std::slice::from_ref(piece)).map(|_| ())
    }

    /// Keep every shown piece of a book, and say what the archive lists then: these, and what it had.
    pub fn sync_book(&self, book: &Book) -> Result<Vec<StudioPieceMeta>, String> {
        self.sync_shown(&shown_versions(book, None))
    }

    fn sync_shown(&self, pieces: &[BorrowedPiece<'_>]) -> Result<Vec<StudioPieceMeta>, String> {
        let _guard = self.write_lock.lock().unwrap_or_else(|e| e.into_inner());
        self.merge(pieces)
    }

    /// Every version the archive lists, in the order they came.
    pub fn index(&self) -> Vec<StudioPieceMeta> {
        let _guard = self.write_lock.lock().unwrap_or_else(|e| e.into_inner());
        self.read_index().into_iter().filter(|m| m.shown).collect()
    }

    /// The shown pieces, each as the version that moved most.
    pub fn public_showcase(&self) -> Vec<StudioPieceMeta> {
        public_showcase_of(&self.index())
    }

    /// The shown piece that `id` names: by its number, its name, or the beginning of its name or of the digest of its process or picture.
    /// `None` where two pieces begin so, and where the file is not the piece that the list says.
    pub fn resolve(&self, id: &str) -> Option<StoredPiece> {
        if !is_studio_id(id) {
            return None;
        }
        if id.len() == 64 && is_hex(id) && let Some(p) = self.read_piece(id) {
            return Some(p);
        }
        let all = self.index();
        self.read_piece(&choose(&all, id)?.content_id)
    }
}

fn public_showcase_of(all: &[StudioPieceMeta]) -> Vec<StudioPieceMeta> {
    let mut positions = HashMap::<&str, usize>::new();
    let mut last: Vec<&StudioPieceMeta> = Vec::new();
    for m in all {
        let i = *positions.entry(m.process_hex.as_str()).or_insert_with(|| {
            last.push(m);
            last.len() - 1
        });
        if last[i].moves <= m.moves {
            last[i] = m;
        }
    }
    last.into_iter().cloned().collect()
}

impl Proofs {
    pub fn new(dir: PathBuf) -> Self {
        let studio_dir = dir.parent().map_or_else(|| dir.join("studio"), |p| p.join("studio"));
        Proofs { dir, store: StudioStore::new(studio_dir), synced: Mutex::default(), syncing: Mutex::new(()), cache: Mutex::default() }
    }

    pub fn studio_store(&self) -> &StudioStore {
        &self.store
    }

    /// The process of a mint and its bytes; `None` for any other action.
    pub fn of(action: &MempoolAction) -> Option<(String, Vec<u8>)> {
        let MempoolAction::Piece { given_hex, .. } = action else { return None };
        let b = hex::decode(given_hex).ok()?;
        let Given::New(p) = Given::from_bytes(&b)? else { return None };
        Some((hex::encode(p.process()), b))
    }

    /// Keep a mint that the sequencer took. A file is there whole or not at all.
    pub fn keep(&self, (process, bytes): &(String, Vec<u8>)) -> Result<(), String> {
        let (at, new) = (self.dir.join(process), self.dir.join(format!("{process}.new")));
        let put = || {
            fs::create_dir_all(&self.dir)?;
            crate::durable::replace(&at, &new, bytes)
        };
        put().map_err(|e: std::io::Error| format!("{}: {e}", at.display()))
    }

    /// Sync an `Arc<Book>` snapshot into the on-disk archive and in-memory cache once per pointer transition,
    /// returning the cached `/studio/showcase` JSON response bytes directly.
    pub fn sync_book_arc(&self, book: &Arc<Book>) -> Result<Bytes, String> {
        if let Some(json) = self.cached_showcase(book) {
            return Ok(json);
        }
        let _sync = self.syncing.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(json) = self.cached_showcase(book) {
            return Ok(json);
        }
        let previous = self.cache.lock().unwrap_or_else(|e| e.into_inner()).as_ref().map(|c| (c.book.clone(), c.current.clone()));
        let shown = shown_versions(book, previous.as_ref().map(|(b, ids)| (b.as_ref(), ids.as_ref())));
        let listed = self.store.sync_shown(&shown)?;
        let mut current = vec![None; book.records.len()];
        for p in shown {
            current[p.number as usize] = Some(p.content_id);
        }
        let showcase = public_showcase_of(&listed);
        let showcase_json = Bytes::from(serde_json::json!({ "ok": showcase }).to_string().into_bytes());
        let live: HashSet<&str> = listed.iter().map(|m| m.content_id.as_str()).collect();
        let mut guard = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        let mut pieces_by_cid = guard.take().map(|c| c.pieces_by_cid).unwrap_or_default();
        pieces_by_cid.retain(|cid, _| live.contains(cid.as_str()));
        *guard = Some(CachedBook { book: Arc::clone(book), current: current.into(), listed, showcase_json: showcase_json.clone(), whole: None, pieces_by_cid });
        Ok(showcase_json)
    }

    /// O(1) zero-copy cached `/studio/showcase` JSON response if `book` is already synced.
    pub fn cached_showcase(&self, book: &Arc<Book>) -> Option<Bytes> {
        let guard = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        guard.as_ref().filter(|c| Arc::ptr_eq(&c.book, book)).map(|c| c.showcase_json.clone())
    }

    /// Sync `book` if needed and return the cached `/studio/showcase` JSON response bytes.
    pub fn sync_and_showcase(&self, book: &Arc<Book>) -> Result<Bytes, String> {
        self.sync_book_arc(book)
    }

    /// O(1) zero-copy cached `/studio/piece/<id>` response when `book` is already synced.
    /// Returns `Some(Ok_bytes)` on hit, `Some(None)` if `id` is private/absent, or `None` if a blocking sync/load is needed.
    pub fn cached_piece(&self, book: &Arc<Book>, id: &str) -> Option<Option<Bytes>> {
        if !is_studio_id(id) {
            return Some(None);
        }
        let guard = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        let cached = guard.as_ref().filter(|c| Arc::ptr_eq(&c.book, book))?;
        let Some(hit) = choose(&cached.listed, id) else {
            return Some(None);
        };
        cached.pieces_by_cid.get(&hit.content_id).cloned().map(Some)
    }

    /// Sync `book` if needed and return the cached bytes of the shown piece named by `id`.
    pub fn sync_and_piece(&self, book: &Arc<Book>, id: &str) -> Result<Option<Bytes>, String> {
        if !is_studio_id(id) {
            return Ok(None);
        }
        self.sync_book_arc(book)?;
        let (cid, number) = {
            let guard = self.cache.lock().unwrap_or_else(|e| e.into_inner());
            let Some(cached) = guard.as_ref().filter(|c| Arc::ptr_eq(&c.book, book)) else {
                return Ok(self.served_piece(id).map(Bytes::from));
            };
            let Some(hit) = choose(&cached.listed, id) else {
                return Ok(None);
            };
            if let Some(b) = cached.pieces_by_cid.get(&hit.content_id) {
                return Ok(Some(b.clone()));
            }
            (hit.content_id.clone(), hit.number)
        };
        // Historical versions may only be on disk. Always confirm the selected
        // record is shown and has the requested ID before serving any bytes.
        let current = usize::try_from(number).ok().and_then(|i| version(book, i, None));
        let bytes = if let Some(piece) = current.filter(|p| p.record.shown && p.content_id == cid) {
            Bytes::from(piece.to_bytes())
        } else if let Some(piece) = self.store.read_piece(&cid) {
            Bytes::from(piece.to_bytes())
        } else {
            return Ok(None);
        };
        let mut guard = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(cached) = guard.as_mut().filter(|c| Arc::ptr_eq(&c.book, book)) {
            if cached.pieces_by_cid.len() >= MAX_CACHED_PIECES
                && !cached.pieces_by_cid.contains_key(&cid)
                && let Some(old) = cached.pieces_by_cid.keys().next().cloned()
            {
                cached.pieces_by_cid.remove(&old);
            }
            cached.pieces_by_cid.insert(cid, bytes.clone());
        }
        Ok(Some(bytes))
    }

    /// O(1) zero-copy cached `/studio/whole` binary payload if `book` has already been encoded.
    pub fn cached_whole(&self, book: &Arc<Book>) -> Option<Bytes> {
        let guard = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        guard.as_ref().filter(|c| Arc::ptr_eq(&c.book, book)).and_then(|c| c.whole.clone())
    }

    /// Sync `book` if needed and encode `/studio/whole` once off the core thread without hex encoding.
    pub fn sync_and_whole(&self, book: &Arc<Book>) -> Result<Bytes, String> {
        self.sync_book_arc(book)?;
        if let Some(b) = self.cached_whole(book) {
            return Ok(b);
        }
        let bytes = Bytes::from(book.to_bytes());
        let mut guard = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(cached) = guard.as_mut().filter(|c| Arc::ptr_eq(&c.book, book)) {
            cached.whole = Some(bytes.clone());
        }
        Ok(bytes)
    }

    /// Take the book of `/studio/whole` into the archive. The book that was taken last is not gone through again.
    pub fn sync_whole(&self, whole_bytes: &[u8]) -> Result<(), String> {
        let digest = *blake3::hash(whole_bytes).as_bytes();
        if *self.synced.lock().unwrap_or_else(|e| e.into_inner()) == Some(digest) {
            return Ok(());
        }
        let _sync = self.syncing.lock().unwrap_or_else(|e| e.into_inner());
        if *self.synced.lock().unwrap_or_else(|e| e.into_inner()) == Some(digest) {
            return Ok(());
        }
        let book = Book::from_bytes(whole_bytes).ok_or_else(|| "invalid studio book bytes".to_string())?;
        self.store.sync_book(&book)?;
        *self.synced.lock().unwrap_or_else(|e| e.into_inner()) = Some(digest);
        *self.cache.lock().unwrap_or_else(|e| e.into_inner()) = None;
        Ok(())
    }

    /// What `GET /studio/piece/<id>` answers with: the bytes of a shown piece, and of no other.
    pub fn served_piece(&self, id: &str) -> Option<Vec<u8>> {
        self.store.resolve(id).filter(|p| p.record.shown).map(|p| p.to_bytes())
    }

    pub fn get(&self, process: &str) -> Option<Vec<u8>> {
        is_process(process).then(|| fs::read(self.dir.join(process)).ok()).flatten()
    }
}

// --- The picture as a PNG, and the head of a piece's page ---

fn crc32_png(tag: &[u8; 4], data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in tag.iter().chain(data.iter()) {
        crc ^= u32::from(b);
        for _ in 0..8 {
            crc = if crc & 1 != 0 { (crc >> 1) ^ 0xEDB8_8320 } else { crc >> 1 };
        }
    }
    !crc
}

fn adler32(data: &[u8]) -> u32 {
    let (mut s1, mut s2) = (1u32, 0u32);
    for chunk in data.chunks(5552) {
        for &b in chunk {
            s1 += u32::from(b);
            s2 += s1;
        }
        s1 %= 65_521;
        s2 %= 65_521;
    }
    (s2 << 16) | s1
}

fn write_png_chunk(out: &mut Vec<u8>, tag: &[u8; 4], data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_be_bytes());
    out.extend_from_slice(tag);
    out.extend_from_slice(data);
    out.extend_from_slice(&crc32_png(tag, data).to_be_bytes());
}

fn zlib_stored(raw: &[u8]) -> Vec<u8> {
    let blocks = (raw.len() / 65_535) + 1;
    let mut z = Vec::with_capacity(2 + raw.len() + 5 * blocks + 4);
    z.extend_from_slice(&[0x78, 0x01]);
    if raw.is_empty() {
        z.extend_from_slice(&[0x01, 0x00, 0x00, 0xFF, 0xFF]);
    } else {
        let total_chunks = raw.chunks(65_535).len();
        for (idx, part) in raw.chunks(65_535).enumerate() {
            let last = idx + 1 == total_chunks;
            let len = part.len() as u16;
            z.push(u8::from(last));
            z.extend_from_slice(&len.to_le_bytes());
            z.extend_from_slice(&(!len).to_le_bytes());
            z.extend_from_slice(part);
        }
    }
    z.extend_from_slice(&adler32(raw).to_be_bytes());
    z
}

/// Deterministically render a public (`shown == true`) piece to an upscaled (`128 * scale`) RFC 2083 PNG.
/// Strictly returns `None` for encrypted `"Kept private"` (`!shown`) pieces so ciphertext is never rendered.
pub fn render_piece_png(piece: &StoredPiece, scale: u32) -> Option<Vec<u8>> {
    if !piece.record.shown {
        return None;
    }
    let scale = scale.clamp(1, 8) as usize;
    let rgba = collection::pixels(piece.record.kind, &piece.canvas);
    if rgba.len() != SIDE * SIDE {
        return None;
    }
    let width = (SIDE * scale) as u32;
    let height = (SIDE * scale) as u32;

    // Generative pieces use a 32-colour palette (5 bitplanes), so Indexed-Color PLTE (type 3) is exact and 3x smaller.
    let mut palette: Vec<[u8; 3]> = Vec::with_capacity(32);
    let mut indices = Vec::with_capacity(SIDE * SIDE);
    let mut overflow_palette = false;
    for &[r, g, b, _] in &rgba {
        let rgb = [r, g, b];
        if let Some(pos) = palette.iter().position(|c| *c == rgb) {
            indices.push(pos as u8);
        } else if palette.len() < 256 {
            indices.push(palette.len() as u8);
            palette.push(rgb);
        } else {
            overflow_palette = true;
            break;
        }
    }

    let mut out = Vec::new();
    out.extend_from_slice(b"\x89PNG\r\n\x1a\n");

    let mut ihdr = [0u8; 13];
    ihdr[..4].copy_from_slice(&width.to_be_bytes());
    ihdr[4..8].copy_from_slice(&height.to_be_bytes());
    ihdr[8] = 8; // bit depth
    ihdr[9] = if overflow_palette { 2 } else { 3 }; // Truecolor RGB (2) or Indexed-color PLTE (3)
    write_png_chunk(&mut out, b"IHDR", &ihdr);

    let scanlines = if !overflow_palette {
        let plte: Vec<u8> = palette.iter().flat_map(|c| c.iter().copied()).collect();
        write_png_chunk(&mut out, b"PLTE", &plte);
        let row_len = 1 + (width as usize);
        let mut raw = Vec::with_capacity(row_len * (height as usize));
        for py in 0..(height as usize) {
            raw.push(0); // Filter type 0 (None)
            let sy = py / scale;
            let row = &indices[sy * SIDE..(sy + 1) * SIDE];
            for &idx in row {
                for _ in 0..scale {
                    raw.push(idx);
                }
            }
        }
        raw
    } else {
        let row_len = 1 + 3 * (width as usize);
        let mut raw = Vec::with_capacity(row_len * (height as usize));
        for py in 0..(height as usize) {
            raw.push(0);
            let sy = py / scale;
            let row = &rgba[sy * SIDE..(sy + 1) * SIDE];
            for &[r, g, b, _] in row {
                for _ in 0..scale {
                    raw.extend_from_slice(&[r, g, b]);
                }
            }
        }
        raw
    };

    let idat = zlib_stored(&scanlines);
    write_png_chunk(&mut out, b"IDAT", &idat);
    write_png_chunk(&mut out, b"IEND", &[]);
    Some(out)
}

fn escape_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
    out
}

/// `html` without the `<meta>` tags of OpenGraph and of Twitter cards, each with the line it stood on where it stood alone.
fn without_social_meta(html: &str) -> String {
    let lower = html.to_ascii_lowercase();
    let (mut out, mut from) = (String::with_capacity(html.len()), 0);
    while let Some(found) = lower[from..].find("<meta") {
        let start = from + found;
        let Some(len) = lower[start..].find('>') else { break };
        let end = start + len + 1;
        let tag: String = lower[start..end].split_whitespace().collect::<Vec<_>>().join(" ").replace(" =", "=").replace("= ", "=");
        let social = ["property=\"og:", "property='og:", "property=og:", "name=\"twitter:", "name='twitter:", "name=twitter:"].iter().any(|k| tag.contains(k));
        if !social {
            out.push_str(&html[from..end]);
            from = end;
            continue;
        }
        // The spaces before it on its line, and the end of the line after it.
        let line = html[..start].rfind('\n').map_or(0, |i| i + 1);
        let alone = line >= from && html[line..start].chars().all(|c| c == ' ' || c == '\t');
        out.push_str(&html[from..if alone { line } else { start }]);
        from = end;
        if alone {
            from += html[from..].strip_prefix("\r\n").map_or_else(|| usize::from(html[from..].starts_with('\n')), |_| 2);
        }
    }
    out.push_str(&html[from..]);
    out
}

/// `https://example.org` of a configured origin, if it is one: a scheme, a host, and nothing that would end an attribute.
pub fn origin_of(configured: Option<&str>) -> Option<&str> {
    let o = configured?.trim().trim_end_matches('/');
    let host = o.strip_prefix("https://").or_else(|| o.strip_prefix("http://"))?;
    (!host.is_empty() && host.bytes().all(|c| c.is_ascii_alphanumeric() || b".-:[]".contains(&c))).then_some(o)
}

/// The page of `GET {at}/studio/<id>`: `index.html` with the head of the piece that `id` names, and with its assets named by their own paths, so
/// that it loads from a path under the site's place. Where an origin is configured, the page's address and its picture's are whole.
///
/// What the page had of OpenGraph and Twitter tags is taken out first, so there is one of each. A piece that is not shown gets a page that says so
/// and no more: no picture, not its kind, and as its route the id that was asked for, so whoever asked by a digest is not told its number.
pub fn render_studio_ssr_html(index_html: &str, at: &str, requested_id: &str, piece: Option<&StoredPiece>, public_origin: Option<&str>) -> String {
    let prefix = at.trim_end_matches('/');
    let whole = format!("{}{prefix}", origin_of(public_origin).unwrap_or(""));
    let shown = piece.filter(|p| p.record.shown);
    let route = shown.map_or_else(|| requested_id.to_string(), |p| p.number.to_string());
    let canonical = shown.map_or(requested_id, |p| p.content_id.as_str());
    let (title, description) = match (shown, piece) {
        (Some(p), _) => (
            format!("{} #{} — Solana² ZK Studio", p.kind_name(), p.number),
            format!("{} #{}, drawn by a RISC-V program from a private seed, with a zero-knowledge proof that it was. Content digest {}…", p.kind_name(), p.number, &p.content_id[..16]),
        ),
        (None, Some(_)) => ("Private Piece — Solana² ZK Studio".to_string(), "Kept private by its holder. A zero-knowledge proof shows which program drew it.".to_string()),
        (None, None) => ("Solana² ZK Generative Studio".to_string(), "Draw from a private seed and mint with a zero-knowledge proof made in your browser.".to_string()),
    };
    let (title, description) = (escape_html(&title), escape_html(&description));
    let mut meta = format!(
        "  <meta name=\"solana2-place\" content=\"{place}/\">\n\
  <meta name=\"solana2-route\" content=\"studio/{route}\">\n\
  <meta property=\"og:type\" content=\"website\">\n\
  <meta property=\"og:site_name\" content=\"Solana²\">\n\
  <meta property=\"og:title\" content=\"{title}\">\n\
  <meta property=\"og:description\" content=\"{description}\">\n\
  <meta property=\"og:url\" content=\"{page}\">\n\
  <meta name=\"twitter:card\" content=\"{card}\">\n\
  <meta name=\"twitter:title\" content=\"{title}\">\n\
  <meta name=\"twitter:description\" content=\"{description}\">\n",
        place = escape_html(prefix),
        route = escape_html(&route),
        page = escape_html(&format!("{whole}/studio/{canonical}")),
        card = if shown.is_some() { "summary_large_image" } else { "summary" },
    );
    if let Some(p) = shown {
        meta.push_str(&format!(
            "  <meta property=\"og:image\" content=\"{image}\">\n\
  <meta property=\"og:image:type\" content=\"image/png\">\n\
  <meta property=\"og:image:width\" content=\"{side}\">\n\
  <meta property=\"og:image:height\" content=\"{side}\">\n\
  <meta name=\"twitter:image\" content=\"{image}\">\n",
            image = escape_html(&format!("{whole}/studio/{}.png", p.content_id)),
            side = (SIDE as u32) * PNG_SCALE
        ));
    }

    let mut html = without_social_meta(index_html);
    for attribute in ["src", "href"] {
        for (from, to) in [("./assets/", "/assets/"), ("assets/", "/assets/"), ("./solana2.svg\"", "/solana2.svg\""), ("solana2.svg\"", "/solana2.svg\"")] {
            html = html.replace(&format!("{attribute}=\"{from}"), &format!("{attribute}=\"{prefix}{to}"));
        }
    }
    if let (Some(t0), Some(t1)) = (html.find("<title>"), html.find("</title>"))
        && t0 < t1
    {
        html.replace_range(t0..t1 + "</title>".len(), &format!("<title>{title}</title>"));
    }
    match html.find("</head>") {
        Some(head_end) => html.insert_str(head_end, &meta),
        None => html.push_str(&meta),
    }
    html
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_piece(number: u64, kind: u8, shown: bool) -> StoredPiece {
        let mut canvas = Box::new([0u64; CANVAS_WORDS]);
        // Thirty-two colours in the first sixteen words, and the planes after them.
        for i in 0..16 {
            let c0 = u32::from_le_bytes([(i * 15) as u8, (80 + i * 7) as u8, (200 - i * 9) as u8, 255]);
            let c1 = u32::from_le_bytes([(15 + i * 13) as u8, (40 + i * 11) as u8, (240 - i * 8) as u8, 255]);
            canvas[i] = u64::from(c0) | (u64::from(c1) << 32);
        }
        for p in 16..CANVAS_WORDS {
            canvas[p] = 0xA5A5_5A5A_F00F_0FF0u64.wrapping_mul(p as u64 + 1) ^ number.rotate_left(29);
        }
        let process = [0x11u8.wrapping_add(number as u8); 50];
        let record = Record {
            kind,
            art: if shown { collection::digest(&collection::art::art_commit(&canvas)) } else { [0x22u8.wrapping_add(number as u8); 50] },
            traits: [0x33; 50],
            cipher: if shown { [0x44u8.wrapping_add(number as u8); 50] } else { collection::digest(&collection::art::cipher_commit(&canvas)) },
            content: [0x55; 50],
            shown,
            holder: [0x66; 50],
            moves: 2,
        };
        StoredPiece::new(number, process, record, canvas)
    }

    /// The same piece after it changed hands once more.
    fn moved(piece: &StoredPiece) -> StoredPiece {
        let mut record = piece.record;
        (record.holder, record.moves) = ([0x77; 50], record.moves + 1);
        StoredPiece::new(piece.number, piece.process, record, piece.canvas.clone())
    }

    fn files(dir: &Path) -> Vec<String> {
        let mut all: Vec<String> = fs::read_dir(dir).map(|d| d.filter_map(|e| Some(e.ok()?.file_name().to_string_lossy().into_owned())).collect()).unwrap_or_default();
        all.sort();
        all
    }

    #[test]
    fn studio_content_id_is_of_every_field_and_of_the_canvas() {
        let piece = sample_piece(3, 1, true);
        assert_eq!(piece.content_id.len(), 64);
        assert_eq!(piece.content_id, content_id_of(&piece.process, &piece.record, &piece.canvas));
        let with = |change: &dyn Fn(&mut StoredPiece)| {
            let mut p = piece.clone();
            change(&mut p);
            content_id_of(&p.process, &p.record, &p.canvas)
        };
        let changed = [
            with(&|p| p.record.kind = 2),
            with(&|p| p.record.shown = false),
            with(&|p| p.record.traits[0] ^= 1),
            with(&|p| p.record.content[49] ^= 1),
            with(&|p| p.record.holder[7] ^= 1),
            with(&|p| p.record.moves += 1),
            with(&|p| p.record.art[0] ^= 1),
            with(&|p| p.record.cipher[0] ^= 1),
            with(&|p| p.process[0] ^= 1),
            with(&|p| p.canvas[0] ^= 1),
            with(&|p| p.canvas[CANVAS_WORDS - 1] ^= 1 << 63),
        ];
        for (i, id) in changed.iter().enumerate() {
            assert_ne!(*id, piece.content_id, "change {i} left the name as it was");
            assert!(changed[..i].iter().all(|other| other != id), "change {i} has the name of another");
        }
        // A file is the piece of its bytes: one whose canvas was changed, under a sum that is right for it, is another piece and has another name.
        let mut other = piece.clone();
        other.canvas[40] ^= 0xFF;
        let read = StoredPiece::from_bytes(&other.to_bytes()).unwrap();
        assert_ne!(read.content_id, piece.content_id);
        assert_eq!(read.content_id, content_id_of(&other.process, &other.record, &other.canvas));
        // And the picture's file is another, so one that was kept under the old name is not shown for it.
        assert_ne!(render_piece_png(&read, PNG_SCALE).unwrap(), render_piece_png(&piece, PNG_SCALE).unwrap());
        let mut torn = piece.to_bytes();
        torn[100] ^= 1;
        assert!(StoredPiece::from_bytes(&torn).is_none());
        assert!(StoredPiece::from_bytes(&piece.to_bytes()[1..]).is_none());
    }

    #[test]
    fn studio_archive_persists_and_has_nothing_of_a_private_piece() {
        let dir = tempfile::tempdir().unwrap();
        let studio_dir = dir.path().join("studio");
        let (shown, private) = (sample_piece(0, 1, true), sample_piece(1, 2, false));
        {
            let store = StudioStore::new(studio_dir.clone());
            store.put_piece(&shown).unwrap();
            store.put_piece(&private).unwrap();
        }
        assert_eq!(files(&studio_dir), [".lock".to_string(), format!("{}.bin", shown.content_id), "index.json".to_string()]);
        let on_disk: Vec<u8> = files(&studio_dir).iter().flat_map(|f| fs::read(studio_dir.join(f)).unwrap()).collect();
        let has = |needle: &[u8]| on_disk.windows(needle.len()).any(|w| w == needle);
        assert!(has(&shown.record.art) && !has(&private.record.art) && !has(&private.record.cipher) && !has(&private.process) && !has(hex::encode(private.process).as_bytes()));
        assert!(has(&shown.canvas[20].to_le_bytes()));
        assert!(!has(&private.canvas[20].to_le_bytes()) && !has(private.content_id.as_bytes()));

        let reopened = StudioStore::new(studio_dir);
        assert_eq!(reopened.index(), [shown.meta()]);
        assert_eq!(reopened.public_showcase(), [shown.meta()]);
        // By its number, its name, the beginning of its name, its process, and the beginning of its picture's digest.
        for id in ["0".to_string(), shown.content_id.clone(), shown.content_id[..16].to_string(), hex::encode(shown.process), hex::encode(shown.record.art)[..40].to_string()] {
            assert_eq!(reopened.resolve(&id).as_ref(), Some(&shown), "{id}");
        }
        for id in ["1".to_string(), private.content_id.clone(), hex::encode(private.process), "../index".to_string(), "00".to_string(), "index".to_string()] {
            assert!(reopened.resolve(&id).is_none(), "{id}");
        }
    }

    #[test]
    fn studio_piece_private_is_not_served() {
        let dir = tempfile::tempdir().unwrap();
        let proofs = Proofs::new(dir.path().join("pieces"));
        let (shown, private) = (sample_piece(0, 0, true), sample_piece(1, 2, false));
        // As a version of this that kept everything left it: the private piece's file and its line in the list.
        let studio_dir = proofs.studio_store().dir().to_path_buf();
        fs::create_dir_all(&studio_dir).unwrap();
        fs::write(studio_dir.join(format!("{}.bin", private.content_id)), private.to_bytes()).unwrap();
        fs::write(studio_dir.join(format!("{}.bin", shown.content_id)), shown.to_bytes()).unwrap();
        fs::write(studio_dir.join(INDEX), serde_json::to_vec(&StudioIndexFile { pieces: vec![shown.meta(), private.meta()] }).unwrap()).unwrap();

        // `GET /studio/piece/<id>` answers 404 for whatever this has no bytes of.
        for id in ["1".to_string(), private.content_id.clone(), private.content_id[..16].to_string(), hex::encode(private.process)] {
            assert!(proofs.served_piece(&id).is_none(), "{id}");
            assert!(proofs.studio_store().resolve(&id).is_none(), "{id}");
        }
        assert_eq!(proofs.served_piece("0"), Some(shown.to_bytes()));
        assert_eq!(proofs.studio_store().public_showcase(), [shown.meta()]);
        // The next piece that is kept takes the private one's file and line away.
        proofs.studio_store().put_piece(&shown).unwrap();
        assert_eq!(files(&studio_dir), [".lock".to_string(), format!("{}.bin", shown.content_id), "index.json".to_string()]);
        assert!(!String::from_utf8(fs::read(studio_dir.join(INDEX)).unwrap()).unwrap().contains(&private.content_id));
        assert!(proofs.served_piece(&private.content_id).is_none() && proofs.served_piece("1").is_none());
    }

    #[test]
    fn studio_archive_keeps_what_a_later_book_lacks_and_does_not_go_back() {
        let dir = tempfile::tempdir().unwrap();
        let store = StudioStore::new(dir.path().join("studio"));
        let pieces: Vec<StoredPiece> = (0..4).map(|n| sample_piece(n, (n % 3) as u8, true)).collect();
        assert_eq!(store.merge(&pieces).unwrap().len(), 4);
        // A book that has only the last two: the first two stay, files and lines.
        assert_eq!(store.merge(&pieces[2..]).unwrap(), pieces.iter().map(StoredPiece::meta).collect::<Vec<_>>());
        for p in &pieces {
            assert_eq!(store.resolve(&p.number.to_string()).as_ref(), Some(p));
            assert_eq!(store.resolve(&p.content_id).as_ref(), Some(p));
        }
        // Piece 1 changes hands, and then a book of before that is seen again.
        let later = moved(&pieces[1]);
        store.put_piece(&later).unwrap();
        assert_eq!(store.resolve("1").as_ref(), Some(&later));
        store.merge(&pieces).unwrap();
        assert_eq!(store.resolve("1").as_ref(), Some(&later), "an older book took the piece back");
        assert_eq!(store.resolve(&hex::encode(later.process)).as_ref(), Some(&later));
        assert_eq!(store.resolve(&pieces[1].content_id).as_ref(), Some(&pieces[1]), "the version of before is still under its own name");
        assert_eq!(store.index().len(), 5);
        let shown = store.public_showcase();
        assert_eq!(shown.len(), 4);
        assert!(shown.contains(&later.meta()) && !shown.contains(&pieces[1].meta()));
        // A new store over the same directory, as after a restart, has all of it.
        let again = StudioStore::new(store.dir().to_path_buf());
        assert_eq!(again.index().len(), 5);
        assert_eq!(again.resolve("0").as_ref(), Some(&pieces[0]));
        assert!(files(store.dir()).iter().all(|f| !f.ends_with(".tmp")));

        // A truncated index must survive a failed merge so its history can be recovered.
        let index = store.dir().join(INDEX);
        fs::write(&index, b"{").unwrap();
        assert!(again.put_piece(&sample_piece(5, 1, true)).is_err());
        assert_eq!(fs::read(index).unwrap().as_slice(), b"{");
    }

    #[test]
    fn studio_archive_repairs_a_file_that_is_not_its_name() {
        let dir = tempfile::tempdir().unwrap();
        let studio_dir = dir.path().join("studio");
        let (a, b) = (sample_piece(0, 0, true), sample_piece(1, 1, true));
        StudioStore::new(studio_dir.clone()).merge(&[a.clone(), b.clone()]).unwrap();
        // One file is cut short, and the other is a whole piece under the wrong name.
        let (at_a, at_b) = (studio_dir.join(format!("{}.bin", a.content_id)), studio_dir.join(format!("{}.bin", b.content_id)));
        fs::write(&at_a, &a.to_bytes()[..200]).unwrap();
        fs::write(&at_b, a.to_bytes()).unwrap();
        let store = StudioStore::new(studio_dir);
        assert!(store.resolve("0").is_none() && store.resolve(&b.content_id).is_none(), "a file that is not its name was served");
        // A book that has piece 0 writes it again. Piece 1 is in no book now, and a file that is not it is not listed as it.
        assert_eq!(store.merge(std::slice::from_ref(&a)).unwrap(), [a.meta()]);
        assert_eq!(fs::read(&at_a).unwrap(), a.to_bytes());
        assert_eq!(store.resolve("0").as_ref(), Some(&a));
        assert!(store.resolve("1").is_none() && !at_b.exists());
        store.merge(std::slice::from_ref(&b)).unwrap();
        assert_eq!(store.resolve("1").as_ref(), Some(&b));
    }

    #[test]
    fn studio_ids_that_two_pieces_begin_with_name_neither() {
        // Two pieces whose processes begin with the same twenty bytes, and whose pictures' digests do.
        let (mut a, mut b) = (sample_piece(0, 0, true), sample_piece(1, 0, true));
        for p in [&mut a, &mut b] {
            p.process[..20].fill(0xAB);
            p.record.art[..20].fill(0xCD);
            p.content_id = content_id_of(&p.process, &p.record, &p.canvas);
        }
        let dir = tempfile::tempdir().unwrap();
        let store = StudioStore::new(dir.path().join("studio"));
        store.merge(&[a.clone(), b.clone()]).unwrap();
        let (shared_process, shared_art) = ("ab".repeat(20), "cd".repeat(20));
        assert!(store.resolve(&shared_process).is_none() && store.resolve(&shared_art).is_none() && store.resolve(&shared_process[..16]).is_none());
        // Enough digits to tell them apart name one.
        assert_eq!(store.resolve(&hex::encode(a.process)[..42]).as_ref(), Some(&a));
        assert_eq!(store.resolve(&hex::encode(b.record.art)[..42]).as_ref(), Some(&b));
        // Two versions of one piece are one piece: its process names the later one.
        let later = moved(&a);
        store.put_piece(&later).unwrap();
        assert_eq!(store.resolve(&hex::encode(a.process)).as_ref(), Some(&later));
        // The same among the metas of a book, where a private piece is found by its process and not by its picture's digest.
        let private = sample_piece(2, 1, false);
        let metas = [a.meta(), b.meta(), private.meta()];
        assert!(choose(&metas, &shared_process).is_none());
        assert_eq!(choose(&metas, &hex::encode(private.process)), Some(&metas[2]));
        assert!(choose(&metas, &hex::encode(private.record.art)).is_none());
        assert_eq!(choose(&metas, "2"), Some(&metas[2]));
        assert!(names(&private, &private.content_id[..16]) && !names(&private, &hex::encode(private.record.art)) && !names(&a, "1"));
        // A number is a number: seven digits at most, and sixteen of them are digits of a digest.
        assert!(is_studio_id("0") && is_studio_id("9999999") && !is_studio_id("01") && !is_studio_id("12345678") && is_studio_id("1234567812345678") && !is_studio_id("ABCDEF0123456789"));
    }

    /// CRC-32 by the table of RFC 1952, which is not how the chunks were written.
    fn crc32(bytes: &[u8]) -> u32 {
        let table: Vec<u32> = (0..256u32).map(|n| (0..8).fold(n, |c, _| if c & 1 == 1 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 })).collect();
        !bytes.iter().fold(!0u32, |c, &b| table[((c ^ u32::from(b)) & 0xFF) as usize] ^ (c >> 8))
    }

    /// The chunks of a PNG, each with its CRC checked.
    fn chunks(png: &[u8]) -> Vec<([u8; 4], Vec<u8>)> {
        assert_eq!(&png[..8], b"\x89PNG\r\n\x1a\n");
        let (mut at, mut out) = (8, Vec::new());
        while at < png.len() {
            let len = u32::from_be_bytes(png[at..at + 4].try_into().unwrap()) as usize;
            let tag: [u8; 4] = png[at + 4..at + 8].try_into().unwrap();
            let data = &png[at + 8..at + 8 + len];
            assert_eq!(u32::from_be_bytes(png[at + 8 + len..at + 12 + len].try_into().unwrap()), crc32(&png[at + 4..at + 8 + len]), "the CRC of {}", String::from_utf8_lossy(&tag));
            out.push((tag, data.to_vec()));
            at += 12 + len;
        }
        assert_eq!(at, png.len());
        out
    }

    /// Inflate a zlib stream of stored blocks (RFC 1950, and RFC 1951 section 3.2.4), with its header, each block's length and its Adler-32 checked.
    fn inflate_stored(z: &[u8]) -> Vec<u8> {
        assert_eq!(z[0] & 0x0F, 8, "deflate");
        assert_eq!(u16::from_be_bytes([z[0], z[1]]) % 31, 0, "the header's check");
        assert_eq!(z[1] & 0x20, 0, "no preset dictionary");
        let (mut at, mut out) = (2, Vec::new());
        loop {
            let head = z[at];
            assert_eq!(head & 0b110, 0, "a stored block");
            let len = u16::from_le_bytes([z[at + 1], z[at + 2]]);
            assert_eq!(!len, u16::from_le_bytes([z[at + 3], z[at + 4]]), "the length and its complement");
            out.extend_from_slice(&z[at + 5..at + 5 + usize::from(len)]);
            at += 5 + usize::from(len);
            if head & 1 == 1 {
                break;
            }
        }
        let (a, b) = out.iter().fold((1u32, 0u32), |(a, b), &x| ((a + u32::from(x)) % 65_521, (b + (a + u32::from(x)) % 65_521) % 65_521));
        assert_eq!(u32::from_be_bytes(z[at..at + 4].try_into().unwrap()), (b << 16) | a, "Adler-32");
        assert_eq!(at + 4, z.len());
        out
    }

    #[test]
    fn studio_png_decodes_to_the_pixels_of_the_piece() {
        for (number, kind) in [(7u64, 1u8), (8, 0), (9, 2)] {
            let piece = sample_piece(number, kind, true);
            let png = render_piece_png(&piece, PNG_SCALE).expect("a shown piece has a picture");
            assert_eq!(png, render_piece_png(&piece, PNG_SCALE).unwrap());
            let all = chunks(&png);
            let tags: Vec<&[u8; 4]> = all.iter().map(|(t, _)| t).collect();
            let ihdr = &all[0].1;
            let (width, height) = (u32::from_be_bytes(ihdr[..4].try_into().unwrap()) as usize, u32::from_be_bytes(ihdr[4..8].try_into().unwrap()) as usize);
            assert_eq!((width, height, ihdr[8], &ihdr[10..]), (512, 512, 8, &[0u8, 0, 0][..]));
            let indexed = ihdr[9] == 3;
            assert!(indexed || ihdr[9] == 2);
            assert_eq!(tags, if indexed { vec![b"IHDR", b"PLTE", b"IDAT", b"IEND"] } else { vec![b"IHDR", b"IDAT", b"IEND"] });
            let palette = if indexed { all[1].1.as_slice() } else { &[] };
            let raw = inflate_stored(&all[if indexed { 2 } else { 1 }].1);
            let each = if indexed { 1 } else { 3 };
            assert_eq!(raw.len(), height * (1 + each * width));
            let want = collection::pixels(kind, &piece.canvas);
            assert_eq!(want.len(), SIDE * SIDE);
            let scale = PNG_SCALE as usize;
            for y in 0..height {
                let row = &raw[y * (1 + each * width)..(y + 1) * (1 + each * width)];
                assert_eq!(row[0], 0, "the filter of row {y}");
                for x in 0..width {
                    let rgb = if indexed { &palette[3 * usize::from(row[1 + x])..][..3] } else { &row[1 + 3 * x..][..3] };
                    assert_eq!(rgb, &want[(y / scale) * SIDE + x / scale][..3], "the pixel at {x}, {y} of {number}");
                }
            }
        }
        assert!(render_piece_png(&sample_piece(8, 2, false), PNG_SCALE).is_none(), "a private piece has no picture here");
    }

    const PAGE: &str = "<!doctype html><html><head>\n  <meta charset=\"UTF-8\">\n  <meta property=\"og:title\" content=\"Old\">\n  <META NAME='twitter:card' content='summary'>\n  <meta name=\"description\" content=\"kept\"><meta property=\"og:image\" content=\"/old.png\">\n  <title>Solana²</title>\n  <link rel=\"icon\" href=\"./solana2.svg\" type=\"image/svg+xml\">\n  <link rel=\"apple-touch-icon\" href=\"solana2.svg\">\n  <link rel=\"stylesheet\" href=\"./assets/app.css\"><link rel=\"modulepreload\" href=\"assets/dep.js\">\n</head><body><img src=\"solana2.svg\"><img src=\"./solana2.svg\"><script type=\"module\" src=\"./assets/app.js\"></script><script src=\"assets/more.js\"></script></body></html>";

    #[test]
    fn studio_page_head_is_of_a_shown_piece_and_says_nothing_of_a_private_one() {
        let (shown, private) = (sample_piece(7, 1, true), sample_piece(8, 2, false));
        let html = render_studio_ssr_html(PAGE, "", &shown.content_id[..16], Some(&shown), None);
        assert!(html.contains("property=\"og:title\" content=\"Bloom #7 — Solana² ZK Studio\"") && html.contains("<title>Bloom #7 — Solana² ZK Studio</title>"));
        assert!(html.contains(&format!("property=\"og:image\" content=\"/studio/{}.png\"", shown.content_id)));
        assert!(html.contains(&format!("property=\"og:url\" content=\"/studio/{}\"", shown.content_id)));
        assert!(html.contains("name=\"twitter:card\" content=\"summary_large_image\"") && html.contains("name=\"solana2-route\" content=\"studio/7\"") && html.contains("name=\"solana2-place\" content=\"/\""));
        // What the page had of these is gone, and each is there once.
        assert!(!html.contains("Old") && !html.contains("/old.png") && !html.contains("content='summary'") && html.contains("name=\"description\" content=\"kept\"") && html.contains("charset=\"UTF-8\""));
        for tag in ["property=\"og:title\"", "property=\"og:image\"", "name=\"twitter:card\"", "property=\"og:url\""] {
            assert_eq!(html.matches(tag).count(), 1, "{tag}");
        }
        // Every form of an asset's address is its own path.
        for want in ["src=\"/assets/app.js\"", "src=\"/assets/more.js\"", "href=\"/assets/app.css\"", "href=\"/assets/dep.js\"", "rel=\"icon\" href=\"/solana2.svg\"", "rel=\"apple-touch-icon\" href=\"/solana2.svg\""] {
            assert!(html.contains(want), "{want}");
        }
        assert_eq!(html.matches("<img src=\"/solana2.svg\">").count(), 2);
        assert!(!html.contains("\"./") && !html.contains("=\"assets/") && !html.contains("=\"solana2.svg"));

        // Under a place, and with an origin: whole addresses.
        let placed = render_studio_ssr_html(PAGE, "/play", "7", Some(&shown), Some("https://solana2.example/"));
        assert!(placed.contains(&format!("property=\"og:image\" content=\"https://solana2.example/play/studio/{}.png\"", shown.content_id)));
        assert!(placed.contains(&format!("property=\"og:url\" content=\"https://solana2.example/play/studio/{}\"", shown.content_id)));
        assert!(placed.contains("src=\"/play/assets/app.js\"") && placed.contains("href=\"/play/solana2.svg\"") && placed.contains("name=\"solana2-place\" content=\"/play/\""));
        // An origin that is none is not written into the page.
        let odd = render_studio_ssr_html(PAGE, "", "7", Some(&shown), Some("javascript:alert(1)\"><script>"));
        assert!(!odd.contains("javascript") && odd.contains(&format!("content=\"/studio/{}.png\"", shown.content_id)));

        // A private piece asked for by a digest: the page does not say its number, its kind, or any digest of it but the one asked with.
        let asked = &private.content_id[..20];
        let hidden = render_studio_ssr_html(PAGE, "", asked, Some(&private), Some("https://solana2.example"));
        assert!(hidden.contains("Private Piece — Solana² ZK Studio") && hidden.contains(&format!("name=\"solana2-route\" content=\"studio/{asked}\"")));
        assert!(hidden.contains(&format!("property=\"og:url\" content=\"https://solana2.example/studio/{asked}\"")) && hidden.contains("name=\"twitter:card\" content=\"summary\""));
        assert!(!hidden.contains("og:image") && !hidden.contains("twitter:image") && !hidden.contains("Weave") && !hidden.contains("content=\"studio/8\"") && !hidden.contains("#8"));
        for secret in [hex::encode(private.record.art), hex::encode(private.record.cipher), hex::encode(private.process), private.content_id[20..].to_string()] {
            assert!(!hidden.contains(&secret));
        }
        // Asked for by its number, it is at its number, and no more is said.
        let by_number = render_studio_ssr_html(PAGE, "", "8", Some(&private), None);
        assert!(by_number.contains("content=\"studio/8\"") && by_number.contains("Private Piece") && !by_number.contains("og:image") && !by_number.contains("Weave") && !by_number.contains(&private.content_id[..16]));
        // No piece: the studio's own head, at what was asked for.
        let none = render_studio_ssr_html(PAGE, "", "41", None, None);
        assert!(none.contains("Solana² ZK Generative Studio") && none.contains("content=\"studio/41\"") && !none.contains("og:image"));
    }

    fn book_of(pieces: &[StoredPiece]) -> Arc<Book> {
        let mut raw = crate::names::studio().to_bytes();
        // Replace trailing 0u64 count with `pieces.len()`.
        raw.truncate(raw.len() - 8);
        raw.extend_from_slice(&(pieces.len() as u64).to_le_bytes());
        for p in pieces {
            raw.extend_from_slice(&p.process);
            p.record.write(&mut raw);
            for w in p.canvas.iter() {
                raw.extend_from_slice(&w.to_le_bytes());
            }
            raw.extend_from_slice(&[0u8; collection::ENVELOPE_BYTES]);
        }
        Arc::new(Book::from_bytes(&raw).expect("valid studio book bytes"))
    }

    #[test]
    fn studio_arc_snapshot_cache_serves_zero_copy_and_hides_private_pieces() {
        let dir = tempfile::tempdir().unwrap();
        let proofs = Proofs::new(dir.path().join("pieces"));
        let shown = sample_piece(0, 1, true);
        let private = sample_piece(1, 2, false);
        let b1 = book_of(&[shown.clone(), private.clone()]);

        // First access syncs and caches; repeated accesses reuse the exact same Bytes allocation in O(1).
        let sc1 = proofs.sync_and_showcase(&b1).unwrap();
        let sc2 = proofs.cached_showcase(&b1).expect("cached showcase hit");
        assert_eq!(sc1.as_ptr(), sc2.as_ptr(), "showcase Bytes must be zero-copy reused");
        let parsed: serde_json::Value = serde_json::from_slice(&sc1).unwrap();
        assert_eq!(parsed["ok"].as_array().unwrap().len(), 1);
        assert_eq!(parsed["ok"][0]["content_id"], shown.content_id);

        // Private piece is never cached or served; shown piece is cached zero-copy after first read.
        assert_eq!(proofs.cached_piece(&b1, "1"), Some(None));
        assert_eq!(proofs.sync_and_piece(&b1, &private.content_id).unwrap(), None);
        let p1 = proofs.sync_and_piece(&b1, "0").unwrap().expect("shown piece bytes");
        let p2 = proofs.cached_piece(&b1, "0").flatten().expect("cached piece hit");
        assert_eq!(p1.as_ptr(), p2.as_ptr(), "piece Bytes must be zero-copy reused");
        assert_eq!(&p1[..], &shown.to_bytes()[..]);

        // `/studio/whole` binary payload is cached zero-copy per Arc<Book>.
        let w1 = proofs.sync_and_whole(&b1).unwrap();
        let w2 = proofs.cached_whole(&b1).expect("cached whole hit");
        assert_eq!(w1.as_ptr(), w2.as_ptr(), "whole book Bytes must be zero-copy reused");
        assert_eq!(&w1[..], &b1.to_bytes()[..]);

        // A new Arc<Book> snapshot with another shown piece invalidates stale pointers immediately.
        let shown2 = sample_piece(2, 0, true);
        let b2 = book_of(&[shown.clone(), private, shown2.clone()]);
        assert!(proofs.cached_showcase(&b2).is_none());
        let sc3 = proofs.sync_and_showcase(&b2).unwrap();
        let parsed3: serde_json::Value = serde_json::from_slice(&sc3).unwrap();
        assert_eq!(parsed3["ok"].as_array().unwrap().len(), 2);
        assert_eq!(proofs.sync_and_piece(&b2, "2").unwrap().unwrap().as_ref(), &shown2.to_bytes()[..]);
    }

    #[test]
    fn studio_archive_borrows_images_and_repairs_shared_versions_after_rollback() {
        let dir = tempfile::tempdir().unwrap();
        let proofs = Proofs::new(dir.path().join("pieces"));
        let first = sample_piece(0, 0, true);
        let hidden = sample_piece(1, 2, false);
        let later = moved(&first);
        let initial = book_of(&[first.clone(), hidden.clone()]);
        let shared = Arc::new((*initial).clone());
        let changed = book_of(&[later.clone(), hidden.clone()]);
        let versions = shown_versions(&shared, None);
        assert_eq!(versions.len(), 1);
        assert!(std::ptr::eq(versions[0].canvas, initial.canvases[0].as_ref()));
        assert_eq!(versions[0].to_bytes(), first.to_bytes());
        assert_eq!(showcase_of_book(&initial), [first.meta()]);
        ID_HASHES.set(0);
        assert_eq!(resolve_in_book(&initial, "1").as_ref(), Some(&hidden));
        assert_eq!(ID_HASHES.replace(0), 1);
        assert_eq!(resolve_in_book(&initial, &first.content_id).as_ref(), Some(&first));
        assert_eq!(ID_HASHES.get(), initial.records.len());

        let start = proofs.sync_book_arc(&initial).unwrap();
        let file = proofs.store.file_of(&first.content_id);
        fs::write(&file, b"torn").unwrap();
        assert!(proofs.store.resolve("0").is_none());
        ID_HASHES.set(0);
        assert_eq!(proofs.sync_book_arc(&shared).unwrap(), start);
        assert_eq!(ID_HASHES.get(), 0, "a shared image was rehashed");
        assert_eq!(fs::read(file).unwrap(), first.to_bytes());
        let latest = proofs.sync_book_arc(&changed).unwrap();
        assert_ne!(latest, start);
        assert_eq!(proofs.sync_book_arc(&initial).unwrap(), latest);
        assert_eq!(proofs.store.index(), [first.meta(), later.meta()]);
        assert_eq!(proofs.sync_and_piece(&initial, "0").unwrap().unwrap().as_ref(), &later.to_bytes()[..]);
        assert_eq!(proofs.sync_and_piece(&initial, &first.content_id).unwrap().unwrap().as_ref(), &first.to_bytes()[..]);
        assert!(proofs.sync_and_piece(&initial, &hidden.content_id).unwrap().is_none());
    }
}
