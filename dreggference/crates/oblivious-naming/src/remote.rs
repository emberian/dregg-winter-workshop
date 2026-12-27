// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two-phase lookup over a network: a server that answers encrypted queries, and a reader that has nothing of it but bytes.
//!
//! **What an honest server learns.** That somebody looked something up. A query is a row index under the reader's ring key; every lookup is one query of
//! the bucket table and then one of the record table, whatever came of the first, and all rows of a table are of one width.
//!
//! **What the reader believes.** Nothing but the directory's root, which it has from the ledger. The engine can check a reply before it is
//! decrypted, by a sketch that the worker must not know; here the worker is who would make it, and it is larger than the tables. So a reply is
//! decrypted as it comes ([`BsgsSubringSession::decrypt_unchecked_slice`]) and its row is checked by the Merkle opening in it. A reply that does
//! not check would tell a server that sees the reader fail something of the reader's key. So a lookup goes on after a bad first reply as after a good one,
//! and its reader's key is not used again ([`Reader::is_good`]).
//!
//! **What is left.** A server may give wrong rows for some names alone, and then watch whether a reader comes back at once: that tells it whether the name was one of those. Nothing
//! here shows a reader that the other rows are good. So a reader who was given a bad row asks this server nothing more in private, and takes the whole directory.
//!
//! **What it costs.** A reader sends its evaluation key once (3.2 MB at the 128-bit parameters), and gets each table's public mask once an epoch.
//! Where the directory is smaller than that, taking all of it ([`crate::WholeDirectory`]) is cheaper and hides more: [`cheaper_whole`].

use dark_pouw::stream_reinspire::{
    pack_bits, unpack_bits, BsgsPrestagedMasks, BsgsPublicMask, BsgsSubringBatchQuery, BsgsSubringConfig, BsgsSubringKskUpload, BsgsSubringLayerParams,
    BsgsSubringPending, BsgsSubringResponse, BsgsSubringServerLayer, BsgsSubringSession, Q_STREAM, STREAM_Q_BITS,
};

use super::wire::Reader as Bytes;
use super::*;

/// The one configuration of a directory that is served over a network: 128-bit ring parameters.
pub const CONFIG: BsgsSubringConfig = BsgsSubringConfig::standard128();
/// Lookups that one evaluation key is good for.
pub const LOOKUPS: usize = CONFIG.t_slots();
/// Bytes of an evaluation key.
pub const KEY_BYTES: usize = (CONFIG.num_ksk_polys() * CONFIG.n * STREAM_Q_BITS as usize).div_ceil(8);
/// The largest table a reader takes in.
const MOST_ROWS: usize = 1 << 20;
const MOST_COLUMNS: usize = 1 << 17;

/// The public matrix of a directory's queries. It is a digest, so nobody chose it.
pub fn matrix_of(scope: &[u8; 32]) -> [u8; 32] {
    tshake32(&[b"DRGNAME/PIR-MATRIX/v1", scope])
}

/// How many leading bits of a key name its bucket: about one name a bucket.
pub fn bucket_bits(names: usize) -> u8 {
    (names.max(2).next_power_of_two().ilog2() as u8).min(16)
}

/// Whether a reader gets all of a directory of `names` for fewer bytes than its first private lookup takes.
pub fn cheaper_whole(names: usize, first_lookup: usize) -> bool {
    names.saturating_mul(SEALED_ENTRY_WIRE_BYTES) < first_lookup
}

fn put(out: &mut Vec<u8>, n: impl TryInto<u64>) {
    out.extend(n.try_into().ok().expect("a count").to_le_bytes());
}

// --- The server ---

struct ServedTable {
    layer: BsgsSubringServerLayer,
    weight: IntWeight,
    mask: BsgsPublicMask,
    row_bytes: usize,
}

impl ServedTable {
    fn new(crs: &[u8; 32], layer: u64, name: &str, rows: &[Vec<u8>]) -> Result<Self, NamingError> {
        let (weight, row_bytes) = encode_rows_to_int_weight(name, rows)?;
        let (layer, mask) = BsgsSubringServerLayer::setup(&CONFIG, crs, layer, &weight)?;
        Ok(Self { layer, weight, mask, row_bytes })
    }

    fn describe(&self, out: &mut Vec<u8>) {
        let p = &self.layer.public;
        for n in [p.k as u64, p.n_cols as u64, u64::from(p.delta_bits), p.msg_abs_max as u64, p.col_l1_max, p.col_l2sq_max, p.noise_bound, self.row_bytes as u64] {
            put(out, n);
        }
        out.extend(p.w_digest);
        out.extend(p.mask_digest);
        out.extend(pack_bits(&self.mask.a_pub.concat(), STREAM_Q_BITS));
    }
}

/// The two tables of one epoch of a directory.
pub struct Server {
    root: DirectoryRoot,
    bits: u8,
    tables: [ServedTable; 2],
}

/// What a server keeps of one reader for one epoch: its key, applied to both tables.
pub struct Staged([BsgsPrestagedMasks; 2]);

/// A reader's evaluation key, checked for its form.
pub struct ReaderKey(BsgsSubringKskUpload);

impl ReaderKey {
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        BsgsSubringKskUpload::from_bytes(b, &CONFIG).map(Self)
    }
}

impl Server {
    /// Compile the tables of `dir`, whose root is `root`: where `dir` was made again of what is published, that has what waits in its forced queue too, and `dir` has not. This takes
    /// seconds, and memory by the width of a row more than by the number of names.
    pub fn new(dir: &ObliviousDirectory, root: &DirectoryRoot) -> Result<Self, NamingError> {
        if dir.gap_tree().state_digest() != root.gap_state_digest || dir.record_tree.root() != root.record_root {
            return Err(NamingError::PirConfig("another directory than the root's"));
        }
        let (root, crs, bits) = (*root, matrix_of(&dir.directory_scope()), bucket_bits(dir.registered_count()));
        let gaps = ServedTable::new(&crs, EpochPirMirror::LAYER_GAP_BUCKETS, "gap-buckets", &gap_bucket_rows(dir.gap_tree(), bits)?)?;
        let records = ServedTable::new(&crs, EpochPirMirror::LAYER_SLOT_RECORDS, "slot-records", &record_rows(dir))?;
        Ok(Self { root, bits, tables: [gaps, records] })
    }

    pub fn root(&self) -> &DirectoryRoot {
        &self.root
    }

    /// What a reader needs of this epoch before it asks anything ([`Tables::from_bytes`]).
    pub fn describe(&self) -> Vec<u8> {
        let mut out = self.root.to_bytes();
        out.push(self.bits);
        self.tables.iter().for_each(|t| t.describe(&mut out));
        out
    }

    /// Take a reader's key for this epoch.
    pub fn stage(&self, key: &ReaderKey) -> Result<Staged, NamingError> {
        let [a, b] = &self.tables;
        Ok(Staged([a.layer.prestage_ksk(&key.0)?, b.layer.prestage_ksk(&key.0)?]))
    }

    /// Answer a query of table 0 or 1.
    pub fn answer(&self, staged: &Staged, table: usize, query: &[u8]) -> Result<Vec<u8>, NamingError> {
        let bad = NamingError::PirConfig("not a query of this table");
        let (Some(t), Some(m)) = (self.tables.get(table), staged.0.get(table)) else { return Err(bad) };
        let (p, mut r) = (&t.layer.public, Bytes(query));
        let row = r.u32().ok_or(bad.clone())? as usize;
        let words = unpack_bits(r.0, STREAM_Q_BITS, p.k).filter(|w| w.iter().all(|x| *x < Q_STREAM)).ok_or(bad)?;
        let centered = |x: u64| if x > Q_STREAM / 2 { x as i64 - Q_STREAM as i64 } else { x as i64 };
        let q = BsgsSubringBatchQuery { layer: p.layer, row_offset: row, active_rows: 1, k: p.k, b_packed: words.into_iter().map(centered).collect() };
        Ok(pack_bits(&t.layer.respond_slice(&t.weight, &q, m)?.b_star, STREAM_Q_BITS))
    }
}

// --- The reader ---

struct Table {
    params: BsgsSubringLayerParams,
    mask: BsgsPublicMask,
    row_bytes: usize,
}

impl Table {
    fn read(r: &mut Bytes<'_>, crs: &[u8; 32], layer: u64) -> Option<Self> {
        let mut n = || r.u64();
        let (k, n_cols, delta_bits, msg_abs_max, col_l1_max, col_l2sq_max, noise_bound, row_bytes) = (n()? as usize, n()? as usize, n()?, n()?, n()?, n()?, n()?, n()? as usize);
        if k > MOST_ROWS || n_cols > MOST_COLUMNS || n_cols != row_bytes.checked_mul(8)?.div_ceil(7) {
            return None;
        }
        let (k_tiles, out_blocks) = (k.div_ceil(CONFIG.d_feat), n_cols.div_ceil(CONFIG.d_feat));
        let params = BsgsSubringLayerParams {
            config: CONFIG,
            seed: *crs,
            layer,
            k,
            n_cols,
            k_tiles,
            out_blocks,
            delta_bits: u32::try_from(delta_bits).ok()?,
            msg_abs_max: i64::try_from(msg_abs_max).ok()?,
            col_l1_max,
            col_l2sq_max,
            noise_bound,
            w_digest: r.fixed()?,
            mask_digest: r.fixed()?,
        };
        params.check_ranges().ok()?;
        let count = out_blocks * CONFIG.n;
        let words = unpack_bits(r.take((count * STREAM_Q_BITS as usize).div_ceil(8))?, STREAM_Q_BITS, count)?;
        let mask = BsgsPublicMask { a_pub: words.chunks_exact(CONFIG.n).map(<[u64]>::to_vec).collect() };
        (mask.digest(&params.config, crs, layer, &params.w_digest) == params.mask_digest && mask.is_canonical(CONFIG.n, out_blocks)).then_some(Self { params, mask, row_bytes })
    }
}

/// The two tables as a reader has them, under a root that it trusts.
pub struct Tables {
    root: DirectoryRoot,
    bits: u8,
    tables: [Table; 2],
}

impl Tables {
    /// Read [`Server::describe`] of the directory whose root is `root`.
    pub fn from_bytes(b: &[u8], root: &DirectoryRoot) -> Result<Self, NamingError> {
        let read = || {
            let mut r = Bytes(b);
            if DirectoryRoot::from_bytes(r.take(DirectoryRoot::BYTES)?)? != *root {
                return None;
            }
            let (bits, crs) = (r.take(1)?[0], matrix_of(&root.directory_scope));
            let tables = [Table::read(&mut r, &crs, EpochPirMirror::LAYER_GAP_BUCKETS)?, Table::read(&mut r, &crs, EpochPirMirror::LAYER_SLOT_RECORDS)?];
            // How many rows there are follows from the root.
            let rows = [1u64 << bits.min(16), root.next_free_idx.max(2)];
            ((1..=16).contains(&bits) && tables.iter().zip(rows).all(|(t, n)| t.params.k as u64 == n) && r.0.is_empty()).then_some(Self { root: *root, bits, tables })
        };
        read().ok_or_else(|| NamingError::LyingMirror("not the tables of this root".into()))
    }
}

/// A reader's ring keys, good for [`LOOKUPS`] lookups at one directory, in any of its epochs, for as long as every row has checked.
pub struct Reader {
    session: BsgsSubringSession,
    scope: [u8; 32],
    next: usize,
    good: bool,
}

/// A lookup between its two queries.
pub struct Pending {
    name: String,
    key: Digest50,
    at: usize,
    query: BsgsSubringPending,
}

/// A lookup after its first reply: what the bucket said, kept until the second is there.
pub struct Halfway {
    name: String,
    key: Digest50,
    found: Result<Phase1Verdict, NamingError>,
    query: BsgsSubringPending,
}

impl Reader {
    /// Make keys from 32 fresh random bytes, for the directory of `scope`.
    pub fn new(scope: &[u8; 32], random: &[u8; 32]) -> Result<Self, NamingError> {
        let session = BsgsSubringSession::new(&CONFIG, &matrix_of(scope), &SeedSource::Drawn(random))?;
        Ok(Self { session, scope: *scope, next: 0, good: true })
    }

    /// The evaluation key, for the server.
    pub fn key(&self) -> Vec<u8> {
        self.session.ksk().to_bytes(&CONFIG)
    }

    /// Whether another lookup may be made with these keys. If not, make others.
    pub fn is_good(&self) -> bool {
        self.good && self.next < LOOKUPS
    }

    /// Whether every row has checked, and there are no look-ups left.
    pub fn is_spent(&self) -> bool {
        self.good && self.next >= LOOKUPS
    }

    fn query(&self, t: &Table, row: usize, at: usize) -> Result<(Vec<u8>, BsgsSubringPending), NamingError> {
        let mut x = vec![0i8; t.params.k];
        x[row] = 1;
        let (q, pending) = self.session.query_slice(&t.params, &x, at, 1)?;
        let words: Vec<u64> = q.b_packed.iter().map(|v| v.rem_euclid(Q_STREAM as i64) as u64).collect();
        let mut out = (at as u32).to_le_bytes().to_vec();
        out.extend(pack_bits(&words, STREAM_Q_BITS));
        Ok((out, pending))
    }

    fn row(&self, t: &Table, pending: BsgsSubringPending, reply: &[u8]) -> Result<Vec<u8>, NamingError> {
        let b_star = unpack_bits(reply, STREAM_Q_BITS, t.params.n_cols).ok_or(NamingError::PirDecodeFailed("a reply of another length"))?;
        let resp = BsgsSubringResponse { row_offset: pending.row_offset(), active_rows: 1, n_cols: t.params.n_cols, b_star };
        let clear = self.session.decrypt_unchecked_slice(pending, &t.params, &resp, &t.mask).map_err(NamingError::PirSketchRejected)?;
        decode_pir_row_bytes(&clear, t.row_bytes)
    }

    /// Begin a lookup: the query of the name's bucket.
    pub fn begin(&mut self, tables: &Tables, name: &str) -> Result<(Vec<u8>, Pending), NamingError> {
        let key = derive_name_key(name)?;
        if !self.is_good() || tables.root.directory_scope != self.scope {
            return Err(NamingError::PirConfig("these keys are used up, or of another directory"));
        }
        let at = self.next;
        self.next += 1;
        let (q, query) = self.query(&tables.tables[0], bucket_of_name_key(&key, tables.bits)?, at)?;
        Ok((q, Pending { name: name.into(), key, at, query }))
    }

    /// Take the bucket in, and make the query of the record. There is one whatever the bucket said, or did not say: of the dummy row where there is no
    /// record to read.
    pub fn record(&mut self, tables: &Tables, p: Pending, reply: &[u8]) -> Result<(Vec<u8>, Halfway), NamingError> {
        let mut found = self.row(&tables.tables[0], p.query, reply).and_then(|b| verify_gap_bucket_bytes(&b, &tables.root, &p.key));
        let rows = tables.tables[1].params.k;
        if matches!(&found, Ok(Phase1Verdict::Found(i)) if i.slot_idx as usize >= rows) {
            found = Err(NamingError::LyingMirror("a slot past the record table".into()));
        }
        self.good &= found.is_ok();
        let row = if let Ok(Phase1Verdict::Found(i)) = &found { i.slot_idx as usize } else { 0 };
        let (q, query) = self.query(&tables.tables[1], row, p.at)?;
        Ok((q, Halfway { name: p.name, key: p.key, found, query }))
    }

    /// Take the record in: what the directory has of the name.
    pub fn finish(&mut self, tables: &Tables, h: Halfway, reply: &[u8]) -> Result<ObliviousLookupResult, NamingError> {
        let row = self.row(&tables.tables[1], h.query, reply);
        self.good &= row.is_ok();
        match h.found? {
            Phase1Verdict::NotFound(gap) => Ok(ObliviousLookupResult::NotFound(gap)),
            Phase1Verdict::Found(item) => {
                let r = row.and_then(|b| verify_and_open_record_row(&b, &tables.root, &h.name, &h.key, item));
                // A record that opens under the root and not under the name is its owner's doing.
                self.good &= r.is_ok() || matches!(r, Err(NamingError::AeadAuthFailed | NamingError::MalformedRecord(_)));
                r.map(ObliviousLookupResult::Found)
            }
        }
    }
}

pub mod active;
pub mod committee;
pub mod compact;
pub mod notes;
