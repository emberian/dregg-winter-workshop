// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-use and ordered, key-cached compact readers. A pinned descriptor carries the complete
//! encrypted snapshot, never projections or server-made evaluation masks.
//! The three queries travel together: two rows of the packed gap buckets, one
//! header and two rows of the packed sidecars, for every key.
use super::*;
use crate::toprf::ToprfPublicParams;
use crate::vpir::{
    account_shape, CompactRecordHeaderRow, DirectoryPreimage, EpochContext, Index, Pending as ActivePending, Verified,
    VpirClientVerifierState, VpirCompactMirror, VpirSnapshot, COMPACT_RECORD_ROW_BYTES, READ_ROWS,
    LOOKUPS_PER_KEY, ROW_FLAG_LIVING_RECORD,
};

const MAGIC: &[u8; 8] = b"DRGACT05";
pub(super) const MAX_DESCRIPTOR: usize = 64 << 20;
const BAD: NamingError = NamingError::PirConfig("invalid compact directory");

/// An immutable directory, with no access to the reader's verifier.
pub struct RecordServer {
    mirror: std::sync::Arc<VpirCompactMirror>,
    pub descriptor: Vec<u8>,
}

impl RecordServer {
    /// Each record is a compact living header followed by its exact sidecar.
    pub fn new(
        scope: [u8; 32],
        epoch: u64,
        params: Option<&ToprfPublicParams>,
        records: &[Vec<u8>],
    ) -> Result<Self, NamingError> {
        if records.len() > MOST_ROWS || params.is_some_and(|p| p.epoch() != epoch) {
            return Err(BAD);
        }
        let context = EpochContext {
            queue_head: [0; 50],
            toprf_key_commit: params.map_or([0; 50], |p| *p.key_commit()),
            batch_seq: 0,
        };
        let snapshot = VpirSnapshot::living(scope, epoch, context, records.to_vec())?;
        Self::from_snapshot(&snapshot, params)
    }

    /// Serve the exact registration list of a certified account. The caller
    /// publishes the descriptor pin under the same authenticated account.
    pub fn from_account(
        scope: [u8; 32],
        preimage: &crate::vpir::DirectoryPreimage,
        params: Option<&ToprfPublicParams>,
        records: &[Vec<u8>],
    ) -> Result<Self, NamingError> {
        if records.len() > MOST_ROWS {
            return Err(BAD);
        }
        let (snapshot, index) = VpirSnapshot::from_account_indexed(scope, preimage, records.to_vec())?;
        Self::compile(&snapshot, &index, params)
    }

    pub fn from_snapshot(snapshot: &VpirSnapshot, params: Option<&ToprfPublicParams>) -> Result<Self, NamingError> {
        Self::compile(snapshot, &snapshot.index()?, params)
    }

    /// `index` is the one built from `snapshot`.
    fn compile(snapshot: &VpirSnapshot, index: &Index, params: Option<&ToprfPublicParams>) -> Result<Self, NamingError> {
        let pin = &snapshot.context.toprf_key_commit;
        let descriptor = descriptor(&snapshot.root, &index.preimage, pin, params, &snapshot.entries)?;
        Ok(Self {
            mirror: std::sync::Arc::new(VpirCompactMirror::compile_indexed(snapshot, index)?),
            descriptor,
        })
    }

    /// What [`Self::from_account`] would publish for these records, and whether
    /// its tables fit, from one pass over the records and with no table built.
    /// A ledger pins the descriptor's hash with every batch; the tables are
    /// compiled where they are served.
    pub fn describe(
        scope: [u8; 32],
        preimage: &DirectoryPreimage,
        params: Option<&ToprfPublicParams>,
        records: &[Vec<u8>],
    ) -> Result<Described, NamingError> {
        let shape = account_shape(scope, preimage, records)?;
        let descriptor = descriptor(&shape.root, preimage, &shape.toprf_key_commit, params, records)?;
        Ok(Described {
            descriptor,
            root: shape.root,
            state: shape.state,
        })
    }

    pub fn answer(&self, bytes: &[u8]) -> Result<Vec<u8>, NamingError> {
        let (key, body) = bytes.split_at_checked(KEY_BYTES).ok_or(BAD)?;
        self.register(key)?.answer(body)
    }

    /// Bind one upload to this snapshot and this ordered connection.
    pub fn register(&self, upload: &[u8]) -> Result<Registered, NamingError> {
        if upload.len() != KEY_BYTES {
            return Err(BAD);
        }
        let key = ReaderKey::from_bytes(upload).ok_or(BAD)?;
        Ok(Registered { mirror: self.mirror.clone(), masks: self.mirror.stage(&key.0)?, next: 0 })
    }
}

/// Drop the connection on loss of ordering. Each side derives the layer
/// offsets from the same ordinal. The server needs no global registry.
pub struct Registered {
    mirror: std::sync::Arc<VpirCompactMirror>,
    masks: [BsgsPrestagedMasks; 3],
    next: usize,
}

impl Registered {
    /// Zero-based query number on the registered stream.
    pub fn ordinal(&self) -> usize {
        self.next
    }

    pub fn answer(&mut self, body: &[u8]) -> Result<Vec<u8>, NamingError> {
        if self.next >= LOOKUPS_PER_KEY {
            return Err(BAD);
        }
        let mut r = Bytes(body);
        let mut read = |p: BsgsSubringLayerParams, rows: usize| -> Result<_, NamingError> {
            let w = words(&mut r, rows * p.k).ok_or(BAD)?;
            Ok(BsgsSubringBatchQuery {
                layer: p.layer,
                k: p.k,
                active_rows: rows,
                row_offset: self.next * rows,
                b_packed: w
                    .into_iter()
                    .map(|x| {
                        if x > Q_STREAM / 2 {
                            x as i64 - Q_STREAM as i64
                        } else {
                            x as i64
                        }
                    })
                    .collect(),
            })
        };
        let [g, h, b] = self.mirror.params();
        let queries = [read(g, READ_ROWS[0])?, read(h, READ_ROWS[1])?, read(b, READ_ROWS[2])?];
        if !r.0.is_empty() {
            return Err(BAD);
        }
        let mut out = Vec::new();
        for response in self.mirror.respond_staged(&self.masks, &queries)? {
            out.extend(pack_bits(&response.b_star, STREAM_Q_BITS));
        }
        self.next += 1;
        Ok(out)
    }
}

/// The compact root, the account commitment and the descriptor of one account's records.
pub struct Described {
    pub descriptor: Vec<u8>,
    pub root: DirectoryRoot,
    pub state: Digest50,
}

/// The bytes a reader takes whole: both pins, the committee and every record with its sidecar.
fn descriptor(
    root: &DirectoryRoot,
    preimage: &DirectoryPreimage,
    committee_pin: &Digest50,
    params: Option<&ToprfPublicParams>,
    entries: &[Vec<u8>],
) -> Result<Vec<u8>, NamingError> {
    if entries.len() > MOST_ROWS {
        return Err(BAD);
    }
    let mut out = MAGIC.to_vec();
    out.extend(root.to_bytes());
    out.extend(preimage);
    let committee = params.map_or_else(Vec::new, ToprfPublicParams::to_bytes);
    if check_committee(&committee, committee_pin).is_none() {
        return Err(BAD);
    }
    put(&mut out, committee.len());
    out.extend(committee);
    put(&mut out, entries.len());
    for entry in entries {
        if CompactRecordHeaderRow::from_bytes(entry.get(..COMPACT_RECORD_ROW_BYTES).ok_or(BAD)?)?.flags
            & ROW_FLAG_LIVING_RECORD
            == 0
        {
            return Err(BAD);
        }
        put(&mut out, entry.len());
        out.extend(entry);
        if out.len() > MAX_DESCRIPTOR {
            return Err(BAD);
        }
    }
    Ok(out)
}

fn check_committee(bytes: &[u8], pin: &Digest50) -> Option<Option<ToprfPublicParams>> {
    if bytes.is_empty() {
        return (*pin == [0; 50]).then_some(None);
    }
    let params = ToprfPublicParams::from_pinned_bytes(bytes, pin)?;
    // The committee key commitment includes its own provisioning epoch.
    // The directory and committee clocks advance independently.
    Some(Some(params))
}

fn words(r: &mut Bytes<'_>, n: usize) -> Option<Vec<u64>> {
    let b = r.take((n * STREAM_Q_BITS as usize).div_ceil(8))?;
    unpack_bits(b, STREAM_Q_BITS, n).filter(|v| v.iter().all(|&x| x < Q_STREAM))
}

pub struct Records {
    pub epoch: u64,
    pub committee: Option<ToprfPublicParams>,
    snapshot: VpirSnapshot,
    /// Built from `snapshot` when it was read, and spent by the one query.
    index: Index,
    state: Digest50,
}

impl Records {
    /// The browser's independently supplied SHA-256 pin authenticates both
    /// roots, the directory account commitment and the exact committee.
    pub fn read(b: &[u8], pin: &[u8; 32], scope: &[u8; 32]) -> Option<Self> {
        if b.len() > MAX_DESCRIPTOR || sha256(b) != *pin {
            return None;
        }
        Self::parse(b, scope, None)
    }

    fn parse(b: &[u8], scope: &[u8; 32], trusted: Option<(&DirectoryRoot, &Digest50)>) -> Option<Self> {
        let mut r = Bytes(b);
        if r.take(8)? != MAGIC {
            return None;
        }
        let root = DirectoryRoot::from_bytes(r.take(DirectoryRoot::BYTES)?)?;
        if root.directory_scope != *scope {
            return None;
        }
        let preimage: crate::vpir::DirectoryPreimage = r.fixed()?;
        let state = tshake50(&[&preimage]);
        if trusted.is_some_and(|(t, s)| root != *t || state != *s) {
            return None;
        }
        let len = usize::try_from(r.u64()?).ok()?;
        let params = r.take(len)?;
        let n = usize::try_from(r.u64()?).ok()?;
        if n > MOST_ROWS || n as u64 + 1 != root.next_free_idx || n > r.0.len() / COMPACT_RECORD_ROW_BYTES {
            return None;
        }
        let mut entries = Vec::with_capacity(n);
        for _ in 0..n {
            let size = usize::try_from(r.u64()?).ok()?;
            let entry = r.take(size)?;
            let header = CompactRecordHeaderRow::from_bytes(entry.get(..COMPACT_RECORD_ROW_BYTES)?).ok()?;
            if header.flags & ROW_FLAG_LIVING_RECORD == 0 {
                return None;
            }
            entries.push(entry.to_vec());
        }
        if !r.0.is_empty() {
            return None;
        }
        let (snapshot, index) = VpirSnapshot::from_account_indexed(*scope, &preimage, entries).ok()?;
        if snapshot.root != root {
            return None;
        }
        let committee = check_committee(params, &snapshot.context.toprf_key_commit)?;
        Some(Self {
            epoch: root.epoch,
            committee,
            snapshot,
            index,
            state,
        })
    }

    /// A ledger reader with both authenticated values needs no descriptor hash.
    pub fn read_pinned(b: &[u8], trusted_root: &DirectoryRoot, trusted_dir_state_commit: &Digest50) -> Option<Self> {
        if b.len() > MAX_DESCRIPTOR {
            return None;
        }
        Self::parse(
            b,
            &trusted_root.directory_scope,
            Some((trusted_root, trusted_dir_state_commit)),
        )
    }

    /// Compare the independently pinned descriptor with its ledger opening.
    pub fn matches_account(&self, trusted_dir_state_commit: &Digest50) -> bool {
        self.state == *trusted_dir_state_commit
    }

    /// The state of the account that these records are all of, and its slot.
    pub fn preimage(&self) -> &DirectoryPreimage {
        &self.index.preimage
    }

    pub fn slot(&self) -> u64 {
        self.snapshot.history.slot
    }

    /// The entry of `key`, with its place under the account's roots. The reader has every sealed record here and asks nobody.
    pub fn place(&self, key: &Digest50) -> Result<Vec<u8>, NamingError> {
        self.index.place(&self.snapshot.entries, key)
    }

    pub fn root(&self) -> &DirectoryRoot {
        &self.snapshot.root
    }

    pub fn ask(self, key: &Digest50, random: &[u8; 32]) -> Result<(Vec<u8>, Asked), NamingError> {
        let (mut out, reader) = self.session(random)?;
        let (request, pending) = reader.ask(key)?;
        out.extend(request);
        Ok((out, pending))
    }

    /// Send the upload once. Later requests contain only the selections.
    /// The mirror can link queries using the same evaluation key.
    pub fn session(self, random: &[u8; 32]) -> Result<(Vec<u8>, Session), NamingError> {
        let state = VpirClientVerifierState::with_index(&self.snapshot, self.index, random)?;
        Ok((state.ksk().to_bytes(&CONFIG), Session { state, next: 0 }))
    }
}

pub struct Session {
    state: VpirClientVerifierState,
    next: usize,
}

impl Session {
    /// Only a successfully verified response returns a usable reader.
    pub fn ask(mut self, key: &Digest50) -> Result<(Vec<u8>, Asked), NamingError> {
        if self.next >= LOOKUPS_PER_KEY {
            return Err(BAD);
        }
        let (queries, pending) = self.state.begin(*key)?;
        let mut out = Vec::new();
        for query in queries {
            let residues: Vec<_> = query
                .b_packed
                .iter()
                .map(|v| v.rem_euclid(Q_STREAM as i64) as u64)
                .collect();
            out.extend(pack_bits(&residues, STREAM_Q_BITS));
        }
        Ok((out, Asked { reader: self, pending }))
    }
}

pub struct Asked {
    reader: Session,
    pending: ActivePending,
}

impl Asked {
    /// Even a framing error consumes the session and drops every sketch.
    pub fn finish(self, b: &[u8]) -> Result<Option<Vec<u8>>, NamingError> {
        self.finish_next(b).map(|(row, _)| row)
    }

    pub fn finish_next(mut self, b: &[u8]) -> Result<(Option<Vec<u8>>, Session), NamingError> {
        let mut r = Bytes(b);
        let mut read = |p: BsgsSubringLayerParams, rows: usize| -> Result<_, NamingError> {
            Ok(BsgsSubringResponse {
                row_offset: self.reader.next * rows,
                active_rows: rows,
                n_cols: p.n_cols,
                b_star: words(&mut r, rows * p.n_cols).ok_or(BAD)?,
            })
        };
        let [g, h, b] = self.reader.state.params();
        let replies = [read(g, READ_ROWS[0])?, read(h, READ_ROWS[1])?, read(b, READ_ROWS[2])?];
        if !r.0.is_empty() {
            return Err(BAD);
        }
        let row = match self.reader.state.finish(self.pending, replies)? {
            Verified::Missing(_) => None,
            Verified::Row(h, blob) => {
                let mut row = h.to_bytes();
                row.extend(blob);
                Some(row)
            }
        };
        self.reader.next += 1;
        Ok((row, self.reader))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_upload_serves_consecutive_distinct_slots() {
        let snapshot = crate::vpir::tests::snapshot();
        let server = RecordServer::from_snapshot(&snapshot, None).unwrap();
        let commit = snapshot.dir_state_commit().unwrap();
        let records = Records::read_pinned(&server.descriptor, &snapshot.root, &commit).unwrap();
        let (upload, mut reader) = records.session(&[6; 32]).unwrap();
        assert_eq!(upload.len(), KEY_BYTES);
        assert!(server.register(&upload[1..]).is_err());
        let mut registered = server.register(&upload).unwrap();
        let mut size = None;
        for i in [0, 2, 1] {
            let expected = snapshot.entries.get(i);
            let key = expected.map_or([88; 50], |e| e[12..62].try_into().unwrap());
            let (q, pending) = reader.ask(&key).unwrap();
            assert_eq!(*size.get_or_insert(q.len()), q.len());
            assert!(q.len() < KEY_BYTES);
            assert!(registered.answer(&q[1..]).is_err());
            let reply = registered.answer(&q).unwrap();
            let (row, next) = pending.finish_next(&reply).unwrap();
            assert_eq!(row.as_ref(), expected);
            reader = next;
        }
        let (q, pending) = reader.ask(&[89; 50]).unwrap();
        let mut reply = registered.answer(&q).unwrap();
        reply.push(0);
        assert!(pending.finish_next(&reply).is_err());
    }

    #[test]
    fn active_codec_checks_roots_and_all_three_reply_frames() {
        let snapshot = crate::vpir::tests::snapshot();
        let root = &snapshot.root;
        let commit = snapshot.dir_state_commit().unwrap();
        let server = RecordServer::from_snapshot(&snapshot, None).unwrap();
        let bytes = &server.descriptor;
        assert!(Records::read(bytes, &[0; 32], &root.directory_scope).is_none());
        assert!(Records::read_pinned(bytes, root, &[0; 50]).is_none());
        let mut changed = bytes.clone();
        *changed.last_mut().unwrap() ^= 1;
        assert!(Records::read_pinned(&changed, root, &commit).is_none());
        let mut sizes = None;
        for i in 0..3 {
            let records = Records::read_pinned(bytes, root, &commit).unwrap();
            let expected = snapshot.entries.get(i);
            let key = expected.map_or([88; 50], |e| e[12..62].try_into().unwrap());
            let (wire, pending) = records.ask(&key, &[i as u8 + 1; 32]).unwrap();
            let reply = server.answer(&wire).unwrap();
            assert_eq!(
                *sizes.get_or_insert((wire.len(), reply.len())),
                (wire.len(), reply.len())
            );
            assert_eq!(pending.finish(&reply).unwrap().as_ref(), expected);
            assert!(server.answer(&wire[..wire.len() - 1]).is_err());
        }
    }
}
