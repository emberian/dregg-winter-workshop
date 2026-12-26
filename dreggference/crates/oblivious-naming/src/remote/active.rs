// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-use compact reader. A pinned descriptor carries the complete
//! encrypted snapshot, never projections or server-made evaluation masks.
//! The three queries (gap, header, padded sidecar) travel together.
use super::*;
use crate::toprf::ToprfPublicParams;
use crate::vpir::{
    CompactRecordHeaderRow, EpochContext, Pending as ActivePending, Verified, VpirClientVerifierState,
    VpirCompactMirror, VpirSnapshot, COMPACT_RECORD_ROW_BYTES, ROW_FLAG_LIVING_RECORD,
};

const MAGIC: &[u8; 8] = b"DRGACT03";
pub(super) const MAX_DESCRIPTOR: usize = 64 << 20;
const BAD: NamingError = NamingError::PirConfig("invalid compact directory");

/// An immutable directory, with no access to the reader's verifier.
pub struct RecordServer {
    mirror: VpirCompactMirror,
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
        if records.len() > MOST_ROWS || params.is_some_and(|p| p.epoch != epoch) {
            return Err(BAD);
        }
        let context = EpochContext {
            queue_head: [0; 50],
            toprf_key_commit: params.map_or([0; 50], |p| p.toprf_key_commit),
            batch_seq: 0,
        };
        let snapshot = VpirSnapshot::living(scope, epoch, context, records.to_vec())?;
        Self::from_snapshot(&snapshot, params)
    }

    /// Serve the exact registration list of a certified account. The caller
    /// publishes the descriptor pin under the same authenticated account.
    pub fn from_account(
        scope: [u8; 32],
        preimage: &[u8; 281],
        params: Option<&ToprfPublicParams>,
        records: &[Vec<u8>],
    ) -> Result<Self, NamingError> {
        if records.len() > MOST_ROWS {
            return Err(BAD);
        }
        let snapshot = VpirSnapshot::from_account(scope, preimage, records.to_vec())?;
        Self::from_snapshot(&snapshot, params)
    }

    pub fn from_snapshot(snapshot: &VpirSnapshot, params: Option<&ToprfPublicParams>) -> Result<Self, NamingError> {
        if snapshot.entries.len() > MOST_ROWS {
            return Err(BAD);
        }
        let mut out = MAGIC.to_vec();
        out.extend(snapshot.root.to_bytes());
        out.extend(snapshot.dir_state_commit()?);
        out.extend(snapshot.context.queue_head);
        out.extend(snapshot.context.toprf_key_commit);
        put(&mut out, snapshot.context.batch_seq);
        let committee = params.map_or_else(Vec::new, ToprfPublicParams::to_bytes);
        if check_committee(&committee, &snapshot.context.toprf_key_commit).is_none() {
            return Err(BAD);
        }
        put(&mut out, committee.len());
        out.extend(committee);
        put(&mut out, snapshot.entries.len());
        for entry in &snapshot.entries {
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
        Ok(Self {
            mirror: VpirCompactMirror::compile(snapshot)?,
            descriptor: out,
        })
    }

    pub fn answer(&self, bytes: &[u8]) -> Result<Vec<u8>, NamingError> {
        let (key, body) = bytes.split_at_checked(KEY_BYTES).ok_or(BAD)?;
        let key = ReaderKey::from_bytes(key).ok_or(BAD)?;
        let mut r = Bytes(body);
        let mut read = |p: BsgsSubringLayerParams| -> Result<_, NamingError> {
            let w = words(&mut r, p.k).ok_or(BAD)?;
            Ok(BsgsSubringBatchQuery {
                layer: p.layer,
                k: p.k,
                active_rows: 1,
                row_offset: 0,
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
        let queries = [read(g)?, read(h)?, read(b)?];
        if !r.0.is_empty() {
            return Err(BAD);
        }
        let mut out = Vec::new();
        for response in self.mirror.respond(&key.0, &queries)? {
            out.extend(pack_bits(&response.b_star, STREAM_Q_BITS));
        }
        Ok(out)
    }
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
        let state = r.fixed()?;
        if trusted.is_some_and(|(t, s)| root != *t || state != *s) {
            return None;
        }
        let context = EpochContext {
            queue_head: r.fixed()?,
            toprf_key_commit: r.fixed()?,
            batch_seq: r.u64()?,
        };
        let len = usize::try_from(r.u64()?).ok()?;
        let committee = check_committee(r.take(len)?, &context.toprf_key_commit)?;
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
        let snapshot = VpirSnapshot { root, context, entries };
        if !r.0.is_empty() || snapshot.dir_state_commit().ok()? != state {
            return None;
        }
        Some(Self {
            epoch: root.epoch,
            committee,
            snapshot,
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

    pub fn root(&self) -> &DirectoryRoot {
        &self.snapshot.root
    }

    pub fn ask(self, key: &Digest50, random: &[u8; 32]) -> Result<(Vec<u8>, Asked), NamingError> {
        let mut state = VpirClientVerifierState::new(&self.snapshot, &self.snapshot.root, &self.state, random)?;
        let (queries, pending) = state.begin(*key)?;
        let mut out = state.ksk().to_bytes(&CONFIG);
        for query in queries {
            let residues: Vec<_> = query
                .b_packed
                .iter()
                .map(|v| v.rem_euclid(Q_STREAM as i64) as u64)
                .collect();
            out.extend(pack_bits(&residues, STREAM_Q_BITS));
        }
        Ok((out, Asked { state, pending }))
    }
}

pub struct Asked {
    state: VpirClientVerifierState,
    pending: ActivePending,
}

impl Asked {
    /// Even a framing error consumes the session and drops every sketch.
    pub fn finish(self, b: &[u8]) -> Result<Option<Vec<u8>>, NamingError> {
        let mut r = Bytes(b);
        let mut read = |p: BsgsSubringLayerParams| -> Result<_, NamingError> {
            Ok(BsgsSubringResponse {
                row_offset: 0,
                active_rows: 1,
                n_cols: p.n_cols,
                b_star: words(&mut r, p.n_cols).ok_or(BAD)?,
            })
        };
        let [g, h, b] = self.state.params();
        let replies = [read(g)?, read(h)?, read(b)?];
        if !r.0.is_empty() {
            return Err(BAD);
        }
        match self.state.finish(self.pending, replies)? {
            Verified::Missing(_) => Ok(None),
            Verified::Row(h, blob) => {
                let mut row = h.to_bytes();
                row.extend(blob);
                Ok(Some(row))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
