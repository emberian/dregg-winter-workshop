// SPDX-License-Identifier: AGPL-3.0-or-later
//! One fresh Standard128 session per batch of private envelope reads.
//! The local profile computes private projections from the whole archive.
//! The compact profile challenges a fixed answer through the read quorum.
mod compact;
pub use compact::{CompactRead, CompactTable, FixedRead, NoteSketch, NoteTarget};
use super::*;
use crate::vpir::VPIR_ACTIVE_PROBES;
use dark_pouw::stream_reinspire::BsgsSubringSketch;
use dark_pouw::xof::SeedSource;

const BAD: NamingError = NamingError::PirConfig("invalid note batch");
pub const READS: usize = 16;

fn table(pin: &[u8; 32], rows: &[Vec<u8>]) -> Result<ServedTable, NamingError> {
    if rows.is_empty() || rows.len() > MOST_ROWS || rows[0].len() > 4096
        || rows.len().saturating_mul(rows[0].len()) > 64 << 20 {
        return Err(BAD);
    }
    ServedTable::new(&matrix_of(pin), 3, "vpir-notes", rows)
}

fn read(b: &[u8], n: usize) -> Result<Vec<u64>, NamingError> {
    if b.len() != (n * STREAM_Q_BITS as usize).div_ceil(8) { return Err(BAD); }
    let v = unpack_bits(b, STREAM_Q_BITS, n).ok_or(BAD)?;
    if v.iter().any(|&x| x >= Q_STREAM) || pack_bits(&v, STREAM_Q_BITS) != b { return Err(BAD); }
    Ok(v)
}

pub struct NoteServer(ServedTable);

impl NoteServer {
    pub fn new(pin: &[u8; 32], rows: &[Vec<u8>]) -> Result<Self, NamingError> {
        Ok(Self(table(pin, rows)?))
    }

    pub fn answer(&self, wire: &[u8]) -> Result<Vec<u8>, NamingError> {
        let (key, body) = wire.split_at_checked(KEY_BYTES).ok_or(BAD)?;
        let key = ReaderKey::from_bytes(key).ok_or(BAD)?;
        let t = &self.0;
        let p = &t.layer.public;
        let q = BsgsSubringBatchQuery {
            layer: p.layer, k: p.k, active_rows: READS, row_offset: 0,
            b_packed: read(body, READS * p.k)?.into_iter().map(|v| {
                if v > Q_STREAM / 2 { v as i64 - Q_STREAM as i64 } else { v as i64 }
            }).collect(),
        };
        let masks = t.layer.prestage_ksk(&key.0)?;
        let reply = t.layer.respond_slice(&t.weight, &q, &masks)?;
        Ok(pack_bits(&reply.b_star, STREAM_Q_BITS))
    }
}

/// Single-use, including on malformed replies. The caller verifies the
/// stake certificate on the entire setup snapshot before calling ask.
pub struct NoteRead {
    session: BsgsSubringSession,
    pending: BsgsSubringPending,
    params: BsgsSubringLayerParams,
    mask: BsgsPublicMask,
    sketch: BsgsSubringSketch,
    width: usize,
}

impl NoteRead {
    pub fn ask(pin: &[u8; 32], rows: &[Vec<u8>], picks: &[usize; READS], random: &[u8; 32]) -> Result<(Vec<u8>, Self), NamingError> {
        if picks.iter().any(|&i| i >= rows.len()) || random.iter().all(|&b| b == 0) { return Err(BAD); }
        #[cfg(target_arch = "wasm32")]
        let entropy = SeedSource::Drawn(random);
        #[cfg(not(target_arch = "wasm32"))]
        let entropy = { let _ = random; SeedSource::OsEntropy };
        let t = table(pin, rows)?;
        let params = t.layer.public;
        let sketch = t.layer.build_sketch(&t.weight, &entropy, VPIR_ACTIVE_PROBES)?;
        let session = BsgsSubringSession::new(&CONFIG, &matrix_of(pin), &entropy)?;
        let mut x = vec![0i8; READS * params.k];
        for (i, &j) in picks.iter().enumerate() { x[i * params.k + j] = 1; }
        let (q, pending) = session.query_slice(&params, &x, 0, READS)?;
        let mut wire = session.ksk().to_bytes(&CONFIG);
        let residues: Vec<_> = q.b_packed.iter().map(|v| v.rem_euclid(Q_STREAM as i64) as u64).collect();
        wire.extend(pack_bits(&residues, STREAM_Q_BITS));
        Ok((wire, Self { session, pending, params, mask: t.mask, sketch, width: t.row_bytes }))
    }

    pub fn finish(self, b: &[u8]) -> Result<Vec<Vec<u8>>, NamingError> {
        let resp = BsgsSubringResponse {
            row_offset: 0, active_rows: READS, n_cols: self.params.n_cols,
            b_star: read(b, READS * self.params.n_cols)?,
        };
        let result = self.session.verify_and_decrypt_slice(self.pending, &self.params, &resp, &self.mask, &self.sketch);
        if result.is_err() { assert_eq!(self.session.sk_reads(), 0, "rejected note reply touched the destination key"); }
        let clear = result.map_err(NamingError::PirSketchRejected)?;
        clear.chunks_exact(self.params.n_cols).map(|row| decode_pir_row_bytes(row, self.width)).collect()
    }
}

/// Magic header for compact split-key FMD tag streams (`GET /sync/tags/<epoch>`).
pub const TAG_STREAM_MAGIC: &[u8; 8] = b"SSQTAG01";
/// Maximum per-entry FMD sidecar length (`8 + 32 + 8 + 9 + 8192 + 4 * 32 = 8,377 B`).
pub const MAX_TAG_SIDECAR_BYTES: usize = 8 + 32 + 8 + 9 + 8192 + 4 * 32;

/// Compact per-note FMD tag entry without the `1,584 B` ML-KEM ciphertext body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TagStreamEntry {
    pub leaf_index: u64,
    pub cm: [u8; 32],
    pub payment: [u8; 32],
    pub sidecar: Vec<u8>,
}

/// Canonical compact FMD tag stream bound to a certified archive pin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TagStream {
    pub vault: [u8; 32],
    pub epoch: u64,
    pub seq: u64,
    pub pin: [u8; 32],
    pub entries: Vec<TagStreamEntry>,
}

pub fn encode_tag_stream(stream: &TagStream) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + 32 + 8 + 8 + 32 + 4 + stream.entries.len() * 80);
    out.extend_from_slice(TAG_STREAM_MAGIC);
    out.extend_from_slice(&stream.vault);
    out.extend_from_slice(&stream.epoch.to_le_bytes());
    out.extend_from_slice(&stream.seq.to_le_bytes());
    out.extend_from_slice(&stream.pin);
    out.extend_from_slice(&(stream.entries.len() as u32).to_le_bytes());
    for e in &stream.entries {
        out.extend_from_slice(&e.leaf_index.to_le_bytes());
        out.extend_from_slice(&e.cm);
        out.extend_from_slice(&e.payment);
        out.extend_from_slice(&(e.sidecar.len() as u16).to_le_bytes());
        out.extend_from_slice(&e.sidecar);
    }
    out
}

pub fn decode_tag_stream(bytes: &[u8]) -> Option<TagStream> {
    let mut r = Bytes(bytes);
    if r.take(8)? != TAG_STREAM_MAGIC { return None; }
    let vault = r.fixed::<32>()?;
    let epoch = r.u64()?;
    let seq = r.u64()?;
    let pin = r.fixed::<32>()?;
    let count = r.u32()? as usize;
    if count > MOST_ROWS { return None; }
    let mut entries = Vec::with_capacity(count.min(4096));
    for _ in 0..count {
        let leaf_index = r.u64()?;
        let cm = r.fixed::<32>()?;
        let payment = r.fixed::<32>()?;
        let sidecar_len = u16::from_le_bytes(r.fixed::<2>()?) as usize;
        if sidecar_len > MAX_TAG_SIDECAR_BYTES { return None; }
        let sidecar = r.take(sidecar_len)?.to_vec();
        entries.push(TagStreamEntry { leaf_index, cm, payment, sidecar });
    }
    r.0.is_empty().then_some(TagStream { vault, epoch, seq, pin, entries })
}

/// Magic header for fixed-width vPIR nullifier-bucket rows (`POST /sync/buckets/vpir/<epoch>`).
pub const BUCKET_ROW_MAGIC: &[u8; 8] = b"SSQBK001";
/// Nullifiers packed per fixed-width bucket row (`16 * 32 = 512 B` payload).
pub const BUCKET_PAGE_NULLIFIERS: usize = 16;
/// Header bytes per bucket row: `magic(8) || epoch(8) || total_in_epoch(4) || page_idx(4) || count_in_row(2)`.
pub const BUCKET_ROW_HEADER: usize = 8 + 8 + 4 + 4 + 2;
/// Fixed byte width of every vPIR nullifier-bucket row (`538 B`, well under `NoteServer`'s `4,096 B` cap).
pub const BUCKET_ROW_BYTES: usize = BUCKET_ROW_HEADER + BUCKET_PAGE_NULLIFIERS * 32;

/// Pack per-epoch nullifier lists (`first_epoch..first_epoch+buckets.len()`) into canonical
/// fixed-width `BUCKET_ROW_BYTES` rows for active 4-probe `StreamReinsPire` `NoteServer` retrieval.
/// Returns `(rows, epoch_row_offsets)` where epoch `first_epoch + i` occupies
/// `rows[offsets[i]..offsets[i + 1]]`. Always emits at least 1 row.
pub fn encode_bucket_rows(first_epoch: u64, buckets: &[Vec<[u8; 32]>]) -> (Vec<Vec<u8>>, Vec<u32>) {
    let mut rows = Vec::new();
    let mut offsets = Vec::with_capacity(buckets.len().max(1) + 1);
    let make_row = |epoch: u64, total: u32, page: u32, chunk: &[[u8; 32]]| {
        let mut row = Vec::with_capacity(BUCKET_ROW_BYTES);
        row.extend_from_slice(BUCKET_ROW_MAGIC);
        row.extend_from_slice(&epoch.to_le_bytes());
        row.extend_from_slice(&total.to_le_bytes());
        row.extend_from_slice(&page.to_le_bytes());
        row.extend_from_slice(&(chunk.len() as u16).to_le_bytes());
        for nf in chunk {
            row.extend_from_slice(nf);
        }
        row.resize(BUCKET_ROW_BYTES, 0);
        row
    };
    if buckets.is_empty() {
        offsets.push(0);
        rows.push(make_row(first_epoch, 0, 0, &[]));
        offsets.push(1);
        return (rows, offsets);
    }
    for (idx, bucket) in buckets.iter().enumerate() {
        offsets.push(rows.len() as u32);
        let epoch = first_epoch.saturating_add(idx as u64);
        let total = u32::try_from(bucket.len()).unwrap_or(u32::MAX);
        if bucket.is_empty() {
            rows.push(make_row(epoch, 0, 0, &[]));
        } else {
            for (page, chunk) in bucket.chunks(BUCKET_PAGE_NULLIFIERS).enumerate() {
                rows.push(make_row(epoch, total, page as u32, chunk));
            }
        }
    }
    offsets.push(rows.len() as u32);
    (rows, offsets)
}

/// Canonical commitment to a fixed-width nullifier-bucket vPIR snapshot table.
pub fn bucket_snapshot(vault: &[u8; 32], first_epoch: u64, epoch: u64, seq: u64, notes_shown: &[u8], rows: &[Vec<u8>]) -> [u8; 32] {
    let mut root = tshake32(&[
        b"SSQBKPIN",
        vault,
        &first_epoch.to_le_bytes(),
        &epoch.to_le_bytes(),
        &seq.to_le_bytes(),
        notes_shown,
        &(rows.len() as u64).to_le_bytes(),
    ]);
    for row in rows {
        root = tshake32(&[b"SSQBKROW", &root, row]);
    }
    root
}

/// Strictly decode one `BUCKET_ROW_BYTES` row, rejecting non-zero trailing padding.
pub fn decode_bucket_row(row: &[u8]) -> Option<(u64, u32, u32, Vec<[u8; 32]>)> {
    if row.len() != BUCKET_ROW_BYTES { return None; }
    let mut r = Bytes(row);
    if r.take(8)? != BUCKET_ROW_MAGIC { return None; }
    let epoch = r.u64()?;
    let total = r.u32()?;
    let page = r.u32()?;
    let count = u16::from_le_bytes(r.fixed::<2>()?) as usize;
    if count > BUCKET_PAGE_NULLIFIERS { return None; }
    let mut items = Vec::with_capacity(count);
    for _ in 0..count {
        items.push(r.fixed::<32>()?);
    }
    if r.0.iter().any(|&b| b != 0) { return None; }
    Some((epoch, total, page, items))
}

/// Reconstruct ordered nullifier buckets for `from_epoch..=to_epoch` from decoded vPIR rows.
/// Verifies contiguous pages and exact per-epoch counts.
pub fn decode_buckets_from_rows(from_epoch: u64, to_epoch: u64, rows: &[&[u8]]) -> Option<Vec<Vec<[u8; 32]>>> {
    if to_epoch < from_epoch { return None; }
    let span = usize::try_from(to_epoch - from_epoch + 1).ok()?;
    let mut out = vec![Vec::new(); span];
    let mut expected_total: Vec<Option<u32>> = vec![None; span];
    let mut expected_page: Vec<u32> = vec![0; span];
    for row in rows {
        let (epoch, total, page, items) = decode_bucket_row(row)?;
        if epoch < from_epoch || epoch > to_epoch { return None; }
        let idx = usize::try_from(epoch - from_epoch).ok()?;
        if expected_page[idx] != page { return None; }
        match expected_total[idx] {
            None => expected_total[idx] = Some(total),
            Some(prev) if prev != total => return None,
            Some(_) => {}
        }
        out[idx].extend(items);
        expected_page[idx] = expected_page[idx].checked_add(1)?;
    }
    for idx in 0..span {
        let total = expected_total[idx]?;
        if out[idx].len() != total as usize { return None; }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn altered_matrix_rejected_before_any_key_read() {
        let pin = [7; 32];
        let rows: Vec<_> = (0..1000u32).map(|i| i.to_le_bytes().to_vec()).collect();
        let good = NoteServer::new(&pin, &rows).unwrap();
        let mut changed = rows.clone();
        changed[37][0] ^= 1;
        let bad = NoteServer::new(&pin, &changed).unwrap();
        let mut shape = None;
        assert!(matches!(NoteRead::ask(&pin, &rows, &[5; READS], &[0; 32]), Err(NamingError::PirConfig(_))));
        for pick in [5, 37] {
            let (q, pending) = NoteRead::ask(&pin, &rows, &[pick; READS], &[1; 32]).unwrap();
            let corrupt = bad.answer(&q).unwrap();
            let sizes = (q.len(), corrupt.len());
            assert_eq!(*shape.get_or_insert(sizes), sizes);
            assert!(matches!(pending.finish(&corrupt), Err(NamingError::PirSketchRejected(_))));
        }
        let (q, pending) = NoteRead::ask(&pin, &rows, &[37; READS], &[2; 32]).unwrap();
        let reply = good.answer(&q).unwrap();
        assert_eq!(shape, Some((q.len(), reply.len())));
        assert_eq!(pending.finish(&reply).unwrap(), vec![rows[37].clone(); READS]);
    }

    #[test]
    fn vpir_bucket_table_round_trips_and_rejects_active_tamper() {
        let vault = [0x42; 32];
        let b0 = vec![[1u8; 32], [2u8; 32]];
        let b1 = Vec::new();
        let b2: Vec<[u8; 32]> = (0..19u8).map(|i| [i + 10; 32]).collect();
        let buckets = vec![b0.clone(), b1.clone(), b2.clone()];
        let (rows, offsets) = encode_bucket_rows(5, &buckets);
        assert_eq!(offsets, vec![0, 1, 2, 4]);
        assert!(rows.iter().all(|r| r.len() == BUCKET_ROW_BYTES));
        let pin = bucket_snapshot(&vault, 5, 7, 12, b"shown", &rows);
        let server = NoteServer::new(&pin, &rows).unwrap();
        let mut picks = [0usize; READS];
        for i in 0..rows.len() { picks[i] = i; }
        let (q, pending) = NoteRead::ask(&pin, &rows, &picks, &[9; 32]).unwrap();
        let reply = server.answer(&q).unwrap();
        let got = pending.finish(&reply).unwrap();
        let refs: Vec<&[u8]> = got[..rows.len()].iter().map(Vec::as_slice).collect();
        assert_eq!(decode_buckets_from_rows(5, 7, &refs).unwrap(), buckets);

        // Active-mirror tamper on one nullifier byte must fail BEFORE decrypting!
        let mut evil_rows = rows.clone();
        evil_rows[3][BUCKET_ROW_HEADER] ^= 1;
        let evil = NoteServer::new(&pin, &evil_rows).unwrap();
        let (q2, pending2) = NoteRead::ask(&pin, &rows, &picks, &[11; 32]).unwrap();
        let corrupt = evil.answer(&q2).unwrap();
        assert!(matches!(pending2.finish(&corrupt), Err(NamingError::PirSketchRejected(_))));

        // Compact FMD tag stream round-trip.
        let stream = TagStream {
            vault,
            epoch: 7,
            seq: 12,
            pin,
            entries: vec![TagStreamEntry { leaf_index: 3, cm: [0xaa; 32], payment: [0xbb; 32], sidecar: vec![1, 2, 3, 4] }],
        };
        let enc = encode_tag_stream(&stream);
        assert_eq!(decode_tag_stream(&enc).unwrap(), stream);
        assert!(decode_tag_stream(&enc[..enc.len() - 1]).is_none());
    }
}
