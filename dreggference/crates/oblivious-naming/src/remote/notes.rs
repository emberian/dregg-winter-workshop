// SPDX-License-Identifier: AGPL-3.0-or-later
//! One fresh Standard128 session per batch of private envelope reads.
//! Both parties compile the same ordered encrypted rows. Only the reader
//! has the private projections. A server-supplied sketch is never accepted.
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
}
