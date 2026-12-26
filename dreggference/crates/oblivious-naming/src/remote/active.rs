// SPDX-License-Identifier: AGPL-3.0-or-later
//! A compact record table for a separately pinned snapshot. The pin covers the
//! epoch, committee, index, row digests, blobs, public mask and all verifier
//! material. It must be obtained independently of the answering mirror.
//! Fetching the whole index and ciphertext sidecars trades bandwidth for not
//! requesting a blob by its identifying digest. Only the record query is PIR.
use super::*;
use crate::living::MAX_LIVING_RECORD_BYTES;
use crate::toprf::ToprfPublicParams;
use crate::vpir::{
    COMPACT_RECORD_ROW_BYTES, CompactRecordHeaderRow, VPIR_ACTIVE_PROBES, VpirEpochSketch, derive_vpir_fiat_shamir_probes,
    verify_vpir_active_response,
};

const MAGIC: &[u8; 8] = b"DRGACT02";
const MAX_DESCRIPTOR: usize = 64 << 20;
const LAYER: u64 = EpochPirMirror::LAYER_SLOT_RECORDS;
const BAD: NamingError = NamingError::PirConfig("invalid compact directory");

/// Build a binary snapshot and answer single-use queries against it.
pub struct RecordServer {
    table: ServedTable,
    pub descriptor: Vec<u8>,
}

impl RecordServer {
    /// Each entry is a 340-byte header followed by its optional sealed blob.
    pub fn new(
        scope: [u8; 32],
        epoch: u64,
        params: Option<&ToprfPublicParams>,
        records: &[Vec<u8>],
    ) -> Result<Self, NamingError> {
        if records.is_empty() || records.len() > MOST_ROWS {
            return Err(BAD);
        }
        let mut out = MAGIC.to_vec();
        out.extend(scope);
        put(&mut out, epoch);
        if let Some(p) = params {
            let bytes = p.to_bytes();
            put(&mut out, bytes.len());
            out.extend(p.toprf_key_commit);
            out.extend(bytes);
        } else {
            put(&mut out, 0u64);
        }
        let mut rows = Vec::new();
        let mut keys = std::collections::BTreeSet::new();
        put(&mut out, records.len());
        for (i, entry) in records.iter().enumerate() {
            let (row, blob) = entry.split_at_checked(COMPACT_RECORD_ROW_BYTES).ok_or(BAD)?;
            let header = CompactRecordHeaderRow::from_bytes(row)?;
            if header.slot_idx != i as u64
                || header.present != 1
                || !keys.insert(header.name_key)
                || blob.len() > MAX_LIVING_RECORD_BYTES + 64
            {
                return Err(BAD);
            }
            rows.push(row.to_vec());
            out.extend(header.name_key);
            out.extend(sha256(row));
            put(&mut out, blob.len());
            out.extend(blob);
            if out.len() > MAX_DESCRIPTOR {
                return Err(BAD);
            }
        }
        let table = ServedTable::new(&matrix_of(&scope), LAYER, "vpir-compact-record-headers", &rows)?;
        let state = tshake50(&[MAGIC, &out]);
        table.describe(&mut out);
        let sketch = VpirEpochSketch::build(
            state,
            &table.layer,
            table.mask.clone(),
            &table.weight,
            COMPACT_RECORD_ROW_BYTES,
            VPIR_ACTIVE_PROBES,
        )?;
        for (u, c0) in sketch.u_scan.iter().zip(&sketch.c0_adjoint) {
            out.extend(pack_bits(u, STREAM_Q_BITS));
            for poly in c0 {
                out.extend(pack_bits(poly, STREAM_Q_BITS));
            }
        }
        if out.len() > MAX_DESCRIPTOR {
            return Err(BAD);
        }
        Ok(Self { table, descriptor: out })
    }

    pub fn answer(&self, bytes: &[u8]) -> Result<Vec<u8>, NamingError> {
        let (key, query) = bytes.split_at_checked(KEY_BYTES).ok_or(BAD)?;
        let key = ReaderKey::from_bytes(key).ok_or(BAD)?;
        let k = self.table.layer.public.k;
        let words = unpack_bits(query, STREAM_Q_BITS, k).filter(|v| v.iter().all(|&x| x < Q_STREAM)).ok_or(BAD)?;
        let q = BsgsSubringBatchQuery {
            layer: LAYER,
            k,
            active_rows: 1,
            row_offset: 0,
            b_packed: words.into_iter().map(|x| if x > Q_STREAM / 2 { x as i64 - Q_STREAM as i64 } else { x as i64 }).collect(),
        };
        let masks = self.table.layer.prestage_ksk(&key.0)?;
        let answer = self.table.layer.respond_slice(&self.table.weight, &q, &masks)?;
        Ok(pack_bits(&answer.b_star, STREAM_Q_BITS))
    }
}

fn words(r: &mut Bytes<'_>, n: usize) -> Option<Vec<u64>> {
    let b = r.take((n * STREAM_Q_BITS as usize).div_ceil(8))?;
    unpack_bits(b, STREAM_Q_BITS, n).filter(|v| v.iter().all(|&x| x < Q_STREAM))
}

pub struct Records {
    pub epoch: u64,
    pub committee: Option<ToprfPublicParams>,
    index: BTreeMap<Digest50, (usize, [u8; 32], Vec<u8>)>,
    sketch: VpirEpochSketch,
}

impl Records {
    pub fn read(b: &[u8], pin: &[u8; 32], scope: &[u8; 32]) -> Option<Self> {
        if b.len() > MAX_DESCRIPTOR || sha256(b) != *pin {
            return None;
        }
        let mut r = Bytes(b);
        if r.take(8)? != MAGIC || r.take(32)? != scope {
            return None;
        }
        let epoch = r.u64()?;
        let len = usize::try_from(r.u64()?).ok()?;
        let committee = if len == 0 {
            None
        } else {
            let key = r.fixed()?;
            Some(ToprfPublicParams::from_pinned_bytes(r.take(len)?, &key)?)
        };
        let k = usize::try_from(r.u64()?).ok()?;
        if !(1..=MOST_ROWS).contains(&k) {
            return None;
        }
        let mut index = BTreeMap::new();
        for i in 0..k {
            let key = r.fixed()?;
            let digest = r.fixed()?;
            let n = usize::try_from(r.u64()?).ok()?;
            if n > MAX_LIVING_RECORD_BYTES + 64 || index.insert(key, (i, digest, r.take(n)?.to_vec())).is_some() {
                return None;
            }
        }
        let state = tshake50(&[MAGIC, &b[..b.len() - r.0.len()]]);
        let table = Table::read(&mut r, &matrix_of(scope), LAYER)?;
        let p = table.params;
        if table.row_bytes != COMPACT_RECORD_ROW_BYTES || p.k != k {
            return None;
        }
        let rho = derive_vpir_fiat_shamir_probes(&state, &p.seed, &p.digest(), p.n_cols, VPIR_ACTIVE_PROBES);
        let mut u_scan = Vec::new();
        let mut c0_adjoint = Vec::new();
        for _ in 0..VPIR_ACTIVE_PROBES {
            u_scan.push(words(&mut r, p.k)?);
            let mut c0 = Vec::new();
            for _ in 0..CONFIG.num_ksk_polys() {
                c0.push(words(&mut r, CONFIG.n)?);
            }
            c0_adjoint.push(c0);
        }
        r.0.is_empty().then_some(Self {
            epoch,
            committee,
            index,
            sketch: VpirEpochSketch {
                dir_state_commit: state,
                layer_params: p,
                public_mask: table.mask,
                row_bytes: table.row_bytes,
                rho,
                u_scan,
                c0_adjoint,
            },
        })
    }

    /// Always ask once with a fresh session, including on a miss.
    pub fn ask(mut self, key: &Digest50, random: &[u8; 32]) -> Result<(Vec<u8>, Asked), NamingError> {
        let p = &self.sketch.layer_params;
        let session = BsgsSubringSession::new(&CONFIG, &p.seed, &SeedSource::Drawn(random))?;
        let expected = self.index.remove(key);
        let mut x = vec![0i8; p.k];
        x[expected.as_ref().map_or(0, |e| e.0)] = 1;
        let (query, pending) = session.query_slice(p, &x, 0, 1)?;
        let mut out = session.ksk().to_bytes(&CONFIG);
        let residues: Vec<_> = query.b_packed.iter().map(|v| v.rem_euclid(Q_STREAM as i64) as u64).collect();
        out.extend(pack_bits(&residues, STREAM_Q_BITS));
        Ok((out, Asked { session, query, pending, sketch: self.sketch, expected }))
    }
}

pub struct Asked {
    session: BsgsSubringSession,
    query: BsgsSubringBatchQuery,
    pending: BsgsSubringPending,
    sketch: VpirEpochSketch,
    expected: Option<(usize, [u8; 32], Vec<u8>)>,
}

impl Asked {
    /// Consume the pending query on every outcome. Verify public ciphertexts
    /// before the only decryption and check the independently pinned row hash.
    pub fn finish(self, b: &[u8]) -> Result<Option<Vec<u8>>, NamingError> {
        let p = &self.sketch.layer_params;
        let mut r = Bytes(b);
        let response = BsgsSubringResponse {
            row_offset: 0,
            active_rows: 1,
            n_cols: p.n_cols,
            b_star: words(&mut r, p.n_cols).ok_or(BAD)?,
        };
        if !r.0.is_empty() {
            return Err(BAD);
        }
        verify_vpir_active_response(&self.sketch, self.session.ksk(), &self.query, &response)?;
        let clear = self
            .session
            .decrypt_unchecked_slice(self.pending, p, &response, &self.sketch.public_mask)
            .map_err(NamingError::PirSketchRejected)?;
        let mut row = decode_pir_row_bytes(&clear, COMPACT_RECORD_ROW_BYTES)?;
        let Some((i, digest, blob)) = self.expected else { return Ok(None) };
        if sha256(&row) != digest || CompactRecordHeaderRow::from_bytes(&row)?.slot_idx != i as u64 {
            return Err(NamingError::LyingMirror("wrong compact record".into()));
        }
        row.extend(blob);
        Ok(Some(row))
    }
}
