// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed width active PIR, one fresh reader key per request. Obtain the
//! descriptor hash from the certified account before parsing a mirror reply.
use super::*;
use crate::vpir::{
    COMPACT_RECORD_ROW_BYTES, CompactGapItem, CompactRecordHeaderRow, VPIR_ACTIVE_PROBES,
    VpirEpochSketch, derive_vpir_fiat_shamir_probes, verify_vpir_active_response,
};

const BAD: NamingError = NamingError::PirConfig("invalid active table");
const LAYERS: [u64; 2] = [EpochPirMirror::LAYER_GAP_BUCKETS, EpochPirMirror::LAYER_SLOT_RECORDS];

/// The first interval begins at the sentinel. A key at the low end of
/// any subsequent interval is registered at the indicated record slot.
pub struct CompactServer {
    pub descriptor: Vec<u8>,
    tables: [ServedTable; 2],
}

impl CompactServer {
    pub fn new(scope: &[u8; 32], state: Digest50, records: &[Vec<u8>]) -> Result<Self, NamingError> {
        if records.len() >= MOST_ROWS { return Err(BAD); }
        let mut keys = vec![(KEY_MIN, u64::MAX)];
        let mut headers = Vec::new();
        for (i, b) in records.iter().enumerate() {
            let row = b.get(..COMPACT_RECORD_ROW_BYTES).ok_or(BAD)?;
            let h = CompactRecordHeaderRow::from_bytes(row)?;
            if h.slot_idx != i as u64 || h.present != 1 || h.name_key == KEY_MIN || h.name_key == KEY_MAX { return Err(BAD); }
            keys.push((h.name_key, h.slot_idx));
            headers.push(row.to_vec());
        }
        keys.sort_by(|a, b| cmp_digest50(&a.0, &b.0));
        keys.push((KEY_MAX, 0));
        let gaps = keys.windows(2).map(|pair| {
            let (lo, slot_idx) = pair[0];
            let hi = pair[1].0;
            if lo == hi { return Err(BAD); }
            let mut row = Vec::new();
            CompactGapItem { slot_idx, leaf: GapLeaf { lo, hi } }.encode_into(&mut row);
            Ok(row)
        }).collect::<Result<Vec<_>, _>>()?;
        if headers.is_empty() { headers.push(CompactRecordHeaderRow::empty().to_bytes()); }
        let crs = matrix_of(scope);
        let tables = [
            ServedTable::new(&crs, LAYERS[0], "vpir-gaps", &gaps)?,
            ServedTable::new(&crs, LAYERS[1], "vpir-compact-record-headers", &headers)?,
        ];
        let mut descriptor = [b"DRGDUL02".as_slice(), scope, &state].concat();
        for t in &tables {
            t.describe(&mut descriptor);
            let s = VpirEpochSketch::build(state, &t.layer, t.mask.clone(), &t.weight, t.row_bytes, VPIR_ACTIVE_PROBES)?;
            for (u, c) in s.u_scan.iter().zip(&s.c0_adjoint) {
                descriptor.extend(pack_bits(u, STREAM_Q_BITS));
                for p in c { descriptor.extend(pack_bits(p, STREAM_Q_BITS)); }
            }
        }
        Ok(Self { descriptor, tables })
    }

    pub fn answer(&self, bytes: &[u8]) -> Result<Vec<u8>, NamingError> {
        let (&which, body) = bytes.split_first().ok_or(BAD)?;
        let table = self.tables.get(which as usize).ok_or(BAD)?;
        let (key, query) = body.split_at_checked(KEY_BYTES).ok_or(BAD)?;
        let key = ReaderKey::from_bytes(key).ok_or(BAD)?;
        let k = table.layer.public.k;
        let mut r = Bytes(query);
        let words = residues(&mut r, k).filter(|_| r.0.is_empty()).ok_or(BAD)?;
        let q = BsgsSubringBatchQuery {
            layer: table.layer.public.layer, k, active_rows: 1, row_offset: 0,
            b_packed: words.into_iter().map(|x| if x > Q_STREAM / 2 { x as i64 - Q_STREAM as i64 } else { x as i64 }).collect(),
        };
        let masks = table.layer.prestage_ksk(&key.0)?;
        Ok(pack_bits(&table.layer.respond_slice(&table.weight, &q, &masks)?.b_star, STREAM_Q_BITS))
    }
}

fn residues(r: &mut Bytes<'_>, n: usize) -> Option<Vec<u64>> {
    let b = r.take(n.checked_mul(STREAM_Q_BITS as usize)?.div_ceil(8))?;
    unpack_bits(b, STREAM_Q_BITS, n).filter(|v| v.iter().all(|&x| x < Q_STREAM))
}

/// Read both public sketches under one independent descriptor pin.
pub fn read(bytes: &[u8], pin: &[u8; 32], scope: &[u8; 32], state: &Digest50) -> Option<[VpirEpochSketch; 2]> {
    if &sha256(bytes) != pin { return None; }
    let mut r = Bytes(bytes);
    if r.take(8)? != b"DRGDUL02" || r.take(32)? != scope || r.take(50)? != state { return None; }
    let mut one = |i: usize, width| {
        let t = Table::read(&mut r, &matrix_of(scope), LAYERS[i])?;
        let p = t.params;
        if p.k == 0 || t.row_bytes != width { return None; }
        let rho = derive_vpir_fiat_shamir_probes(state, &p.seed, &p.digest(), p.n_cols, VPIR_ACTIVE_PROBES);
        let mut u_scan = Vec::new();
        let mut c0_adjoint = Vec::new();
        for _ in 0..VPIR_ACTIVE_PROBES {
            u_scan.push(residues(&mut r, p.k)?);
            c0_adjoint.push((0..CONFIG.num_ksk_polys()).map(|_| residues(&mut r, CONFIG.n)).collect::<Option<_>>()?);
        }
        Some(VpirEpochSketch { dir_state_commit: *state, layer_params: p, public_mask: t.mask, row_bytes: width, rho, u_scan, c0_adjoint })
    };
    let pair = [one(0, crate::vpir::COMPACT_GAP_ITEM_BYTES)?, one(1, COMPACT_RECORD_ROW_BYTES)?];
    r.0.is_empty().then_some(pair)
}

pub struct Query<'a> {
    sketch: &'a VpirEpochSketch,
    session: BsgsSubringSession,
    q: BsgsSubringBatchQuery,
    pending: BsgsSubringPending,
}

impl<'a> Query<'a> {
    pub fn ask(sketch: &'a VpirEpochSketch, row: usize, random: &[u8; 32]) -> Result<(Vec<u8>, Self), NamingError> {
        let p = &sketch.layer_params;
        let which = LAYERS.iter().position(|l| *l == p.layer).ok_or(BAD)?;
        let mut x = vec![0i8; p.k];
        *x.get_mut(row).ok_or(BAD)? = 1;
        let session = BsgsSubringSession::new(&CONFIG, &p.seed, &SeedSource::Drawn(random))?;
        let (q, pending) = session.query_slice(p, &x, 0, 1)?;
        let mut out = vec![which as u8];
        out.extend(session.ksk().to_bytes(&CONFIG));
        let vals: Vec<_> = q.b_packed.iter().map(|v| v.rem_euclid(Q_STREAM as i64) as u64).collect();
        out.extend(pack_bits(&vals, STREAM_Q_BITS));
        Ok((out, Self { sketch, session, q, pending }))
    }

    pub fn finish(self, reply: &[u8]) -> Result<Vec<u8>, NamingError> {
        let p = &self.sketch.layer_params;
        let mut r = Bytes(reply);
        let a = BsgsSubringResponse { row_offset: 0, active_rows: 1, n_cols: p.n_cols, b_star: residues(&mut r, p.n_cols).ok_or(BAD)? };
        if !r.0.is_empty() { return Err(BAD); }
        verify_vpir_active_response(self.sketch, self.session.ksk(), &self.q, &a)?;
        let clear = self.session.decrypt_unchecked_slice(self.pending, p, &a, &self.sketch.public_mask)
            .map_err(NamingError::PirSketchRejected)?;
        decode_pir_row_bytes(&clear, self.sketch.row_bytes)
    }
}
