// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compact setup for a known set of note indices. The read committee must
//! authenticate the snapshot and independently evaluate a second-round probe.
//! Neither the mirror nor an unsigned tag stream can authenticate a reply.
use super::*;
use dreggference_wire::pool5::POOL5_QUAD_DEPTH as DEPTH;
use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
const WIDTH: usize = 105 + dsig_realcrypto::mlkem_diversified::CT_BYTES;
const WITH_PATH: usize = WIDTH + DEPTH*96;
use dark_pouw::stream_reinspire::verified_pir as pir;

const _: () = assert!(pir::BATCH == READS && pir::PROBES == VPIR_ACTIVE_PROBES);

#[derive(Clone, Copy)]
pub struct NoteSketch {
    shape: pir::Shape,
    count: usize,
    width: usize,
    k: usize,
    blocks: usize,
}

impl NoteSketch {
    /// Local constructor for the server or for already authenticated geometry.
    /// Use from_certificate for any metadata obtained over the network.
    pub fn new(pin: &[u8; 32], count: usize, width: usize) -> Result<Self, NamingError> {
        if !(1..=MOST_ROWS).contains(&count) || !(1..=4096).contains(&width)
            || count.saturating_mul(width) > 64 << 20 {
            return Err(BAD);
        }
        // Transpose groups of k rows. A query selects one offset in all
        // groups. Only the reader knows which group to use in each lane.
        let blocks = count.div_ceil(1024).next_power_of_two().ilog2().div_ceil(2);
        let blocks = 1usize << blocks;
        let k = count.div_ceil(blocks);
        let scope = tshake32(&[b"SSQPIR02/table", pin, &(count as u64).to_le_bytes(), &(width as u64).to_le_bytes()]);
        let shape = pir::Shape::new(scope, k, (width * blocks * 8).div_ceil(7))?;
        Ok(Self { shape, count, width, k, blocks })
    }

    /// Sign the dimensions separately from the original archive certificate.
    /// The latter is opaque to a thin reader, which cannot open its header.
    pub fn descriptor(vault: &[u8;32], epoch: u64, seq: u64, pin: &[u8;32],
                      count: usize, width: usize) -> [u8;32] {
        tshake32(&[b"SSQPIR02/geometry", vault, &epoch.to_le_bytes(), &seq.to_le_bytes(), pin,
                   &(count as u64).to_le_bytes(), &(width as u64).to_le_bytes()])
    }

    /// Only the caller's pinned vault, epoch and sequence are admissible.
    /// Verify the descriptor before inspecting a private selection.
    pub fn from_certificate(vault: &[u8;32], epoch: u64, seq: u64, pin: &[u8;32],
                            count: usize, width: usize, certified: impl FnOnce(&[u8;32]) -> bool)
                            -> Result<Self, NamingError> {
        if width != WITH_PATH || !certified(&Self::descriptor(vault,epoch,seq,pin,count,width)) {
            return Err(BAD);
        }
        Self::new(pin,count,width)
    }

    pub fn project(&self, id: &[u8; 32], coins: &[u8; 32], reply: &[u8]) -> Result<[u8; 32], NamingError> {
        Ok(self.shape.project(id, coins, reply)?)
    }

    pub fn witness(statement: &[u8; 32], minute: u64) -> Vec<u8> {
        [b"SSQPIRW2".as_slice(), &minute.to_le_bytes(), statement].concat()
    }

    pub fn reply_len(&self) -> usize { self.shape.reply_len() }

    /// Six bytes of response framing share 256 compact return cells.
    pub fn wide(&self) -> bool { self.reply_len() + 6 > 256 * 1980 }

    pub fn read_path(&self, epoch: u64) -> String {
        let version = if self.wide() { "v2-wide" } else { "v2" };
        format!("/sync/vpir/{version}/{epoch}")
    }

    pub fn query_len(&self) -> usize { self.shape.query_len() }
}

pub struct CompactTable {
    sketch: NoteSketch,
    weight: IntWeight,
}

impl CompactTable {
    pub fn new(pin: &[u8; 32], rows: &[Vec<u8>]) -> Result<Self, NamingError> {
        let width = rows.first().ok_or(BAD)?.len();
        let sketch = NoteSketch::new(pin, rows.len(), width)?;
        if rows.iter().any(|row| row.len() != width) { return Err(BAD); }
        let mut grouped = vec![vec![0; width * sketch.blocks]; sketch.k];
        for (i, row) in rows.iter().enumerate() {
            let start = (i / sketch.k) * width;
            grouped[i % sketch.k][start..start+width].copy_from_slice(row);
        }
        let (weight, _) = encode_rows_to_int_weight("vpir-notes-v2", &grouped)?;
        Ok(Self { sketch, weight })
    }

    pub fn answer(&self, query: &[u8]) -> Result<([u8; 32], Vec<u8>), NamingError> {
        let s = self.sketch.shape;
        Ok((s.ticket(query), s.answer(&self.weight, query)?))
    }

    pub fn attest(&self, query: &[u8], coins: &[u8; 32]) -> Result<[u8; 32], NamingError> {
        // All witnesses recompute concurrently. Give each one the two
        // independent chains of a packed block. A team per chain would
        // spin at every step while other witnesses compete for the cores.
        Ok(dark_pouw::par::with_thread_limit(2, || self.sketch.shape.attest(&self.weight, query, coins))?)
    }
}

struct Selection {
    width: usize,
    blocks: usize,
    groups: [usize; READS],
    picks: [usize; READS],
}

/// Table ordinals and tree indices differ for a sparse payment log.
/// The wallet pins the leaf independently. A known commitment is an extra check.
/// A row digest, if available from a separate authenticated source, also
/// pins the encrypted envelope. The L1 pool root alone cannot do that.
#[derive(Clone, Copy)]
pub struct NoteTarget {
    pub row: usize,
    pub leaf: u64,
    pub cm: Option<[u8;32]>,
    pub envelope: Option<[u8;32]>,
}

impl NoteTarget {
    pub fn digest(base_row: &[u8]) -> [u8;32] {
        dsig_field::keccak::digest50_framed(b"SSQENV02", &[base_row])[..32].try_into().unwrap()
    }

    fn matches(&self, row: &[u8], root: &[u8;32]) -> bool {
        let Some(cm) = row.first_chunk::<32>() else { return false; };
        if row.len() != WITH_PATH || *cm == [0;32] || self.leaf >= 1 << (2*DEPTH)
            || self.cm.is_some_and(|p| p != *cm) || row[32..40] != self.leaf.to_le_bytes()
            || self.envelope.is_some_and(|h| Self::digest(&row[..WIDTH]) != h) { return false; }
        let mut path = Vec::with_capacity(DEPTH);
        for (l, bytes) in row[WIDTH..].chunks_exact(96).enumerate() {
            let mut step = QuadStep { position: ((self.leaf >> (2*l)) & 3) as u8, siblings: [[0;32];3] };
            step.siblings.as_flattened_mut().copy_from_slice(bytes);
            path.push(step);
        }
        &quad_path_root(cm, &path) == root
    }
}

pub struct CompactRead(pir::Read, Selection);
pub struct FixedRead(pir::Fixed, Selection);

impl NoteRead {
    /// Keep the acyclic, locally verified reader available separately.
    /// This opt-in reader assumes packed Galois-key privacy and a live quorum.
    /// On wasm32 supply fresh, secret CSPRNG output on every attempt.
    /// Native readers draw from the OS internally.
    pub fn ask_from_sketch(sketch: &NoteSketch, picks: &[usize; READS], random: &[u8; 32])
        -> Result<(Vec<u8>, CompactRead), NamingError> {
        if picks.iter().any(|&i| i >= sketch.count) || random == &[0; 32] { return Err(BAD); }
        #[cfg(target_arch = "wasm32")]
        let source = SeedSource::Drawn(random);
        #[cfg(not(target_arch = "wasm32"))]
        let source = SeedSource::OsEntropy;
        let (query, read) = sketch.shape.ask(&picks.map(|i| i % sketch.k), &source)?;
        let selection = Selection {
            width: sketch.width, blocks: sketch.blocks, picks: *picks, groups: picks.map(|i| i / sketch.k),
        };
        Ok((query, CompactRead(read, selection)))
    }
}

impl CompactRead {
    pub fn fix(self, reply: &[u8]) -> Result<([u8; 64], FixedRead), NamingError> {
        let (challenge, fixed) = self.0.fix(reply)?;
        Ok((challenge, FixedRead(fixed, self.1)))
    }
}

impl FixedRead {
    /// Verify the read committee signature on the exact statement, against
    /// the locally pinned vault and the wallet clock. Consume on either result.
    /// Selection and opening failures stay local. Do not issue a lookup
    /// or retry based on the result. Never derive targets from this reply.
    pub fn finish(self, pool_root: &[u8;32], targets: &[NoteTarget; READS],
                  certified: impl FnOnce(&[u8; 32]) -> bool) -> Result<Vec<Vec<u8>>, NamingError> {
        if self.1.width != WITH_PATH || self.1.picks != targets.map(|t| t.row) { return Err(BAD); }
        let rows = self.decode(certified)?;
        if rows.len() != READS || !targets.iter().zip(&rows).all(|(t, row)| t.matches(row, pool_root)) {
            return Err(BAD);
        }
        Ok(rows)
    }

    fn decode(self, certified: impl FnOnce(&[u8; 32]) -> bool) -> Result<Vec<Vec<u8>>, NamingError> {
        let clear = self.0.finish(certified).map_err(NamingError::PirSketchRejected)?;
        let Selection { width, blocks, groups, .. } = self.1;
        let bytes = width * blocks;
        clear.chunks_exact((bytes * 8).div_ceil(7)).zip(groups).map(|(row, group)| {
            let whole = decode_pir_row_bytes(row, bytes)?;
            Ok(whole[group*width..(group+1)*width].to_vec())
        }).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_read_without_archive() {
        let pin = [81; 32];
        let mut rows: Vec<_> = (0..1000usize).map(|i| {
            (0..1689).map(|j| ((i + j*31) ^ (i >> 3)) as u8).collect::<Vec<_>>()
        }).collect();
        let mut tree = dreggference_wire::pool5::SparsePool5Tree::new(DEPTH).unwrap();
        for (i, row) in rows.iter_mut().enumerate() {
            row[..8].copy_from_slice(&(i as u64 + 1).to_le_bytes());
            row[32..40].copy_from_slice(&(i as u64).to_le_bytes());
            tree.insert(row[..32].try_into().unwrap()).unwrap();
        }
        for (i, row) in rows.iter_mut().enumerate() {
            for step in tree.opening(i as u32).unwrap().0 {
                row.extend_from_slice(step.siblings.as_flattened());
            }
        }
        let s = NoteSketch::new(&pin, 1000, WITH_PATH).unwrap();
        assert_eq!(s.reply_len(), 502940);
        assert!(s.reply_len() + 6 <= 1980*256);
        let picks = [999, 37, 2, 0, 5, 12, 55, 456, 99, 400, 1, 123, 254, 255, 256, 257];
        let old = {
            let base = rows.iter().map(|r| r[..WIDTH].to_vec()).collect::<Vec<_>>();
            NoteRead::ask(&pin, &base, &picks, &[11;32]).unwrap().0.len()
        };
        assert_eq!(old, KEY_BYTES + 116000);
        let (query, pending) = NoteRead::ask_from_sketch(&s, &picks, &[1;32]).unwrap();
        assert_eq!(query.len(), 242360);
        assert_eq!(query.len(), s.query_len());
        let table = CompactTable::new(&pin, &rows).unwrap();
        let mut bad_scope = query.clone();
        bad_scope[8] ^= 1;
        assert!(table.answer(&bad_scope).is_err());
        let (id, reply) = table.answer(&query).unwrap();
        assert!(s.project(&id,&[1;32],&reply[1..]).is_err());
        assert_eq!(reply.len(), 502940);
        let (challenge, fixed) = pending.fix(&reply).unwrap();
        assert_eq!(&challenge[..32], &id);
        let expected = table.attest(&query, challenge[32..].try_into().unwrap()).unwrap();
        let targets = picks.map(|i| NoteTarget { row: i, leaf: i as u64,
            cm: Some(rows[i][..32].try_into().unwrap()), envelope: Some(NoteTarget::digest(&rows[i][..WIDTH])) });
        let got = fixed.finish(&tree.root(), &targets, |statement| *statement == expected).unwrap();
        // Even an authentic adjacent note with a good path is not the requested opening.
        assert!(!targets[0].matches(&got[1], &tree.root()));
        assert!(!targets[0].matches(&got[0], &[0;32]));
        for x in [0,32,40,WITH_PATH-1] {
            let mut altered = got[0].clone();
            altered[x] ^= 1;
            assert!(!targets[0].matches(&altered, &tree.root()));
        }
        assert_eq!(got, picks.map(|i| rows[i].clone()));
        // Keep two fully valid openings, swap their encrypted table rows,
        // and model a faulty quorum that signs the wrong product.
        rows.swap(picks[0],picks[1]);
        let wrong = CompactTable::new(&pin,&rows).unwrap();
        let (q, read) = NoteRead::ask_from_sketch(&s,&picks,&[8;32]).unwrap();
        let (_,altered) = wrong.answer(&q).unwrap();
        let (_,fixed) = read.fix(&altered).unwrap();
        assert!(fixed.finish(&tree.root(), &targets.map(|t| NoteTarget { cm: None, envelope: None, ..t }), |_| true).is_err());
        rows.swap(picks[0], picks[1]);
        rows[picks[0]][40] ^= 1;
        let tampered = CompactTable::new(&pin, &rows).unwrap();
        let (q, read) = NoteRead::ask_from_sketch(&s,&picks,&[9;32]).unwrap();
        let (_,ciphertext) = tampered.answer(&q).unwrap();
        let (_,fixed) = read.fix(&ciphertext).unwrap();
        assert!(fixed.finish(&tree.root(), &targets, |_| true).is_err());
        // A corrupt signer cannot negotiate a different opening width, or
        // substitute a product with a different number of response blocks.
        assert!(NoteSketch::from_certificate(&pin, 1, 1, &pin, rows.len(), WIDTH, |_| true).is_err());
        let wide = NoteSketch::new(&pin, 1025, WITH_PATH).unwrap();
        assert_eq!(s.read_path(8), "/sync/vpir/v2/8");
        assert_eq!(wide.read_path(8), "/sync/vpir/v2-wide/8");
        let (_,read) = NoteRead::ask_from_sketch(&wide, &picks, &[10;32]).unwrap();
        assert!(read.fix(&reply).is_err());
        eprintln!("1000x2841 Standard128 original={} compact={} challenge={} encrypted_reply={} cells_needed={}",
            old, query.len(), challenge.len(), reply.len(), (reply.len()+6).div_ceil(1980));
    }

    #[test]
    fn compact_metadata_is_pinned_before_selection() {
        let vault = [4;32];
        let pin = [5;32];
        let expected = NoteSketch::descriptor(&vault,6,7,&pin,1000,WITH_PATH);
        let check = |e, seq, id: &[u8;32], count, width| NoteSketch::from_certificate(
            &vault,e,seq,id,count,width, |d| *d == expected).is_ok();
        assert!(check(6,7,&pin,1000,WITH_PATH));
        assert!(!check(6,7,&pin,999,WITH_PATH));
        assert!(!check(6,7,&pin,1000,WIDTH));
        assert!(!check(6,8,&pin,1000,WITH_PATH));
        assert!(!check(5,7,&pin,1000,WITH_PATH));
        assert!(!check(6,7,&[0;32],1000,WITH_PATH));
    }

    #[test]
    fn compact_grouped_read_refuses_tamper() {
        let rows: Vec<_> = (0..1025u32).map(|i| i.to_le_bytes().to_vec()).collect();
        let pin = [17;32];
        let s = NoteSketch::new(&pin, rows.len(), 4).unwrap();
        let picks = std::array::from_fn(|i| if i%2 == 0 { 1024 } else { 511 });
        assert!(NoteRead::ask_from_sketch(&s, &picks, &[0;32]).is_err());
        assert!(NoteRead::ask_from_sketch(&s, &[1025;READS], &[1;32]).is_err());
        let table = CompactTable::new(&pin, &rows).unwrap();
        for change in 0..3 {
            let (q, read) = NoteRead::ask_from_sketch(&s, &picks, &[2;32]).unwrap();
            assert!(table.answer(&q[1..]).is_err());
            let (_, mut reply) = table.answer(&q).unwrap();
            if change == 1 { reply[0] ^= 1; }
            if change == 2 { *reply.last_mut().unwrap() ^= 1; }
            let (ch, fixed) = read.fix(&reply).unwrap();
            let expected = table.attest(&q, ch[32..].try_into().unwrap()).unwrap();
            let result = fixed.decode(|statement| *statement == expected);
            if change == 0 {
                assert_eq!(result.unwrap(), picks.map(|i| rows[i].clone()));
            } else {
                assert!(matches!(result, Err(NamingError::PirSketchRejected(_))));
            }
        }
    }
}
