// SPDX-License-Identifier: AGPL-3.0-or-later
//! The row format shared with the browser. The signed header is supplied
//! separately. Neither peers nor the first packet get to choose the root.
use dsig_binfield::merkle::{bin_root_from_opening, hash_leaf_gf64};
use dsig_binfield::zoda::{TREE_ZODA_X, ZodaProverState, commit_zoda_owned, reconstruct_from_rows};
use dsig_binfield::{GF2_64, TensorZodaPlan, ZodaCommitment, ZodaSecurityTarget};
use std::collections::BTreeMap;
use std::ops::Range;

const MAGIC: &[u8; 8] = b"SSQXROW1";
const PREFIX: usize = 9;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecoveryError {
    Shape,
    WrongCommitment,
    InsufficientStripes { have: usize, need: usize },
    NoAuthenticatedRows,
}

/// Each stake interval takes all cells of width totalStake that it intersects.
/// The first seat touching a row is its primary. The other copies are shadows.
/// A seat with zero stake neither votes nor takes a primary slot.
pub fn assigned(n: usize, stakes: &[u64], seat: usize) -> Option<(Range<usize>, Range<usize>)> {
    let w = *stakes.get(seat)? as u128;
    let sum = |s: &[u64]| s.iter().map(|&x| x as u128).sum::<u128>();
    let total = sum(stakes);
    if n == 0 || total == 0 || w == 0 {
        return None;
    }
    let start = sum(&stakes[..seat]);
    let left = start.checked_mul(n as u128)?;
    let right = (start + w).checked_mul(n as u128)?;
    let first = (left / total) as usize;
    let primary = left.div_ceil(total) as usize;
    let end = right.div_ceil(total) as usize;
    Some((primary..end, first..primary))
}

fn plan(vars: u8) -> Option<TensorZodaPlan> {
    // Bound allocation before reading any untrusted indices or lengths.
    if !(8..=22).contains(&vars) {
        return None;
    }
    TensorZodaPlan::for_word_table(vars as usize, 2, ZodaSecurityTarget::Das128)
        .ok()
        .filter(|p| 3 * p.rows() < p.encoded_rows())
}

fn width(p: &TensorZodaPlan) -> usize {
    4 + p.cols() * 8 + p.encoded_rows().ilog2() as usize * 48
}

/// SSQXROW1, word_vars, then fixed records. Each has index LE32,
/// cols words LE64 and log2(n) ordered 48-byte siblings.
pub fn pack(state: &ZodaProverState, indices: impl Iterator<Item = usize>) -> Option<Vec<u8>> {
    let p = state.plan();
    let vars = u8::try_from(p.row_vars + p.col_vars).ok()?;
    if *p != plan(vars)? {
        return None;
    }
    let mut out = MAGIC.to_vec();
    out.push(vars);
    for i in indices {
        let path = state.x_path(i)?;
        out.extend((i as u32).to_le_bytes());
        for word in state.x_row(i) {
            out.extend(word.0.to_le_bytes());
        }
        out.extend(path.as_flattened());
    }
    Some(out)
}

/// Split a bundle without trusting its embedded row numbers.
pub fn records(packet: &[u8]) -> Option<(&[u8], std::slice::ChunksExact<'_, u8>)> {
    let (tag, bytes) = packet.split_at_checked(PREFIX)?;
    let p = plan(tag[8])?;
    let rows = bytes.chunks_exact(width(&p));
    (tag.starts_with(MAGIC) && rows.remainder().is_empty() && rows.len() <= p.encoded_rows()).then_some((tag, rows))
}

fn verified(p: &TensorZodaPlan, com: &ZodaCommitment, r: &[u8]) -> Option<(usize, Vec<GF2_64>)> {
    let (index, rest) = r.split_first_chunk::<4>()?;
    let i = u32::from_le_bytes(*index) as usize;
    if i >= p.encoded_rows() {
        return None;
    }
    let (data, path) = rest.split_at_checked(8 * p.cols())?;
    let words: Vec<_> = data.as_chunks::<8>().0.iter().map(|w| GF2_64(u64::from_le_bytes(*w))).collect();
    let leaf = hash_leaf_gf64(TREE_ZODA_X, i as u64, &words);
    let height = p.encoded_rows().ilog2() as usize;
    let root = bin_root_from_opening(TREE_ZODA_X, height, &[(i, leaf)], path.as_chunks::<48>().0)?;
    (root == com.rt_x).then_some((i, words))
}

/// Check the complete assignment, including order and cardinality, before signing again.
pub fn keeps(zoda: &[u8; 144], packet: &[u8], stakes: &[u64], seat: usize) -> bool {
    let Some((tag, rows)) = records(packet) else { return false };
    let Some(p) = plan(tag[8]) else { return false };
    let Some((primary, shadows)) = assigned(p.encoded_rows(), stakes, seat) else {
        return false;
    };
    let com = ZodaCommitment::from_bytes(zoda);
    rows.map(|r| verified(&p, &com, r).map(|pair| pair.0))
        .eq(primary.chain(shadows).map(Some))
}

/// Accumulate only individually authenticated rows. A malformed peer
/// cannot reserve an index or set the shape before a valid reply arrives.
pub struct Collector {
    com: ZodaCommitment,
    shape: Option<TensorZodaPlan>,
    rows: BTreeMap<usize, Vec<GF2_64>>,
}

impl Collector {
    pub fn new(zoda: &[u8; 144]) -> Self {
        Self {
            com: ZodaCommitment::from_bytes(zoda),
            shape: None,
            rows: BTreeMap::new(),
        }
    }

    pub fn take(&mut self, packet: &[u8]) -> bool {
        if self.shape.as_ref().is_some_and(|p| self.rows.len() >= p.rows()) {
            return true;
        }
        let Some((tag, rows)) = records(packet) else { return false };
        let Some(p) = plan(tag[8]) else { return false };
        if self.shape.as_ref().is_some_and(|q| *q != p) {
            return false;
        }
        for record in rows {
            let i = u32::from_le_bytes(*record.first_chunk().unwrap()) as usize;
            if self.rows.contains_key(&i) {
                continue;
            }
            if let Some((i, words)) = verified(&p, &self.com, record) {
                self.shape.get_or_insert_with(|| p.clone());
                self.rows.entry(i).or_insert(words);
                if self.rows.len() == p.rows() {
                    return true;
                }
            }
        }
        false
    }

    pub fn finish(self) -> Result<Vec<u8>, RecoveryError> {
        let p = self.shape.ok_or(RecoveryError::NoAuthenticatedRows)?;
        if self.rows.len() < p.rows() {
            return Err(RecoveryError::InsufficientStripes {
                have: self.rows.len(),
                need: p.rows(),
            });
        }
        let rows = self.rows.into_iter().collect::<Vec<_>>();
        let words = reconstruct_from_rows(&p, &rows).map_err(|_| RecoveryError::Shape)?;
        let (len, rest) = words.split_first().ok_or(RecoveryError::Shape)?;
        let n = usize::try_from(len.0).map_err(|_| RecoveryError::Shape)?;
        if n > rest.len() * 8 || (n.div_ceil(8) + 1).next_power_of_two().max(256) != words.len() {
            return Err(RecoveryError::Shape);
        }
        let mut bytes = Vec::with_capacity(n);
        for (i, b) in rest.iter().flat_map(|w| w.0.to_le_bytes()).enumerate() {
            if i < n {
                bytes.push(b);
            } else if b != 0 {
                return Err(RecoveryError::Shape);
            }
        }
        // Bind padding, both axes and the product, even for a caller without a DAS proof.
        if commit_zoda_owned(&p, words).map_err(|_| RecoveryError::Shape)?.0 != self.com {
            return Err(RecoveryError::WrongCommitment);
        }
        Ok(bytes)
    }
}

pub fn reconstruct_escape_from_zoda_stripes<'a>(
    zoda: &[u8; 144],
    packets: impl IntoIterator<Item = &'a [u8]>,
) -> Result<Vec<u8>, RecoveryError> {
    let mut collector = Collector::new(zoda);
    for packet in packets {
        if collector.take(packet) {
            break;
        }
    }
    collector.finish()
}
