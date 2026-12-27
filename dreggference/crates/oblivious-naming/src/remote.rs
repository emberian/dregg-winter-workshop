// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private reads over a network: a server that answers encrypted queries of a table, and a reader that has nothing of it but bytes. Here are the ring's parameters and the table
//! that both are made of. [`active`] reads a name of a directory, in one round of three tables; [`compact`] is the same under a pin of the snapshot; [`notes`] reads envelopes of notes;
//! [`committee`] is the wire form of the committee's public parameters.
//!
//! **What an honest server learns.** That somebody looked something up. A query is a row index under the reader's ring key, and all rows of a table are of one width.
//!
//! **What the reader believes.** What it has pinned, from the ledger. It has the whole encrypted table, makes the sketch that checks a reply from it, and checks before it decrypts:
//! a server that sees the reader fail learns nothing of the reader's key.

use dark_pouw::stream_reinspire::{
    pack_bits, unpack_bits, BsgsPublicMask, BsgsSubringBatchQuery, BsgsSubringConfig, BsgsSubringKskUpload, BsgsSubringLayerParams,
    BsgsSubringPending, BsgsSubringResponse, BsgsSubringServerLayer, BsgsSubringSession, Q_STREAM, STREAM_Q_BITS,
};

use super::wire::Reader as Bytes;
use super::*;

/// The one configuration of a directory that is served over a network: 128-bit ring parameters.
pub const CONFIG: BsgsSubringConfig = BsgsSubringConfig::standard128();
/// Bytes of an evaluation key.
pub const KEY_BYTES: usize = (CONFIG.num_ksk_polys() * CONFIG.n * STREAM_Q_BITS as usize).div_ceil(8);
/// The largest table a reader takes in.
const MOST_ROWS: usize = 1 << 20;

/// The public matrix of a directory's queries. It is a digest, so nobody chose it.
pub fn matrix_of(scope: &[u8; 32]) -> [u8; 32] {
    tshake32(&[b"DRGNAME/PIR-MATRIX/v1", scope])
}

/// How many leading bits of a key name its bucket: about one name a bucket.
pub fn bucket_bits(names: usize) -> u8 {
    (names.max(2).next_power_of_two().ilog2() as u8).min(16)
}

fn put(out: &mut Vec<u8>, n: impl TryInto<u64>) {
    out.extend(n.try_into().ok().expect("a count").to_le_bytes());
}

/// A table as it is served: compiled for the queries, under the public matrix `crs`.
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
}

/// A reader's evaluation key, checked for its form.
pub struct ReaderKey(BsgsSubringKskUpload);

impl ReaderKey {
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        BsgsSubringKskUpload::from_bytes(b, &CONFIG).map(Self)
    }
}

pub mod active;
pub mod committee;
pub mod compact;
pub mod notes;
