// SPDX-License-Identifier: AGPL-3.0-or-later
//! Discover positions from independently proved, dense FMD segments. The
//! mirror responses are common inputs. Intersection and selection stay local.
use super::{OnionClient, OnionRequest, now};
use crate::l1_snapshot::proof::verify_read;
use dsig_realcrypto::pq_multikey_fmd::MultiKeyFmdSecret;
use dsig_solana_wire::bridge_vault::Handoff;
use oblivious_naming::remote::notes::{NoteRead, NoteSketch, NoteTarget, READS};
use panzk_zkvm::solana_squared::{
    global_nullifiers::GlobalSpend,
    shielded_note::sync,
    oblivious_frontier::{
        Anchor, Append, Witness, proof::{FilterBook, FilteredStep, advance_filtered},
    },
};

type Hash = [u8;32];

/// Public facts pinned by the wallet, never copied from the answering
/// mirror. Record counts can differ from leaf counts.
pub struct Segment<'a> {
    pub old: &'a Anchor,
    pub tip: &'a Anchor,
    pub old_records: usize,
    pub records: usize,
    pub pin: Hash,
    pub epoch: u64,
    pub seq: u64,
    pub roster: &'a Handoff,
    pub books: &'a [FilterBook<'a>],
}

/// Untrusted input. The proofs cover every tagged append including misses.
/// The geometry and archive certificates are raw bytes from /sync/v2/root.
pub struct Evidence<'a> {
    /// Initial SSQNOTE2 digest under the new header, checked by folding
    /// the exact suffix into the independently certified final pin.
    pub prefix: Hash,
    pub archive_certificate: &'a [u8],
    pub geometry_certificate: &'a [u8],
    pub filters: &'a [FilteredStep<'a>],
    pub appends: &'a [Append],
    pub spends: &'a [GlobalSpend],
}

pub struct Recovered {
    pub refreshed: Vec<Option<Witness>>,
    /// Includes false positives. Open locally and check each commitment.
    pub candidates: Vec<Vec<u8>>,
}

// Use only positions already verified by the same transcript. A no-hit
// segment has a valid opening too. The server cannot select the padding.
fn batch(hits: &[(usize,u32,Hash,Hash)], cover: (usize,u32,Hash,Hash), offset: usize) -> [NoteTarget;READS] {
    std::array::from_fn(|j| {
        let (row,leaf,cm,envelope) = hits.get(offset+j).copied().unwrap_or(cover);
        NoteTarget { row, leaf: leaf.into(), cm: Some(cm), envelope: Some(envelope) }
    })
}

impl OnionClient {
    /// Select the number of rounds from public policy before looking at
    /// this segment. A caller must not retry based on local results. Cases
    /// with a bad proof, unsupported record or detection-key change must
    /// never be interpreted as a successful scan with no matches.
    pub fn discover_segment(&self, s: &Segment<'_>, e: Evidence<'_>, secret: &MultiKeyFmdSecret,
                            wallet: &[Witness], rounds: usize) -> Result<Recovered,String> {
        let slots = rounds.checked_mul(READS).filter(|_| rounds > 0).ok_or("invalid public read budget")?;
        let vault = &s.roster.instance;
        verify_read(s.roster, now(), e.archive_certificate, |m| Ok(sync::witness(&s.pin,m)))?;
        let shape = NoteSketch::from_certificate(vault,s.epoch,s.seq,&s.pin,s.records,sync::PATH_WIDTH, |d|
            verify_read(s.roster, now(), e.geometry_certificate, |m| Ok(NoteSketch::witness(d,m))).is_ok())
            .map_err(|_| "uncertified note geometry")?;
        let (hits, refreshed) = advance_filtered(s.old,s.tip,[&e.prefix,&s.pin],[s.old_records,s.records],
            vault,s.epoch,secret,s.books,e.filters,e.appends,e.spends,wallet)
            .map_err(|_| "invalid filter or witness interval")?;
        let first = e.filters.first().ok_or("empty append segment")?;
        let cover = (s.old_records, s.old.next, first.cm, first.envelope);
        let post = |target: String, body: Vec<u8>| -> Result<Vec<u8>,String> {
            let (status,reply) = self.call(&OnionRequest { post:true, target, body })?;
            if status != 200 { return Err("unavailable read quorum".into()); }
            Ok(reply)
        };
        // Complete the whole public network schedule before any secret
        // decryption can change control flow or the timing of a later read.
        let mut pending = Vec::new();
        for offset in (0..slots).step_by(READS) {
            let targets = batch(&hits,cover,offset);
            let (query,read) = NoteRead::ask_from_sketch(&shape,&targets.map(|t| t.row),&crate::cli::fresh_secret()?)
                .map_err(|_| "cannot encode private read")?;
            let reply = post(shape.read_path(s.epoch),query)?;
            let (challenge,fixed) = read.fix(&reply).map_err(|_| "malformed read response")?;
            let cert = post(format!("/sync/probe/{}",s.epoch),challenge.to_vec())?;
            pending.push((fixed,targets,cert,now()));
        }
        let mut candidates = Vec::new();
        for (fixed,targets,cert,at) in pending {
            let rows = fixed.finish(&s.tip.root,&targets, |d|
                verify_read(s.roster,at,&cert, |m| Ok(NoteSketch::witness(d,m))).is_ok())
                .map_err(|_| "unverified note opening")?;
            candidates.extend(rows);
        }
        if hits.len() > slots { return Err("public recovery budget exhausted".into()); }
        candidates.truncate(hits.len());
        Ok(Recovered { refreshed, candidates })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discovery_cover_preserves_row_and_leaf() {
        let cover = (11,25,[1;32],[3;32]);
        let hit = (14,28,[2;32],[4;32]);
        let empty = batch(&[],cover,0);
        assert!(empty.iter().all(|t| t.row == 11 && t.leaf == 25 && t.cm == Some([1;32]) && t.envelope == Some([3;32])));
        let partial = batch(&[hit],cover,0);
        assert_eq!((partial[0].row,partial[0].leaf,partial[0].cm), (14,28,Some([2;32])));
        assert_eq!(partial[0].envelope, Some([4;32]));
        assert!(partial[1..].iter().all(|t| t.row == 11));
        let full = batch(&[hit;READS],cover,0);
        assert!(full.iter().all(|t| t.row == 14 && t.leaf == 28));
        assert!(batch(&[hit;READS],cover,READS).iter().all(|t| t.row == 11));
    }
}
