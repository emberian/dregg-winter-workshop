// SPDX-License-Identifier: AGPL-3.0-or-later
//! The certified batches that a node keeps on its disk, for whoever has to be shown one later: a member that was away, a prover that settles for an
//! operator that is gone, somebody whose exit is still to be claimed, and the holders of accounts when the vault is frozen.
//!
//! `<number>.batch` is a batch as it was published, and stays. `<number>.state` is the state after it, and stays until L1 has settled a later one. A file is
//! there whole or not at all. What is read is checked again like what comes from a peer, so a file that went bad is as one that is missing.
//!
//! `<number>.orders` is what became of the batch's sealed orders ([`super::standing`]), which this node checked when it wrote it. It stays.

use std::fs::{self, File};
use std::io::Write as _;
use std::path::{Path, PathBuf};

use super::Strip;
use super::standing::Course;
use crate::l1_shown::Shown;
#[cfg(test)]
use crate::l1_shown::Call;
use super::{BinReader, BinWriter, decode_availability, encode_availability, read_op_cert, write_op_cert};
use dsig_solana_wire::bridge_vault::Header;

const MOST: usize = 256 << 20;

pub(super) struct Shelf {
    dir: PathBuf,
}

impl Strip {
    fn to_file(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.fixed(&self.header.to_bytes());
        write_op_cert(&mut w, &self.cert);
        w.bytes(&self.data);
        w.bytes(&encode_availability(&self.availability));
        w.fixed(&self.operator_sig);
        w.opt(self.shown.as_ref(), |w, s| w.bytes(&s.to_bytes()));
        w.finish()
    }

    fn of_file(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let s = Strip {
            header: Header::from_bytes(&r.fixed()?),
            cert: read_op_cert(&mut r)?,
            data: r.vec(MOST)?,
            availability: decode_availability(r.slice(MOST)?)?,
            operator_sig: r.fixed()?,
            shown: r.opt(|r| Shown::from_bytes(r.slice(MOST)?))?,
            state: None,
        };
        r.is_empty().then_some(s)
    }
}

impl Shelf {
    pub(super) fn open(dir: PathBuf) -> Result<Self, String> {
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        Ok(Shelf { dir })
    }

    fn path(&self, seq: u64, kind: &str) -> PathBuf {
        self.dir.join(format!("{seq}.{kind}"))
    }

    fn write(&self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        let new = path.with_extension("new");
        let put = || {
            let mut f = File::create(&new)?;
            f.write_all(bytes)?;
            f.sync_all()?;
            fs::rename(&new, path)?;
            File::open(&self.dir)?.sync_all()
        };
        put().map_err(|e: std::io::Error| format!("{}: {e}", path.display()))
    }

    /// Keep a checked batch, with its state when it has one.
    pub(super) fn put(&self, s: &Strip) -> Result<(), String> {
        let seq = s.header.seq;
        if let Some(state) = s.state.as_ref().filter(|_| !self.path(seq, "state").exists()) {
            self.write(&self.path(seq, "state"), state)?;
        }
        if self.has(seq) { Ok(()) } else { self.write(&self.path(seq, "batch"), &s.to_file()) }
    }

    pub(super) fn has(&self, seq: u64) -> bool {
        self.path(seq, "batch").exists()
    }

    /// Batch `seq`, with the state after it if that is still here.
    pub(super) fn get(&self, seq: u64) -> Option<Strip> {
        let s = Strip::of_file(&fs::read(self.path(seq, "batch")).ok()?).filter(|s| s.header.seq == seq)?;
        Some(Strip { state: fs::read(self.path(seq, "state")).ok(), ..s })
    }

    pub(super) fn put_course(&self, seq: u64, c: &Course) -> Result<(), String> {
        self.write(&self.path(seq, "orders"), &serde_json::to_vec(c).map_err(|e| e.to_string())?)
    }

    pub(super) fn course(&self, seq: u64) -> Option<Course> {
        serde_json::from_slice(&fs::read(self.path(seq, "orders")).ok()?).ok()
    }

    /// The numbers of the states that are here, in order.
    pub(super) fn states(&self) -> Vec<u64> {
        let of = |f: fs::DirEntry| f.file_name().to_str()?.strip_suffix(".state")?.parse().ok();
        let mut all: Vec<u64> = fs::read_dir(&self.dir).into_iter().flatten().flatten().filter_map(of).collect();
        all.sort_unstable();
        all
    }

    /// Remove the state after batch `seq`. One that stays costs room and nothing else.
    pub(super) fn drop_state(&self, seq: u64) {
        let _ = fs::remove_file(self.path(seq, "state"));
    }

    /// Remove a batch that turned out bad, so that a good one can be had for it.
    pub(super) fn discard(&self, seq: u64) {
        self.drop_state(seq);
        let _ = fs::remove_file(self.path(seq, "batch"));
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use panzk_zkvm::solana_squared::batch::{Availability, publish};
    use panzk_zkvm::solana_squared::operator::Certificate;

    use super::*;

    #[test]
    fn a_batch_is_there_whole_and_its_state_goes_first() {
        let dir = tempfile::tempdir().unwrap();
        let shelf = Shelf::open(dir.path().join("batches")).unwrap();
        let data = b"what a batch did".to_vec();
        let header = Header { seq: 12, ..Header::from_bytes(&[0; dsig_solana_wire::bridge_vault::HEADER_BYTES]) };
        let cert = Certificate { members: vec![[1; 32], [2; 32]], signatures: vec![(1, [3; 64])] };
        let availability = Availability::open_under(&[7; 50], &data, &publish(&data).unwrap().1).unwrap();
        let s = Strip { header, cert, availability, data, operator_sig: [4; 64], state: Some(vec![5; 100]), shown: Some(Shown { space: 16, opening: vec![6; 9], calls: vec![Call { data: vec![7], signed: vec![([1; 32], [2; 64], vec![3])] }], checks: vec![], children: vec![] }) };
        shelf.put(&s).unwrap();
        // Another copy without the state does not take it away.
        shelf.put(&Strip { state: None, ..s.clone() }).unwrap();
        let got = shelf.get(12).unwrap();
        assert_eq!((got.to_file(), &got.state), (s.to_file(), &s.state));
        assert_eq!((shelf.states(), shelf.has(12), shelf.has(1)), (vec![12], true, false));
        shelf.drop_state(12);
        assert_eq!((shelf.states(), shelf.get(12).unwrap().state), (vec![], None));
        // One that is cut short is as one that is missing.
        let path = shelf.path(12, "batch");
        let whole = fs::read(&path).unwrap();
        fs::write(&path, &whole[..whole.len() - 1]).unwrap();
        assert!(shelf.get(12).is_none());
        shelf.discard(12);
        assert!(!shelf.has(12));
    }
}
