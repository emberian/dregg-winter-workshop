// SPDX-License-Identifier: AGPL-3.0-or-later
//! The certified batches that a node keeps on its disk, for whoever has to be shown one later: a member that was away, a prover that settles for an
//! operator that is gone, somebody whose exit is still to be claimed, and the holders of accounts when the vault is frozen.
//!
//! `<number>.batch` is a batch as published. Archival nodes keep it. A seat configured for coded retention keeps the two restart checkpoints and their suffix. `<number>.script` makes the state after it from the one before ([`crate::again`]), and stays until nobody begins at so old a state any
//! more ([`super::states`]). A file is there whole or not at all. What is read is checked again like what comes from a peer, so a file that went bad is as one that is missing.
//!
//! `<number>.orders` is what became of the batch's sealed orders ([`super::standing`]), which this node checked when it wrote it. It stays.

use std::cell::Cell;
use std::fs;
use std::path::PathBuf;

use super::Strip;
use super::standing::Course;
use super::states::{numbers, write};
use crate::again::After;
use crate::l1_shown::Shown;
#[cfg(test)]
use crate::l1_shown::Call;
use super::{BinReader, BinWriter, decode_availability, encode_availability, read_op_cert, write_op_cert};
use dsig_solana_wire::bridge_vault::Header;

const MOST: usize = 256 << 20;

pub(super) struct Shelf {
    dir: PathBuf,
    /// There is no script of a batch before this one.
    scripts: Cell<u64>,
    pub(super) mail: std::cell::RefCell<crate::names::LetterIndex>,
}

impl Strip {
    /// But for its script.
    pub(super) fn to_file(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.fixed(&self.header.to_bytes());
        write_op_cert(&mut w, &self.cert);
        w.bytes(&self.data);
        w.bytes(&encode_availability(&self.availability));
        w.fixed(&self.operator_sig);
        w.bytes(&self.after.to_bytes());
        write_op_cert(&mut w, &self.after_cert);
        w.bytes(&serde_json::to_vec(&self.records).expect("records are JSON"));
        w.opt(self.shown.as_ref(), |w, s| w.bytes(&s.to_bytes()));
        w.finish()
    }

    pub(super) fn of_file(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let s = Strip {
            header: Header::from_bytes(&r.fixed()?),
            cert: read_op_cert(&mut r)?,
            data: r.vec(MOST)?,
            availability: decode_availability(r.slice(MOST)?)?,
            operator_sig: r.fixed()?,
            after: After::from_bytes(r.slice(MOST)?)?,
            after_cert: read_op_cert(&mut r)?,
            records: serde_json::from_slice(r.slice(MOST)?).ok()?,
            shown: r.opt(|r| Shown::from_bytes(r.slice(MOST)?))?,
            script: None,
        };
        r.is_empty().then_some(s)
    }
}

impl Shelf {
    pub(super) fn open(dir: PathBuf) -> Result<Self, String> {
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let scripts = Cell::new(numbers(&dir, "script").first().copied().unwrap_or(0));
        Ok(Shelf { dir, scripts, mail: Default::default() })
    }

    fn path(&self, seq: u64, kind: &str) -> PathBuf {
        self.dir.join(format!("{seq}.{kind}"))
    }

    /// Keep a checked batch, with its script when somebody may still need that and it has one.
    pub(super) fn put(&self, s: &Strip, needed: bool) -> Result<(), String> {
        let seq = s.header.seq;
        // Keep the certificate separately. A frozen reader needs neither the batch nor the script.
        if self.path(seq, "zoda").is_file() {
            let mut head = s.header.to_bytes().to_vec();
            super::packed(&mut head, &s.cert);
            write(&self.path(seq, "zcert"), &head)?;
        }
        if let Some(script) = s.script.as_ref().filter(|_| needed && !self.has_script(seq)) {
            write(&self.path(seq, "script"), script)?;
        }
        if self.has(seq) { Ok(()) } else { write(&self.path(seq, "batch"), &s.to_file()) }
    }

    /// If `{seq}.zoda` was repaired after `{seq}.batch` was shelved, restore `{seq}.zcert` from it.
    pub(super) fn ensure_zcert(&self, seq: u64) -> Result<(), String> {
        if !self.path(seq, "zoda").is_file() || crate::da::intact(&self.dir, seq) {
            return Ok(());
        }
        let Some(s) = self.get(seq) else { return Ok(()) };
        let mut head = s.header.to_bytes().to_vec();
        super::packed(&mut head, &s.cert);
        write(&self.path(seq, "zcert"), &head)
    }

    /// The numbers of the batches that are here.
    pub(super) fn numbers(&self) -> Vec<u64> {
        numbers(&self.dir, "batch")
    }

    pub(super) fn has_script(&self, seq: u64) -> bool {
        self.path(seq, "script").exists()
    }

    pub(super) fn has(&self, seq: u64) -> bool {
        self.path(seq, "batch").exists()
    }

    /// Batch `seq`, with its script if that is still here.
    pub(super) fn get(&self, seq: u64) -> Option<Strip> {
        let s = Strip::of_file(&fs::read(self.path(seq, "batch")).ok()?).filter(|s| s.header.seq == seq)?;
        Some(Strip { script: fs::read(self.path(seq, "script")).ok(), ..s })
    }

    pub(super) fn put_course(&self, seq: u64, c: &Course) -> Result<(), String> {
        write(&self.path(seq, "orders"), &serde_json::to_vec(c).map_err(|e| e.to_string())?)
    }

    pub(super) fn course(&self, seq: u64) -> Option<Course> {
        serde_json::from_slice(&fs::read(self.path(seq, "orders")).ok()?).ok()
    }

    pub(super) fn drop_script(&self, seq: u64) {
        let _ = fs::remove_file(self.path(seq, "script"));
    }

    /// Remove all of the batches before `from`.
    pub(super) fn drop_batches(&self, from: u64) {
        for seq in self.numbers().into_iter().filter(|n| *n < from) {
            self.drop_script(seq);
            let _ = fs::remove_file(self.path(seq, "batch"));
        }
    }

    /// Remove the scripts of the batches before `from`. One that stays costs room and nothing else.
    pub(super) fn drop_scripts(&self, from: u64) {
        let compact = std::env::var_os("SOLANA_SQUARED_CODED_RETENTION").is_some_and(|v| v == "1");
        // Revisit the preceding checkpoint's authenticating batch when the window advances.
        for seq in self.scripts.get().saturating_sub(1)..from {
            self.drop_script(seq);
            // The oldest retained state is authenticated by the batch immediately before it.
            // Never compact an archive predating row custody, or a light client's archive.
            if compact && seq + 1 < from && crate::da::intact(&self.dir, seq) {
                let _ = fs::remove_file(self.path(seq, "batch"));
            }
        }
        self.scripts.set(self.scripts.get().max(from));
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use panzk_zkvm::solana_squared::batch::{Availability, publish};
    use panzk_zkvm::solana_squared::operator::Certificate;

    use super::*;

    #[test]
    fn a_batch_is_there_whole_and_its_script_goes_first() {
        let dir = tempfile::tempdir().unwrap();
        let shelf = Shelf::open(dir.path().join("batches")).unwrap();
        let data = b"what a batch did".to_vec();
        let header = Header { seq: 12, ..Header::from_bytes(&[0; dsig_solana_wire::bridge_vault::HEADER_BYTES]) };
        let cert = Certificate { members: vec![[1; 32], [2; 32]], stakes: vec![], signatures: vec![(1, [3; 64])] };
        let availability = Availability::open_under(&[7; 50], &data, &publish(&data).unwrap().1).unwrap();
        let after = After { made: [8; 50], records: [9; 50], whole: None };
        let s = Strip { header, cert: cert.clone(), availability, data, operator_sig: [4; 64], after, after_cert: cert, records: Default::default(), script: Some(vec![5; 100]), shown: Some(Shown { space: 16, opening: vec![6; 9], calls: vec![Call { data: vec![7], signed: vec![([1; 32], [2; 64], vec![3])] }], checks: vec![], steps: vec![] }) };
        shelf.put(&s, false).unwrap();
        assert!(shelf.has(12) && !shelf.has(1) && !shelf.has_script(12));
        // A later copy may have what the first one lacked, and one without it does not take it away.
        shelf.put(&s, true).unwrap();
        shelf.put(&Strip { script: None, ..s.clone() }, true).unwrap();
        let got = shelf.get(12).unwrap();
        assert_eq!((got.to_file(), &got.script), (s.to_file(), &s.script));
        shelf.drop_scripts(12);
        assert!(shelf.has_script(12));
        shelf.drop_scripts(13);
        assert_eq!(shelf.get(12).unwrap().script, None);
        shelf.put(&Strip { header: Header { seq: 11, ..header }, ..s.clone() }, true).unwrap();
        shelf.drop_batches(12);
        assert!(shelf.numbers() == [12] && !shelf.has_script(11));
        // One that is cut short is as one that is missing.
        let path = shelf.path(12, "batch");
        let whole = fs::read(&path).unwrap();
        fs::write(&path, &whole[..whole.len() - 1]).unwrap();
        assert!(shelf.get(12).is_none());
    }

    #[test]
    fn ensure_zcert_restores_certificate_after_zoda_repair() {
        let dir = tempfile::tempdir().unwrap();
        let shelf = Shelf::open(dir.path().join("batches")).unwrap();
        let data = b"public repaired batch".to_vec();
        let (zoda, coded) = publish(&data).unwrap();
        let header = Header { seq: 12, zoda, ..Header::from_bytes(&[0; dsig_solana_wire::bridge_vault::HEADER_BYTES]) };
        let cert = Certificate { members: vec![[1; 32], [2; 32]], stakes: vec![], signatures: vec![(1, [3; 64])] };
        let availability = Availability::open_under(&[7; 50], &data, &coded).unwrap();
        let after = After { made: [8; 50], records: [9; 50], whole: None };
        let s = Strip { header, cert: cert.clone(), availability, data, operator_sig: [4; 64], after, after_cert: cert, records: Default::default(), script: None, shown: None };
        shelf.put(&s, false).unwrap();
        assert!(!shelf.path(12, "zcert").exists());
        crate::da::keep(&shelf.dir, &header, &[], &coded, &[1, 1], 0).unwrap();
        assert!(!crate::da::intact(&shelf.dir, 12));
        shelf.ensure_zcert(12).unwrap();
        assert!(crate::da::intact(&shelf.dir, 12));
    }
}
