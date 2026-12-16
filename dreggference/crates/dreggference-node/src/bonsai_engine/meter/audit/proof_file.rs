//! Durable DRGAUD01 storage in a trusted private directory. The file has no
//! authority over the payment history. A reader still needs independently
//! authenticated controller pins and the full verifier.
use super::{
    record_header, response_len, sha256, Archive, Digest, ExpectedCall, VrfServerCommitment,
    MAX_GENERATION_STEPS, PROOFS, RECORD_HEADER, STAPLED_REPLAY_MAGIC,
};
use std::{
    fs::{File, OpenOptions},
    io::{Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

fn failure(err: impl std::fmt::Display) -> String {
    format!("proof file: {err}")
}

/// One writer holds an exclusive advisory lock. Each append syncs before
/// returning. Keep this file in a private directory protected from replacement
/// and rollback. Store controller pins separately, never alongside a proof as
/// authority for that proof. Reader memory is bounded by one response.
pub struct ProofFile {
    file: File,
    path: PathBuf,
    limit: usize,
    // Ends of complete records, prefixed with the end of the magic.
    offsets: Vec<u64>,
    missing: Option<Digest>,
}

impl ProofFile {
    fn check_limit(limit: usize) -> Result<(), String> {
        if !(STAPLED_REPLAY_MAGIC.len()..=u32::MAX as usize).contains(&limit) {
            return Err("invalid replay response bound".into());
        }
        Ok(())
    }

    /// Publish a new private, empty archive without replacing a previous run.
    pub fn create(path: &Path, max_response_bytes: usize) -> Result<Self, String> {
        Self::check_limit(max_response_bytes)?;
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut tmp = NamedTempFile::new_in(dir).map_err(failure)?;
        tmp.as_file().try_lock().map_err(failure)?;
        tmp.write_all(PROOFS).map_err(failure)?;
        tmp.as_file().sync_all().map_err(failure)?;
        let file = tmp.persist_noclobber(path).map_err(failure)?;
        File::open(dir)
            .and_then(|d| d.sync_all())
            .map_err(failure)?;
        Ok(Self {
            file,
            path: path.into(),
            limit: max_response_bytes,
            offsets: vec![PROOFS.len() as u64],
            missing: None,
        })
    }

    /// Rebuild only the offset table and check each pinned response digest.
    /// A crash can leave the last pin ahead of its bytes, or one unpinned
    /// record beyond the pins. Neither case authorizes a read or a truncation.
    /// Finish the exact interrupted append before continuing.
    pub fn resume(
        path: &Path,
        max_response_bytes: usize,
        pins: &[ExpectedCall],
    ) -> Result<Self, String> {
        Self::check_limit(max_response_bytes)?;
        if pins.len() > MAX_GENERATION_STEPS {
            return Err("too many proof pins".into());
        }
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .map_err(failure)?;
        file.try_lock().map_err(failure)?;
        let size = file.metadata().map_err(failure)?.len();
        check_magic(&mut file)?;
        let mut offsets = vec![PROOFS.len() as u64];
        let mut end = offsets[0];
        while end < size {
            let index = offsets.len() - 1;
            if index == MAX_GENERATION_STEPS {
                return Err("proof archive exceeds generation limit".into());
            }
            let remaining = size - end;
            if remaining < RECORD_HEADER as u64 {
                break;
            }
            let mut header = [0; RECORD_HEADER];
            file.read_exact(&mut header).map_err(failure)?;
            let len = response_len(&header, max_response_bytes).map_err(|e| {
                let kind = if index == pins.len() {
                    "unpinned tail"
                } else {
                    "pinned record"
                };
                format!("{kind} at step {index}: {e}")
            })?;
            let total = RECORD_HEADER as u64 + len as u64;
            if index == pins.len() {
                if remaining > total {
                    return Err("multiple unpinned proof records".into());
                }
                break;
            }
            if remaining < total {
                break;
            }
            let entry = Archive::read_body(&mut file, header, len)?;
            if sha256(&[&entry.response]) != pins[index].response {
                return Err(format!("proof differs from controller pin {index}"));
            }
            end += total;
            offsets.push(end);
        }
        if pins.len() > offsets.len() {
            return Err("more than one missing pinned proof".into());
        }
        let missing = pins.get(offsets.len() - 1).map(|p| p.response);
        // A previous process may have exited between write and sync.
        file.sync_data().map_err(failure)?;
        Ok(Self {
            file,
            path: path.into(),
            limit: max_response_bytes,
            offsets,
            missing,
        })
    }

    /// The raw archive can go directly to an independent strict verifier.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Append at a zero-based generation index, across all lease changes.
    /// Repeating any completed append compares bytes without writing them.
    /// A partial tail must be a byte-for-byte prefix of the supplied record.
    pub fn append(
        &mut self,
        index: usize,
        nonce: Digest,
        offer: VrfServerCommitment,
        response: &[u8],
    ) -> Result<(), String> {
        if index >= MAX_GENERATION_STEPS
            || index >= self.offsets.len()
            || response.len() > self.limit
            || !response.starts_with(STAPLED_REPLAY_MAGIC)
        {
            return Err("invalid proof index or response".into());
        }
        let start = self.offsets[index];
        let size = self.file.metadata().map_err(failure)?.len();
        let tip = *self.offsets.last().unwrap();
        let next = start == tip;
        let end = start + RECORD_HEADER as u64 + response.len() as u64;
        if size < tip || (next && size > end) || (!next && self.offsets[index + 1] != end) {
            return Err("proof length differs from existing record".into());
        }
        if next && self.missing.is_some_and(|d| d != sha256(&[response])) {
            return Err("retry differs from missing pinned proof".into());
        }
        let header = record_header(nonce, offer, response.len());
        let mut existing = size.min(end) - start;
        self.file.seek(SeekFrom::Start(start)).map_err(failure)?;
        for part in [&header[..], response] {
            let shared = existing.min(part.len() as u64) as usize;
            if shared != 0 {
                compare_prefix(&mut self.file, &part[..shared])?;
            }
            existing -= shared as u64;
            self.file.write_all(&part[shared..]).map_err(failure)?;
        }
        if next {
            self.file.sync_data().map_err(failure)?;
            self.offsets.push(end);
            self.missing = None;
        }
        Ok(())
    }

    /// Stream one record at a time, refusing incomplete or extra bytes.
    /// The tuples are untrusted input for model replay.
    pub fn records(
        &self,
    ) -> Result<
        impl Iterator<Item = Result<(Digest, VrfServerCommitment, Vec<u8>), String>> + '_,
        String,
    > {
        let mut file = File::open(&self.path).map_err(failure)?;
        check_magic(&mut file)?;
        if self.missing.is_some()
            || file.metadata().map_err(failure)?.len() != *self.offsets.last().unwrap()
        {
            return Err("incomplete proof archive, retry the interrupted append".into());
        }
        Ok(self.offsets.windows(2).map(move |pair| {
            let entry = Archive::read_entry(&mut file, self.limit)?;
            if pair[1] - pair[0] != RECORD_HEADER as u64 + entry.response.len() as u64 {
                return Err("proof record length changed".into());
            }
            Ok((entry.nonce, entry.offer, entry.response))
        }))
    }
}

fn check_magic(file: &mut File) -> Result<(), String> {
    let mut magic = [0; PROOFS.len()];
    file.read_exact(&mut magic).map_err(failure)?;
    if &magic != PROOFS {
        return Err("invalid proof archive".into());
    }
    Ok(())
}

fn compare_prefix(file: &mut File, expected: &[u8]) -> Result<(), String> {
    let mut scratch = [0; 8192];
    for chunk in expected.chunks(scratch.len()) {
        file.read_exact(&mut scratch[..chunk.len()])
            .map_err(failure)?;
        if chunk != &scratch[..chunk.len()] {
            return Err("proof retry differs from archived bytes".into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::Terms;
    use super::*;
    use std::fs;

    const LIMIT: usize = 16384;
    const NONCE: Digest = [8; 32];
    const OFFER: VrfServerCommitment = VrfServerCommitment([9; 32]);

    // Storage tests isolate framing and interruption. The audit module
    // exercises model replay with an actual compact response.
    fn proof(byte: u8) -> Vec<u8> {
        let mut bytes = STAPLED_REPLAY_MAGIC.to_vec();
        bytes.resize(LIMIT, byte);
        bytes
    }

    fn pin(tick: u32, bytes: &[u8]) -> ExpectedCall {
        ExpectedCall {
            scope: [5; 32],
            terms: Terms::open_from_seed(&[1; 32], 4, 2, 500, [2; 32], [3; 32]).unwrap(),
            id: u64::from(tick),
            tick,
            request: [4; 48],
            response: sha256(&[bytes]),
            handoff: None,
            slot: 400,
        }
    }

    #[test]
    fn bounded_private_file_reopens_with_exact_wire_and_idempotent_retries() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("responses");
        let mut file = ProofFile::create(&path, LIMIT).unwrap();
        assert!(ProofFile::create(&path, LIMIT).is_err());
        assert!(ProofFile::resume(&path, LIMIT, &[]).is_err());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o077, 0);
        }
        let a = proof(1);
        let b = proof(2);
        let pins = [pin(1, &a), pin(2, &b)];
        assert!(file.append(1, NONCE, OFFER, &a).is_err());
        assert!(file.append(0, NONCE, OFFER, b"not a proof").is_err());
        assert!(file
            .append(0, NONCE, OFFER, &[a.as_slice(), &[0]].concat())
            .is_err());
        assert_eq!(fs::read(&path).unwrap(), PROOFS.as_slice());
        file.append(0, NONCE, OFFER, &a).unwrap();
        file.append(1, NONCE, OFFER, &b).unwrap();
        let mut legacy = Archive::default();
        legacy.push(NONCE, OFFER, a.clone()).unwrap();
        legacy.push(NONCE, OFFER, b.clone()).unwrap();
        let expected = legacy.to_bytes();
        assert_eq!(fs::read(file.path()).unwrap(), expected);
        drop(file);
        assert!(ProofFile::resume(&path, LIMIT - 1, &pins).is_err());
        assert!(ProofFile::resume(&path, LIMIT, &[pins[1], pins[0]]).is_err());
        assert!(ProofFile::resume(&path, LIMIT, &[]).is_err());
        let mut fresh = ProofFile::resume(&path, LIMIT, &pins).unwrap();
        fresh.append(0, NONCE, OFFER, &a).unwrap();
        fresh.append(1, NONCE, OFFER, &b).unwrap();
        assert!(fresh.append(0, NONCE, OFFER, &b).is_err());
        assert!(fresh.append(1, [0; 32], OFFER, &b).is_err());
        assert!(fresh
            .append(1, NONCE, VrfServerCommitment([1; 32]), &b)
            .is_err());
        assert!(fresh.append(1, NONCE, OFFER, &b[..LIMIT - 1]).is_err());
        assert_eq!(fs::read(&path).unwrap(), expected);
        let mut records = fresh.records().unwrap();
        for body in [a, b] {
            let (nonce, offer, response) = records.next().unwrap().unwrap();
            assert_eq!((nonce, offer.0, response), (NONCE, OFFER.0, body));
        }
        assert!(records.next().is_none());
    }

    #[test]
    fn smaller_resume_limit_preserves_an_oversized_unpinned_tail() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("responses");
        let first = proof(1);
        let short = &first[..LIMIT / 2];
        let tail = proof(2);
        let pins = [pin(1, short)];
        let mut file = ProofFile::create(&path, LIMIT).unwrap();
        file.append(0, NONCE, OFFER, short).unwrap();
        file.append(1, NONCE, OFFER, &tail).unwrap();
        drop(file);
        let original = fs::read(&path).unwrap();
        let err = ProofFile::resume(&path, LIMIT / 2, &pins).err().unwrap();
        assert!(err.contains("unpinned tail at step 1"));
        assert_eq!(fs::read(&path).unwrap(), original);
        let mut resumed = ProofFile::resume(&path, LIMIT, &pins).unwrap();
        assert!(resumed.records().is_err());
        assert!(resumed.append(1, NONCE, OFFER, short).is_err());
        resumed.append(1, NONCE, OFFER, &tail).unwrap();
        let mut records = resumed.records().unwrap();
        assert_eq!(records.next().unwrap().unwrap().2, short);
        assert_eq!(records.next().unwrap().unwrap().2, tail);
        assert!(records.next().is_none());
        assert_eq!(fs::read(&path).unwrap(), original);
    }

    #[test]
    fn interrupted_header_and_body_require_an_exact_retry() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("responses");
        let a = proof(1);
        let b = proof(2);
        let pins = [pin(1, &a), pin(2, &b)];
        let mut file = ProofFile::create(&path, LIMIT).unwrap();
        file.append(0, NONCE, OFFER, &a).unwrap();
        file.append(1, NONCE, OFFER, &b).unwrap();
        drop(file);
        let expected = fs::read(&path).unwrap();
        let start = PROOFS.len() + RECORD_HEADER + LIMIT;
        for cut in [
            start,
            start + 1,
            start + RECORD_HEADER - 1,
            start + RECORD_HEADER,
            start + RECORD_HEADER + 1,
            expected.len() - 1,
        ] {
            fs::write(&path, &expected[..cut]).unwrap();
            let mut file = ProofFile::resume(&path, LIMIT, &pins).unwrap();
            assert!(file.records().is_err());
            assert!(file.append(1, NONCE, OFFER, &a).is_err());
            if cut > start {
                assert!(file.append(1, [0; 32], OFFER, &b).is_err());
            }
            assert_eq!(fs::read(&path).unwrap(), &expected[..cut]);
            file.append(1, NONCE, OFFER, &b).unwrap();
            assert_eq!(fs::read(&path).unwrap(), expected);
            assert_eq!(file.records().unwrap().count(), 2);
        }
        // Crash after data reaches disk but before the caller records a pin.
        let mut file = ProofFile::resume(&path, LIMIT, &pins[..1]).unwrap();
        assert!(file.records().is_err());
        assert!(file.append(1, NONCE, OFFER, &a).is_err());
        file.append(1, NONCE, OFFER, &b).unwrap();
        assert_eq!(fs::read(&path).unwrap(), expected);
        drop(file);
        // A durable conflicting byte in an unpinned tail cannot be erased.
        let mut torn = expected[..expected.len() - 1].to_vec();
        *torn.last_mut().unwrap() ^= 1;
        fs::write(&path, &torn).unwrap();
        let mut file = ProofFile::resume(&path, LIMIT, &pins[..1]).unwrap();
        assert!(file.append(1, NONCE, OFFER, &b).is_err());
        assert_eq!(fs::read(&path).unwrap(), torn);
        drop(file);
        fs::write(&path, PROOFS).unwrap();
        assert!(ProofFile::resume(&path, LIMIT, &pins).is_err());
    }
}
