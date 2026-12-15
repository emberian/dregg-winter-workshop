//! A genesis-selected WPRG application with public per-block advice.
//!
//! A cumulative proof alone can describe a different path from the same
//! genesis. Replay the new block from this node's tip before accepting it.
//! The journal stores the accepted inputs and a digest. The latest proof
//! lives in one of two alternating files, synced before the journal frame.
//! Host snapshots can skip old host mutations, but the application always
//! rebuilds its own state from its compact records.

use super::{
    Dec, Digest50, File, MAX_FRAME_BYTES, OP_EXPORT_TRANSITION, OP_SUBMIT_TRANSITION, Path,
    PathBuf, SpineRpcClient, Spined, SpinedError, digest50_framed, err_response, io, ok_response,
    put_bytes, put_u32, put_u64,
};
use crate::word_ivc::WordIvc;
use dsig_sheetpan::transition::State;
use std::io::Write;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitionRegistration {
    pub wprg: Vec<u8>,
    pub lanes: usize,
    pub initial: State,
    pub advice_indices: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitionTip {
    pub steps: u64,
    pub state: State,
    pub receipt: Vec<u8>,
}

fn read_state(d: &mut Dec<'_>) -> Result<State, SpinedError> {
    Ok([d.u64()?, d.u64()?, d.u64()?, d.u64()?])
}

fn write_state(bytes: &mut Vec<u8>, words: State) {
    for word in words {
        put_u64(bytes, word);
    }
}

impl TransitionRegistration {
    pub(super) fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"WIVC0001");
        write_state(out, self.initial);
        put_u32(out, self.lanes as u32);
        put_u32(out, self.advice_indices.len() as u32);
        for &index in &self.advice_indices {
            put_u32(out, index as u32);
        }
        put_bytes(out, &self.wprg);
    }

    pub(super) fn get(d: &mut Dec<'_>) -> Result<Self, SpinedError> {
        if d.take(8)? != b"WIVC0001" {
            return Err(SpinedError::Malformed("transition registration"));
        }
        let initial = read_state(d)?;
        let lanes = d.u32()? as usize;
        let n = d.count(4)?;
        let advice_indices = (0..n)
            .map(|_| d.u32().map(|i| i as usize))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            initial,
            lanes,
            advice_indices,
            wprg: d.bytes()?,
        })
    }

    pub(super) fn compile(&self) -> Result<WordIvc, SpinedError> {
        WordIvc::register(&self.wprg, self.lanes, &self.advice_indices)
            .map_err(|e| SpinedError::Genesis(format!("transition registration: {e:?}")))
    }
}

pub(super) struct Stream {
    program: WordIvc,
    initial: State,
    arity: usize,
    tip: Option<TransitionTip>,
    latest_record: Vec<u8>,
}

fn proof_path(path: &Path, generation: u64) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(if generation.is_multiple_of(2) {
        ".ivc.0"
    } else {
        ".ivc.1"
    });
    name.into()
}

pub(super) fn check_empty_paths(journal: &Path) -> io::Result<()> {
    for generation in 0..2 {
        let slot = proof_path(journal, generation);
        if slot.try_exists()? {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                slot.display().to_string(),
            ));
        }
    }
    Ok(())
}

fn digest(receipt: &[u8]) -> Digest50 {
    digest50_framed(b"panzk-spined/transition-receipt/v1", &[receipt])
}

fn persist(path: &Path, receipt: &[u8]) -> io::Result<()> {
    let tmp = path.with_added_extension(format!("{}.tmp", std::process::id()));
    let mut file = File::create_new(&tmp)?;
    let result = (|| {
        file.write_all(receipt)?;
        file.sync_all()?;
        drop(file);
        std::fs::rename(&tmp, path)?;
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        File::open(parent)?.sync_all()
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(tmp);
    }
    result
}

impl Stream {
    fn generation(&self, steps: u64) -> u64 {
        steps / self.program.relation().ports().lanes as u64
    }

    /// The network request ends in an SSP1 proof. Its compact journal
    /// representation ends in the digest of the very same bytes.
    fn split<'a>(&self, request: &'a [u8]) -> Result<(&'a [u8], &'a [u8]), SpinedError> {
        let words = self.arity * self.program.relation().ports().lanes;
        let mut d = Dec(request);
        let header = d.take(1 + 8 + 32 + 8 * words)?;
        Ok((header, d.0))
    }

    fn advance(&self, header: &[u8]) -> Result<TransitionTip, SpinedError> {
        let mut d = Dec(header);
        if d.u8()? != OP_SUBMIT_TRANSITION {
            return Err(SpinedError::Malformed("transition opcode"));
        }
        let steps = d.u64()?;
        let state = read_state(&mut d)?;
        let k = self.program.relation().ports().lanes;
        let (prev, count) = self
            .tip
            .as_ref()
            .map_or((self.initial, 0), |t| (t.state, t.steps));
        if count.checked_add(k as u64) != Some(steps) {
            return Err(SpinedError::Malformed(
                "transition count must extend the current tip",
            ));
        }
        let mut rows = Vec::with_capacity(k);
        for _ in 0..k {
            rows.push(
                (0..self.arity)
                    .map(|_| d.u64())
                    .collect::<Result<Vec<_>, _>>()?,
            );
        }
        d.end()?;
        let end = self
            .program
            .check_block(prev, &rows)
            .map_err(|_| SpinedError::Malformed("unsatisfied transition block"))?;
        if end != state {
            return Err(SpinedError::Malformed(
                "transition does not extend local state",
            ));
        }
        Ok(TransitionTip {
            steps,
            state,
            receipt: Vec::new(),
        })
    }

    fn verify(&self, tip: &TransitionTip, receipt: &[u8]) -> Result<(), SpinedError> {
        self.program
            .relation()
            .verify(receipt, self.initial, tip.steps, tip.state)
            .map(|_| ())
            .map_err(|_| SpinedError::Malformed("transition proof"))
    }

    pub(super) fn restore(
        path: &Path,
        registration: Option<TransitionRegistration>,
        frames: &[&[u8]],
    ) -> Result<Option<Self>, SpinedError> {
        let mut records = frames
            .iter()
            .copied()
            .filter(|f| f.first() == Some(&OP_SUBMIT_TRANSITION));
        let Some(config) = registration else {
            if records.next().is_some() {
                return Err(SpinedError::Malformed("missing transition registration"));
            }
            return Ok(None);
        };
        let mut stream = Self {
            program: config.compile()?,
            initial: config.initial,
            arity: config.advice_indices.len(),
            tip: None,
            latest_record: Vec::new(),
        };
        let mut expected = None;
        for record in records {
            let (header, hash) = stream.split(record)?;
            let hash: Digest50 = hash
                .try_into()
                .map_err(|_| SpinedError::Malformed("transition digest"))?;
            stream.tip = Some(stream.advance(header)?);
            expected = Some(hash);
            stream.latest_record = record.to_vec();
        }
        if let Some(hash) = expected {
            let mut tip = stream.tip.take().expect("nonempty transition log");
            let proof = std::fs::read(proof_path(path, stream.generation(tip.steps)))?;
            if digest(&proof) != hash {
                return Err(SpinedError::Malformed("transition receipt checksum"));
            }
            stream.verify(&tip, &proof)?;
            tip.receipt = proof;
            stream.tip = Some(tip);
        }
        Ok(Some(stream))
    }

    fn submit(&mut self, node: &Spined, request: &[u8]) -> Result<(), SpinedError> {
        let (header, proof) = self.split(request)?;
        let mut record = header.to_vec();
        record.extend_from_slice(&digest(proof));
        if record == self.latest_record {
            return Ok(());
        }
        let mut tip = self.advance(header)?;
        self.verify(&tip, proof)?;
        let path = node
            .state
            .lock()
            .map_err(|_| io::Error::other("journal lock"))?
            .path
            .clone();
        persist(&proof_path(&path, self.generation(tip.steps)), proof)?;
        tip.receipt = proof.to_vec();
        let mut state = node
            .state
            .lock()
            .map_err(|_| io::Error::other("journal lock"))?;
        state.append(&record)?;
        self.latest_record = record;
        self.tip = Some(tip);
        Ok(())
    }
}

impl Spined {
    pub(super) fn handle_transition(&self, request: &[u8]) -> io::Result<Vec<u8>> {
        if request.len() > MAX_FRAME_BYTES {
            return Ok(err_response("transition request exceeds frame limit"));
        }
        // Serialize this application independently of the main host lock.
        let mut guard = self
            .transition
            .lock()
            .map_err(|_| io::Error::other("transition lock"))?;
        let Some(stream) = guard.as_mut() else {
            return Ok(err_response("no transition registered"));
        };
        if request == [OP_EXPORT_TRANSITION] {
            let mut out = Vec::new();
            if let Some(tip) = &stream.tip {
                put_u64(&mut out, tip.steps);
                write_state(&mut out, tip.state);
                out.extend_from_slice(&tip.receipt);
            }
            return Ok(ok_response(out));
        }
        match stream.submit(self, request) {
            Ok(()) => Ok(ok_response(Vec::new())),
            Err(SpinedError::Io(e)) => Err(e),
            Err(e) => Ok(err_response(&e.to_string())),
        }
    }
}

impl SpineRpcClient {
    /// Advice is public, flattened in lane order. Resending the latest
    /// accepted request is idempotent.
    pub fn submit_transition(
        &mut self,
        steps: u64,
        end: State,
        advice: &[u64],
        receipt: &[u8],
    ) -> Result<(), SpinedError> {
        let mut request = vec![OP_SUBMIT_TRANSITION];
        put_u64(&mut request, steps);
        write_state(&mut request, end);
        for &word in advice {
            put_u64(&mut request, word);
        }
        request.extend_from_slice(receipt);
        Dec(&self.call(&request)?).end()
    }

    pub fn export_transition(&mut self) -> Result<Option<TransitionTip>, SpinedError> {
        let payload = self.call(&[OP_EXPORT_TRANSITION])?;
        if payload.is_empty() {
            return Ok(None);
        }
        let mut d = Dec(&payload);
        Ok(Some(TransitionTip {
            steps: d.u64()?,
            state: read_state(&mut d)?,
            receipt: d.0.to_vec(),
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spined::{STATUS_ERR, STATUS_OK, SpinedGenesis};
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn transition_tip_replays_across_snapshot_and_retry() {
        let dir = std::env::temp_dir().join(format!(
            "spined-word-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("app");
        let mut genesis = SpinedGenesis::new([0x53; 32], 10);
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        genesis.transition = Some(TransitionRegistration {
            wprg: include_bytes!(
                "../../../../../dsig-v2/crates/dsig-sheetpan/descriptors/transition_mixer.wprg"
            )
            .to_vec(),
            initial: [1, 17, 23, 41],
            lanes: 3,
            advice_indices: vec![8],
        });
        assert_eq!(
            SpinedGenesis::from_bytes(&genesis.to_bytes()).unwrap(),
            genesis
        );
        Spined::create(&path, &genesis).unwrap();
        let node = Spined::open(&path).unwrap();
        assert_eq!(node.handle(&[OP_EXPORT_TRANSITION]).unwrap(), [STATUS_OK]);
        let before = node.journal_head();
        let mut request = vec![OP_SUBMIT_TRANSITION];
        put_u64(&mut request, 3);
        write_state(&mut request, [41, 17, 18, 21]);
        for n in 1..=3 {
            put_u64(&mut request, n);
        }
        assert_eq!(node.handle(&request).unwrap()[0], STATUS_ERR);
        assert_eq!(node.journal_head(), before);
        // An externally produced fixture exercises the expensive verified
        // publication path without duplicating the full recursive prover.
        if let Some(root) = std::env::var_os("DWW_SPINED_MIXER_DIR") {
            let root = Path::new(&root);
            request.extend_from_slice(&fs::read(root.join("3-0.ssp")).unwrap());
            let mut wrong = request.clone();
            wrong[41] ^= 1;
            assert_eq!(node.handle(&wrong).unwrap()[0], STATUS_ERR);
            assert_eq!(node.journal_head(), before);
            assert_eq!(node.handle(&request).unwrap(), [STATUS_OK]);
            let accepted = node.journal_head();
            assert_eq!(accepted.1, before.1 + 1);
            assert_eq!(node.handle(&request).unwrap(), [STATUS_OK]);
            assert_eq!(node.journal_head(), accepted);
            node.checkpoint().unwrap();
            drop(node);

            // Simulate a crash after installing the inactive file but
            // before the next journal append. Last committed tip must win.
            fs::write(proof_path(&path, 2), b"uncommitted").unwrap();
            let node = Spined::open(&path).unwrap();
            assert_eq!(node.journal_head(), accepted);
            assert_eq!(node.handle(&request).unwrap(), [STATUS_OK]);
            let mut next = vec![OP_SUBMIT_TRANSITION];
            put_u64(&mut next, 6);
            write_state(&mut next, [21, 61, 4, 1]);
            for n in 4..=6 {
                put_u64(&mut next, n);
            }
            let proof = fs::read(root.join("3-1.ssp")).unwrap();
            next.extend_from_slice(&proof);
            assert_eq!(node.handle(&next).unwrap(), [STATUS_OK]);
            assert_eq!(node.handle(&request).unwrap()[0], STATUS_ERR);
            let head = node.journal_head();
            drop(node);
            let restored = Spined::open(&path).unwrap();
            assert_eq!(restored.journal_head(), head);
            let exported = restored.handle(&[OP_EXPORT_TRANSITION]).unwrap();
            assert_eq!(exported[0], STATUS_OK);
            assert_eq!(&exported[41..], proof);
            drop(restored);
            fs::write(proof_path(&path, 2), b"damaged").unwrap();
            assert!(Spined::open(&path).is_err());
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
