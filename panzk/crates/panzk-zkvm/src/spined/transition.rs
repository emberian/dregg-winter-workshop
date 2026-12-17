//! A genesis-selected WPRG application with public per-block advice.
//!
//! A receipt alone can describe a different path from the same genesis.
//! Replay the new block from this node's tip before accepting it, and
//! accept the receipt only if it proves the replayed state and digest
//! ([`Tip::verify`]). The journal stores the accepted inputs and a digest
//! of the receipt. The latest receipt lives in one of two alternating
//! files, synced before the journal frame. Host snapshots can skip old
//! host mutations, but the application always rebuilds its own state from
//! its compact records.

use super::{
    Dec, Digest50, File, MAX_FRAME_BYTES, OP_EXPORT_TRANSITION, OP_SUBMIT_TRANSITION, Path,
    PathBuf, SpineRpcClient, Spined, SpinedError, digest50_framed, err_response, io, ok_response,
    put_bytes, put_u32, put_u64,
};
use crate::word_ivc::{Tip, WordIvc};
use dsig_sheetpan::transition::join::prefix::Cycle;
use std::io::Write;

/// The program a genesis registers: `lanes` applications of `wprg` per
/// block from the constant state `initial`, each application publishing
/// the words at `advice_indices`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitionRegistration {
    pub wprg: Vec<u8>,
    pub lanes: usize,
    pub initial: Vec<u64>,
    pub advice_indices: Vec<usize>,
}

/// The latest accepted receipt and the statement it proves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitionTip {
    pub tip: Tip,
    pub receipt: Vec<u8>,
}

fn read_words(d: &mut Dec<'_>, n: usize) -> Result<Vec<u64>, SpinedError> {
    (0..n).map(|_| d.u64()).collect()
}

fn write_words(bytes: &mut Vec<u8>, words: &[u64]) {
    for &word in words {
        put_u64(bytes, word);
    }
}

impl TransitionRegistration {
    pub(super) fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"WCYC0001");
        put_u32(out, self.initial.len() as u32);
        write_words(out, &self.initial);
        put_u32(out, self.lanes as u32);
        put_u32(out, self.advice_indices.len() as u32);
        for &index in &self.advice_indices {
            put_u32(out, index as u32);
        }
        put_bytes(out, &self.wprg);
    }

    pub(super) fn get(d: &mut Dec<'_>) -> Result<Self, SpinedError> {
        if d.take(8)? != b"WCYC0001" {
            return Err(SpinedError::Malformed("transition registration"));
        }
        let n = d.count(8)?;
        let initial = read_words(d, n)?;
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
        let program = WordIvc::register(&self.wprg, self.lanes, &self.advice_indices)
            .map_err(|e| SpinedError::Genesis(format!("transition registration: {e:?}")))?;
        if self.initial.len() != program.program().state_words() {
            return Err(SpinedError::Genesis(
                "transition registration: initial state has the wrong length".into(),
            ));
        }
        Ok(program)
    }
}

pub(super) struct Stream {
    program: WordIvc,
    cycle: Cycle<'static, 'static>,
    genesis: Tip,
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
    digest50_framed(b"panzk-spined/transition-receipt/v2", &[receipt])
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
    fn current(&self) -> &Tip {
        self.tip.as_ref().map_or(&self.genesis, |t| &t.tip)
    }

    /// The network request ends in a cycle receipt. Its compact journal
    /// representation ends in the digest of the very same bytes.
    fn split<'a>(&self, request: &'a [u8]) -> Result<(&'a [u8], &'a [u8]), SpinedError> {
        let words = self.genesis.state.len() + self.program.arity() * self.program.lanes();
        let mut d = Dec(request);
        let header = d.take(1 + 8 + 8 * words)?;
        Ok((header, d.0))
    }

    /// Replay the block a request header carries from the current tip.
    fn advance(&self, header: &[u8]) -> Result<Tip, SpinedError> {
        let mut d = Dec(header);
        if d.u8()? != OP_SUBMIT_TRANSITION {
            return Err(SpinedError::Malformed("transition opcode"));
        }
        let blocks = d.u64()?;
        let state = read_words(&mut d, self.genesis.state.len())?;
        let prev = self.current();
        if prev.blocks.checked_add(1) != Some(blocks) {
            return Err(SpinedError::Malformed(
                "transition count must extend the current tip",
            ));
        }
        let rows = (0..self.program.lanes())
            .map(|_| read_words(&mut d, self.program.arity()))
            .collect::<Result<Vec<_>, _>>()?;
        d.end()?;
        let next = self
            .program
            .check_block(prev, &rows)
            .map_err(|_| SpinedError::Malformed("unsatisfied transition block"))?;
        if next.state != state {
            return Err(SpinedError::Malformed(
                "transition does not extend local state",
            ));
        }
        Ok(next)
    }

    fn verify(&self, tip: &Tip, receipt: &[u8]) -> Result<(), SpinedError> {
        tip.verify(&self.cycle, receipt)
            .map_err(|_| SpinedError::Malformed("transition proof"))
    }

    pub(super) fn begin_restore(config: TransitionRegistration) -> Result<Self, SpinedError> {
        let program = config.compile()?;
        let cycle = program
            .cycle(config.initial.clone())
            .map_err(|e| SpinedError::Genesis(format!("transition cycle: {e:?}")))?;
        let genesis = Tip::genesis(program.program(), config.initial)
            .map_err(|e| SpinedError::Genesis(format!("transition genesis: {e:?}")))?;
        Ok(Self {
            program,
            cycle,
            genesis,
            tip: None,
            latest_record: Vec::new(),
        })
    }

    pub(super) fn restore_record(&mut self, record: &[u8]) -> Result<(), SpinedError> {
        let (header, hash) = self.split(record)?;
        if hash.len() != super::JOURNAL_TAG_BYTES {
            return Err(SpinedError::Malformed("transition digest"));
        }
        let tip = self.advance(header)?;
        self.tip = Some(TransitionTip {
            tip,
            receipt: Vec::new(),
        });
        self.latest_record.clear();
        self.latest_record.extend_from_slice(record);
        Ok(())
    }

    pub(super) fn finish_restore(&mut self, path: &Path) -> Result<(), SpinedError> {
        if let Some(mut tip) = self.tip.take() {
            let (_, expected) = self.split(&self.latest_record)?;
            let proof = std::fs::read(proof_path(path, tip.tip.blocks))?;
            if digest(&proof) != expected {
                return Err(SpinedError::Malformed("transition receipt checksum"));
            }
            self.verify(&tip.tip, &proof)?;
            tip.receipt = proof;
            self.tip = Some(tip);
        }
        Ok(())
    }

    fn submit(&mut self, node: &Spined, request: &[u8]) -> Result<(), SpinedError> {
        let (header, proof) = self.split(request)?;
        let mut record = header.to_vec();
        record.extend_from_slice(&digest(proof));
        if record == self.latest_record {
            return Ok(());
        }
        let tip = self.advance(header)?;
        self.verify(&tip, proof)?;
        let path = node
            .state
            .lock()
            .map_err(|_| io::Error::other("journal lock"))?
            .path
            .clone();
        persist(&proof_path(&path, tip.blocks), proof)?;
        let mut state = node
            .state
            .lock()
            .map_err(|_| io::Error::other("journal lock"))?;
        state.append(&record)?;
        self.latest_record = record;
        self.tip = Some(TransitionTip {
            tip,
            receipt: proof.to_vec(),
        });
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
            if let Some(TransitionTip { tip, receipt }) = &stream.tip {
                put_u64(&mut out, tip.blocks);
                put_u32(&mut out, tip.state.len() as u32);
                write_words(&mut out, &tip.state);
                write_words(&mut out, &tip.digest);
                out.extend_from_slice(receipt);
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
    /// Submit the receipt after `blocks` blocks, the state it ends in and
    /// the latest block's advice, flattened in lane order. Resending the
    /// latest accepted request is idempotent.
    pub fn submit_transition(
        &mut self,
        blocks: u64,
        end: &[u64],
        advice: &[u64],
        receipt: &[u8],
    ) -> Result<(), SpinedError> {
        let mut request = vec![OP_SUBMIT_TRANSITION];
        put_u64(&mut request, blocks);
        write_words(&mut request, end);
        write_words(&mut request, advice);
        request.extend_from_slice(receipt);
        Dec(&self.call(&request)?).end()
    }

    pub fn export_transition(&mut self) -> Result<Option<TransitionTip>, SpinedError> {
        let payload = self.call(&[OP_EXPORT_TRANSITION])?;
        if payload.is_empty() {
            return Ok(None);
        }
        let mut d = Dec(&payload);
        let blocks = d.u64()?;
        let n = d.count(8)?;
        let state = read_words(&mut d, n)?;
        let digest = read_words(&mut d, 4)?.try_into().expect("four words");
        Ok(Some(TransitionTip {
            tip: Tip {
                blocks,
                state,
                digest,
            },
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

    /// Submission, idempotent retry, restart and export of the two mixer
    /// receipts from [`crate::word_ivc::tests::mixer_history`]:
    /// `cargo test --locked -j4 -p panzk-zkvm --lib -- spined::transition --nocapture`
    /// with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`.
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
            initial: vec![1, 17, 23, 41],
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
        // Opcode, block count and four state words: 41 bytes before the advice.
        let mut request = vec![OP_SUBMIT_TRANSITION];
        put_u64(&mut request, 1);
        write_words(&mut request, &[41, 17, 18, 21]);
        write_words(&mut request, &[1, 2, 3]);
        assert_eq!(node.handle(&request).unwrap()[0], STATUS_ERR);
        assert_eq!(node.journal_head(), before);
        let [(_, first), (end, second)] = crate::word_ivc::tests::mixer_history();
        request.extend_from_slice(first);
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
        put_u64(&mut next, 2);
        write_words(&mut next, &[21, 61, 4, 1]);
        write_words(&mut next, &[4, 5, 6]);
        next.extend_from_slice(second);
        assert_eq!(node.handle(&next).unwrap(), [STATUS_OK]);
        assert_eq!(node.handle(&request).unwrap()[0], STATUS_ERR);
        let head = node.journal_head();
        drop(node);
        let restored = Spined::open(&path).unwrap();
        assert_eq!(restored.journal_head(), head);
        let exported = restored.handle(&[OP_EXPORT_TRANSITION]).unwrap();
        assert_eq!(exported[0], STATUS_OK);
        // Status, block count, state length, four state words, digest.
        let mut statement = vec![STATUS_OK];
        put_u64(&mut statement, 2);
        put_u32(&mut statement, 4);
        write_words(&mut statement, &end.state);
        write_words(&mut statement, &end.digest);
        assert_eq!(&exported[..statement.len()], statement);
        assert_eq!(&exported[statement.len()..], &second[..]);
        drop(restored);
        fs::write(proof_path(&path, 2), b"damaged").unwrap();
        assert!(Spined::open(&path).is_err());
        fs::remove_dir_all(dir).unwrap();
    }
}
