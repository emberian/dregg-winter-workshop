// SPDX-License-Identifier: AGPL-3.0-or-later
//! The write-ahead log of a sequencer or a member of the committee.
//!
//! A promise, a vote, a release of ticket keys or a signature is on the disk before it is sent, so a node that starts again never contradicts what it said. What a
//! crash left of a record at the end is cut off; damage before the end is an error. One process at a time has the log.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use dsig_solana_wire::bridge_vault::HEADER_BYTES;
use dsig_solana_wire::samasika::{PRECONF_BYTES, Preconf};
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::{Phase, StandSnapshot};

const FRAME_MAGIC: [u8; 4] = *b"SSQW";
const WAL_FILENAME: &str = "node.wal";
/// Frame header: 4B magic + 4B payload len + 8B monotonic seq + 8B BLAKE3-64 checksum = 24 bytes.
const FRAME_HEADER_BYTES: usize = 24;
/// Upper bound on one WAL frame payload (64 MiB).
const MAX_FRAME_PAYLOAD: usize = 64 << 20;

#[derive(Debug, thiserror::Error)]
pub enum WalError {
    #[error("wal I/O error at {path}: {source}")]
    Io { path: PathBuf, source: std::io::Error },
    #[error("corrupt wal frame at byte offset {offset}: {reason}")]
    Corrupt { offset: u64, reason: String },
    #[error("{0}: another process of this node has the log")]
    Held(PathBuf),
    #[error("wal frame payload too large ({0} bytes)")]
    TooLarge(usize),
}

/// What is in the log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WalRecord {
    /// Sequencer pre-confirmation promise for `(instance, seq)` (`Preconf`), persisted before returning/broadcasting.
    SequencerPreconf {
        instance: [u8; 32],
        slot: u64,
        seq: u64,
        digest: [u8; 32],
        signature: [u8; 64],
        value_at_risk: u64,
        promised: bool,
    },
    /// Sequencer blind-batch proposal for `(seq, round)`.
    SequencerProposal {
        lane_bytes: [u8; 49],
        blind_root: Digest,
        batch_wire: Vec<u8>,
    },
    /// Sequencer L1 settlement confirmation for `seq`, releasing `released_var` from `economics::Desk`.
    SequencerSettled {
        seq: u64,
        post_state: Digest,
        released_var: u64,
    },
    /// Committee member Tendermint ballot (`Prevote` or `Precommit`) + updated `StandSnapshot`, persisted before signing/sending.
    CommitteeBallot {
        seq: u64,
        round: u8,
        phase: Phase,
        batch_root: Digest,
        stand: StandSnapshot,
        vote_wire: Vec<u8>,
        /// Of a precommit where there are many producers: the batch and the prevotes for it (`core::Proposal::to_bytes`). A member that is locked on a batch
        /// has to be able to show it to whoever proposes another.
        locked_on: Option<Vec<u8>>,
    },
    /// Committee member `pqtr-sched` cover seed release for a quorum-locked batch, persisted before puncturing/sending.
    CommitteeRelease {
        seq: u64,
        round: u8,
        batch_root: Digest,
        stand: StandSnapshot,
        release_wire: Option<Vec<u8>>,
        /// Its keys of slot encryption: `slots::encode_slot_keys`.
        slot_key: Option<Vec<u8>>,
    },
    /// Committee member Ed25519 signature on a verified L1 settlement `Header`.
    CommitteeHeaderSig {
        seq: u64,
        header_bytes: [u8; HEADER_BYTES],
        signature: [u8; 64],
    },
    /// Periodic step-ledger checkpoint for fast `O(1)` restart + WAL tail replay.
    LedgerCheckpoint {
        seq: u64,
        inbox: u64,
        inbox_chain: [u8; 32],
        ledger_snapshot: Vec<u8>,
    },
    /// A promise of the operator that a watchtower was shown: the first of its number, or one that conflicts with it.
    WatchtowerPreconf {
        preconf: Preconf,
        signature: [u8; 64],
    },
}

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    put_u32(out, b.len() as u32);
    out.extend_from_slice(b);
}

fn put_stand(out: &mut Vec<u8>, s: &StandSnapshot) {
    put_u32(out, s.prevoted.len() as u32);
    for &r in &s.prevoted {
        out.push(r);
    }
    put_u32(out, s.precommitted.len() as u32);
    for &r in &s.precommitted {
        out.push(r);
    }
    match &s.locked {
        None => out.push(0),
        Some((r, d)) => {
            out.push(1);
            out.push(*r);
            out.extend_from_slice(d);
        }
    }
    out.push(u8::from(s.released));
}

fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
    let (head, tail) = b.split_first_chunk::<N>()?;
    *b = tail;
    Some(*head)
}

fn take_u8(b: &mut &[u8]) -> Option<u8> {
    Some(take::<1>(b)?[0])
}

fn take_u32(b: &mut &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(take::<4>(b)?))
}

fn take_u64(b: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take::<8>(b)?))
}

fn take_vec(b: &mut &[u8]) -> Option<Vec<u8>> {
    let len = take_u32(b)? as usize;
    let (chunk, rest) = b.split_at_checked(len)?;
    *b = rest;
    Some(chunk.to_vec())
}

fn take_stand(b: &mut &[u8]) -> Option<StandSnapshot> {
    let n_pre = take_u32(b)? as usize;
    if n_pre > 256 {
        return None;
    }
    let mut prevoted = BTreeSet::new();
    for _ in 0..n_pre {
        prevoted.insert(take_u8(b)?);
    }
    let n_com = take_u32(b)? as usize;
    if n_com > 256 {
        return None;
    }
    let mut precommitted = BTreeSet::new();
    for _ in 0..n_com {
        precommitted.insert(take_u8(b)?);
    }
    let locked = match take_u8(b)? {
        0 => None,
        1 => Some((take_u8(b)?, take::<50>(b)?)),
        _ => return None,
    };
    let released = match take_u8(b)? {
        0 => false,
        1 => true,
        _ => return None,
    };
    Some(StandSnapshot { prevoted, precommitted, locked, released })
}

impl WalRecord {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            WalRecord::SequencerPreconf { instance, slot, seq, digest, signature, value_at_risk, promised } => {
                out.push(1);
                out.extend_from_slice(instance);
                put_u64(&mut out, *slot);
                put_u64(&mut out, *seq);
                out.extend_from_slice(digest);
                out.extend_from_slice(signature);
                put_u64(&mut out, *value_at_risk);
                out.push(u8::from(*promised));
            }
            WalRecord::SequencerProposal { lane_bytes, blind_root, batch_wire } => {
                out.push(2);
                out.extend_from_slice(lane_bytes);
                out.extend_from_slice(blind_root);
                put_bytes(&mut out, batch_wire);
            }
            WalRecord::SequencerSettled { seq, post_state, released_var } => {
                out.push(3);
                put_u64(&mut out, *seq);
                out.extend_from_slice(post_state);
                put_u64(&mut out, *released_var);
            }
            WalRecord::CommitteeBallot { seq, round, phase, batch_root, stand, vote_wire, locked_on } => {
                out.push(4);
                put_u64(&mut out, *seq);
                out.push(*round);
                out.push(*phase as u8);
                out.extend_from_slice(batch_root);
                put_stand(&mut out, stand);
                put_bytes(&mut out, vote_wire);
                put_bytes(&mut out, locked_on.as_deref().unwrap_or(&[]));
            }
            WalRecord::CommitteeRelease { seq, round, batch_root, stand, release_wire, slot_key } => {
                out.push(5);
                put_u64(&mut out, *seq);
                out.push(*round);
                out.extend_from_slice(batch_root);
                put_stand(&mut out, stand);
                for wire in [release_wire, slot_key] {
                    match wire {
                        None => out.push(0),
                        Some(w) => {
                            out.push(1);
                            put_bytes(&mut out, w);
                        }
                    }
                }
            }
            WalRecord::CommitteeHeaderSig { seq, header_bytes, signature } => {
                out.push(6);
                put_u64(&mut out, *seq);
                out.extend_from_slice(header_bytes);
                out.extend_from_slice(signature);
            }
            WalRecord::LedgerCheckpoint { seq, inbox, inbox_chain, ledger_snapshot } => {
                out.push(7);
                put_u64(&mut out, *seq);
                put_u64(&mut out, *inbox);
                out.extend_from_slice(inbox_chain);
                put_bytes(&mut out, ledger_snapshot);
            }
            WalRecord::WatchtowerPreconf { preconf, signature } => {
                out.push(8);
                out.extend_from_slice(&preconf.to_bytes());
                out.extend_from_slice(signature);
            }
        }
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let tag = take_u8(&mut b)?;
        let rec = match tag {
            1 => {
                let instance = take::<32>(&mut b)?;
                let slot = take_u64(&mut b)?;
                let seq = take_u64(&mut b)?;
                let digest = take::<32>(&mut b)?;
                let signature = take::<64>(&mut b)?;
                let value_at_risk = take_u64(&mut b)?;
                let promised = match take_u8(&mut b)? {
                    0 => false,
                    1 => true,
                    _ => return None,
                };
                WalRecord::SequencerPreconf { instance, slot, seq, digest, signature, value_at_risk, promised }
            }
            2 => {
                let lane_bytes = take::<49>(&mut b)?;
                let blind_root = take::<50>(&mut b)?;
                let batch_wire = take_vec(&mut b)?;
                WalRecord::SequencerProposal { lane_bytes, blind_root, batch_wire }
            }
            3 => {
                let seq = take_u64(&mut b)?;
                let post_state = take::<50>(&mut b)?;
                let released_var = take_u64(&mut b)?;
                WalRecord::SequencerSettled { seq, post_state, released_var }
            }
            4 => {
                let seq = take_u64(&mut b)?;
                let round = take_u8(&mut b)?;
                let phase = match take_u8(&mut b)? {
                    0 => Phase::Prevote,
                    1 => Phase::Precommit,
                    _ => return None,
                };
                let batch_root = take::<50>(&mut b)?;
                let stand = take_stand(&mut b)?;
                let vote_wire = take_vec(&mut b)?;
                let locked_on = Some(take_vec(&mut b)?).filter(|p| !p.is_empty());
                WalRecord::CommitteeBallot { seq, round, phase, batch_root, stand, vote_wire, locked_on }
            }
            5 => {
                let seq = take_u64(&mut b)?;
                let round = take_u8(&mut b)?;
                let batch_root = take::<50>(&mut b)?;
                let stand = take_stand(&mut b)?;
                let mut wire = || match take_u8(&mut b)? {
                    0 => Some(None),
                    1 => Some(Some(take_vec(&mut b)?)),
                    _ => None,
                };
                let (release_wire, slot_key) = (wire()?, wire()?);
                WalRecord::CommitteeRelease { seq, round, batch_root, stand, release_wire, slot_key }
            }
            6 => {
                let seq = take_u64(&mut b)?;
                let header_bytes = take::<HEADER_BYTES>(&mut b)?;
                let signature = take::<64>(&mut b)?;
                WalRecord::CommitteeHeaderSig { seq, header_bytes, signature }
            }
            7 => {
                let seq = take_u64(&mut b)?;
                let inbox = take_u64(&mut b)?;
                let inbox_chain = take::<32>(&mut b)?;
                let ledger_snapshot = take_vec(&mut b)?;
                WalRecord::LedgerCheckpoint { seq, inbox, inbox_chain, ledger_snapshot }
            }
            8 => WalRecord::WatchtowerPreconf { preconf: Preconf::from_bytes(&take::<PRECONF_BYTES>(&mut b)?)?, signature: take::<64>(&mut b)? },
            _ => return None,
        };
        b.is_empty().then_some(rec)
    }
}

fn frame_checksum(seq: u64, payload: &[u8]) -> [u8; 8] {
    let mut h = blake3::Hasher::new();
    h.update(b"solana-squared.wal.frame/v1");
    h.update(&seq.to_le_bytes());
    h.update(&(payload.len() as u32).to_le_bytes());
    h.update(payload);
    let digest = h.finalize();
    digest.as_bytes()[..8].try_into().expect("8 bytes")
}

fn sync_dir(dir: &Path) -> Result<(), WalError> {
    #[cfg(unix)]
    {
        let f = File::open(dir).map_err(|source| WalError::Io { path: dir.to_path_buf(), source })?;
        f.sync_all().map_err(|source| WalError::Io { path: dir.to_path_buf(), source })?;
    }
    Ok(())
}

/// Recorded pre-confirmation recovered from the Sequencer's WAL.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedPreconf {
    pub preconf: Preconf,
    pub signature: [u8; 64],
    pub value_at_risk: u64,
    pub promised: bool,
}

/// What a member gave out for a number's locked batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Released {
    pub round: u8,
    pub root: Digest,
    pub release: Option<Vec<u8>>,
    pub slot_key: Option<Vec<u8>>,
}

/// What the records of a log say together.
#[derive(Clone, Debug, Default)]
pub struct ReplayState {
    pub sequencer_preconfs: BTreeMap<u64, RecordedPreconf>,
    pub sequencer_proposals: BTreeMap<(u64, u8), (Digest, Vec<u8>)>,
    pub sequencer_settled: BTreeMap<u64, (Digest, u64)>,
    pub active_promised_var: u128,
    pub committee_stands: BTreeMap<u64, StandSnapshot>,
    pub committee_votes: BTreeMap<(u64, u8, Phase), (Digest, Vec<u8>)>,
    /// The last batch it precommitted, with its number, where there are many producers.
    pub committee_locked_on: Option<(u64, Vec<u8>)>,
    pub committee_releases: BTreeMap<u64, Released>,
    pub committee_header_sigs: BTreeMap<u64, ([u8; HEADER_BYTES], [u8; 64])>,
    pub latest_checkpoint: Option<(u64, u64, [u8; 32], Vec<u8>)>,
    /// What a watchtower was shown, in that order.
    pub watchtower_preconfs: Vec<(Preconf, [u8; 64])>,
}

impl ReplayState {
    pub fn from_records(records: &[WalRecord]) -> Self {
        let mut st = ReplayState::default();
        for r in records {
            st.apply(r);
        }
        st
    }

    pub fn apply(&mut self, r: &WalRecord) {
        match r {
            WalRecord::SequencerPreconf { instance, slot, seq, digest, signature, value_at_risk, promised } => {
                let is_new = !self.sequencer_preconfs.contains_key(seq);
                self.sequencer_preconfs.insert(
                    *seq,
                    RecordedPreconf {
                        preconf: Preconf { instance: *instance, slot: *slot, seq: *seq, digest: *digest },
                        signature: *signature,
                        value_at_risk: *value_at_risk,
                        promised: *promised,
                    },
                );
                if is_new && *promised && !self.sequencer_settled.contains_key(seq) {
                    self.active_promised_var = self.active_promised_var.saturating_add(u128::from(*value_at_risk));
                }
            }
            WalRecord::SequencerProposal { lane_bytes, blind_root, batch_wire } => {
                let seq = u64::from_le_bytes(lane_bytes[40..48].try_into().expect("8 bytes"));
                let round = lane_bytes[48];
                self.sequencer_proposals.insert((seq, round), (*blind_root, batch_wire.clone()));
            }
            WalRecord::SequencerSettled { seq, post_state, released_var } => {
                if self.sequencer_settled.insert(*seq, (*post_state, *released_var)).is_none() {
                    self.active_promised_var = self.active_promised_var.saturating_sub(u128::from(*released_var));
                }
            }
            WalRecord::CommitteeBallot { seq, round, phase, batch_root, stand, vote_wire, locked_on } => {
                self.committee_locked_on = locked_on.clone().map(|p| (*seq, p)).or(self.committee_locked_on.take());
                self.committee_stands.insert(*seq, stand.clone());
                self.committee_votes.insert((*seq, *round, *phase), (*batch_root, vote_wire.clone()));
            }
            WalRecord::CommitteeRelease { seq, round, batch_root, stand, release_wire, slot_key } => {
                self.committee_stands.insert(*seq, stand.clone());
                let r = Released { round: *round, root: *batch_root, release: release_wire.clone(), slot_key: slot_key.clone() };
                self.committee_releases.insert(*seq, r);
            }
            WalRecord::CommitteeHeaderSig { seq, header_bytes, signature } => {
                self.committee_header_sigs.insert(*seq, (*header_bytes, *signature));
            }
            WalRecord::LedgerCheckpoint { seq, inbox, inbox_chain, ledger_snapshot } => {
                self.latest_checkpoint = Some((*seq, *inbox, *inbox_chain, ledger_snapshot.clone()));
            }
            WalRecord::WatchtowerPreconf { preconf, signature } => self.watchtower_preconfs.push((*preconf, *signature)),
        }
    }
}

/// The whole records at the start of a log, and where they end: what follows was being written when the node went down.
fn scan(raw: &[u8]) -> Result<(Vec<WalRecord>, usize), WalError> {
    let mut records = Vec::new();
    let mut offset = 0usize;
    let mut expected_seq = 0u64;

    while offset < raw.len() {
        let rem = &raw[offset..];
        if rem.len() < FRAME_HEADER_BYTES {
            // Torn trailing frame header at EOF: truncate cleanly to `offset`.
            break;
        }
        if rem[..4] != FRAME_MAGIC {
            return Err(WalError::Corrupt {
                offset: offset as u64,
                reason: format!("bad frame magic {:02x?}", &rem[..4]),
            });
        }
        let len = u32::from_le_bytes(rem[4..8].try_into().expect("4 bytes")) as usize;
        if len > MAX_FRAME_PAYLOAD {
            return Err(WalError::Corrupt {
                offset: offset as u64,
                reason: format!("frame payload length {len} exceeds max {MAX_FRAME_PAYLOAD}"),
            });
        }
        let seq = u64::from_le_bytes(rem[8..16].try_into().expect("8 bytes"));
        let tag: [u8; 8] = rem[16..24].try_into().expect("8 bytes");

        if rem.len() < FRAME_HEADER_BYTES + len {
            // Torn trailing payload at EOF: truncate cleanly back to `offset`.
            break;
        }
        let payload = &rem[FRAME_HEADER_BYTES..FRAME_HEADER_BYTES + len];
        if frame_checksum(seq, payload) != tag {
            // If this is the very last frame in the file, treat a checksum mismatch at tail as a torn write
            // during crash before `fsync` completed; mid-file corruption is a hard error.
            if offset + FRAME_HEADER_BYTES + len == raw.len() {
                break;
            }
            return Err(WalError::Corrupt {
                offset: offset as u64,
                reason: format!("frame {seq} checksum mismatch in middle of WAL"),
            });
        }
        if seq != expected_seq {
            return Err(WalError::Corrupt {
                offset: offset as u64,
                reason: format!("out-of-order frame seq {seq}, expected {expected_seq}"),
            });
        }
        let rec = WalRecord::from_bytes(payload).ok_or_else(|| WalError::Corrupt {
            offset: offset as u64,
            reason: format!("malformed record payload in frame {seq}"),
        })?;
        records.push(rec);
        offset += FRAME_HEADER_BYTES + len;
        expected_seq += 1;
    }
    Ok((records, offset))
}

/// An open log.
pub struct Wal {
    dir: PathBuf,
    path: PathBuf,
    file: File,
    next_seq: u64,
    truncated_torn_bytes: u64,
    /// Held locked while the log is open.
    _held: File,
}

impl Wal {
    /// Open or create the WAL in `dir`, replaying all intact frames and truncating any torn trailing write
    /// left by an unclean shutdown or power failure.
    pub fn open(dir: impl AsRef<Path>) -> Result<(Self, Vec<WalRecord>), WalError> {
        let dir = dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir).map_err(|source| WalError::Io { path: dir.clone(), source })?;
        // Two processes that go by one log would each sign what the other has not seen.
        let lock_path = dir.join("node.lock");
        let held = File::create(&lock_path).map_err(|source| WalError::Io { path: lock_path.clone(), source })?;
        match held.try_lock() {
            Ok(()) => {}
            Err(fs::TryLockError::WouldBlock) => return Err(WalError::Held(dir)),
            Err(fs::TryLockError::Error(source)) => return Err(WalError::Io { path: lock_path, source }),
        }
        let path = dir.join(WAL_FILENAME);
        let existed = path.exists();
        let mut file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .open(&path)
            .map_err(|source| WalError::Io { path: path.clone(), source })?;
        if !existed {
            file.sync_all().map_err(|source| WalError::Io { path: path.clone(), source })?;
            sync_dir(&dir)?;
        }

        let mut raw = Vec::new();
        file.seek(SeekFrom::Start(0)).map_err(|source| WalError::Io { path: path.clone(), source })?;
        file.read_to_end(&mut raw).map_err(|source| WalError::Io { path: path.clone(), source })?;

        let (records, offset) = scan(&raw)?;
        let (expected_seq, truncated_torn_bytes) = (records.len() as u64, (raw.len() - offset) as u64);

        if truncated_torn_bytes > 0 {
            file.set_len(offset as u64).map_err(|source| WalError::Io { path: path.clone(), source })?;
            file.sync_all().map_err(|source| WalError::Io { path: path.clone(), source })?;
        }
        file.seek(SeekFrom::End(0)).map_err(|source| WalError::Io { path: path.clone(), source })?;

        Ok((
            Wal {
                dir,
                path,
                file,
                next_seq: expected_seq,
                truncated_torn_bytes,
                _held: held,
            },
            records,
        ))
    }

    /// The records in `dir` and the bytes after the last whole one, without touching them or waiting for the node that writes there.
    pub fn read(dir: impl AsRef<Path>) -> Result<(Vec<WalRecord>, u64), WalError> {
        let path = dir.as_ref().join(WAL_FILENAME);
        let raw = fs::read(&path).map_err(|source| WalError::Io { path, source })?;
        let (records, end) = scan(&raw)?;
        Ok((records, (raw.len() - end) as u64))
    }

    /// Directory containing this WAL.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Path to the underlying WAL file.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Number of committed records currently in this WAL segment.
    pub fn next_seq(&self) -> u64 {
        self.next_seq
    }

    /// Bytes of the log on disk.
    pub fn bytes(&self) -> u64 {
        self.file.metadata().map_or(0, |m| m.len())
    }

    /// Bytes truncated from a torn trailing frame on `open`, if any (`0` on clean startup).
    pub fn truncated_torn_bytes(&self) -> u64 {
        self.truncated_torn_bytes
    }

    /// Append `record` and immediately `fsync` to stable storage before returning its frame sequence number.
    pub fn append(&mut self, record: &WalRecord) -> Result<u64, WalError> {
        let payload = record.to_bytes();
        if payload.len() > MAX_FRAME_PAYLOAD {
            return Err(WalError::TooLarge(payload.len()));
        }
        let seq = self.next_seq;
        let checksum = frame_checksum(seq, &payload);
        let mut frame = Vec::with_capacity(FRAME_HEADER_BYTES + payload.len());
        frame.extend_from_slice(&FRAME_MAGIC);
        frame.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        frame.extend_from_slice(&seq.to_le_bytes());
        frame.extend_from_slice(&checksum);
        frame.extend_from_slice(&payload);

        let start_pos = self.file.seek(SeekFrom::End(0)).map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        if let Err(source) = self.file.write_all(&frame).and_then(|()| self.file.sync_all()) {
            // Roll back any partial write so in-process file length stays aligned to committed frames.
            let _ = self.file.set_len(start_pos);
            return Err(WalError::Io { path: self.path.clone(), source });
        }
        self.next_seq += 1;
        Ok(seq)
    }

    /// Atomically compact the WAL into `retained` records via temp-file write + `fsync` + atomic `rename` + dir `fsync`.
    pub fn compact(&mut self, retained: &[WalRecord]) -> Result<(), WalError> {
        let tmp_path = self.dir.join("node.wal.tmp");
        {
            let mut tmp = OpenOptions::new()
                .create(true)
                .truncate(true)
                .write(true)
                .open(&tmp_path)
                .map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
            for (idx, rec) in retained.iter().enumerate() {
                let payload = rec.to_bytes();
                if payload.len() > MAX_FRAME_PAYLOAD {
                    return Err(WalError::TooLarge(payload.len()));
                }
                let seq = idx as u64;
                let checksum = frame_checksum(seq, &payload);
                tmp.write_all(&FRAME_MAGIC).map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
                tmp.write_all(&(payload.len() as u32).to_le_bytes()).map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
                tmp.write_all(&seq.to_le_bytes()).map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
                tmp.write_all(&checksum).map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
                tmp.write_all(&payload).map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
            }
            tmp.sync_all().map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
        }
        fs::rename(&tmp_path, &self.path).map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        sync_dir(&self.dir)?;
        self.file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&self.path)
            .map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        self.file.seek(SeekFrom::End(0)).map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        self.next_seq = retained.len() as u64;
        self.truncated_torn_bytes = 0;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_records() -> Vec<WalRecord> {
        let mut stand = StandSnapshot::default();
        stand.prevoted.insert(0);
        stand.precommitted.insert(0);
        stand.locked = Some((0, [0xAB; 50]));
        vec![
            WalRecord::SequencerPreconf {
                instance: [0x11; 32],
                slot: 1,
                seq: 0,
                digest: [0x22; 32],
                signature: [0x33; 64],
                value_at_risk: 500_000,
                promised: true,
            },
            WalRecord::CommitteeBallot {
                seq: 0,
                round: 0,
                phase: Phase::Precommit,
                batch_root: [0xAB; 50],
                stand: stand.clone(),
                vote_wire: vec![1, 2, 3, 4, 5],
                locked_on: Some(vec![7; 90]),
            },
            WalRecord::CommitteeRelease {
                seq: 0,
                round: 0,
                batch_root: [0xAB; 50],
                stand: StandSnapshot { released: true, ..stand },
                release_wire: Some(vec![9; 256]),
                slot_key: Some(vec![8; 646]),
            },
            WalRecord::CommitteeHeaderSig {
                seq: 0,
                header_bytes: [0x77; HEADER_BYTES],
                signature: [0x88; 64],
            },
            WalRecord::SequencerSettled {
                seq: 0,
                post_state: [0x99; 50],
                released_var: 500_000,
            },
            WalRecord::WatchtowerPreconf { preconf: Preconf { instance: [0x11; 32], slot: 8, seq: 7, digest: [0x55; 32] }, signature: [0x66; 64] },
        ]
    }

    #[test]
    fn one_process_has_the_log_and_others_may_read_it() {
        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        let all = sample_records();
        all.iter().for_each(|r| drop(wal.append(r).unwrap()));
        assert!(matches!(Wal::open(dir.path()), Err(WalError::Held(_))));
        // Half of a record more, as a reader may find it.
        let path = wal.path().to_path_buf();
        OpenOptions::new().append(true).open(&path).unwrap().write_all(&FRAME_MAGIC).unwrap();
        let before = fs::read(&path).unwrap();
        assert_eq!(Wal::read(dir.path()).unwrap(), (all.clone(), 4));
        assert_eq!(fs::read(&path).unwrap(), before);
        // Another log in its place is still this process's.
        wal.compact(&all[..1]).unwrap();
        assert!(matches!(Wal::open(dir.path()), Err(WalError::Held(_))));
        drop(wal);
        assert_eq!(Wal::open(dir.path()).unwrap().1, all[..1]);
    }

    #[test]
    fn wal_roundtrip_replay_and_compaction() {
        let tmp = tempfile::tempdir().unwrap();
        let expected = sample_records();
        {
            let (mut wal, initial) = Wal::open(tmp.path()).unwrap();
            assert!(initial.is_empty());
            for (i, r) in expected.iter().enumerate() {
                assert_eq!(wal.append(r).unwrap(), i as u64);
            }
        }
        let (mut wal, loaded) = Wal::open(tmp.path()).unwrap();
        assert_eq!(wal.truncated_torn_bytes(), 0);
        assert_eq!(loaded, expected);

        let replay = ReplayState::from_records(&loaded);
        assert_eq!(replay.active_promised_var, 0);
        assert_eq!(replay.watchtower_preconfs, [(Preconf { instance: [0x11; 32], slot: 8, seq: 7, digest: [0x55; 32] }, [0x66; 64])]);
        assert!(replay.committee_stands[&0].released);
        assert_eq!(replay.committee_stands[&0].locked, Some((0, [0xAB; 50])));

        wal.compact(&expected[1..3]).unwrap();
        drop(wal);
        let (_, compacted) = Wal::open(tmp.path()).unwrap();
        assert_eq!(compacted, expected[1..3]);
    }

    #[test]
    fn wal_recovers_torn_tail_frames_and_rejects_mid_file_corruption() {
        let tmp = tempfile::tempdir().unwrap();
        let expected = sample_records();
        {
            let (mut wal, _) = Wal::open(tmp.path()).unwrap();
            for r in &expected {
                wal.append(r).unwrap();
            }
        }
        let wal_path = tmp.path().join(WAL_FILENAME);
        let clean_bytes = fs::read(&wal_path).unwrap();

        // 1. Torn partial frame header (7 trailing bytes) -> truncated cleanly on open.
        let mut torn_hdr = clean_bytes.clone();
        torn_hdr.extend_from_slice(&[b'S', b'S', b'Q', b'W', 10, 0, 0]);
        fs::write(&wal_path, &torn_hdr).unwrap();
        let (wal, rec1) = Wal::open(tmp.path()).unwrap();
        assert_eq!(wal.truncated_torn_bytes(), 7);
        assert_eq!(rec1, expected);
        drop(wal);

        // 2. Torn partial payload -> truncated cleanly on open, and subsequent append succeeds cleanly.
        let mut torn_payload = clean_bytes.clone();
        torn_payload.extend_from_slice(&FRAME_MAGIC);
        torn_payload.extend_from_slice(&100u32.to_le_bytes());
        torn_payload.extend_from_slice(&(expected.len() as u64).to_le_bytes());
        torn_payload.extend_from_slice(&[0xAA; 8]);
        torn_payload.extend_from_slice(&[0xFF; 37]); // only 37 of 100 payload bytes written before crash
        fs::write(&wal_path, &torn_payload).unwrap();
        let (mut wal, rec2) = Wal::open(tmp.path()).unwrap();
        assert_eq!(wal.truncated_torn_bytes(), (FRAME_HEADER_BYTES + 37) as u64);
        assert_eq!(rec2, expected);
        let extra = WalRecord::SequencerSettled { seq: 1, post_state: [0x44; 50], released_var: 0 };
        assert_eq!(wal.append(&extra).unwrap(), expected.len() as u64);
        drop(wal);
        let (_, rec3) = Wal::open(tmp.path()).unwrap();
        assert_eq!(rec3.len(), expected.len() + 1);

        // 3. Mid-file bit flip -> detected and rejected rather than silently swallowed!
        let mut mid_corrupt = fs::read(&wal_path).unwrap();
        mid_corrupt[FRAME_HEADER_BYTES + 2] ^= 0x01;
        fs::write(&wal_path, &mid_corrupt).unwrap();
        assert!(matches!(Wal::open(tmp.path()), Err(WalError::Corrupt { .. })));
    }
}
