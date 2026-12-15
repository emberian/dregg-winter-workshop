// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Append-only, crash-persistent billing state of the escrows a worker serves.
//!
//! A verified `PayWord` preimage is the worker's only claim on an escrow and cannot be derived
//! again, and the per-escrow bill (`last_seq`, `answered_fee`) is what stops a payer from
//! replaying sequence numbers or re-borrowing credit after a restart. The journal records, in
//! order: each escrow registration (its address and `DRGTAB01` account bytes), each verified tick
//! frame, and the bill after each answered query. Replay re-registers every escrow, re-verifies
//! its ticks against its own verifier, and restores the latest bill.
//!
//! Every frame is `payload_len: u32 LE || payload || tag: [u8; 32]`, the tag BLAKE3 over the
//! journal header, length word, and payload, synced before the append returns. A partial final
//! frame, a bad final tag, or a malformed final payload is truncated and synced; corruption in a
//! non-final frame is an error.

use dregg_id::ed448::PUBLIC_KEY_LEN as ED448_PUBLIC_KEY_LEN;
use dreggference_wire::tab_escrow::TabEscrow;
use dreggference_wire::tab_voucher::TAB_TICK_WIRE_BYTES;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

const JOURNAL_MAGIC: &[u8; 8] = b"DRGTABJ\0";
const JOURNAL_VERSION: u16 = 1;
const HEADER_BYTES: usize = JOURNAL_MAGIC.len() + 2;
const LENGTH_BYTES: usize = 4;
const TAG_BYTES: usize = 32;
const KIND_REGISTER: u8 = 1;
const KIND_TICK: u8 = 2;
const KIND_BILL: u8 = 3;
const KIND_QAUTH_KEY: u8 = 4;
const REGISTER_PAYLOAD: usize = 1 + 32 + TabEscrow::LEN;
const TICK_PAYLOAD: usize = 1 + TAB_TICK_WIRE_BYTES;
const BILL_PAYLOAD: usize = 1 + 32 + 8 + 8;
const QAUTH_KEY_PAYLOAD: usize = 1 + 32 + ED448_PUBLIC_KEY_LEN + 64;
const MAX_PAYLOAD: usize = REGISTER_PAYLOAD;
const COMPACT_AFTER_APPENDS: usize = 4_096;

/// One journaled billing event.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TabRecord {
    /// The escrow account at `address` was registered with these `DRGTAB01` bytes.
    Register { address: [u8; 32], escrow: Box<[u8; TabEscrow::LEN]> },
    /// A `DTIK0001` frame (escrow tick numbering) the escrow's verifier accepted.
    Tick { frame: [u8; TAB_TICK_WIRE_BYTES] },
    /// The bill of escrow `tab` after an answered query.
    Bill { tab: [u8; 32], last_seq: u64, answered_fee: u64 },
    /// Final payer-authenticated Ed448 query key of escrow `tab`.
    QAuthKey {
        tab: [u8; 32],
        ed448_pk: [u8; ED448_PUBLIC_KEY_LEN],
        payer_sig: [u8; 64],
    },
}

impl TabRecord {
    fn encode(&self) -> Vec<u8> {
        match self {
            Self::Register { address, escrow } => {
                let mut out = Vec::with_capacity(REGISTER_PAYLOAD);
                out.push(KIND_REGISTER);
                out.extend_from_slice(address);
                out.extend_from_slice(&escrow[..]);
                out
            }
            Self::Tick { frame } => {
                let mut out = Vec::with_capacity(TICK_PAYLOAD);
                out.push(KIND_TICK);
                out.extend_from_slice(frame);
                out
            }
            Self::Bill { tab, last_seq, answered_fee } => {
                let mut out = Vec::with_capacity(BILL_PAYLOAD);
                out.push(KIND_BILL);
                out.extend_from_slice(tab);
                out.extend_from_slice(&last_seq.to_le_bytes());
                out.extend_from_slice(&answered_fee.to_le_bytes());
                out
            }
            Self::QAuthKey { tab, ed448_pk, payer_sig } => {
                let mut out = Vec::with_capacity(QAUTH_KEY_PAYLOAD);
                out.push(KIND_QAUTH_KEY);
                out.extend_from_slice(tab);
                out.extend_from_slice(ed448_pk);
                out.extend_from_slice(payer_sig);
                out
            }
        }
    }

    fn decode(payload: &[u8]) -> Result<Self, String> {
        let (&kind, body) = payload.split_first().ok_or("empty tab journal payload")?;
        let fixed = |n: usize| -> Result<(), String> {
            (body.len() + 1 == n)
                .then_some(())
                .ok_or_else(|| format!("tab journal record kind {kind} has {} bytes", payload.len()))
        };
        match kind {
            KIND_REGISTER => {
                fixed(REGISTER_PAYLOAD)?;
                let mut escrow = Box::new([0u8; TabEscrow::LEN]);
                escrow.copy_from_slice(&body[32..]);
                Ok(Self::Register { address: body[..32].try_into().expect("32 B"), escrow })
            }
            KIND_TICK => {
                fixed(TICK_PAYLOAD)?;
                Ok(Self::Tick { frame: body.try_into().expect("tick frame") })
            }
            KIND_BILL => {
                fixed(BILL_PAYLOAD)?;
                Ok(Self::Bill {
                    tab: body[..32].try_into().expect("32 B"),
                    last_seq: u64::from_le_bytes(body[32..40].try_into().expect("8 B")),
                    answered_fee: u64::from_le_bytes(body[40..48].try_into().expect("8 B")),
                })
            }
            KIND_QAUTH_KEY => {
                fixed(QAUTH_KEY_PAYLOAD)?;
                Ok(Self::QAuthKey {
                    tab: body[..32].try_into().expect("32 B"),
                    ed448_pk: body[32..32 + ED448_PUBLIC_KEY_LEN].try_into().expect("Ed448 key"),
                    payer_sig: body[32 + ED448_PUBLIC_KEY_LEN..].try_into().expect("payer signature"),
                })
            }
            other => Err(format!("unknown tab journal record kind {other}")),
        }
    }
}

fn journal_header() -> [u8; HEADER_BYTES] {
    let mut header = [0u8; HEADER_BYTES];
    header[..JOURNAL_MAGIC.len()].copy_from_slice(JOURNAL_MAGIC);
    header[JOURNAL_MAGIC.len()..].copy_from_slice(&JOURNAL_VERSION.to_le_bytes());
    header
}

fn record_tag(length: &[u8; LENGTH_BYTES], payload: &[u8]) -> [u8; TAG_BYTES] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&journal_header());
    hasher.update(length);
    hasher.update(payload);
    *hasher.finalize().as_bytes()
}

fn truncate_tail(file: &mut File, len: u64) -> Result<(), String> {
    file.set_len(len)
        .and_then(|_| file.sync_data())
        .map_err(|e| format!("truncate torn tab journal tail to {len}: {e}"))
}

pub(crate) struct TabJournal {
    file: File,
    path: PathBuf,
    records: Vec<TabRecord>,
    dirty: usize,
}

impl TabJournal {
    /// Open or create `path` and return every complete record, oldest first, after recovering a
    /// torn tail.
    pub(crate) fn open(path: impl AsRef<Path>) -> Result<(Self, Vec<TabRecord>), String> {
        let path = path.as_ref().to_path_buf();
        let mut file = OpenOptions::new()
            .create(true)
            .read(true)
            .append(true)
            .open(&path)
            .map_err(|e| format!("open tab journal {}: {e}", path.display()))?;
        let file_len = file.metadata().map_err(|e| format!("tab journal metadata: {e}"))?.len();
        if file_len < HEADER_BYTES as u64 {
            file.set_len(0)
                .and_then(|_| file.write_all(&journal_header()))
                .and_then(|_| file.sync_data())
                .map_err(|e| format!("write tab journal header: {e}"))?;
            return Ok((
                Self {
                    file,
                    path,
                    records: Vec::new(),
                    dirty: 0,
                },
                Vec::new(),
            ));
        }
        let mut bytes = Vec::new();
        file.seek(SeekFrom::Start(0))
            .and_then(|_| file.read_to_end(&mut bytes))
            .map_err(|e| format!("read tab journal: {e}"))?;
        if bytes[..HEADER_BYTES] != journal_header() {
            return Err("tab journal magic/version mismatch".into());
        }
        let mut records = Vec::new();
        let mut offset = HEADER_BYTES;
        while offset < bytes.len() {
            let rest = &bytes[offset..];
            let frame = rest.get(..LENGTH_BYTES).and_then(|len| {
                let length: [u8; LENGTH_BYTES] = len.try_into().ok()?;
                let payload_len = u32::from_le_bytes(length) as usize;
                let frame_len = LENGTH_BYTES.checked_add(payload_len)?.checked_add(TAG_BYTES)?;
                let frame = rest.get(..frame_len)?;
                let payload = &frame[LENGTH_BYTES..frame_len - TAG_BYTES];
                let decoded = if payload_len > MAX_PAYLOAD {
                    Err("oversized record".into())
                } else if frame[frame_len - TAG_BYTES..] != record_tag(&length, payload) {
                    Err("bad record tag".into())
                } else {
                    TabRecord::decode(payload)
                };
                // Keep the boundary even if verification failed. A later torn
                // append is still evidence this complete frame was not last.
                Some((frame_len, decoded))
            });
            match frame {
                Some((frame_len, Ok(record))) => {
                    records.push(record);
                    offset += frame_len;
                }
                Some((frame_len, Err(_)))
                    if frame_len == rest.len() && !has_valid_frame_after(&bytes, offset) =>
                {
                    truncate_tail(&mut file, offset as u64)?;
                    break;
                }
                Some((_, Err(e))) => return Err(format!("invalid tab journal record at byte {offset}: {e}")),
                // Only the final frame can be torn: every earlier append was synced whole.
                None if !has_valid_frame_after(&bytes, offset) => {
                    truncate_tail(&mut file, offset as u64)?;
                    break;
                }
                None => return Err(format!("corrupt non-final tab journal record at byte {offset}")),
            }
        }
        let compacted = compact(&records);
        if compacted.len() < records.len() {
            file = rewrite(&path, &compacted)?;
        }
        Ok((
            Self {
                file,
                path,
                records: compacted.clone(),
                dirty: 0,
            },
            compacted,
        ))
    }

    /// Append and sync one record; a failed append is rolled back to the previous length.
    pub(crate) fn append(&mut self, record: &TabRecord) -> Result<(), String> {
        if self.dirty >= COMPACT_AFTER_APPENDS {
            self.compact_now()?;
        }
        let payload = record.encode();
        let length = (payload.len() as u32).to_le_bytes();
        let tag = record_tag(&length, &payload);
        let len_before = self
            .file
            .metadata()
            .map_err(|e| format!("tab journal length before append: {e}"))?
            .len();
        let written = self
            .file
            .write_all(&length)
            .and_then(|_| self.file.write_all(&payload))
            .and_then(|_| self.file.write_all(&tag))
            .and_then(|_| self.file.sync_data());
        if let Err(e) = written {
            let _ = self.file.set_len(len_before).and_then(|_| self.file.sync_data());
            return Err(format!("tab journal append failed at {len_before}: {e}"));
        }
        self.records.push(record.clone());
        self.dirty += 1;
        Ok(())
    }

    fn compact_now(&mut self) -> Result<(), String> {
        let compacted = compact(&self.records);
        let file = rewrite(&self.path, &compacted)?;
        self.file = file;
        self.records = compacted;
        self.dirty = 0;
        Ok(())
    }
}

/// The records that replay to the same state: each escrow's latest registration, then the
/// highest tick of each `(tab, allowance)`, then each escrow's latest bill. Startup regenerates any intermediate
/// claim checkpoints from this highest frame before using the bounded live verifier.
fn compact(records: &[TabRecord]) -> Vec<TabRecord> {
    use std::collections::BTreeMap;
    let mut registers = BTreeMap::new();
    let mut qauth_keys = BTreeMap::new();
    let mut ticks: BTreeMap<[u8; 64], (u32, [u8; TAB_TICK_WIRE_BYTES])> = BTreeMap::new();
    let mut bills = BTreeMap::new();
    for record in records {
        match record {
            TabRecord::Register { address, .. } => {
                registers.insert(*address, record.clone());
            }
            TabRecord::Tick { frame } => {
                // `DTIK0001 || tab_id || allowance_id || tick_le4 || preimage`.
                let key: [u8; 64] = frame[8..72].try_into().expect("ids");
                let tick = u32::from_le_bytes(frame[72..76].try_into().expect("tick"));
                if ticks.get(&key).is_none_or(|(t, _)| tick > *t) {
                    ticks.insert(key, (tick, *frame));
                }
            }
            TabRecord::Bill { tab, .. } => {
                bills.insert(*tab, record.clone());
            }
            TabRecord::QAuthKey { tab, .. } => {
                qauth_keys.insert(*tab, record.clone());
            }
        }
    }
    registers
        .into_values()
        .chain(qauth_keys.into_values())
        .chain(ticks.into_values().map(|(_, frame)| TabRecord::Tick { frame }))
        .chain(bills.into_values())
        .collect()
}

/// Replace the journal at `path` with exactly `records`: written to a temporary file, synced,
/// renamed over the journal, and the directory synced, so a crash leaves the old or the new one.
fn rewrite(path: &Path, records: &[TabRecord]) -> Result<File, String> {
    let mut tmp_path = path.as_os_str().to_os_string();
    tmp_path.push(".compact.tmp");
    let tmp_path = std::path::PathBuf::from(tmp_path);
    let mut out = journal_header().to_vec();
    for record in records {
        let payload = record.encode();
        let length = (payload.len() as u32).to_le_bytes();
        out.extend_from_slice(&length);
        out.extend_from_slice(&payload);
        out.extend_from_slice(&record_tag(&length, &payload));
    }
    let io = |e: std::io::Error| format!("compact tab journal {}: {e}", path.display());
    {
        let mut tmp = File::create(&tmp_path).map_err(io)?;
        tmp.write_all(&out).and_then(|_| tmp.sync_all()).map_err(io)?;
    }
    std::fs::rename(&tmp_path, path).map_err(io)?;
    if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
        File::open(dir).and_then(|d| d.sync_all()).map_err(io)?;
    }
    OpenOptions::new().read(true).append(true).open(path).map_err(io)
}

/// Whether a whole, correctly tagged frame starts anywhere after `offset`: then the damage at
/// `offset` is not a torn tail and must not be truncated away.
fn has_valid_frame_after(bytes: &[u8], offset: usize) -> bool {
    (offset + 1..bytes.len()).any(|start| {
        let rest = &bytes[start..];
        let Some(length) = rest.get(..LENGTH_BYTES).and_then(|l| <[u8; LENGTH_BYTES]>::try_from(l).ok()) else {
            return false;
        };
        let payload_len = u32::from_le_bytes(length) as usize;
        if !(1..=MAX_PAYLOAD).contains(&payload_len) {
            return false;
        }
        match (
            rest.get(LENGTH_BYTES..LENGTH_BYTES + payload_len),
            rest.get(LENGTH_BYTES + payload_len..LENGTH_BYTES + payload_len + TAG_BYTES),
        ) {
            (Some(payload), Some(tag)) => tag == record_tag(&length, payload),
            _ => false,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn records() -> Vec<TabRecord> {
        vec![
            TabRecord::Register { address: [1; 32], escrow: Box::new([7; TabEscrow::LEN]) },
            TabRecord::QAuthKey { tab: [1; 32], ed448_pk: [5; ED448_PUBLIC_KEY_LEN], payer_sig: [6; 64] },
            TabRecord::Tick { frame: [9; TAB_TICK_WIRE_BYTES] },
            TabRecord::Bill { tab: [1; 32], last_seq: 41, answered_fee: 5_000 },
        ]
    }

    #[test]
    fn records_survive_reopen_and_a_torn_tail_is_dropped() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tabs.journal");
        let (mut journal, replayed) = TabJournal::open(&path).unwrap();
        assert!(replayed.is_empty());
        for r in records() {
            journal.append(&r).unwrap();
        }
        drop(journal);
        let (_, replayed) = TabJournal::open(&path).unwrap();
        assert_eq!(replayed, records());

        // A crash mid-append leaves a partial final frame: it is truncated, the rest kept.
        let full = std::fs::metadata(&path).unwrap().len();
        let mut f = OpenOptions::new().append(true).open(&path).unwrap();
        f.write_all(&[60, 0, 0, 0, KIND_BILL, 1, 2, 3]).unwrap();
        drop(f);
        let (mut journal, replayed) = TabJournal::open(&path).unwrap();
        assert_eq!(replayed, records());
        assert_eq!(std::fs::metadata(&path).unwrap().len(), full);
        journal.append(&TabRecord::Bill { tab: [1; 32], last_seq: 42, answered_fee: 6_000 }).unwrap();
        drop(journal);
        let (_, replayed) = TabJournal::open(&path).unwrap();
        assert_eq!(replayed.len(), 4, "the older bill of the same escrow is compacted away");
        assert_eq!(replayed[3], TabRecord::Bill { tab: [1; 32], last_seq: 42, answered_fee: 6_000 });
    }

    #[test]
    fn compaction_keeps_the_highest_tick_per_allowance() {
        let frame = |allowance: u8, tick: u32| {
            let mut f = [0u8; TAB_TICK_WIRE_BYTES];
            f[..8].copy_from_slice(b"DTIK0001");
            f[8..40].fill(1);
            f[40..72].fill(allowance);
            f[72..76].copy_from_slice(&tick.to_le_bytes());
            f[76..].fill(tick as u8);
            TabRecord::Tick { frame: f }
        };
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tabs.journal");
        let (mut journal, _) = TabJournal::open(&path).unwrap();
        for r in [frame(2, 3), frame(2, 9), frame(5, 4), frame(2, 7)] {
            journal.append(&r).unwrap();
        }
        drop(journal);
        let (_, replayed) = TabJournal::open(&path).unwrap();
        assert_eq!(replayed, vec![frame(2, 9), frame(5, 4)]);
        let (_, again) = TabJournal::open(&path).unwrap();
        assert_eq!(again, replayed);
    }

    #[test]
    fn live_appends_compact_and_replay_only_the_latest_bill() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tabs.journal");
        let (mut journal, _) = TabJournal::open(&path).unwrap();
        for seq in 0..(COMPACT_AFTER_APPENDS + 17) as u64 {
            journal
                .append(&TabRecord::Bill {
                    tab: [1; 32],
                    last_seq: seq,
                    answered_fee: seq * 10,
                })
                .unwrap();
        }
        assert!(journal.records.len() <= 18, "dirty history must not grow with total query count");
        assert!(journal.dirty < COMPACT_AFTER_APPENDS);
        let compacted_len = std::fs::metadata(&path).unwrap().len();
        let max_len = (HEADER_BYTES + 18 * (LENGTH_BYTES + BILL_PAYLOAD + TAG_BYTES)) as u64;
        assert!(compacted_len <= max_len);
        drop(journal);
        let (_, replayed) = TabJournal::open(&path).unwrap();
        assert_eq!(replayed.len(), 1);
        assert_eq!(
            replayed[0],
            TabRecord::Bill {
                tab: [1; 32],
                last_seq: (COMPACT_AFTER_APPENDS + 16) as u64,
                answered_fee: (COMPACT_AFTER_APPENDS + 16) as u64 * 10,
            }
        );
    }

    #[test]
    fn corrupt_complete_record_before_any_torn_append_is_preserved() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tabs.journal");
        let (mut journal, _) = TabJournal::open(&path).unwrap();
        let entries = records();
        journal.append(&entries[0]).unwrap();
        journal.append(&entries[2]).unwrap();
        let boundary = std::fs::metadata(&path).unwrap().len() as usize;
        journal.append(&entries[3]).unwrap();
        drop(journal);
        let mut data = std::fs::read(&path).unwrap();
        data[boundary - 1] ^= 1;
        for end in boundary + 1..=data.len() {
            std::fs::write(&path, &data[..end]).unwrap();
            assert!(TabJournal::open(&path).is_err(), "accepted suffix at {end}");
            assert_eq!(std::fs::read(&path).unwrap(), &data[..end]);
        }
        // A complete bad tag really at EOF retains the documented tail policy.
        std::fs::write(&path, &data[..boundary]).unwrap();
        assert_eq!(TabJournal::open(&path).unwrap().1, entries[..1]);
    }

    #[test]
    fn corruption_before_a_valid_frame_is_an_error_not_a_truncation() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tabs.journal");
        let (mut journal, _) = TabJournal::open(&path).unwrap();
        for r in records() {
            journal.append(&r).unwrap();
        }
        drop(journal);
        let mut bytes = std::fs::read(&path).unwrap();
        bytes[HEADER_BYTES + LENGTH_BYTES + 3] ^= 1;
        std::fs::write(&path, &bytes).unwrap();
        assert!(TabJournal::open(&path).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), bytes, "nothing was truncated");
    }
}
