// SPDX-License-Identifier: AGPL-3.0-or-later
//! The write-ahead log of a sequencer or a member of the committee.
//!
//! A promise, a vote, a release of ticket keys or a signature is on the disk before it is sent, so a node that starts again never contradicts what it said. What a
//! crash left of a record at the end is cut off, also where the file has its new length and zeros for what did not arrive; damage before the end is an error. One process at a
//! time has the log. That it reads whatever a power cut left of the last append, and has every record before it, is `reads_after_a_power_cut` in Lean's `NodeLog`;
//! that a node which goes by it says one thing at each place, through any number of power cuts, floors and logs written anew, is `says_one_thing` in `NodeLogSigns`.
//!
//! The first of these takes that nothing in a record passes for a frame (`Unforged`). Records have what strangers sent: a batch's orders, an order of a flow curve, a
//! header that a sequencer made. So a frame's checksum is under a key that the file begins with and that no record has ([`crate::durable`]): a stranger who knows the
//! format and every number makes no frame.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use dsig_solana_wire::bridge_vault::HEADER_BYTES;
use dsig_solana_wire::samasika::{PRECONF_BYTES, Preconf};
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::{Phase, StandSnapshot};

use crate::again::Whole;
use crate::durable::{Damage, Frames, Key, MAX_PAYLOAD};

/// Each record is a frame of [`crate::durable`]: 4B magic + 4B payload len + 8B monotonic seq + 8B of BLAKE3 under the file's key, then the payload of at most 64 MiB.
const FRAMES: Frames = Frames { magic: *b"SSQW", domain: b"solana-squared.wal.frame/v1" };
pub(crate) const WAL_FILENAME: &str = "node.wal";

#[derive(Debug, thiserror::Error)]
pub enum WalError {
    #[error("wal I/O error at {path}: {source}")]
    Io { path: PathBuf, source: std::io::Error },
    #[error("corrupt wal frame at byte offset {offset}: {reason}")]
    Corrupt { offset: u64, reason: String },
    /// The record arrived whole, by its checksum, and is not one that this program writes.
    #[error("record {seq} of the log was written by another version of this program, which this one cannot read. The log is not damaged: go on with the version that wrote it, and do not delete it, for a node without its log can sign twice")]
    Foreign { seq: u64 },
    #[error("{0}: another process of this node has the log")]
    Held(PathBuf),
    /// A write failed, and so did taking it back.
    #[error("what this log has on the disk is not known since a write to it failed: nothing more is written, so nothing more is signed, until the node is started again and reads it")]
    Unsure,
    #[error("wal frame payload too large ({0} bytes)")]
    TooLarge(usize),
    #[error("SignsOnce violation at log_seq {log_seq} ({what}): refusing conflicting signing or key release")]
    SignsOnceConflict { log_seq: u64, what: &'static str },
    #[error("{what} was opened under another number: this member opens nothing at {log_seq} that has it")]
    OpenedBefore { log_seq: u64, what: String },
}

/// What is in the log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WalRecord {
    /// The exact signed highest wish or entry report. A report subsumes a
    /// wish for its view and is never replaced by a different report.
    ViewStatement(crate::wire::ViewWord),
    /// A checked quorum certificate. The block and body have durable
    /// content-addressed copies before a member can sign on this evidence.
    ViewCertificate { number: u64, round: u64, phase: Phase, cert: Vec<u8> },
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
        round: u64,
        phase: Phase,
        batch_root: Digest,
        stand: StandSnapshot,
        vote_wire: Vec<u8>,
    },
    /// The ciphertext and seed opening sent with a precommit. A failed round
    /// consumes neither the locked batch's release nor its one anchor signature.
    RoundRelease { seq: u64, round: u64, batch_root: Digest, layer: Vec<u8> },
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
        /// Of what is said of the state after it ([`crate::again::After::message`]).
        after_signature: [u8; 64],
    },
    /// L1 has settled the batches before `seq`, and this member says nothing of their numbers any more: what it said of them is not in the log. The pairs of keys of slot encryption
    /// before `pairs` are used.
    CommitteeFloor {
        seq: u64,
        pairs: u32,
    },
    /// The sequencer's log goes on from the state before batch `seq`, which is in a file beside it ([`crate::core`], `states`). `beside`: the batch before with its lock, and what wallets
    /// are shown of it.
    LedgerBase {
        seq: u64,
        whole: Whole,
        beside: Vec<u8>,
    },
    /// L1 has settled batch `seq`: what makes the state after it from the one before ([`crate::again::Script`]).
    LedgerStep {
        seq: u64,
        header_bytes: [u8; HEADER_BYTES],
        script: Vec<u8>,
        beside: Vec<u8>,
    },
    /// A promise of the operator that a watchtower was shown: the first of its number, or one that conflicts with it.
    WatchtowerPreconf {
        preconf: Preconf,
        signature: [u8; 64],
    },
    /// Alpenglow `< 150 ms` micro-batch `ANCHOR(inputs_root, zoda_da_root)` Witness `Seal` vote (`SSQRTFY1` Ed25519 or `QAx` one-time hash vote),
    /// durably appended (`SignsOnce`) BEFORE any signature or vote leaves the node.
    WitnessAnchorSeal {
        log_seq: u64,
        inputs_root: [u8; 32],
        zoda_da_root: [u8; 32],
        vote_wire: Vec<u8>,
    },
    /// One physical member's complete release for a locked sum. `share_wire` is
    /// all its consecutive, signed FLOWSHR1 rows (one for a singleton), or
    /// ZLMODE01 for price-only clearing. Proofs are deterministic from the
    /// logged rows, slot secrets and locked sum. Never log a prefix separately.
    FlowShareRelease {
        log_seq: u64,
        venue_id: [u8; 32],
        batch_digest: [u8; 32],
        /// The escrow notes and spent nullifiers of all orders in the sum.
        orders: Vec<[u8; 32]>,
        share_wire: Vec<u8>,
    },
    /// Validator single-use GGM ticket release for `(ticket_j, ct_hash)` entries finalized in unified-log `log_seq`,
    /// durably appended (`SignsOnce`) BEFORE puncturing/transmitting any ticket key.
    GgmTicketRelease {
        log_seq: u64,
        batch_digest: [u8; 32],
        /// The tickets, by slab and place, whose keys these are. They are used from here on, also for every other `log_seq`.
        tickets: Vec<(u32, u32)>,
        tickets_wire: Vec<u8>,
    },
    /// Committee member's key of a window of L1's clock ([`crate::forced_windows`]), durably appended BEFORE it leaves the node. It is of the window and of no batch: entries of one window may be in
    /// two batches, and both are opened with it.
    WindowRelease {
        epoch: u64,
        window: u64,
        key_wire: Vec<u8>,
    },
    /// Tickets whose keys were given out, in runs of a slab from a first place to a last: in a log that was written anew, for all releases before it, those below the floor too. The
    /// keys are made from the member's secret again when it starts, and these are taken out of them.
    GgmTicketsUsed {
        runs: Vec<(u32, u32, u32)>,
    },
    /// Tickets, by slab and place, each with the key that this member signed it to be the ticket of ([`crate::tickets::Keys::give_to`]): written before the signature leaves, since it
    /// signs for one key a ticket (Lean `TicketLease.SignsOnce`). In a log that was written anew, those of all tickets whose keys it still has.
    GgmTicketOwners {
        owners: Vec<(u32, u32, [u8; 32])>,
    },
    /// The same of the orders of a flow curve that were in a sum it gave a share of, each by its escrow note.
    FlowOrdersOpened {
        orders: Vec<[u8; 32]>,
    },
    /// A sequencer's: who has which ticket of batch `seq + 1`, in the tickets' order, each by its key and its signature. Batch `seq` says so when it is made; until then the last of these does.
    TicketsReserved {
        seq: u64,
        by: Vec<([u8; 32], [u8; 64])>,
    },
    /// A sequencer's: an order of a flow curve that it proposes a batch with, as JSON, and with what pays it where a keeper does, which no batch has. The state names those that wait and does not have them.
    FlowOrderTaken {
        order: Vec<u8>,
    },
    /// Committee member post-lock lattice TIBE binding (`Lock`-before-`ω`), durably persisted BEFORE emitting any `PreShare`.
    TibeLock {
        epoch: u64,
        seq: u64,
        pool: u64,
        batch_id: [u8; 32],
    },
    /// Committee member lattice TIBE `Echo` vote on certified challenge `w_digest`, durably persisted BEFORE sending `SignedEcho`.
    TibeEcho {
        pool: u64,
        w_digest: [u8; 32],
    },
    /// Committee member lattice TIBE `ζ` release (`RelShare`s) for `(seq, pool, w_digest)`, durably persisted BEFORE erasing pool share and sending `SignedZeta`.
    TibeZeta {
        seq: u64,
        pool: u64,
        w_digest: [u8; 32],
        zeta_wire: Vec<u8>,
    },
}

/// Tickets as runs.
pub fn runs_of(tickets: &BTreeSet<(u32, u32)>) -> Vec<(u32, u32, u32)> {
    let mut runs: Vec<(u32, u32, u32)> = vec![];
    for &(slab, j) in tickets {
        match runs.last_mut() {
            Some((s, _, last)) if *s == slab && last.checked_add(1) == Some(j) => *last = j,
            _ => runs.push((slab, j, j)),
        }
    }
    runs
}

fn take_hashes(b: &mut &[u8]) -> Option<Vec<[u8; 32]>> {
    let v = take_vec(b)?;
    let (all, rest) = v.as_chunks::<32>();
    rest.is_empty().then(|| all.to_vec())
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
    match s.prevoted {
        None => out.push(0),
        Some(r) => {
            out.push(1);
            put_u64(out, r);
        }
    }
    match &s.locked {
        None => out.push(0),
        Some((r, d)) => {
            out.push(1);
            put_u64(out, *r);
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
    let prevoted = match take_u8(b)? {
        0 => None,
        1 => Some(take_u64(b)?),
        _ => return None,
    };
    let locked = match take_u8(b)? {
        0 => None,
        1 => Some((take_u64(b)?, take::<50>(b)?)),
        _ => return None,
    };
    let released = match take_u8(b)? {
        0 => false,
        1 => true,
        _ => return None,
    };
    Some(StandSnapshot { prevoted, locked, released })
}

impl WalRecord {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            WalRecord::ViewStatement(word) => {
                out.push(23);
                put_bytes(&mut out, &serde_json::to_vec(word).expect("a view statement"));
            }
            WalRecord::ViewCertificate { number, round, phase, cert } => {
                out.push(24);
                put_u64(&mut out, *number);
                put_u64(&mut out, *round);
                out.push(*phase as u8);
                put_bytes(&mut out, cert);
            }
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
                out.reserve_exact(1 + lane_bytes.len() + blind_root.len() + 4 + batch_wire.len());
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
            WalRecord::CommitteeBallot { seq, round, phase, batch_root, stand, vote_wire } => {
                out.push(4);
                put_u64(&mut out, *seq);
                put_u64(&mut out, *round);
                out.push(*phase as u8);
                out.extend_from_slice(batch_root);
                put_stand(&mut out, stand);
                put_bytes(&mut out, vote_wire);
            }
            WalRecord::RoundRelease { seq, round, batch_root, layer } => {
                out.push(19);
                put_u64(&mut out, *seq);
                put_u64(&mut out, *round);
                out.extend_from_slice(batch_root);
                put_bytes(&mut out, layer);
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
            WalRecord::CommitteeHeaderSig { seq, header_bytes, signature, after_signature } => {
                out.push(6);
                put_u64(&mut out, *seq);
                out.extend_from_slice(header_bytes);
                out.extend_from_slice(signature);
                out.extend_from_slice(after_signature);
            }
            WalRecord::LedgerBase { seq, whole, beside } => {
                out.reserve_exact(1 + 8 + 8 + whole.root.len() + 4 + beside.len());
                out.push(7);
                put_u64(&mut out, *seq);
                put_u64(&mut out, whole.bytes);
                out.extend_from_slice(&whole.root);
                put_bytes(&mut out, beside);
            }
            WalRecord::LedgerStep { seq, header_bytes, script, beside } => {
                let script_len = if script.len() > MAX_PAYLOAD {
                    4 + script.len()
                } else {
                    crate::wire::packed::encoded_len(script)
                };
                out.reserve_exact(1 + 8 + header_bytes.len() + script_len + 4 + beside.len());
                out.push(9);
                put_u64(&mut out, *seq);
                out.extend_from_slice(header_bytes);
                // Enforce the same size limit on append, compaction and replay.
                // A script too large to read must not fit by being packed.
                if script.len() > MAX_PAYLOAD {
                    put_bytes(&mut out, script);
                } else {
                    crate::wire::packed::write(&mut out, script);
                }
                put_bytes(&mut out, beside);
            }
            WalRecord::CommitteeFloor { seq, pairs } => {
                out.push(10);
                put_u64(&mut out, *seq);
                put_u32(&mut out, *pairs);
            }
            WalRecord::WatchtowerPreconf { preconf, signature } => {
                out.push(8);
                out.extend_from_slice(&preconf.to_bytes());
                out.extend_from_slice(signature);
            }
            WalRecord::WitnessAnchorSeal { log_seq, inputs_root, zoda_da_root, vote_wire } => {
                out.push(11);
                put_u64(&mut out, *log_seq);
                out.extend_from_slice(inputs_root);
                out.extend_from_slice(zoda_da_root);
                put_bytes(&mut out, vote_wire);
            }
            WalRecord::FlowShareRelease { log_seq, venue_id, batch_digest, orders, share_wire } => {
                out.push(12);
                put_u64(&mut out, *log_seq);
                out.extend_from_slice(venue_id);
                out.extend_from_slice(batch_digest);
                put_bytes(&mut out, orders.as_flattened());
                put_bytes(&mut out, share_wire);
            }
            WalRecord::GgmTicketRelease { log_seq, batch_digest, tickets, tickets_wire } => {
                out.push(13);
                put_u64(&mut out, *log_seq);
                out.extend_from_slice(batch_digest);
                put_bytes(&mut out, &tickets.iter().flat_map(|(slab, j)| [slab.to_le_bytes(), j.to_le_bytes()]).flatten().collect::<Vec<u8>>());
                put_bytes(&mut out, tickets_wire);
            }
            WalRecord::WindowRelease { epoch, window, key_wire } => {
                out.push(26);
                put_u64(&mut out, *epoch);
                put_u64(&mut out, *window);
                put_bytes(&mut out, key_wire);
            }
            WalRecord::GgmTicketsUsed { runs } => {
                out.push(14);
                put_bytes(&mut out, &runs.iter().flat_map(|r| [r.0.to_le_bytes(), r.1.to_le_bytes(), r.2.to_le_bytes()]).flatten().collect::<Vec<u8>>());
            }
            WalRecord::FlowOrdersOpened { orders } => {
                out.push(15);
                put_bytes(&mut out, orders.as_flattened());
            }
            WalRecord::GgmTicketOwners { owners } => {
                out.push(18);
                put_bytes(&mut out, &owners.iter().flat_map(|(slab, j, owner)| slab.to_le_bytes().into_iter().chain(j.to_le_bytes()).chain(*owner)).collect::<Vec<u8>>());
            }
            WalRecord::TicketsReserved { seq, by } => {
                out.push(17);
                put_u64(&mut out, *seq);
                put_bytes(&mut out, &by.iter().flat_map(|(k, s)| k.iter().chain(s)).copied().collect::<Vec<u8>>());
            }
            WalRecord::FlowOrderTaken { order } => {
                out.push(16);
                put_bytes(&mut out, order);
            }
            WalRecord::TibeLock { epoch, seq, pool, batch_id } => {
                out.push(20);
                put_u64(&mut out, *epoch);
                put_u64(&mut out, *seq);
                put_u64(&mut out, *pool);
                out.extend_from_slice(batch_id);
            }
            WalRecord::TibeEcho { pool, w_digest } => {
                out.push(21);
                put_u64(&mut out, *pool);
                out.extend_from_slice(w_digest);
            }
            WalRecord::TibeZeta { seq, pool, w_digest, zeta_wire } => {
                out.push(22);
                put_u64(&mut out, *seq);
                put_u64(&mut out, *pool);
                out.extend_from_slice(w_digest);
                put_bytes(&mut out, zeta_wire);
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
                let round = take_u64(&mut b)?;
                let phase = match take_u8(&mut b)? {
                    0 => Phase::Prevote,
                    1 => Phase::Precommit,
                    _ => return None,
                };
                let batch_root = take::<50>(&mut b)?;
                let stand = take_stand(&mut b)?;
                let vote_wire = take_vec(&mut b)?;
                WalRecord::CommitteeBallot { seq, round, phase, batch_root, stand, vote_wire }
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
                let (signature, after_signature) = (take::<64>(&mut b)?, take::<64>(&mut b)?);
                WalRecord::CommitteeHeaderSig { seq, header_bytes, signature, after_signature }
            }
            7 => {
                let seq = take_u64(&mut b)?;
                let whole = Whole { bytes: take_u64(&mut b)?, root: take::<50>(&mut b)? };
                WalRecord::LedgerBase { seq, whole, beside: take_vec(&mut b)? }
            }
            9 => {
                let seq = take_u64(&mut b)?;
                let header_bytes = take::<HEADER_BYTES>(&mut b)?;
                let mut r = crate::wire::BinReader::new(b);
                let script = crate::wire::packed::read(&mut r, MAX_PAYLOAD)?;
                b = r.0;
                WalRecord::LedgerStep { seq, header_bytes, script, beside: take_vec(&mut b)? }
            }
            10 => WalRecord::CommitteeFloor { seq: take_u64(&mut b)?, pairs: take_u32(&mut b)? },
            8 => WalRecord::WatchtowerPreconf { preconf: Preconf::from_bytes(&take::<PRECONF_BYTES>(&mut b)?)?, signature: take::<64>(&mut b)? },
            11 => WalRecord::WitnessAnchorSeal {
                log_seq: take_u64(&mut b)?,
                inputs_root: take::<32>(&mut b)?,
                zoda_da_root: take::<32>(&mut b)?,
                vote_wire: take_vec(&mut b)?,
            },
            12 => WalRecord::FlowShareRelease {
                log_seq: take_u64(&mut b)?,
                venue_id: take::<32>(&mut b)?,
                batch_digest: take::<32>(&mut b)?,
                orders: take_hashes(&mut b)?,
                share_wire: take_vec(&mut b)?,
            },
            26 => WalRecord::WindowRelease { epoch: take_u64(&mut b)?, window: take_u64(&mut b)?, key_wire: take_vec(&mut b)? },
            13 => WalRecord::GgmTicketRelease {
                log_seq: take_u64(&mut b)?,
                batch_digest: take::<32>(&mut b)?,
                tickets: {
                    let v = take_vec(&mut b)?;
                    let (all, rest) = v.as_chunks::<8>();
                    if !rest.is_empty() {
                        return None;
                    }
                    all.iter().map(|t| (u32::from_le_bytes([t[0], t[1], t[2], t[3]]), u32::from_le_bytes([t[4], t[5], t[6], t[7]]))).collect()
                },
                tickets_wire: take_vec(&mut b)?,
            },
            14 => {
                let v = take_vec(&mut b)?;
                let (all, rest) = v.as_chunks::<12>();
                if !rest.is_empty() {
                    return None;
                }
                let word = |r: &[u8; 12], i: usize| u32::from_le_bytes([r[i], r[i + 1], r[i + 2], r[i + 3]]);
                WalRecord::GgmTicketsUsed { runs: all.iter().map(|r| (word(r, 0), word(r, 4), word(r, 8))).collect() }
            }
            15 => WalRecord::FlowOrdersOpened { orders: take_hashes(&mut b)? },
            17 => {
                let (seq, v) = (take_u64(&mut b)?, take_vec(&mut b)?);
                let (all, rest) = v.as_chunks::<96>();
                if !rest.is_empty() {
                    return None;
                }
                WalRecord::TicketsReserved { seq, by: all.iter().map(|x| (x[..32].try_into().expect("32 bytes"), x[32..].try_into().expect("64 bytes"))).collect() }
            }
            16 => WalRecord::FlowOrderTaken { order: take_vec(&mut b)? },
            19 => WalRecord::RoundRelease {
                seq: take_u64(&mut b)?,
                round: take_u64(&mut b)?,
                batch_root: take(&mut b)?,
                layer: take_vec(&mut b)?,
            },
            18 => {
                let v = take_vec(&mut b)?;
                let (all, rest) = v.as_chunks::<40>();
                if !rest.is_empty() {
                    return None;
                }
                let word = |r: &[u8; 40], i: usize| u32::from_le_bytes([r[i], r[i + 1], r[i + 2], r[i + 3]]);
                WalRecord::GgmTicketOwners { owners: all.iter().map(|r| (word(r, 0), word(r, 4), r[8..].try_into().expect("32 bytes"))).collect() }
            }
            23 => WalRecord::ViewStatement(serde_json::from_slice(&take_vec(&mut b)?).ok()?),
            24 => WalRecord::ViewCertificate {
                number: take_u64(&mut b)?, round: take_u64(&mut b)?,
                phase: match take_u8(&mut b)? {
                    x if x == Phase::Prevote as u8 => Phase::Prevote,
                    x if x == Phase::Precommit as u8 => Phase::Precommit,
                    _ => return None,
                },
                cert: take_vec(&mut b)?,
            },
            20 => WalRecord::TibeLock {
                epoch: take_u64(&mut b)?,
                seq: take_u64(&mut b)?,
                pool: take_u64(&mut b)?,
                batch_id: take::<32>(&mut b)?,
            },
            21 => WalRecord::TibeEcho {
                pool: take_u64(&mut b)?,
                w_digest: take::<32>(&mut b)?,
            },
            22 => WalRecord::TibeZeta {
                seq: take_u64(&mut b)?,
                pool: take_u64(&mut b)?,
                w_digest: take::<32>(&mut b)?,
                zeta_wire: take_vec(&mut b)?,
            },
            _ => return None,
        };
        b.is_empty().then_some(rec)
    }
}

impl From<Damage> for WalError {
    fn from(d: Damage) -> Self {
        WalError::Corrupt { offset: d.offset, reason: d.reason }
    }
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

/// The votes that a member can give again, of one number. Without a quorum for a long time there is a round for each block, and nobody asks for the votes of an old one.
const VOTES: usize = 32;

/// A settled batch in a sequencer's log: its header, its script, and what is beside the state after it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub header: [u8; HEADER_BYTES],
    pub script: Vec<u8>,
    pub beside: Vec<u8>,
}

/// What the records of a log say together.
#[derive(Clone, Debug, Default)]
pub struct ReplayState {
    pub views: BTreeMap<u64, crate::wire::ViewWord>,
    pub certificates: BTreeMap<(u64, Phase), (u64, Vec<u8>)>,
    pub sequencer_preconfs: BTreeMap<u64, RecordedPreconf>,
    pub sequencer_proposals: BTreeMap<(u64, u8), (Digest, Vec<u8>)>,
    pub sequencer_settled: BTreeMap<u64, (Digest, u64)>,
    pub active_promised_var: u128,
    pub committee_stands: BTreeMap<u64, StandSnapshot>,
    /// By number, round and phase: those of the last [`VOTES`] rounds of each number.
    pub committee_votes: BTreeMap<(u64, u64, Phase), (Digest, Vec<u8>)>,
    /// Keep every spent round until the floor passes its number, even if its ballot ages out.
    pub round_releases: BTreeMap<(u64, u64), (Digest, Vec<u8>)>,
    pub committee_releases: BTreeMap<u64, Released>,
    pub committee_header_sigs: BTreeMap<u64, ([u8; HEADER_BYTES], [u8; 64], [u8; 64])>,
    /// Below the first number it says nothing any more, and of the pairs of slot encryption those before the second are used.
    pub committee_floor: (u64, u32),
    /// Durable `SignsOnce` Witness `Seal` votes by `log_seq`: `(inputs_root, zoda_da_root, vote_wire)`.
    pub witness_seals: BTreeMap<u64, ([u8; 32], [u8; 32], Vec<u8>)>,
    /// Durable `SignsOnce` `FlowBatchShare` partial decryptions by `(log_seq, venue_id)`: `(batch_digest, share_wire)`.
    pub flow_share_releases: BTreeMap<(u64, [u8; 32]), ([u8; 32], Vec<u8>)>,
    /// Durable `SignsOnce` single-use GGM ticket releases by `log_seq`: `(batch_digest, tickets, tickets_wire)`.
    /// This member's keys of windows of L1's clock, by epoch and window.
    pub window_releases: BTreeMap<(u64, u64), Vec<u8>>,
    pub ggm_ticket_releases: BTreeMap<u64, ([u8; 32], Vec<(u32, u32)>, Vec<u8>)>,
    /// Every ticket whose keys were given out, by slab and place. A floor takes none of them away.
    pub ggm_used: BTreeSet<(u32, u32)>,
    /// The key that this member signed each ticket to be the ticket of, by slab and place: the first that its log has. A floor takes none of them away.
    pub ggm_owners: BTreeMap<(u32, u32), [u8; 32]>,
    /// Every order of a flow curve that was in a sum this node gave a share of, by its escrow note. A floor takes none of them away: two sums that differ in one order say what it is.
    pub flow_opened: BTreeSet<[u8; 32]>,
    /// The orders of a flow curve that a sequencer proposed batches with.
    pub flow_taken: Vec<Vec<u8>>,
    /// The tickets that a sequencer gave last, and the batch that is to say so.
    pub reserved: Option<(u64, Vec<([u8; 32], [u8; 64])>)>,
    /// Where a sequencer's ledger is: the state that is in a file, with what is beside it, and the steps since by their batches.
    pub base: Option<(u64, Whole, Vec<u8>)>,
    pub steps: BTreeMap<u64, Step>,
    /// What a watchtower was shown, in that order.
    pub watchtower_preconfs: Vec<(Preconf, [u8; 64])>,
    /// Durable lattice TIBE post-lock single-syndrome guard (`Lock`-before-`ω` -> `Echo` -> `ζ` + pool erasure).
    pub tibe_guard: panzk_zkvm::solana_squared::lattice_tibe::LockGuard,
    /// Durable post-lock TIBE bindings by `(epoch, seq)` -> `(pool, batch_id)`. Never dropped across floors.
    pub tibe_locks: BTreeMap<(u64, u64), (u64, [u8; 32])>,
    /// Durable TIBE `Echo` challenge bindings by `pool` -> `w_digest`. Never dropped across floors.
    pub tibe_echoes: BTreeMap<u64, [u8; 32]>,
    /// Durable TIBE `ζ` releases by `seq` -> `(pool, w_digest, zeta_wire)` above floor (plus consumed marker in `tibe_guard`).
    pub tibe_zetas: BTreeMap<u64, (u64, [u8; 32], Vec<u8>)>,
    /// Pools whose `ζ` release has already consumed & erased the pool share (`pool -> (seq, w_digest)`). Never dropped across floors.
    pub tibe_consumed: BTreeMap<u64, (u64, [u8; 32])>,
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
            WalRecord::ViewStatement(w) => {
                if w.number >= self.committee_floor.0 && self.views.get(&w.number).is_none_or(|old|
                    old.view < w.view || old.view == w.view && old.report.is_none() && w.report.is_some()) {
                    self.views.insert(w.number, w.clone());
                }
            }
            WalRecord::ViewCertificate { number, round, phase, cert } => {
                let at = (*number, *phase);
                if *number >= self.committee_floor.0 && self.certificates.get(&at).is_none_or(|(was, _)| was < round) {
                    self.certificates.insert(at, (*round, cert.clone()));
                }
            }
            WalRecord::CommitteeBallot { seq, round, phase, batch_root, stand, vote_wire } => {
                self.committee_stands.insert(*seq, stand.clone());
                self.committee_votes.insert((*seq, *round, *phase), (*batch_root, vote_wire.clone()));
                let of = (*seq, 0, Phase::Prevote)..=(*seq, u64::MAX, Phase::Precommit);
                if self.committee_votes.range(of.clone()).count() > VOTES {
                    // Not the last precommit: whoever gathers that one may still need it.
                    let last = self.committee_votes.range(of.clone()).rev().find(|v| v.0.2 == Phase::Precommit).map(|v| *v.0);
                    let old = self.committee_votes.range(of).map(|v| *v.0).find(|k| Some(*k) != last);
                    old.map(|k| self.committee_votes.remove(&k));
                }
            }
            WalRecord::CommitteeRelease { seq, round, batch_root, stand, release_wire, slot_key } => {
                // The number is locked: nobody needs a layer of it any more, and its seeds stay no longer than they have to.
                self.round_releases.retain(|at, _| at.0 != *seq);
                self.committee_stands.insert(*seq, stand.clone());
                let r = Released { round: *round, root: *batch_root, release: release_wire.clone(), slot_key: slot_key.clone() };
                self.committee_releases.insert(*seq, r);
            }
            WalRecord::CommitteeHeaderSig { seq, header_bytes, signature, after_signature } => {
                self.committee_header_sigs.insert(*seq, (*header_bytes, *signature, *after_signature));
            }
            WalRecord::CommitteeFloor { seq, pairs } => {
                self.committee_floor = (self.committee_floor.0.max(*seq), self.committee_floor.1.max(*pairs));
                let from = self.committee_floor.0;
                self.views = self.views.split_off(&from);
                self.certificates = self.certificates.split_off(&(from, Phase::Prevote));
                self.committee_stands = self.committee_stands.split_off(&from);
                self.committee_votes = self.committee_votes.split_off(&(from, 0, Phase::Prevote));
                self.round_releases = self.round_releases.split_off(&(from, 0));
                self.committee_releases = self.committee_releases.split_off(&from);
                self.committee_header_sigs = self.committee_header_sigs.split_off(&from);
                self.witness_seals = self.witness_seals.split_off(&from);
                self.flow_share_releases = self.flow_share_releases.split_off(&(from, [0; 32]));
                self.ggm_ticket_releases = self.ggm_ticket_releases.split_off(&from);
                self.tibe_zetas = self.tibe_zetas.split_off(&from);
            }
            WalRecord::LedgerBase { seq, whole, beside } => {
                self.base = Some((*seq, *whole, beside.clone()));
                self.steps = self.steps.split_off(seq);
            }
            WalRecord::LedgerStep { seq, header_bytes, script, beside } => {
                self.steps.insert(*seq, Step { header: *header_bytes, script: script.clone(), beside: beside.clone() });
            }
            WalRecord::WatchtowerPreconf { preconf, signature } => self.watchtower_preconfs.push((*preconf, *signature)),
            WalRecord::WitnessAnchorSeal { log_seq, inputs_root, zoda_da_root, vote_wire } => {
                if *log_seq >= self.committee_floor.0 {
                    self.witness_seals.insert(*log_seq, (*inputs_root, *zoda_da_root, vote_wire.clone()));
                }
            }
            WalRecord::FlowShareRelease { log_seq, venue_id, batch_digest, orders, share_wire } => {
                self.flow_opened.extend(orders);
                if *log_seq >= self.committee_floor.0 {
                    self.flow_share_releases.insert((*log_seq, *venue_id), (*batch_digest, share_wire.clone()));
                }
            }
            WalRecord::GgmTicketRelease { log_seq, batch_digest, tickets, tickets_wire } => {
                self.ggm_used.extend(tickets);
                if *log_seq >= self.committee_floor.0 {
                    self.ggm_ticket_releases.insert(*log_seq, (*batch_digest, tickets.clone(), tickets_wire.clone()));
                }
            }
            WalRecord::WindowRelease { epoch, window, key_wire } => {
                self.window_releases.entry((*epoch, *window)).or_insert_with(|| key_wire.clone());
            }
            WalRecord::GgmTicketsUsed { runs } => self.ggm_used.extend(runs.iter().flat_map(|&(slab, first, last)| (first..=last).map(move |j| (slab, j)))),
            WalRecord::FlowOrdersOpened { orders } => self.flow_opened.extend(orders),
            WalRecord::GgmTicketOwners { owners } => {
                for (slab, j, owner) in owners {
                    self.ggm_owners.entry((*slab, *j)).or_insert(*owner);
                }
            }
            WalRecord::TicketsReserved { seq, by } => self.reserved = Some((*seq, by.clone())),
            WalRecord::RoundRelease { seq, round, batch_root, layer } => {
                if *seq >= self.committee_floor.0 {
                    self.round_releases.entry((*seq, *round)).or_insert_with(|| (*batch_root, layer.clone()));
                }
            }
            WalRecord::FlowOrderTaken { order } => self.flow_taken.push(order.clone()),
            WalRecord::TibeLock { epoch, seq, pool, batch_id } => {
                let _ = self.tibe_guard.bind_after_lock(*epoch, *seq, *pool, *batch_id);
                self.tibe_locks.entry((*epoch, *seq)).or_insert((*pool, *batch_id));
            }
            WalRecord::TibeEcho { pool, w_digest } => {
                let _ = self.tibe_guard.record_echo(*pool, *w_digest);
                self.tibe_echoes.entry(*pool).or_insert(*w_digest);
            }
            WalRecord::TibeZeta { seq, pool, w_digest, zeta_wire } => {
                let _ = self.tibe_guard.consume_for_zeta(*pool, *w_digest);
                self.tibe_consumed.entry(*pool).or_insert((*seq, *w_digest));
                if *seq >= self.committee_floor.0 && !zeta_wire.is_empty() {
                    self.tibe_zetas.entry(*seq).or_insert((*pool, *w_digest, zeta_wire.clone()));
                }
            }
        }
    }
}

/// The records of a log, and where the last whole one ends.
fn scan(raw: &[u8]) -> Result<(Vec<WalRecord>, usize), WalError> {
    FRAMES.scan(raw, |seq, payload| WalRecord::from_bytes(payload).ok_or(WalError::Foreign { seq }))
}

/// Where a write can fail: what [`Wal::append`] and [`Wal::compact`] have done by then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Point {
    /// The frame is in the file, and not durable.
    Appended,
    /// The file has its old length again.
    TakenBack,
    /// The new log is durable beside the old one.
    Beside,
    /// It has the old one's name.
    Renamed,
}

/// The records `all` as a whole log under a key of its own, durable, in the file beside the log. It is the log once it has the log's name.
fn beside(dir: &Path, all: &[WalRecord]) -> Result<(PathBuf, Key), WalError> {
    let tmp = dir.join("node.wal.tmp");
    let io = |source| WalError::Io { path: tmp.clone(), source };
    let key = Frames::fresh_key().map_err(io)?;
    let mut too_large = None;
    let payloads = all.iter().map(WalRecord::to_bytes).inspect(|p| too_large = too_large.or((p.len() > MAX_PAYLOAD).then_some(p.len())));
    let written = FRAMES.beside(&tmp, &key, payloads);
    match (too_large, written) {
        (Some(len), _) => Err(WalError::TooLarge(len)),
        (None, Err(source)) => Err(io(source)),
        (None, Ok(_)) => Ok((tmp, key)),
    }
}

/// An open log.
pub struct Wal {
    dir: PathBuf,
    path: PathBuf,
    file: File,
    /// The key of the file that has the log's name.
    key: Key,
    next_seq: u64,
    truncated_torn_bytes: u64,
    /// See [`WalError::Unsure`].
    unsure: bool,
    /// Why the last write did not get to the disk.
    trouble: Option<String>,
    /// Where it fails, for tests.
    fails: Vec<Point>,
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
        let raw = match fs::read(&path) {
            Ok(raw) => raw,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => vec![],
            Err(source) => return Err(WalError::Io { path, source }),
        };

        let (records, offset) = scan(&raw)?;
        let (expected_seq, truncated_torn_bytes) = (records.len() as u64, (raw.len() - offset) as u64);

        let had = FRAMES.key_of(&raw)?;
        let key = match had {
            Some(key) => key,
            None => {
                // No log yet.
                let (tmp, key) = beside(&dir, &[])?;
                fs::rename(&tmp, &path).map_err(|source| WalError::Io { path: path.clone(), source })?;
                key
            }
        };
        let mut file = OpenOptions::new().read(true).write(true).open(&path).map_err(|source| WalError::Io { path: path.clone(), source })?;
        if had.is_some() && truncated_torn_bytes > 0 {
            file.set_len(offset as u64).map_err(|source| WalError::Io { path: path.clone(), source })?;
        }
        // A process that was killed may have left a record, or the name of a new log, that is read here and that the disk does not have. What it says is said again, so it is durable first
        // (Lean `tooth_what_is_read_must_be_durable`).
        file.sync_all().map_err(|source| WalError::Io { path: path.clone(), source })?;
        sync_dir(&dir)?;
        if let Some(above) = dir.parent().filter(|p| !p.as_os_str().is_empty()) {
            sync_dir(above)?;
        }
        file.seek(SeekFrom::End(0)).map_err(|source| WalError::Io { path: path.clone(), source })?;

        Ok((
            Wal {
                dir,
                path,
                file,
                key,
                next_seq: expected_seq,
                truncated_torn_bytes,
                unsure: false,
                trouble: None, fails: vec![],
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

    fn done(&self, step: Point) -> std::io::Result<()> {
        if self.fails.contains(&step) { Err(std::io::Error::other(format!("failed at {step:?}"))) } else { Ok(()) }
    }

    /// Append `record` and immediately `fsync` to stable storage before returning its frame sequence number.
    pub fn append(&mut self, record: &WalRecord) -> Result<u64, WalError> {
        let r = self.append_now(record);
        self.trouble = r.as_ref().err().map(|e| e.to_string());
        r
    }

    /// Why nothing gets into this log now, and so nothing is signed: its last write failed.
    pub fn trouble(&self) -> Option<&str> {
        self.trouble.as_deref()
    }

    /// Whether each write fails from here on, as on a full disk: for tests.
    #[doc(hidden)]
    pub fn refuse(&mut self, on: bool) {
        self.fails = if on { vec![Point::Appended] } else { vec![] };
    }

    /// Before replacing any data needed to replay the current log, ensure
    /// that the open file still describes the state on disk.
    pub(crate) fn ensure_current(&self) -> Result<(), WalError> {
        if self.unsure { Err(WalError::Unsure) } else { Ok(()) }
    }

    #[cfg(feature = "node-tests")]
    #[doc(hidden)]
    pub fn interrupt_after_rename(&mut self) {
        self.fails = vec![Point::Renamed];
    }

    fn append_now(&mut self, record: &WalRecord) -> Result<u64, WalError> {
        self.ensure_current()?;
        let payload = record.to_bytes();
        if payload.len() > MAX_PAYLOAD {
            return Err(WalError::TooLarge(payload.len()));
        }
        let seq = self.next_seq;
        let frame = FRAMES.frame(&self.key, seq, &payload);

        let start_pos = self.file.seek(SeekFrom::End(0)).map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        if let Err(source) = self.file.write_all(&frame).and_then(|()| self.done(Point::Appended)).and_then(|()| self.file.sync_all()) {
            // Whoever asked is told that it was not written, and may write another in its place: so it is gone, also from the disk, or this log is not written to again.
            self.unsure = self.file.set_len(start_pos).and_then(|()| self.done(Point::TakenBack)).and_then(|()| self.file.sync_all()).is_err();
            return Err(WalError::Io { path: self.path.clone(), source });
        }
        self.next_seq += 1;
        Ok(seq)
    }

    /// Atomically compact the WAL into `retained` records via temp-file write + `fsync` + atomic `rename` + dir `fsync`.
    pub fn compact(&mut self, retained: &[WalRecord]) -> Result<(), WalError> {
        let r = self.compact_now(retained);
        self.trouble = r.as_ref().err().map(|e| e.to_string());
        r
    }

    fn compact_now(&mut self, retained: &[WalRecord]) -> Result<(), WalError> {
        self.ensure_current()?;
        // Under a key of its own: nothing that is left of the old log on the disk is a frame of the new one.
        let (tmp_path, key) = beside(&self.dir, retained)?;
        self.done(Point::Beside).map_err(|source| WalError::Io { path: tmp_path.clone(), source })?;
        // From here on the open file may be one without a name, and what is appended to it nobody would read.
        self.unsure = true;
        fs::rename(&tmp_path, &self.path).map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        self.key = key;
        self.done(Point::Renamed).map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        sync_dir(&self.dir)?;
        self.file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(&self.path)
            .map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        self.file.seek(SeekFrom::End(0)).map_err(|source| WalError::Io { path: self.path.clone(), source })?;
        self.next_seq = retained.len() as u64;
        self.truncated_torn_bytes = 0;
        self.unsure = false;
        Ok(())
    }

    /// Journal a layer only for the precommit already on disk. A retry reads
    /// the original ciphertext instead of sealing a second time with one key.
    pub(crate) fn record_round_release(
        &mut self, replay: &mut ReplayState, seq: u64, round: u64, root: Digest,
        make: impl FnOnce() -> Option<Vec<u8>>,
    ) -> Result<Option<Vec<u8>>, String> {
        let conflict = || WalError::SignsOnceConflict { log_seq: seq, what: "round release" }.to_string();
        if seq < replay.committee_floor.0 {
            return Err(conflict());
        }
        if let Some((was, wire)) = replay.round_releases.get(&(seq, round)) {
            return if *was == root { Ok(Some(wire.clone())) } else { Err(conflict()) };
        }
        if replay.committee_votes.get(&(seq, round, Phase::Precommit)).map(|v| v.0) != Some(root)
            || replay.committee_releases.contains_key(&seq)
        {
            return Err(conflict());
        }
        let Some(layer) = make() else { return Ok(None) };
        let r = WalRecord::RoundRelease { seq, round, batch_root: root, layer: layer.clone() };
        self.append(&r).map_err(|e| e.to_string())?;
        replay.apply(&r);
        Ok(Some(layer))
    }

    /// `SignsOnce` WAL-before-sign guard for Alpenglow `< 150 ms` `ANCHOR(inputs_root, zoda_da_root)` Witness `Seal` votes.
    /// Appends and `fsync`s [`WalRecord::WitnessAnchorSeal`] BEFORE returning any signature or `QAx` vote bytes.
    pub fn record_witness_seal_once(
        &mut self,
        replay: &mut ReplayState,
        log_seq: u64,
        inputs_root: [u8; 32],
        zoda_da_root: [u8; 32],
        make_vote: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<Vec<u8>, String> {
        let mut pair = [0u8; 64];
        pair[..32].copy_from_slice(&inputs_root);
        pair[32..].copy_from_slice(&zoda_da_root);
        let cand_dg = crate::honest_cores::digest_words4("solana-squared.witness-seal/v1", &pair);
        let existing: Vec<(u64, u64, u64, [u64; 4])> = replay
            .witness_seals
            .get(&log_seq)
            .map(|(was_in, was_da, _)| {
                let mut p = [0u8; 64];
                p[..32].copy_from_slice(was_in);
                p[32..].copy_from_slice(was_da);
                (1, log_seq, 0, crate::honest_cores::digest_words4("solana-squared.witness-seal/v1", &p))
            })
            .into_iter()
            .collect();
        match crate::honest_cores::signs_once_decide(replay.committee_floor.0, 1, log_seq, 0, &cand_dg, &existing) {
            crate::honest_cores::HonestDecision::Refuse => {
                let what = if log_seq < replay.committee_floor.0 { "witness_anchor_seal below floor" } else { "witness_anchor_seal" };
                return Err(WalError::SignsOnceConflict { log_seq, what }.to_string());
            }
            crate::honest_cores::HonestDecision::Replay => {
                if let Some((was_in, was_da, was_vote)) = replay.witness_seals.get(&log_seq)
                    && (*was_in, *was_da) == (inputs_root, zoda_da_root)
                {
                    return Ok(was_vote.clone());
                }
                return Err(WalError::SignsOnceConflict { log_seq, what: "witness_anchor_seal" }.to_string());
            }
            crate::honest_cores::HonestDecision::WriteThenSign => {}
        }
        let vote_wire = make_vote()?;
        let rec = WalRecord::WitnessAnchorSeal { log_seq, inputs_root, zoda_da_root, vote_wire: vote_wire.clone() };
        self.append(&rec).map_err(|e| e.to_string())?;
        replay.apply(&rec);
        Ok(vote_wire)
    }

    /// `SignsOnce` WAL-before-release guard for a member's entire Flow contribution.
    /// Appends and `fsync`s [`WalRecord::FlowShareRelease`] BEFORE any partial decryption leaves the node.
    pub fn record_flow_share_once(
        &mut self,
        replay: &mut ReplayState,
        log_seq: u64,
        venue_id: [u8; 32],
        batch_digest: [u8; 32],
        orders: &[[u8; 32]],
        make_share: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<Vec<u8>, String> {
        let venue_tag = u64::from_le_bytes(*venue_id.first_chunk::<8>().expect("8 bytes"));
        let cand_dg = crate::honest_cores::bytes32_to_words4(&batch_digest);
        let existing: Vec<(u64, u64, u64, [u64; 4])> = replay
            .flow_share_releases
            .get(&(log_seq, venue_id))
            .map(|(was_dg, _)| (2, log_seq, venue_tag, crate::honest_cores::bytes32_to_words4(was_dg)))
            .into_iter()
            .collect();
        match crate::honest_cores::signs_once_decide(replay.committee_floor.0, 2, log_seq, venue_tag, &cand_dg, &existing) {
            crate::honest_cores::HonestDecision::Refuse => {
                let what = if log_seq < replay.committee_floor.0 { "flow_share_release below floor" } else { "flow_share_release" };
                return Err(WalError::SignsOnceConflict { log_seq, what }.to_string());
            }
            crate::honest_cores::HonestDecision::Replay => {
                if let Some((was_digest, was_share)) = replay.flow_share_releases.get(&(log_seq, venue_id))
                    && *was_digest == batch_digest
                {
                    return Ok(was_share.clone());
                }
                return Err(WalError::SignsOnceConflict { log_seq, what: "flow_share_release" }.to_string());
            }
            crate::honest_cores::HonestDecision::WriteThenSign => {}
        }
        // The difference of two sums that this member opened is what one of them has more: an order by itself, if that is all.
        if let Some(o) = orders.iter().find(|o| replay.flow_opened.contains(*o)) {
            return Err(WalError::OpenedBefore { log_seq, what: format!("order {}", hex::encode(o)) }.to_string());
        }
        let share_wire = make_share()?;
        let rec = WalRecord::FlowShareRelease { log_seq, venue_id, batch_digest, orders: orders.to_vec(), share_wire: share_wire.clone() };
        self.append(&rec).map_err(|e| e.to_string())?;
        replay.apply(&rec);
        Ok(share_wire)
    }

    /// This member's key of `window` of `epoch`: the log's, or the one that `make` makes, which is in the log when this returns. Whoever asks again has the same, also after a restart between the two
    /// (Lean `ForcedWindowLife.a_restart_between_the_log_and_the_word`).
    pub fn record_window_release(&mut self, replay: &mut ReplayState, (epoch, window): (u64, u64), make: impl FnOnce() -> Result<Vec<u8>, String>) -> Result<Vec<u8>, String> {
        if let Some(was) = replay.window_releases.get(&(epoch, window)) {
            return Ok(was.clone());
        }
        let r = WalRecord::WindowRelease { epoch, window, key_wire: make()? };
        self.append(&r).map_err(|e| e.to_string())?;
        replay.apply(&r);
        Ok(replay.window_releases[&(epoch, window)].clone())
    }

    /// `SignsOnce` WAL-before-release guard for single-use GGM ticket keys of unified-log `log_seq`.
    /// A ticket that was opened at one number is opened at no other.
    /// Appends and `fsync`s [`WalRecord::GgmTicketRelease`] BEFORE any GGM ticket key leaves the node. `tickets` are those whose keys `make_tickets` gives.
    pub fn record_ggm_release_once(
        &mut self,
        replay: &mut ReplayState,
        log_seq: u64,
        batch_digest: [u8; 32],
        tickets: &[(u32, u32)],
        make_tickets: impl FnOnce() -> Result<Vec<u8>, String>,
    ) -> Result<Vec<u8>, String> {
        let cand_dg = crate::honest_cores::bytes32_to_words4(&batch_digest);
        let existing: Vec<(u64, u64, u64, [u64; 4])> = replay
            .ggm_ticket_releases
            .get(&log_seq)
            .map(|(was_dg, ..)| (3, log_seq, 0, crate::honest_cores::bytes32_to_words4(was_dg)))
            .into_iter()
            .collect();
        match crate::honest_cores::signs_once_decide(replay.committee_floor.0, 3, log_seq, 0, &cand_dg, &existing) {
            crate::honest_cores::HonestDecision::Refuse => {
                let what = if log_seq < replay.committee_floor.0 { "ggm_ticket_release below floor" } else { "ggm_ticket_release" };
                return Err(WalError::SignsOnceConflict { log_seq, what }.to_string());
            }
            crate::honest_cores::HonestDecision::Replay => {
                if let Some((was_digest, _, was_tickets)) = replay.ggm_ticket_releases.get(&log_seq)
                    && *was_digest == batch_digest
                {
                    return Ok(was_tickets.clone());
                }
                return Err(WalError::SignsOnceConflict { log_seq, what: "ggm_ticket_release" }.to_string());
            }
            crate::honest_cores::HonestDecision::WriteThenSign => {}
        }
        if let Some((slab, j)) = tickets.iter().find(|t| replay.ggm_used.contains(*t)) {
            return Err(WalError::OpenedBefore { log_seq, what: format!("ticket {j} of slab {slab}") }.to_string());
        }
        let tickets_wire = make_tickets()?;
        let rec = WalRecord::GgmTicketRelease { log_seq, batch_digest, tickets: tickets.to_vec(), tickets_wire: tickets_wire.clone() };
        self.append(&rec).map_err(|e| e.to_string())?;
        replay.apply(&rec);
        Ok(tickets_wire)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::durable::{FRAME_HEADER, HEAD};

    #[test]
    fn a_precommit_release_is_once_per_number_and_round() {
        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        let mut replay = ReplayState::default();
        let a = [1; 50];
        let b = [2; 50];
        assert!(wal.record_round_release(&mut replay, 7, 0, a, || panic!()).is_err());
        for (round, root) in [(0, a), (1, b)] {
            let r = WalRecord::CommitteeBallot {
                seq: 7, round, phase: Phase::Precommit, batch_root: root,
                stand: StandSnapshot { locked: Some((round, root)), ..StandSnapshot::default() },
                vote_wire: vec![0],
            };
            wal.append(&r).unwrap();
            replay.apply(&r);
            assert_eq!(wal.record_round_release(&mut replay, 7, round, root, || Some(root.to_vec())).unwrap(), Some(root.to_vec()));
        }
        drop(wal);
        let (mut wal, records) = Wal::open(dir.path()).unwrap();
        wal.compact(&records).unwrap();
        drop(wal);
        let (mut wal, records) = Wal::open(dir.path()).unwrap();
        let mut state = ReplayState::from_records(&records);
        assert_eq!(state.round_releases.len(), 2);
        assert_eq!(wal.record_round_release(&mut state, 7, 1, b, || panic!()).unwrap(), Some(b.to_vec()));
        assert!(wal.record_round_release(&mut state, 7, 0, b, || panic!()).is_err());
        assert!(state.committee_releases.is_empty() && state.witness_seals.is_empty());
        state.apply(&WalRecord::CommitteeFloor { seq: 8, pairs: 0 });
        assert!(state.round_releases.is_empty());
        assert!(wal.record_round_release(&mut state, 7, 1, b, || panic!()).is_err());
    }

    #[test]
    fn packed_steps_reopen_and_old_steps_still_read() {
        let mut script = vec![0, 255, 0];
        let legacy = br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0],"keys":["AB","zz"],"flow_paid_hex":"0"}"#;
        script.extend_from_slice(legacy);
        script.extend_from_slice(&crate::book::PublicPart {
            keys: vec![vec![0xab; 1 << 16].into()],
            opened_ggm_hex: vec![vec![0xfe; 1 << 17].into()],
            ..Default::default()
        }.to_bytes());
        script.extend_from_slice(b"00AAbbXXX123");
        let step = WalRecord::LedgerStep { seq: 7, header_bytes: [8; HEADER_BYTES], script: script.clone(), beside: vec![9] };
        let mut old = vec![9];
        put_u64(&mut old, 7);
        old.extend_from_slice(&[8; HEADER_BYTES]);
        put_bytes(&mut old, &script);
        put_bytes(&mut old, &[9]);
        let packed = step.to_bytes();
        assert!(packed.len() * 10 < old.len() * 6);
        for bytes in [&old, &packed] {
            assert_eq!(WalRecord::from_bytes(bytes).unwrap(), step);
            assert!(WalRecord::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        }
        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        wal.append(&step).unwrap();
        drop(wal);
        let (mut wal, records) = Wal::open(dir.path()).unwrap();
        assert_eq!(records, [step.clone()]);
        wal.compact(&records).unwrap();
        drop(wal);
        assert_eq!(Wal::open(dir.path()).unwrap().1, [step]);

        let mut field = vec![];
        crate::wire::packed::write(&mut field, &script);
        let read = |b, max| crate::wire::packed::read(&mut crate::wire::BinReader::new(b), max);
        let expanded = read(&field, script.len()).unwrap();
        assert_eq!(expanded, script);
        let restored = &expanded[3..3 + legacy.len()];
        assert_eq!(crate::book::PublicPart::locked(restored).unwrap(), crate::book::PublicPart::locked(legacy).unwrap());
        assert!(read(&field, script.len() - 1).is_none());
        for cut in [0, 3, 4, 20, field.len() - 1] {
            assert!(read(&field[..cut], usize::MAX).is_none());
        }
        assert!(read(&[4, 0, 0, 128, 255, 255, 255, 255], MAX_PAYLOAD).is_none());
        assert!(read(&[4, 0, 0, 128, 0, 0, 0, 128], MAX_PAYLOAD).is_none());
    }

    #[test]
    fn wishes_and_certificates_survive_compaction_without_regression() {
        use crate::wire::{ViewReport, ViewWord};
        let dir = tempfile::tempdir().unwrap();
        let (mut log, _) = Wal::open(dir.path()).unwrap();
        let word = |view, status: bool| WalRecord::ViewStatement(ViewWord {
            number: 5, view, member: 3, signature_hex: "abcd".to_owned(),
            report: status.then_some(ViewReport { tip: [1; 4], prior: Some(([2; 4], "ac".to_owned())) }),
        });
        let cert = |round, phase| WalRecord::ViewCertificate { number: 5, round, phase, cert: vec![round as u8] };
        let records = [word(3, false), word(3, true), word(2, true), word(3, false),
            cert(2, Phase::Prevote), cert(1, Phase::Prevote), cert(2, Phase::Precommit)];
        for rec in &records { log.append(rec).unwrap(); }
        log.compact(&records).unwrap();
        drop(log);
        let (_, r) = Wal::open(dir.path()).unwrap();
        let mut said = ReplayState::from_records(&r);
        assert_eq!(WalRecord::ViewStatement(said.views[&5].clone()), word(3, true));
        for phase in [Phase::Prevote, Phase::Precommit] {
            assert_eq!(said.certificates[&(5, phase)], (2, vec![2]));
        }
        said.apply(&WalRecord::CommitteeFloor { seq: 6, pairs: 1 });
        assert!(said.views.is_empty() && said.certificates.is_empty());
    }

    fn sample_records() -> Vec<WalRecord> {
        let mut stand = StandSnapshot::default();
        stand.prevoted = Some(90_000);
        stand.locked = Some((90_000, [0xAB; 50]));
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
                round: 90_000,
                phase: Phase::Precommit,
                batch_root: [0xAB; 50],
                stand: stand.clone(),
                vote_wire: vec![1, 2, 3, 4, 5],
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
                after_signature: [0x89; 64],
            },
            WalRecord::SequencerSettled {
                seq: 0,
                post_state: [0x99; 50],
                released_var: 500_000,
            },
            WalRecord::WatchtowerPreconf { preconf: Preconf { instance: [0x11; 32], slot: 8, seq: 7, digest: [0x55; 32] }, signature: [0x66; 64] },
            WalRecord::LedgerBase { seq: 64, whole: Whole { bytes: 1 << 40, root: [0x12; 50] }, beside: vec![7; 9] },
            WalRecord::LedgerStep { seq: 64, header_bytes: [0x13; HEADER_BYTES], script: vec![1; 70], beside: vec![] },
            WalRecord::WitnessAnchorSeal { log_seq: 65, inputs_root: [0x21; 32], zoda_da_root: [0x22; 32], vote_wire: vec![0x31; 68] },
            WalRecord::FlowShareRelease { log_seq: 65, venue_id: [0x41; 32], batch_digest: [0x42; 32], orders: vec![[0x44; 32], [0x45; 32]], share_wire: vec![0x43; 128] },
            WalRecord::FlowOrdersOpened { orders: vec![[0x46; 32]] },
            WalRecord::FlowOrderTaken { order: vec![0x47; 77] },
            WalRecord::TicketsReserved { seq: 65, by: vec![([0x48; 32], [0x49; 64]), ([0x4a; 32], [0x4b; 64])] },
            WalRecord::GgmTicketRelease { log_seq: 65, batch_digest: [0x51; 32], tickets: vec![(0, 7), (3, u32::MAX)], tickets_wire: vec![0x52; 96] },
            WalRecord::RoundRelease { seq: 65, round: 3, batch_root: [0x55; 50], layer: vec![0x56; 425] },
            WalRecord::GgmTicketsUsed { runs: vec![(0, 7, 7), (3, 9, 12)] },
            WalRecord::GgmTicketOwners { owners: vec![(0, 7, [0x53; 32]), (3, u32::MAX, [0x54; 32])] },
            WalRecord::TibeLock { epoch: 0, seq: 65, pool: 65, batch_id: [0x61; 32] },
            WalRecord::TibeEcho { pool: 65, w_digest: [0x62; 32] },
            WalRecord::ViewStatement(crate::wire::ViewWord {
                number: 65,
                view: 3,
                member: 2,
                report: Some(crate::wire::ViewReport { tip: [1; 4], prior: Some(([2; 4], "ab".to_owned())) }),
                signature_hex: "cd".to_owned(),
            }),
            WalRecord::ViewCertificate { number: 65, round: 2, phase: Phase::Prevote, cert: vec![0x71; 32] },
            WalRecord::TibeZeta { seq: 65, pool: 65, w_digest: [0x62; 32], zeta_wire: vec![0x63; 64] },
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
        OpenOptions::new().append(true).open(&path).unwrap().write_all(&FRAMES.magic).unwrap();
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
        assert_eq!(replay.committee_stands[&0].locked, Some((90_000, [0xAB; 50])));

        wal.compact(&expected[1..3]).unwrap();
        drop(wal);
        let (_, compacted) = Wal::open(tmp.path()).unwrap();
        assert_eq!(compacted, expected[1..3]);
    }

    /// A floor takes with it what was said below it and nothing else, wherever it is in the log, and never comes down.
    #[test]
    fn a_floor_keeps_what_was_said_from_there_on() {
        let of = |n: u64| {
            let mut l = sample_records()[1..4].to_vec();
            for r in &mut l {
                match r {
                    WalRecord::CommitteeBallot { seq, .. } | WalRecord::CommitteeRelease { seq, .. } | WalRecord::CommitteeHeaderSig { seq, .. } => *seq = n,
                    _ => {}
                }
            }
            l
        };
        let floor = |seq, pairs| WalRecord::CommitteeFloor { seq, pairs };
        let all: Vec<_> = (0..5).flat_map(of).chain([floor(3, 2), floor(1, 0)]).collect();
        let s = ReplayState::from_records(&all);
        assert_eq!(s.committee_floor, (3, 2));
        assert_eq!(s.committee_stands.keys().chain(s.committee_releases.keys()).chain(s.committee_header_sigs.keys()).copied().collect::<Vec<_>>(), [3, 4, 3, 4, 3, 4]);
        assert_eq!(s.committee_votes.keys().map(|k| k.0).collect::<Vec<_>>(), [3, 4]);
    }

    #[test]
    fn flow_share_payload_matches_node_log_signs() {
        let record = sample_records().into_iter().find(|r| matches!(r, WalRecord::FlowShareRelease { .. })).unwrap();
        let mut bytes = vec![12, 65, 0, 0, 0, 0, 0, 0, 0];
        bytes.extend([0x41; 32]);
        bytes.extend([0x42; 32]);
        let header = bytes.len();
        bytes.extend([64, 0, 0, 0]);
        bytes.extend([0x44; 32]);
        bytes.extend([0x45; 32]);
        bytes.extend([128, 0, 0, 0]);
        bytes.extend([0x43; 128]);
        assert_eq!(record.to_bytes(), bytes);
        assert_eq!(WalRecord::from_bytes(&bytes), Some(record));
        bytes.push(0);
        assert!(WalRecord::from_bytes(&bytes).is_none());
        bytes.truncate(header);
        bytes.extend([1, 0, 0, 0, 0x44, 0, 0, 0, 0]);
        assert!(WalRecord::from_bytes(&bytes).is_none());
    }

    #[test]
    fn a_damaged_length_cannot_hide_a_later_frame() {
        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        let path = wal.path().to_path_buf();
        let floor = |seq| WalRecord::CommitteeFloor { seq, pairs: 0 };
        for n in 0..3 {
            wal.append(&floor(n)).unwrap();
        }
        drop(wal);
        let mut bytes = fs::read(&path).unwrap();
        let frame = FRAME_HEADER + floor(0).to_bytes().len();
        // Every proper prefix of the last append leaves the first two records.
        for cut in HEAD + 2 * frame..bytes.len() {
            let (records, end) = scan(&bytes[..cut]).unwrap();
            assert_eq!(end, HEAD + 2 * frame);
            assert_eq!(records, [floor(0), floor(1)]);
        }
        // The middle frame claims all the remaining bytes, or extends past EOF.
        for len in [(2 * frame - FRAME_HEADER) as u32, 141] {
            bytes[HEAD + frame + 4..HEAD + frame + 8].copy_from_slice(&len.to_le_bytes());
            fs::write(&path, &bytes).unwrap();
            assert!(matches!(Wal::open(dir.path()), Err(WalError::Corrupt { offset, .. }) if offset == (HEAD + frame) as u64));
            assert_eq!(fs::read(&path).unwrap(), bytes);
        }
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
        torn_payload.extend_from_slice(&FRAMES.magic);
        torn_payload.extend_from_slice(&100u32.to_le_bytes());
        torn_payload.extend_from_slice(&(expected.len() as u64).to_le_bytes());
        torn_payload.extend_from_slice(&[0xAA; 8]);
        torn_payload.extend_from_slice(&[0xFF; 37]); // only 37 of 100 payload bytes written before crash
        fs::write(&wal_path, &torn_payload).unwrap();
        let (mut wal, rec2) = Wal::open(tmp.path()).unwrap();
        assert_eq!(wal.truncated_torn_bytes(), (FRAME_HEADER + 37) as u64);
        assert_eq!(rec2, expected);
        let extra = WalRecord::SequencerSettled { seq: 1, post_state: [0x44; 50], released_var: 0 };
        assert_eq!(wal.append(&extra).unwrap(), expected.len() as u64);
        drop(wal);
        let (_, rec3) = Wal::open(tmp.path()).unwrap();
        assert_eq!(rec3.len(), expected.len() + 1);

        // 3. Mid-file bit flip -> detected and rejected rather than silently swallowed!
        let mut mid_corrupt = fs::read(&wal_path).unwrap();
        mid_corrupt[HEAD + FRAME_HEADER + 2] ^= 0x01;
        fs::write(&wal_path, &mid_corrupt).unwrap();
        assert!(matches!(Wal::open(tmp.path()), Err(WalError::Corrupt { .. })));
    }

    /// An append that failed is not there, and one that could not be taken back is the last that this process tries: it does not know whether the next life will read it.
    #[test]
    fn a_write_that_failed_is_taken_back_or_the_last() {
        let all = sample_records();
        for fails in [vec![Point::Appended], vec![Point::Appended, Point::TakenBack]] {
            let dir = tempfile::tempdir().unwrap();
            let (mut wal, _) = Wal::open(dir.path()).unwrap();
            wal.append(&all[0]).unwrap();
            let before = wal.bytes();
            wal.fails = fails.clone();
            assert!(matches!(wal.append(&all[1]), Err(WalError::Io { .. })));
            wal.fails.clear();
            assert_eq!(wal.bytes(), before);
            let sure = fails.len() == 1;
            match wal.append(&all[2]) {
                Ok(n) => assert!(sure && n == 1),
                Err(e) => assert!(!sure && matches!(e, WalError::Unsure) && matches!(wal.compact(&all[..1]), Err(WalError::Unsure))),
            }
            drop(wal);
            let (mut wal, read) = Wal::open(dir.path()).unwrap();
            assert_eq!(read, if sure { vec![all[0].clone(), all[2].clone()] } else { vec![all[0].clone()] });
            wal.append(&all[3]).unwrap();
        }
    }

    /// Wherever a log that is written anew stops, there is the old one or the new one, whole; and no record goes to a file that has lost its name.
    #[test]
    fn a_log_written_anew_is_the_old_one_or_the_new_one() {
        let all = sample_records();
        for (step, renamed) in [(Point::Beside, false), (Point::Renamed, true)] {
            let dir = tempfile::tempdir().unwrap();
            let (mut wal, _) = Wal::open(dir.path()).unwrap();
            all[..3].iter().for_each(|r| drop(wal.append(r).unwrap()));
            wal.fails = vec![step];
            assert!(matches!(wal.compact(&all[1..2]), Err(WalError::Io { .. })));
            wal.fails.clear();
            let next = wal.append(&all[3]);
            assert_eq!(next.is_err(), renamed, "{next:?}");
            drop(wal);
            let want = if renamed { all[1..2].to_vec() } else { all[..4].to_vec() };
            assert_eq!(Wal::open(dir.path()).unwrap().1, want, "{step:?}");
        }
    }

    /// A record that is whole and that this program does not know is another version's, and the log is left as it is.
    #[test]
    fn a_log_of_another_version_is_called_that_and_kept() {
        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        wal.append(&sample_records()[0]).unwrap();
        let path = wal.path().to_path_buf();
        drop(wal);
        let payload = [&sample_records()[1].to_bytes()[..], &[7; 32]].concat();
        let mut b = fs::read(&path).unwrap();
        let key = FRAMES.key_of(&b).unwrap().expect("a key");
        b.extend([&FRAMES.magic[..], &(payload.len() as u32).to_le_bytes(), &1u64.to_le_bytes(), &FRAMES.sum(&key, 1, &payload), &payload].concat());
        fs::write(&path, &b).unwrap();
        assert!(matches!(Wal::open(dir.path()), Err(WalError::Foreign { seq: 1 })));
        assert_eq!(fs::read(&path).unwrap(), b);
    }

    /// A filesystem may give a file its new length before its data: whatever part of the last append did not arrive, the log opens with what was there before it.
    #[test]
    fn what_a_power_cut_left_as_zeros_is_cut_off() {
        let dir = tempfile::tempdir().unwrap();
        let all = sample_records();
        let (last, there) = all.split_last().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        there.iter().for_each(|r| drop(wal.append(r).unwrap()));
        let path = wal.path().to_path_buf();
        let before = fs::read(&path).unwrap().len();
        wal.append(last).unwrap();
        drop(wal);
        let whole = fs::read(&path).unwrap();
        let opens = |b: &[u8]| {
            fs::write(&path, b).unwrap();
            Wal::open(dir.path()).map(|w| w.1)
        };
        for at in before..whole.len() {
            // What is before `at` is there and the rest is not; and the other way round.
            for lost in [at..whole.len(), before..at] {
                let mut b = whole.clone();
                b[lost.clone()].fill(0);
                let want = if b == whole { &all[..] } else { there };
                assert_eq!(opens(&b).unwrap(), want, "{lost:?}");
            }
        }
        // Any blocks of a disk may be missing, wherever they begin, if none is shorter than a header (Lean `Left.of_blocks`).
        for size in [FRAME_HEADER, 32, 64] {
            for from in 0..size {
                for there_too in 0u8..16 {
                    let mut b = whole.clone();
                    b[before..].iter_mut().enumerate().filter(|(i, _)| (there_too >> ((from + i) / size % 4)) & 1 == 0).for_each(|(_, x)| *x = 0);
                    let want = if b == whole { &all[..] } else { there };
                    assert_eq!(scan(&b).unwrap().0, want, "blocks of {size} from {from}, {there_too:b}");
                }
            }
        }
        assert_eq!(opens(&[&whole[..], &[0; 4_096]].concat()).unwrap(), all);
        // Zeros in the middle are damage: what was said after them is there. So are zeros where the file's key is.
        for lost in [HEAD..HEAD + 4, HEAD..HEAD + FRAME_HEADER, HEAD + 16..HEAD + FRAME_HEADER, HEAD..before, 0..4, 0..HEAD, 8..40, 40..HEAD, 0..before] {
            let mut b = whole.clone();
            b[lost.clone()].fill(0);
            assert!(matches!(opens(&b), Err(WalError::Corrupt { .. })), "{lost:?}");
        }
    }

    #[test]
    fn signs_once_wal_before_sign_and_release_survives_restarts() {
        let dir = tempfile::tempdir().unwrap();
        {
            let (mut wal, recs) = Wal::open(dir.path()).unwrap();
            let mut replay = ReplayState::from_records(&recs);
            let v1 = wal.record_witness_seal_once(&mut replay, 7, [0xAA; 32], [0xBB; 32], || Ok(vec![1, 2, 3, 4])).unwrap();
            assert_eq!(v1, vec![1, 2, 3, 4]);
            // Idempotent replay on identical (inputs_root, zoda_da_root) without invoking closure again.
            let v1_again = wal.record_witness_seal_once(&mut replay, 7, [0xAA; 32], [0xBB; 32], || Err("should not re-sign".into())).unwrap();
            assert_eq!(v1_again, v1);
            // Conflicting anchor at same log_seq is strictly refused (`SignsOnce`).
            assert!(wal.record_witness_seal_once(&mut replay, 7, [0xCC; 32], [0xBB; 32], || Ok(vec![9])).unwrap_err().contains("SignsOnce"));

            let s1 = wal.record_flow_share_once(&mut replay, 7, [0x01; 32], [0xDD; 32], &[[0x10; 32]], || Ok(vec![0x55; 64])).unwrap();
            assert_eq!(s1, vec![0x55; 64]);
            assert!(wal.record_flow_share_once(&mut replay, 7, [0x01; 32], [0xEE; 32], &[[0x10; 32]], || Ok(vec![0x66; 64])).unwrap_err().contains("SignsOnce"));

            let g1 = wal.record_ggm_release_once(&mut replay, 7, [0xDD; 32], &[(0, 1)], || Ok(vec![0x77; 32])).unwrap();
            assert_eq!(g1, vec![0x77; 32]);
            assert!(wal.record_ggm_release_once(&mut replay, 7, [0xEE; 32], &[(0, 2)], || Ok(vec![0x88; 32])).unwrap_err().contains("SignsOnce"));
        }
        // Re-open after simulated restart: durable WAL prevents equivocation across restarts too.
        let (mut wal, recs) = Wal::open(dir.path()).unwrap();
        let mut replay = ReplayState::from_records(&recs);
        assert!(wal.record_witness_seal_once(&mut replay, 7, [0xFF; 32], [0xBB; 32], || Ok(vec![9])).unwrap_err().contains("SignsOnce"));
        assert_eq!(wal.record_witness_seal_once(&mut replay, 7, [0xAA; 32], [0xBB; 32], || Err("cached".into())).unwrap(), vec![1, 2, 3, 4]);
    }

    /// Two sums that share an order are both sealed before either is opened. One of them is opened, whichever is asked for first, also after a restart; and so with a ticket.
    #[test]
    fn what_was_opened_under_one_number_is_opened_under_no_other() {
        let dir = tempfile::tempdir().unwrap();
        let (a, b, c) = ([1; 32], [2; 32], [3; 32]);
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        let mut replay = ReplayState::default();
        let share = |wal: &mut Wal, replay: &mut ReplayState, n: u64, orders: &[[u8; 32]]| wal.record_flow_share_once(replay, n, [9; 32], [n as u8; 32], orders, || Ok(vec![n as u8]));
        let keys = |wal: &mut Wal, replay: &mut ReplayState, n: u64, of: &[(u32, u32)]| wal.record_ggm_release_once(replay, n, [n as u8; 32], of, || Ok(vec![n as u8]));
        share(&mut wal, &mut replay, 8, &[a, b, c]).unwrap();
        keys(&mut wal, &mut replay, 8, &[(0, 1), (0, 2)]).unwrap();
        for _ in 0..2 {
            assert!(share(&mut wal, &mut replay, 7, &[a, b]).unwrap_err().contains("under another number"));
            assert!(keys(&mut wal, &mut replay, 7, &[(0, 3), (0, 2)]).unwrap_err().contains("under another number"));
            assert_eq!((share(&mut wal, &mut replay, 8, &[a, b, c]).unwrap(), keys(&mut wal, &mut replay, 8, &[(0, 1), (0, 2)]).unwrap()), (vec![8], vec![8]));
            drop(wal);
            let (w, r) = Wal::open(dir.path()).unwrap();
            (wal, replay) = (w, ReplayState::from_records(&r));
        }
        share(&mut wal, &mut replay, 7, &[[4; 32]]).unwrap();
        keys(&mut wal, &mut replay, 7, &[(0, 3)]).unwrap();
    }

    /// One request of each kind that is said once a place, at `log_seq`, for a batch that `batch` tells from others. The bytes that leave name both, and `life`.
    fn say(wal: &mut Wal, replay: &mut ReplayState, kind: usize, log_seq: u64, batch: u8, life: u8) -> Result<Vec<u8>, String> {
        let wire = [&[kind as u8 | 0x80, batch, life][..], &[0xEE; 30]].concat();
        match kind {
            0 => wal.record_witness_seal_once(replay, log_seq, [batch; 32], [0xDA; 32], || Ok(wire)),
            1 => wal.record_flow_share_once(replay, log_seq, [0x0F; 32], [batch; 32], &[[[batch; 16], [log_seq as u8; 16]].concat().try_into().unwrap()], || Ok(wire)),
            _ => wal.record_ggm_release_once(replay, log_seq, [batch; 32], &[(1, log_seq as u32)], || Ok(wire)),
        }
    }

    /// The power goes while a vote for an anchor, a share of a flow or the keys of tickets are written down, with any part of the record on the disk: what was said before it is said again to the byte and
    /// never otherwise, and of the place that was being written one thing is said, whichever is asked for first (Lean `NodeLogSigns.says_one_thing`).
    #[test]
    fn a_power_cut_in_any_record_of_the_unified_log_never_has_it_said_twice() {
        for kind in 0..3 {
            let dir = tempfile::tempdir().unwrap();
            let (mut wal, _) = Wal::open(dir.path()).unwrap();
            let mut replay = ReplayState::default();
            let before: Vec<_> = (0..3).map(|k| say(&mut wal, &mut replay, k, 7, 1, 0).unwrap()).collect();
            let path = wal.path().to_path_buf();
            let start = wal.bytes() as usize;
            let last = say(&mut wal, &mut replay, kind, 8, 1, 0).unwrap();
            drop(wal);
            let whole = fs::read(&path).unwrap();
            let frame = whole.len() - start;
            let mut left: Vec<Vec<u8>> = vec![];
            // It ends early, or has its length and zeros from there on, or zeros up to there; at every byte.
            for at in 0..=frame {
                left.push(whole[..start + at].to_vec());
                for lost in [start + at..whole.len(), start..start + at] {
                    let mut b = whole.clone();
                    b[lost].fill(0);
                    left.push(b);
                }
            }
            // Any blocks of the frame are missing.
            for from in 0..FRAME_HEADER {
                for there in 0u8..16 {
                    let mut b = whole.clone();
                    b[start..].iter_mut().enumerate().filter(|(i, _)| (there >> ((from + i) / FRAME_HEADER % 4)) & 1 == 0).for_each(|(_, x)| *x = 0);
                    left.push(b);
                }
            }
            // It is whole, and the file is longer than it.
            left.push([&whole[..], &[0; 4_096]].concat());
            left.push([&whole[..start], &[0; 4_096]].concat());
            left.sort();
            left.dedup();
            let mut kept = 0;
            for (i, b) in left.iter().enumerate() {
                let (read, _) = scan(b).unwrap();
                let there = b.starts_with(&whole);
                assert_eq!(read.len(), 3 + usize::from(there), "kind {kind}, {i}");
                kept += usize::from(there);
                // The node itself, for some of them: each is a dozen writes that wait for the disk.
                if i % 23 != 0 && !there {
                    continue;
                }
                fs::write(&path, b).unwrap();
                let open = || {
                    let (w, r) = Wal::open(dir.path()).unwrap();
                    (w, ReplayState::from_records(&r))
                };
                let (mut wal, mut replay) = open();
                for (k, was) in before.iter().enumerate() {
                    assert!(say(&mut wal, &mut replay, k, 7, 2, 1).unwrap_err().contains("SignsOnce"));
                    assert_eq!(say(&mut wal, &mut replay, k, 7, 1, 1).unwrap(), *was);
                }
                // Another batch is asked for at the place of the cut.
                let other = say(&mut wal, &mut replay, kind, 8, 2, 1);
                drop(wal);
                let (mut wal, mut replay) = open();
                if there {
                    assert!(other.unwrap_err().contains("SignsOnce"));
                    assert_eq!(say(&mut wal, &mut replay, kind, 8, 1, 2).unwrap(), last);
                } else {
                    assert_eq!(say(&mut wal, &mut replay, kind, 8, 2, 2).unwrap(), other.unwrap());
                    assert!(say(&mut wal, &mut replay, kind, 8, 1, 2).unwrap_err().contains("SignsOnce"));
                }
            }
            assert_eq!(kept, 2, "the whole record, and that with zeros behind it");
        }
    }

    /// Every way in which a power cut leaves the last append: it ends early, or has its length and zeros from some byte on, or up to it, or any blocks of it are missing.
    fn cuts(whole: &[u8], start: usize) -> Vec<Vec<u8>> {
        let mut left: Vec<Vec<u8>> = vec![];
        for at in start..=whole.len() {
            left.push(whole[..at].to_vec());
            for lost in [at..whole.len(), start..at] {
                let mut b = whole.to_vec();
                b[lost].fill(0);
                left.push(b);
            }
        }
        for size in [FRAME_HEADER, 64] {
            for from in 0..size {
                for there in 0u8..16 {
                    let mut b = whole.to_vec();
                    b[start..].iter_mut().enumerate().filter(|(i, _)| (there >> ((from + i) / size % 4)) & 1 == 0).for_each(|(_, x)| *x = 0);
                    left.push(b);
                }
            }
        }
        left.sort();
        left.dedup();
        left
    }

    /// What a stranger can have a node write down: frames of this log for the numbers to come, whole by everything that is known outside the node, which is all but the
    /// file's key. They are in an order of a flow curve, the power goes while that record is written, and any part of it is on the disk. The log opens, with what was
    /// said before; and the record itself when all of it arrived. Without a key such an order would close the log for good at the next power cut.
    #[test]
    fn a_strangers_frames_in_a_record_never_keep_the_log_shut() {
        let before = sample_records();
        let strangers = |next: u64| {
            let inner = WalRecord::CommitteeFloor { seq: u64::MAX, pairs: u32::MAX }.to_bytes();
            let mut order = vec![0x7Bu8; 9];
            for n in [next, next + 1, next + 2, u64::MAX] {
                for p in [&inner[..], &[][..]] {
                    // A key that is not the file's: one that is guessed, and what another file's frames are.
                    order.extend(FRAMES.frame(&[0; 32], n, p));
                    order.extend([0x7D; 3]);
                }
            }
            WalRecord::FlowOrderTaken { order }
        };
        let last = strangers(before.len() as u64);
        let all: Vec<WalRecord> = before.iter().cloned().chain([last.clone()]).collect();

        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        before.iter().for_each(|r| drop(wal.append(r).unwrap()));
        let (path, start) = (wal.path().to_path_buf(), wal.bytes() as usize);
        wal.append(&last).unwrap();
        drop(wal);
        let whole = fs::read(&path).unwrap();
        let left = cuts(&whole, start);
        assert!(left.len() > 1_000);
        for (i, b) in left.iter().enumerate() {
            let there = b.starts_with(&whole);
            let (read, end) = scan(b).unwrap_or_else(|e| panic!("cut {i}: {e}"));
            assert_eq!((read.len(), end), if there { (all.len(), whole.len()) } else { (before.len(), start) }, "cut {i}");
            // The node itself, for some of them: it opens, cuts off what is left and writes on.
            if i % 97 == 0 || there {
                fs::write(&path, b).unwrap();
                let (mut wal, read) = Wal::open(dir.path()).unwrap();
                assert_eq!(read, if there { &all[..] } else { &before[..] }, "cut {i}");
                assert_eq!((wal.bytes(), wal.truncated_torn_bytes()), (end as u64, (b.len() - end) as u64));
                wal.append(&strangers(wal.next_seq())).unwrap();
                drop(wal);
                assert_eq!(Wal::open(dir.path()).unwrap().1.len(), read.len() + 1);
            }
        }
    }

    /// A log that does not begin with its key is damaged, and is kept: nothing in it can be told from what a stranger sent.
    #[test]
    fn a_log_that_does_not_begin_with_its_key_is_kept_shut() {
        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        sample_records().iter().for_each(|r| drop(wal.append(r).unwrap()));
        let path = wal.path().to_path_buf();
        drop(wal);
        let whole = fs::read(&path).unwrap();
        let old: Vec<u8> = sample_records().iter().enumerate().flat_map(|(n, r)| FRAMES.frame_without_key(n as u64, &r.to_bytes())).collect();
        let torn = [&old[..], &FRAMES.frame_without_key(99, &[1; 40])[..FRAME_HEADER + 9]].concat();
        for b in [&old[..], &torn, &whole[HEAD..], &whole[..HEAD - 1], &whole[1..]] {
            fs::write(&path, b).unwrap();
            assert!(matches!(Wal::open(dir.path()), Err(WalError::Corrupt { offset: 0, .. })));
            assert_eq!(fs::read(&path).unwrap(), b);
        }
        fs::write(&path, &whole).unwrap();
        assert_eq!(Wal::open(dir.path()).unwrap().1, sample_records());
    }

    /// A ticket is used once, whatever becomes of the record of its release: below a floor, in a log that is written anew and in the next life, whose keys are made from the secret again.
    #[test]
    fn a_used_ticket_stays_used() {
        use panzk_zkvm::solana_squared::slot_encrypt::GgmTicketMaster;
        let dir = tempfile::tempdir().unwrap();
        let (mut wal, _) = Wal::open(dir.path()).unwrap();
        let mut replay = ReplayState::default();
        for (n, tickets) in [(5, vec![(0, 0), (0, 1)]), (6, vec![(0, 2), (4, 9)]), (900, vec![(0, 4)])] {
            wal.record_ggm_release_once(&mut replay, n, [n as u8; 32], &tickets, || Ok(vec![1])).unwrap();
        }
        let used = BTreeSet::from([(0, 0), (0, 1), (0, 2), (0, 4), (4, 9)]);
        let floor = WalRecord::CommitteeFloor { seq: 800, pairs: 0 };
        wal.append(&floor).unwrap();
        replay.apply(&floor);
        assert_eq!(replay.ggm_ticket_releases.keys().copied().collect::<Vec<_>>(), [900]);
        assert_eq!(runs_of(&replay.ggm_used), [(0, 0, 2), (0, 4, 4), (4, 9, 9)]);
        wal.compact(&[floor, WalRecord::GgmTicketsUsed { runs: runs_of(&replay.ggm_used) }]).unwrap();
        drop(wal);
        let replay = ReplayState::from_records(&Wal::open(dir.path()).unwrap().1);
        assert_eq!(replay.ggm_used, used);
        let mut masters = vec![(0, GgmTicketMaster::from_seed(0, 0, [3; 32])), (5, GgmTicketMaster::from_seed(5, 0, [4; 32]))];
        for (_, m) in &mut masters {
            // As a member does when it starts (`tickets::Keys::open`).
            replay.ggm_used.iter().for_each(|t| drop(m.puncture_excluded(t.0, t.1)));
            for t in [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (4, 8), (4, 9)] {
                assert_eq!(m.is_punctured(t.0, t.1), used.contains(&t), "{t:?}");
            }
        }
    }

    #[test]
    fn ledger_step_to_bytes_allocates_exact_capacity_once() {
        let mut script = br#"{"slot":1,"opened_ggm_hex":[""#.to_vec();
        script.extend_from_slice(&b"ab".repeat(32 << 10));
        script.extend_from_slice(br#"",""#);
        script.extend_from_slice(&b"cd".repeat(32 << 10));
        script.extend_from_slice(br#""],"meta":"short"}"#);
        let rec = WalRecord::LedgerStep {
            seq: 77,
            header_bytes: [0x11; HEADER_BYTES],
            script: script.clone(),
            beside: vec![0x55; 4096],
        };
        let encoded = rec.to_bytes();
        assert_eq!(encoded.len(), encoded.capacity(), "LedgerStep::to_bytes should reserve exact capacity once");
        assert_eq!(WalRecord::from_bytes(&encoded), Some(rec));
    }
}
