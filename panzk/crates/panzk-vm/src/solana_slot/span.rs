// SPDX-License-Identifier: AGPL-3.0-or-later
//! A span of consecutive Solana slots under ONE certificate (prototype): the blocks' shared fields
//! and proofs as one object with one byte form (`SPANRCP3`), and one receiver.
//!
//! A bank hash is `SHA-256` of an inner hash and the bank's lattice vector, and the inner hash is
//! `SHA-256(parent bank hash ‖ signature count ‖ last blockhash)`: a bank hash commits to its
//! parent's. So the certificate of a span's last block (its tip) finalizes every block before it,
//! and those blocks (the links) carry no certificate and no opening of a BlockId. A span of `N`
//! blocks holds
//!
//! * per link: the bank hash it claims, its entries with their transactions' bytes, the shape of its
//!   bank step and the bank step's proof;
//! * the tip: a slot receipt's shared fields (the certificate, the opening of the certified
//!   BlockId, its entries), the shape of its bank step and the bank step's proof;
//! * ONE epoch key table proof and ONE certificate proof (the tip's), where `N` slot receipts
//!   ([`super::SlotReceipt`]) hold `N` of each;
//! * the Ed25519 batches over every block's signatures in block order, laid out for their total
//!   count ([`super::batch_layouts`]);
//! * ONE seam proof ([`super::seam`]) when some block's bank step reads old account images from the
//!   records an earlier block's step wrote instead of hashing them again: most of a slot's accounts
//!   were written by the slot before it;
//! * optionally ONE conservation section over its blocks ([`super::partial_zk`]): accounts opened across
//!   each block and the steps of Solana's builtin programs that explain their change, with one proof for
//!   all the steps.
//!
//! [`SpanReceiver::receive_bytes`] reads the bytes (a receipt that is not exactly one is refused
//! there), then runs the receiver `Solana.SpanReceipt.receive` (`panzk/lean/Solana/SpanReceive.lean`)
//! in Rust ([`super::rust_receive::rust_span_receive`]) on what the receiver holds ([`Held`]) and
//! the shared fields: it chains each block's proof of history from the last blockhash before it
//! and returns every proof's public input ([`SpanStatement`]). A link's bank step words are
//! `parent ‖ LE64 count ‖ last` and the bank hash the link claims, `parent` the bank hash before
//! it; the tip's are a slot receipt's, ending at the bank hash the certificate's target names. The
//! Rust then computes each block's bank key from its shape ([`super::lean_step_key`]), checks the
//! seam on the bank proofs' commitments and hands each bank proof the claim it left there, and checks
//! every proof on exactly those inputs. With more than one thread the checks run side by side:
//! they are independent once the statement and the seam's claims are known.
//!
//! What acceptance gives is proved of the Lean receiver (`Solana.SpanReceipt.receive_span_sound`,
//! `receive_span_signatures`, `SolanaLift.Consensus.SpanFinality.span_is_execution`): the `N` bank
//! steps are one chain over root records from an opening of the held parent bank hash to the
//! certified bank hash, each block with the last blockhash and signature count its own entries
//! give, and every signature of every block satisfies `verify_strict`. A claimed bank hash is
//! checked by nothing but the two bank steps that meet at it, and a record read is one a step wrote
//! by the seam (`Solana.BankKey.Seamed`, the theorem's hypothesis `seam`). No theorem covers the byte forms
//! here (this frame, the Lean receiver's reader of the links, its answer's bytes).
use core::marker::PhantomData;
#[cfg(feature = "lean-native")]
use std::sync::{Arc, Mutex};
use std::time::Instant;

use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_field::rng::XofRng;
#[cfg(feature = "lean-native")]
use dsig_sidecar::bls12381::BlsCertificatePublic;
use dsig_sidecar::bls12381::witness::pairing_copy;
use dsig_sidecar::bls12381::{BlsCertificate, BlsCertificateProof, BlsEpoch, G2Coords, cert_copies};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_sidecar::sidecar::{Sidecar, SidecarProof};
#[cfg(feature = "lean-native")]
use dsig_slab::slab_circuit::{ExtraClaims, verify_slab_circuit_transparent_with_claims};
use dsig_slab::slab_circuit::{CommittedSlabTable, LoadedSlabCircuit, SlabCircuitTransparentProof, begin_slab_circuit_transparent};

#[cfg(feature = "lean-native")]
use super::rust_receive::rust_span_receive;
#[cfg(feature = "lean-native")]
use super::seam::{SeamTable, verify_seam};
#[cfg(feature = "lean-native")]
use super::{BANK_WORDS, Lap, lean_step_key};
#[cfg(feature = "lean-native")]
use super::account_proof::BankTable;
#[cfg(feature = "lean-native")]
use super::partial_zk::{BlockView, PartialVerifyStats, SeenAccount};
#[cfg(feature = "lean-native")]
use dsig_slab::slab::Claim;
use super::partial_zk::{AccountChange, BlockData, HeldAccounts, PartialExecProof, ProvedBlock, Section, extract_conservation, parse_sbnk_v2_changes};
use super::seam::{Pick, RecordWindow, SeamProof, SeamStep, prove_seam};
use super::{BankKey, BankRecords, CONTEXT, ChangeRecords, Capture, Held, Level, SIGNATURE_BYTES, Statement, batch_layouts, entries_from_capture, hash_to_g2};

/// The tag a span receipt's bytes begin with.
const SPAN_TAG: &[u8; 8] = b"SPANRCP3";

/// One signature as the batches take it: signer, signature, message.
pub type Signature = ([u8; 32], [u8; 64], Vec<u8>);

/// A link of a span: the bank hash it claims, its entries in the Lean receiver's layout (`u32`
/// count, each `num_hashes` `u64`, hash 32, `u32` transaction count, each transaction `u16` length
/// and bytes), the shape of its bank step and the bank step's proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanLink {
    pub bank: [u8; 32],
    pub entries: Vec<u8>,
    pub shape: Vec<u8>,
    pub proof: SlabCircuitTransparentProof,
}

/// A span's receipt at level `L`: its links, its tip's shared fields and bank step, and the
/// proofs the span has once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanReceipt<L: Level> {
    pub links: Vec<SpanLink>,
    /// The tip's shared fields, as a slot receipt's ([`super::SlotReceipt::shared`]).
    pub tip: Vec<u8>,
    pub tip_shape: Vec<u8>,
    pub tip_bank: SlabCircuitTransparentProof,
    /// That the old images some blocks' bank steps read are the records earlier blocks' steps wrote
    /// ([`super::seam`]); `None` when every step opens its own.
    pub seam: Option<SeamProof>,
    /// The conservation section over the span's blocks.
    pub partial: Option<PartialExecProof>,
    pub epoch: SidecarProof<L::Bls>,
    pub cert: BlsCertificateProof<L::Bls>,
    pub sigs: Vec<SidecarProof<L::Ed>>,
}

/// A link's parts as its bytes hold them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkParts<'a> {
    pub bank: &'a [u8],
    pub entries: &'a [u8],
    pub shape: &'a [u8],
    pub proof: &'a [u8],
}

/// A span receipt's bytes read into its parts ([`SpanReceipt::to_bytes`]): the tag, every length
/// and the end checked, nothing decoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanParts<'a> {
    /// The level word ([`Level::tag`]).
    pub level: u8,
    /// Every block's signatures together.
    pub signatures: usize,
    pub links: Vec<LinkParts<'a>>,
    pub tip: &'a [u8],
    pub epoch: &'a [u8],
    pub cert: &'a [u8],
    pub sigs: Vec<&'a [u8]>,
    pub tip_shape: &'a [u8],
    pub tip_bank: &'a [u8],
    pub seam: &'a [u8],
    pub partial: &'a [u8],
}

/// The fewest bytes of a link: its bank hash and the three length words of its other parts.
const LINK_BYTES: usize = 32 + 3 * COUNT_BYTES;

impl<'a> SpanParts<'a> {
    /// The parts of `bytes`. The signature count sizes the receiver's batch layouts before
    /// anything is checked: it is refused unless the entries (the links' and, within its shared
    /// fields, the tip's) are long enough to hold that many signatures. The link count is refused
    /// unless that many links fit the bytes left.
    pub fn read(bytes: &'a [u8]) -> Result<Self, String> {
        fn part<'a>(r: &mut Reader<'a>, what: &str) -> Result<&'a [u8], String> {
            let n = r.count_within(usize::MAX, 1).ok_or(format!("span: the {what}'s length passes the end"))?;
            r.part(n).ok_or(format!("span: the {what} passes the end"))
        }
        let mut r = Reader::new(bytes);
        r.tag(SPAN_TAG).ok_or("span: not SPANRCP3")?;
        let level = r.count().and_then(|l| u8::try_from(l).ok()).ok_or("span: no level word")?;
        let signatures = r.count().ok_or("span: no signature count")?;
        let n = r.count_within(usize::MAX, LINK_BYTES).ok_or("span: the link count passes the end")?;
        let mut links = Vec::with_capacity(n);
        for _ in 0..n {
            let bank = r.part(32).ok_or("span: a link's bank hash passes the end")?;
            let entries = part(&mut r, "link's entries")?;
            let shape = part(&mut r, "link's bank shape")?;
            let proof = part(&mut r, "link's bank proof")?;
            links.push(LinkParts { bank, entries, shape, proof });
        }
        let tip = part(&mut r, "tip's shared fields")?;
        let room = links.iter().map(|l| l.entries.len()).sum::<usize>() + tip.len();
        if signatures > room / SIGNATURE_BYTES {
            return Err(format!("span: it counts {signatures} signatures, more than its {room} bytes of entries hold"));
        }
        let epoch = part(&mut r, "epoch proof")?;
        let cert = part(&mut r, "certificate proofs")?;
        let n = r.count_within(usize::MAX, COUNT_BYTES).ok_or("span: the signature batch count passes the end")?;
        let sigs = (0..n).map(|_| part(&mut r, "signature proof")).collect::<Result<_, _>>()?;
        let tip_shape = part(&mut r, "tip's bank shape")?;
        let tip_bank = part(&mut r, "tip's bank proof")?;
        let seam = part(&mut r, "seam proof")?;
        let partial = part(&mut r, "conservation section")?;
        r.finish().ok_or("span: bytes after the conservation section")?;
        Ok(SpanParts { level, signatures, links, tip, epoch, cert, sigs, tip_shape, tip_bank, seam, partial })
    }

    /// The bytes [`Self::read`] reads these parts from (a link's bank hash is 32 bytes).
    pub fn write(&self) -> Vec<u8> {
        fn part(w: &mut Writer, bytes: &[u8]) {
            w.count(bytes.len());
            w.part(bytes);
        }
        let mut w = Writer::new();
        w.tag(SPAN_TAG);
        w.count(self.level as usize);
        w.count(self.signatures);
        w.count(self.links.len());
        for l in &self.links {
            assert_eq!(l.bank.len(), 32, "a link's bank hash is 32 bytes");
            w.part(l.bank);
            part(&mut w, l.entries);
            part(&mut w, l.shape);
            part(&mut w, l.proof);
        }
        part(&mut w, self.tip);
        part(&mut w, self.epoch);
        part(&mut w, self.cert);
        w.count(self.sigs.len());
        for s in &self.sigs {
            part(&mut w, s);
        }
        part(&mut w, self.tip_shape);
        part(&mut w, self.tip_bank);
        part(&mut w, self.seam);
        part(&mut w, self.partial);
        w.finish()
    }

    /// The bytes by part of the `total` bytes these were read from.
    pub fn bytes(&self, total: usize) -> SpanBytes {
        let b = SpanBytes {
            frame: 0,
            links: self.links.iter().map(|l| l.bank.len() + l.entries.len()).sum(),
            tip: self.tip.len(),
            shapes: self.links.iter().map(|l| l.shape.len()).sum::<usize>() + self.tip_shape.len(),
            epoch: self.epoch.len(),
            certificate: self.cert.len(),
            signatures: self.sigs.iter().map(|s| s.len()).sum(),
            banks: self.links.iter().map(|l| l.proof.len()).chain([self.tip_bank.len()]).collect(),
            seam: self.seam.len(),
            partial: self.partial.len(),
        };
        SpanBytes { frame: total - b.total(), ..b }
    }

    /// The Lean receiver's input after what it holds: the link count, each link's claimed bank
    /// hash and entries, then the tip's shared fields (`Solana.SpanReceipt.input`).
    pub(super) fn receiver_fields(&self) -> Result<Vec<u8>, String> {
        let mut o = super::le32(self.links.len(), "the span's link count")?.to_vec();
        for l in &self.links {
            o.extend_from_slice(l.bank);
            o.extend_from_slice(l.entries);
        }
        o.extend_from_slice(self.tip);
        Ok(o)
    }
}

/// The bytes of a span receipt by part: `frame` is the tag and the count and length words;
/// `links` the links' claimed bank hashes and entries; `tip` the tip's shared fields; `banks` the
/// bank step proofs in block order.
#[derive(Clone, Debug, Default)]
pub struct SpanBytes {
    pub frame: usize,
    pub links: usize,
    pub tip: usize,
    pub shapes: usize,
    pub epoch: usize,
    pub certificate: usize,
    pub signatures: usize,
    pub banks: Vec<usize>,
    pub seam: usize,
    pub partial: usize,
}

impl SpanBytes {
    pub fn total(&self) -> usize {
        self.frame + self.links + self.tip + self.shapes + self.epoch + self.certificate + self.signatures + self.banks.iter().sum::<usize>() + self.seam + self.partial
    }
}

impl<L: Level> SpanReceipt<L> {
    /// The receipt's bytes (`SPANRCP3`, words little-endian): the tag, the level, the span's
    /// signature count, the link count and each link (bank hash 32, then its entries, bank shape
    /// and bank proof after their lengths), then after its length each of: the tip's shared
    /// fields, the epoch proof, the certificate proofs, the signature batches (their count
    /// first), the tip's bank shape and bank proof, the seam proof (of no bytes when no block reads an
    /// earlier one's records), the conservation section (of no bytes when there is none). Each proof is its own wire form at the layout given.
    pub fn to_bytes(&self, epoch: &BlsEpoch, cert: &BlsCertificate, batches: &[&Sidecar<Fp25519>]) -> Vec<u8> {
        assert_eq!(batches.len(), self.sigs.len(), "one layout per signature batch");
        let sigs: Vec<Vec<u8>> = self.sigs.iter().zip(batches).map(|(p, sc)| p.to_bytes(sc)).collect();
        let proofs: Vec<Vec<u8>> = self.links.iter().map(|l| l.proof.to_bytes()).collect();
        SpanParts {
            level: L::tag(),
            signatures: batches.iter().map(|b| b.n).sum(),
            links: self
                .links
                .iter()
                .zip(&proofs)
                .map(|(l, proof)| LinkParts { bank: &l.bank, entries: &l.entries, shape: &l.shape, proof })
                .collect(),
            tip: &self.tip,
            epoch: &self.epoch.to_bytes(&epoch.keys),
            cert: &self.cert.to_bytes(cert),
            sigs: sigs.iter().map(|s| &s[..]).collect(),
            tip_shape: &self.tip_shape,
            tip_bank: &self.tip_bank.to_bytes(),
            seam: &self.seam.as_ref().map(SeamProof::to_bytes).unwrap_or_default(),
            partial: &self.partial.as_ref().map(PartialExecProof::to_bytes).unwrap_or_default(),
        }
        .write()
    }

    /// The receipt in `parts`, its proofs decoded at the receiver's layouts (`batches`: one per
    /// signature proof, [`batch_layouts`] of `parts.signatures`). No proof is checked.
    pub fn from_parts(parts: &SpanParts<'_>, epoch: &BlsEpoch, cert: &BlsCertificate, batches: &[Sidecar<Fp25519>]) -> Result<Self, String> {
        if parts.level != L::tag() {
            return Err(format!("span: its level word is {}, the receiver's is {} ({})", parts.level, L::tag(), L::name()));
        }
        if batches.len() != parts.sigs.len() {
            return Err(format!("span: {} signature proofs for {} batches", parts.sigs.len(), batches.len()));
        }
        let bank = |b: &[u8]| SlabCircuitTransparentProof::from_bytes(b).ok_or("span: a bank proof does not decode");
        Ok(SpanReceipt {
            links: parts
                .links
                .iter()
                .map(|l| {
                    Ok(SpanLink {
                        bank: l.bank.try_into().map_err(|_| "span: a link's bank hash is not 32 bytes")?,
                        entries: l.entries.to_vec(),
                        shape: l.shape.to_vec(),
                        proof: bank(l.proof)?,
                    })
                })
                .collect::<Result<_, String>>()?,
            tip: parts.tip.to_vec(),
            tip_shape: parts.tip_shape.to_vec(),
            tip_bank: bank(parts.tip_bank)?,
            seam: match parts.seam {
                [] => None,
                b => Some(SeamProof::from_bytes(b).ok_or("span: the seam proof does not decode")?),
            },
            partial: match parts.partial {
                [] => None,
                b => Some(PartialExecProof::from_bytes(b).map_err(|e| format!("span: {e}"))?),
            },
            epoch: SidecarProof::from_bytes(parts.epoch, &epoch.keys, true).ok_or("span: the epoch proof does not decode")?,
            cert: BlsCertificateProof::from_bytes(parts.cert, cert).ok_or("span: the certificate proofs do not decode")?,
            sigs: parts
                .sigs
                .iter()
                .zip(batches)
                .map(|(b, sc)| SidecarProof::from_bytes(b, sc, false))
                .collect::<Option<_>>()
                .ok_or("span: a signature proof does not decode")?,
        })
    }
}

/// What the Lean receiver returns for a link (`Solana.SpanReceipt.LinkStatement`): the bank hash
/// and last blockhash the next block starts from, its signature count, its bank step's public
/// words and its signatures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkStatement {
    pub bank: [u8; 32],
    pub last: [u8; 32],
    pub signatures: u64,
    pub pub_io: Vec<u64>,
    pub items: Vec<Signature>,
}

/// What `Solana.SpanReceipt.receive` returns: every link's statement, then the tip's, whose
/// `bank` and `last` a next receiver holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanStatement {
    pub links: Vec<LinkStatement>,
    pub tip: Statement,
}

impl SpanStatement {
    /// The blocks of the span.
    pub fn blocks(&self) -> usize {
        self.links.len() + 1
    }

    /// Every block's signatures in block order: what the batches are checked on.
    pub fn items(&self) -> impl Iterator<Item = &Signature> {
        self.links.iter().flat_map(|l| &l.items).chain(&self.tip.items)
    }

    /// Each block's signatures, in block order.
    pub fn blocks_items(&self) -> impl Iterator<Item = &[Signature]> {
        self.links.iter().map(|l| &l.items[..]).chain([&self.tip.items[..]])
    }

    /// The bank steps' public words in block order.
    pub fn pub_ios(&self) -> impl Iterator<Item = &[u64]> {
        self.links.iter().map(|l| &l.pub_io[..]).chain([&self.tip.pub_io[..]])
    }
}

#[cfg(feature = "lean-native")]
impl SpanStatement {
    /// The Lean receiver's answer (`SPANSTM1`, `Solana.SpanReceipt.encode`) read to its exact end.
    fn decode(b: &[u8]) -> Result<Self, String> {
        let mut at = 0usize;
        let mut take = |n: usize| -> Result<&[u8], String> {
            let s = at.checked_add(n).and_then(|e| b.get(at..e)).ok_or("span statement truncated")?;
            at += n;
            Ok(s)
        };
        if take(8)? != b"SPANSTM1" {
            return Err("not SPANSTM1".into());
        }
        if take(1)? != [1] {
            return Err(format!("the Lean receiver: {}", String::from_utf8_lossy(&b[9..])));
        }
        let u = |s: &[u8]| s.iter().rev().fold(0u64, |a, &x| a << 8 | x as u64);
        let n = u(take(4)?) as usize;
        // A link is at least its two hashes, its count and its two list counts.
        let mut links = Vec::with_capacity(n.min(b.len() / 80));
        for _ in 0..n {
            let bank: [u8; 32] = take(32)?.try_into().unwrap();
            let last: [u8; 32] = take(32)?.try_into().unwrap();
            let signatures = u(take(8)?);
            let k = u(take(4)?) as usize;
            let pub_io = (0..k).map(|_| take(8).map(u)).collect::<Result<_, _>>()?;
            let k = u(take(4)?) as usize;
            let mut items = Vec::with_capacity(k.min(b.len() / 100));
            for _ in 0..k {
                let key: [u8; 32] = take(32)?.try_into().unwrap();
                let sig: [u8; 64] = take(64)?.try_into().unwrap();
                let m = u(take(4)?) as usize;
                items.push((key, sig, take(m)?.to_vec()));
            }
            links.push(LinkStatement { bank, last, signatures, pub_io, items });
        }
        Ok(SpanStatement { links, tip: Statement::decode(&b[at..])? })
    }
}

/// The compiled Lean receiver of a span, linked (`Solana.SpanReceipt.receiveBytes`): its answer to
/// what `held` holds and the span's shared fields in `parts`.
#[cfg(feature = "lean-native")]
pub fn lean_receive_span(held: &Held, parts: &SpanParts<'_>) -> Result<SpanStatement, String> {
    let mut input = held.lean_prefix()?;
    input.extend_from_slice(&parts.receiver_fields()?);
    SpanStatement::decode(&super::lean::span(&input)?)
}

/// A span receive's wall ms by part. With more than one thread the proofs' parts overlap, and
/// `wall` is what the receive took.
#[derive(Clone, Debug, Default)]
pub struct SpanMs {
    /// Reading the receipt's parts and decoding its proofs.
    pub decode: f64,
    /// The receiver of the shared fields: every block's proof of history, Votor's receiver and the
    /// tip's opening.
    pub receive: f64,
    /// Each block's bank key computed from its shape and loaded, in block order.
    pub keys: Vec<f64>,
    /// The seam of the blocks' bank steps.
    pub seam: f64,
    pub epoch: f64,
    /// `H` and the certificate's two proofs.
    pub certificate: f64,
    /// The challenges and the batches.
    pub signatures: f64,
    /// Each block's bank step, in block order.
    pub banks: Vec<f64>,
    /// The conservation section, after every proof.
    pub partial: f64,
    /// The signature batches' layouts, built for the receipt's count.
    pub setup: f64,
    /// The whole receive but `setup`.
    pub wall: f64,
    /// User-mode instructions of the whole receive but `setup` (Linux; 0 elsewhere), threads
    /// included.
    pub instructions: u64,
    /// The threads the proofs were checked on.
    pub threads: usize,
}

impl SpanMs {
    /// The parts added up, which is `wall` on one thread and the work done on several.
    pub fn work(&self) -> f64 {
        self.decode + self.receive + self.keys.iter().sum::<f64>() + self.seam + self.epoch + self.certificate + self.signatures + self.banks.iter().sum::<f64>() + self.partial
    }
}

/// What a span receiver returns for a receipt it accepts.
#[cfg(feature = "lean-native")]
#[derive(Debug)]
pub struct SpanReceived {
    pub statement: SpanStatement,
    pub ms: SpanMs,
    pub bytes: SpanBytes,
    /// What the conservation section covers, when the receipt has one, and the mints and lookup tables it
    /// opened ([`HeldAccounts::learn`]).
    pub partial: Option<PartialVerifyStats>,
    pub seen: Vec<SeenAccount>,
}

/// The receiver of spans at level `L`: what it holds, its proof layouts and the bank keys of the
/// last span it received.
#[cfg(feature = "lean-native")]
pub struct SpanReceiver<L: Level> {
    pub held: Held,
    /// The mints and lookup tables a conservation section may read beside its own.
    pub accounts: HeldAccounts,
    epoch: BlsEpoch,
    cert: BlsCertificate,
    /// The shapes of the last span's blocks with the keys computed from them, in block order: a span
    /// received again does not pay for its keys twice. A key is its block's: how far back its reads may
    /// go was checked for the block's place.
    keys: Mutex<Vec<(Vec<u8>, Arc<StepKey>)>>,
    level: PhantomData<L>,
}

/// The checks of a span that run side by side: the epoch table and the certificate on it (one
/// after the other: the certificate opens the table the epoch proof commits), the signature
/// batches, and each block's bank step.
#[cfg(feature = "lean-native")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Check {
    Certificate,
    Signatures,
    Bank(usize),
}

#[cfg(feature = "lean-native")]
impl<L: Level> SpanReceiver<L> {
    /// A receiver holding `held` and the epoch's `ranks` voters' layouts. Every block's bank key
    /// is computed from the shape its receipt carries ([`lean_step_key`]).
    pub fn new(held: Held, ranks: usize) -> Result<Self, String> {
        Ok(SpanReceiver {
            held,
            accounts: HeldAccounts::default(),
            epoch: BlsEpoch::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            cert: BlsCertificate::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(|e| format!("{e:?}"))?,
            keys: Mutex::new(Vec::new()),
            level: PhantomData,
        })
    }

    /// The bank keys of `shapes`, each computed by the compiled Lean from its shape for at most
    /// [`BANK_WORDS`] words, as a step that may read the blocks before it, unless the last span had
    /// that shape at that place, with the ms each took.
    fn bank_keys(&self, shapes: &[&[u8]]) -> Result<Vec<(Arc<StepKey>, f64)>, String> {
        let mut kept = self.keys.lock().unwrap_or_else(|e| e.into_inner());
        let mut out: Vec<(Arc<StepKey>, f64)> = Vec::with_capacity(shapes.len());
        for (k, shape) in shapes.iter().enumerate() {
            let t = Instant::now();
            let key = match kept.get(k).filter(|(s, _)| s == shape).map(|(_, key)| key.clone()) {
                Some(key) => key,
                None => {
                    let key = lean_step_key(shape, BANK_WORDS, k as u64).map_err(|e| format!("bank key of block {k}: {e}"))?;
                    Arc::new(StepKey::new(&key).map_err(|e| format!("bank key of block {k}: {e}"))?)
                }
            };
            out.push((key, t.elapsed().as_secs_f64() * 1e3));
        }
        *kept = shapes.iter().zip(&out).map(|(s, (key, _))| (s.to_vec(), key.clone())).collect();
        Ok(out)
    }

    /// Receive the span `receipt` ([`SpanReceipt::to_bytes`]) with its proofs checked on `threads`
    /// threads: its parts read and its proofs decoded (bytes that are not exactly one receipt are
    /// refused here), the receiver of the shared fields, each block's bank key from its
    /// shape, then every proof on the public input it returned. On success the
    /// statement, of which the tip's `bank` and `last` are a next receiver's parent.
    pub fn receive_bytes(&self, receipt: &[u8], threads: usize) -> Result<SpanReceived, String> {
        self.receive_with(receipt, threads, |shapes| self.bank_keys(shapes))
    }

    /// [`Self::receive_bytes`] under the bank keys `keys`, one per block in block order, in place
    /// of the keys of the receipt's shapes. A caller whose keys are not
    /// the ones `BankOpen.openKeyBytes` answers for those shapes has checked nothing about the banks: this is for
    /// measuring a receive apart from the keys' computation.
    pub fn receive_bytes_under(&self, receipt: &[u8], threads: usize, keys: &[Arc<StepKey>]) -> Result<SpanReceived, String> {
        self.receive_with(receipt, threads, |_| Ok(keys.iter().map(|k| (k.clone(), 0.0)).collect()))
    }

    fn receive_with(
        &self,
        receipt: &[u8],
        threads: usize,
        keys: impl FnOnce(&[&[u8]]) -> Result<Vec<(Arc<StepKey>, f64)>, String>,
    ) -> Result<SpanReceived, String> {
        let mut ms = SpanMs { threads: threads.max(1), ..SpanMs::default() };
        let begin = Instant::now();
        let mut lap = Lap::start();
        let parts = SpanParts::read(receipt)?;
        let bytes = parts.bytes(receipt.len());
        let read = lap.next();
        if parts.level != L::tag() {
            return Err(format!("span: its level word is {}, the receiver's is {} ({})", parts.level, L::tag(), L::name()));
        }
        let batches = batch_layouts::<L>(parts.signatures).map_err(|e| format!("span: {e}"))?;
        (ms.setup, _) = lap.next();
        let r = SpanReceipt::<L>::from_parts(&parts, &self.epoch, &self.cert, &batches)?;
        let decode = lap.next();
        ms.decode = read.0 + decode.0;
        ms.instructions = read.1 + decode.1;

        let st = rust_span_receive(&self.held, &parts)?;
        let receive = lap.next();
        (ms.receive, ms.instructions) = (receive.0, ms.instructions + receive.1);
        // The batches were laid out from the receipt's count; the blocks' own count is the
        // statement's: the signatures it returns and the counts its bank step words hold.
        let (items, counted) = (st.items().count(), st.links.iter().map(|l| l.signatures).sum::<u64>() + st.tip.signatures);
        if st.links.len() != r.links.len() || items != parts.signatures || counted != parts.signatures as u64 {
            return Err(format!(
                "the span counts {} signatures in {} links, the blocks' entries {counted} ({items} to verify) in {}",
                parts.signatures,
                r.links.len(),
                st.links.len()
            ));
        }

        let shapes: Vec<&[u8]> = r.links.iter().map(|l| &l.shape[..]).chain([&r.tip_shape[..]]).collect();
        let (keys, key_ms): (Vec<Arc<StepKey>>, Vec<f64>) = keys(&shapes)?.into_iter().unzip();
        if keys.len() != shapes.len() {
            return Err(format!("{} bank keys for {} blocks", keys.len(), shapes.len()));
        }
        ms.keys = key_ms;
        ms.instructions += lap.next().1;

        let proofs: Vec<&SlabCircuitTransparentProof> = r.links.iter().map(|l| &l.proof).chain([&r.tip_bank]).collect();
        let pub_ios: Vec<&[u64]> = st.pub_ios().collect();
        // The seam first: it hands each bank proof the claims its one opening also answers.
        let steps: Vec<SeamStep<'_>> = keys.iter().map(|k| k.seam_step()).collect();
        let seam: Option<Vec<ExtraClaims>> = match (steps.iter().any(|s| !s.picks.is_empty()), &r.seam) {
            (false, None) => None,
            (true, Some(proof)) => {
                let tables = keys
                    .iter()
                    .map(|k| k.circuit.transparent_table(L::BANK, Destination::Offchain).map_err(|e| format!("seam: {e:?}")))
                    .collect::<Result<Vec<_>, _>>()?;
                let tables: Vec<SeamTable<'_>> =
                    proofs.iter().zip(&tables).map(|(p, table)| SeamTable { commitment: &p.opening.commitment, table }).collect();
                Some(verify_seam(&steps, &tables, proof)?)
            }
            (true, None) => return Err("seam: a block reads an earlier block's records and the span has no seam proof".into()),
            (false, Some(_)) => return Err("seam: the span has a seam proof and no block reads another's records".into()),
        };
        let lapped = lap.next();
        (ms.seam, ms.instructions) = (lapped.0, ms.instructions + lapped.1);
        let all: Vec<&Signature> = st.items().collect();
        // What each bank proof leaves for later openings of its words.
        let claims: Vec<std::sync::OnceLock<Claim>> = keys.iter().map(|_| std::sync::OnceLock::new()).collect();
        // A check's ms: the bank step's, the batches', or the epoch's then the certificate's.
        let run = |check: Check| -> Result<(f64, f64), String> {
            let t = Instant::now();
            let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
            match check {
                Check::Certificate => {
                    let table = self.epoch.verify(&st.tip.keys, &r.epoch).map_err(|e| format!("epoch: {e:?}"))?;
                    let epoch = ms(t);
                    let public = BlsCertificatePublic { bits: st.tip.bits.clone(), sig: st.tip.sig, h: hash_to_g2(&st.tip.payload) };
                    self.cert.verify(&table, &public, &r.cert).map_err(|e| format!("certificate: {e:?}"))?;
                    Ok((epoch, ms(t) - epoch))
                }
                Check::Signatures => {
                    let mut start = 0;
                    for (sc, proof) in batches.iter().zip(&r.sigs) {
                        let items: Vec<([u8; 32], [u8; 64], [u8; 32])> =
                            all[start..start + sc.n].iter().map(|(key, sig, msg)| (*key, *sig, ed25519::challenge(key, sig, msg))).collect();
                        ed25519::verify_batch(sc, &items, proof).map_err(|e| format!("signatures: {e:?}"))?;
                        start += sc.n;
                    }
                    Ok((ms(t), 0.0))
                }
                Check::Bank(k) => {
                    let extra = seam.as_ref().map(|s| &s[k]);
                    let claim =
                        verify_slab_circuit_transparent_with_claims(&keys[k].circuit, pub_ios[k], CONTEXT, L::BANK, Destination::Offchain, proofs[k], extra)
                            .map_err(|e| format!("bank step of block {k}: {e:?}"))?;
                    let _ = claims[k].set(claim);
                    Ok((ms(t), 0.0))
                }
            }
        };
        // The bank steps first: they are the longest, so a thread that frees takes the next.
        let checks: Vec<Check> = (0..keys.len()).map(Check::Bank).chain([Check::Certificate, Check::Signatures]).collect();
        let mut done: Vec<(usize, Result<(f64, f64), String>)> = if ms.threads == 1 {
            checks.iter().enumerate().map(|(i, &c)| (i, run(c))).collect()
        } else {
            let next = std::sync::atomic::AtomicUsize::new(0);
            let results = std::sync::Mutex::new(Vec::new());
            std::thread::scope(|s| {
                for _ in 0..ms.threads.min(checks.len()) {
                    s.spawn(|| {
                        loop {
                            let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(&c) = checks.get(i) else { return };
                            let out = run(c);
                            results.lock().unwrap_or_else(|e| e.into_inner()).push((i, out));
                        }
                    });
                }
            });
            results.into_inner().unwrap_or_else(|e| e.into_inner())
        };
        // Every check ran; a refusal is reported in the checks' order, whichever thread found it.
        done.sort_by_key(|(i, _)| *i);
        ms.banks = vec![0.0; keys.len()];
        for (i, out) in done {
            let (a, b) = out?;
            match checks[i] {
                Check::Certificate => (ms.epoch, ms.certificate) = (a, b),
                Check::Signatures => ms.signatures = a,
                Check::Bank(k) => ms.banks[k] = a,
            }
        }
        ms.instructions += lap.next().1;
        let partial = match &r.partial {
            None => None,
            Some(section) => {
                let views = st
                    .blocks_items()
                    .zip(&shapes)
                    .zip(keys.iter().zip(&proofs).zip(claims))
                    .map(|((items, shape), ((key, proof), claim))| {
                        let words_claim = claim.into_inner().ok_or("a bank proof left no claim")?;
                        let bank = BankTable { commitment: proof.opening.commitment.clone(), words_claim };
                        Ok(BlockView { items, changes: BankRecords::changes(shape)?, circuit: &key.circuit, bank })
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                Some(section.verify::<L>(&views, st.tip.slot, &self.accounts)?)
            }
        };
        let lapped = lap.next();
        (ms.partial, ms.instructions) = (lapped.0, ms.instructions + lapped.1);
        let seen = r.partial.map_or_else(Vec::new, |p| p.seen);
        ms.wall = begin.elapsed().as_secs_f64() * 1e3 - ms.setup;
        Ok(SpanReceived { statement: st, ms, bytes, partial, seen })
    }
}

/// A bank step's key loaded, with what the span's seam needs of the step.
pub struct StepKey {
    pub circuit: LoadedSlabCircuit,
    records: BankRecords,
    picks: Vec<Pick>,
    /// The windows of the added records and of the read ones: a record's words of its head, and its
    /// lattice words.
    add: [RecordWindow; 2],
    read: [RecordWindow; 2],
}

impl StepKey {
    pub fn new(key: &BankKey) -> Result<Self, String> {
        let windows = |first: usize| {
            let (head, lattice) = key.records.at(first);
            [
                RecordWindow { base: head, stride: BankRecords::HEAD_WORDS, len: BankRecords::RECORD_WORDS },
                RecordWindow { base: lattice, stride: BankRecords::LATTICE_WORDS, len: BankRecords::LATTICE_WORDS },
            ]
        };
        Ok(StepKey {
            circuit: LoadedSlabCircuit::from_slcl_bytes(&key.slcl).map_err(|e| format!("{e:?}"))?,
            records: key.records,
            picks: key.picks.iter().map(|&(back, index)| Pick { back, index }).collect(),
            add: windows(0),
            read: windows(key.records.added),
        })
    }

    /// The key a prover holds: the circuit the emitter wrote for `shape`, and the shape's own numbers.
    pub fn emitted(shape: &[u8], slcl: Vec<u8>) -> Result<Self, String> {
        let (records, picks) = BankRecords::of_shape(shape)?;
        Self::new(&BankKey { records, picks, slcl })
    }

    /// How many old sides the step reads.
    pub fn reads(&self) -> usize {
        self.picks.len()
    }

    fn seam_step(&self) -> SeamStep<'_> {
        SeamStep { added: self.records.added, add: &self.add, read: &self.read, picks: &self.picks }
    }
}

/// One block's bank step for a span's prover: its shape, key, vector values and run order.
pub struct BankStep {
    pub shape: Vec<u8>,
    pub key: StepKey,
    pub values: Vec<u64>,
    pub slrn: Vec<u8>,
}

/// A span's prover at level `L`: the epoch's key copies, the tip's certificate, every block's
/// signatures in the batches' layouts, every block's bank step, the links' entries and the tip's
/// shared fields.
pub struct SpanProver<L: Level> {
    pub epoch: BlsEpoch,
    pub cert: BlsCertificate,
    pub key_copies: Vec<Vec<FpBls381>>,
    pub cert_bits: Vec<bool>,
    pub cert_sig: [u8; 96],
    pub cert_h: G2Coords,
    pub sigs: Vec<(Sidecar<Fp25519>, Vec<Signature>)>,
    /// In block order: the links, then the tip.
    pub banks: Vec<BankStep>,
    pub link_entries: Vec<Vec<u8>>,
    pub tip: Vec<u8>,
    /// Every block's signatures and account changes, for a conservation section over them; and the mints
    /// and lookup tables the receiver holds. Without them the receipt has no section.
    pub accounts: Option<(Vec<BlockAccounts>, HeldAccounts)>,
    level: PhantomData<L>,
}

/// A block's signatures and its account changes in the order of their addresses
/// ([`super::partial_zk::parse_sbnk_v2_changes`]).
pub struct BlockAccounts {
    pub items: Vec<Signature>,
    pub changes: Vec<AccountChange>,
}

/// A span prove's wall ms by part: the epoch table, the certificate's witnesses and proof, the
/// signatures' witnesses and proofs, each block's bank witness and bank step, and the seam.
#[derive(Clone, Debug, Default)]
pub struct SpanProveMs {
    pub epoch: f64,
    pub certificate_witness: f64,
    pub certificate: f64,
    pub signature_witnesses: f64,
    pub signatures: f64,
    /// Per block: its bank witness, its bank step.
    pub banks: Vec<(f64, f64)>,
    /// The seam between the bank steps' commitments and their openings.
    pub seam: f64,
    /// Finding the steps of the conservation section, then proving it.
    pub partial: (f64, f64),
}

/// The bank hash a bank step records: its last eight public words, each a big-endian 32-bit word.
fn bank_hash(io: &[u64]) -> Result<[u8; 32], String> {
    let words = io.len().checked_sub(8).map(|at| &io[at..]).ok_or("a bank step has fewer than eight public words")?;
    let mut out = [0u8; 32];
    for (j, &w) in words.iter().enumerate() {
        out[4 * j..4 * j + 4].copy_from_slice(&u32::try_from(w).map_err(|_| "a bank hash word passes 32 bits")?.to_be_bytes());
    }
    Ok(out)
}

impl<L: Level> SpanProver<L> {
    /// `r`'s bytes ([`SpanReceipt::to_bytes`]) at this prover's layouts.
    pub fn receipt_bytes(&self, r: &SpanReceipt<L>) -> Vec<u8> {
        let batches: Vec<&Sidecar<Fp25519>> = self.sigs.iter().map(|(sc, _)| sc).collect();
        r.to_bytes(&self.epoch, &self.cert, &batches)
    }

    /// Prove the span. `rng` gives the proofs' pads, masks and salts: [`XofRng::from_os`] for a
    /// receipt that leaves the prover.
    pub fn prove(&self, rng: &mut XofRng) -> Result<(SpanReceipt<L>, SpanProveMs), String> {
        let mut ms = SpanProveMs::default();
        let e = |e: dsig_sidecar::sidecar::SidecarError| format!("{e:?}");
        let lap = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let (_, epoch, table) = self.epoch.prove::<L::Bls>(&self.key_copies, rng).map_err(e)?;
        ms.epoch = lap(t);
        let t = Instant::now();
        let (copies, end) = cert_copies(&self.key_copies, &self.cert_bits);
        let pairing = pairing_copy(&self.cert_sig, &self.cert_h, &[end[1], end[2]]).ok_or("the signature does not decode")?;
        ms.certificate_witness = lap(t);
        let t = Instant::now();
        let (_, cert) = self.cert.prove::<L::Bls>(&table, &copies, &pairing, rng).map_err(e)?;
        ms.certificate = lap(t);
        let mut sigs = Vec::new();
        for (sc, items) in &self.sigs {
            let t = Instant::now();
            let copies: Vec<Vec<Fp25519>> = items.iter().map(|(k, s, m)| ed25519::witness(k, s, m)).collect();
            ms.signature_witnesses += lap(t);
            let t = Instant::now();
            sigs.push(sc.prove::<L::Ed>(&copies, rng).map_err(e)?.1);
            ms.signatures += lap(t);
        }
        // Every bank step is committed before the seam's challenges are drawn, and opened after.
        let mut pending = Vec::new();
        let mut hashes = Vec::new();
        for b in &self.banks {
            let t = Instant::now();
            let witness = b.key.circuit.run(&b.slrn, &b.values).map_err(|e| format!("{e:?}"))?;
            let io: Vec<u64> = b.key.circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
            let run = lap(t);
            let t = Instant::now();
            let step = begin_slab_circuit_transparent(&b.key.circuit, &io, &witness, CONTEXT, L::BANK, Destination::Offchain, rng)
                .map_err(|e| format!("{e:?}"))?;
            ms.banks.push((run, lap(t)));
            pending.push(step);
            hashes.push(bank_hash(&io)?);
        }
        let t = Instant::now();
        let (seam, extra) = if self.banks.iter().any(|b| b.key.reads() != 0) {
            let steps: Vec<SeamStep<'_>> = self.banks.iter().map(|b| b.key.seam_step()).collect();
            let (proof, extra) = prove_seam(&steps, &pending)?;
            (Some(proof), extra.into_iter().map(Some).collect())
        } else {
            (None, vec![None; pending.len()])
        };
        ms.seam = lap(t);
        let changes: Vec<Vec<ChangeRecords>> = self.banks.iter().map(|b| BankRecords::changes(&b.shape)).collect::<Result<_, _>>()?;
        let t = Instant::now();
        let slot = u64::from_le_bytes(self.tip.get(..8).ok_or("the tip has no slot")?.try_into().unwrap());
        let section = match &self.accounts {
            None => Section::default(),
            Some((blocks, held)) => {
                if blocks.len() != pending.len() {
                    return Err(format!("account changes of {} blocks for a span of {}", blocks.len(), pending.len()));
                }
                let blocks: Vec<BlockData<'_>> = blocks
                    .iter()
                    .zip(&changes)
                    .zip(&pending)
                    .map(|((b, changes), p)| BlockData { items: &b.items, accounts: &b.changes, changes, words: p.words() })
                    .collect();
                extract_conservation(&blocks, slot, held)?
            }
        };
        ms.partial.0 = lap(t);
        let mut tables: Vec<Option<CommittedSlabTable>> = Vec::new();
        let mut proofs = Vec::new();
        for (k, ((step, bank), extra)) in pending.into_iter().zip(hashes).zip(extra).enumerate() {
            let t = Instant::now();
            let (proof, table) = if section.blocks.is_empty() {
                (step.finish(extra.as_ref()).map_err(|e| format!("{e:?}"))?, None)
            } else {
                let (proof, table) = step.finish_with_table(extra.as_ref()).map_err(|e| format!("{e:?}"))?;
                (proof, Some(table))
            };
            proofs.push((bank, proof));
            tables.push(table);
            ms.banks[k].1 += lap(t);
        }
        let t = Instant::now();
        let partial = match &self.accounts {
            Some((blocks, held)) if !section.blocks.is_empty() => {
                let blocks: Vec<ProvedBlock<'_>> = blocks
                    .iter()
                    .zip(&changes)
                    .zip(&tables)
                    .filter_map(|((b, changes), table)| Some(ProvedBlock { items: &b.items, changes, table: table.as_ref()? }))
                    .collect();
                Some(PartialExecProof::prove::<L>(section, &blocks, slot, held, rng)?)
            }
            _ => None,
        };
        ms.partial.1 = lap(t);
        let (_, tip_bank) = proofs.pop().ok_or("a span has a tip")?;
        let links = proofs
            .into_iter()
            .zip(&self.banks)
            .zip(&self.link_entries)
            .map(|(((bank, proof), b), entries)| SpanLink { bank, entries: entries.clone(), shape: b.shape.clone(), proof })
            .collect();
        let tip_shape = self.banks.last().ok_or("a span has a tip")?.shape.clone();
        Ok((SpanReceipt { links, tip: self.tip.clone(), tip_shape, tip_bank, seam, partial, epoch, cert, sigs }, ms))
    }
}

/// A span of consecutive captured mainnet slots in the repository at `root` ([`Capture`]'s
/// files): `slots` blocks from `first`, the last certified in `carrier`'s footer. The links need
/// only their `block-<slot>.{wire,entries}` and bank step; the tip also its `opening.json`.
#[derive(Clone, Debug)]
pub struct SpanCapture {
    pub root: std::path::PathBuf,
    pub first: u64,
    pub slots: usize,
    pub carrier: u64,
    pub bank_dirs: String,
}

impl SpanCapture {
    fn at(&self, slot: u64) -> Capture {
        Capture { root: self.root.clone(), slot, carrier: self.carrier, bank_dirs: self.bank_dirs.clone() }
    }

    /// The span's last slot, the one certified.
    pub fn tip_slot(&self) -> u64 {
        self.first + self.slots as u64 - 1
    }

    /// The tip's capture: the epoch's stakes and the certificate are read through it.
    pub fn tip(&self) -> Capture {
        self.at(self.tip_slot())
    }

    /// The epoch's ranked voters' count.
    pub fn ranks(&self) -> Result<usize, String> {
        self.tip().ranks()
    }

    /// The span's certificate: the fast certificate in the carrier's footer, which must be the
    /// tip's.
    pub fn certificate(&self, ranks: usize) -> Result<dsig_sidecar::bls12381::alpenglow::FastCertificate, String> {
        let cert = self.tip().certificate(self.carrier, ranks)?;
        if cert.slot != self.tip_slot() {
            return Err(format!("block {}'s footer certifies slot {}, the span's tip is {}", self.carrier, cert.slot, self.tip_slot()));
        }
        Ok(cert)
    }

    /// What the receiver holds: the epoch's stake rows, the shred version, and the bank hash and
    /// last blockhash of the block before the span's first.
    pub fn held(&self, version: u64) -> Result<Held, String> {
        self.at(self.first).held(version)
    }

    /// A slot's entries in the Lean receiver's layout, `edit` applied to the captured entries and
    /// transactions first.
    pub fn entries(&self, slot: u64, edit: impl FnOnce(&mut Vec<u8>, &mut Vec<u8>)) -> Result<Vec<u8>, String> {
        let c = self.at(slot);
        let mut entries = c.read(&format!("consensus/solcap/mainnet/block-{slot}.entries"))?;
        let mut wire = c.read(&format!("consensus/solcap/mainnet/block-{slot}.wire"))?;
        edit(&mut entries, &mut wire);
        let mut out = Vec::new();
        entries_from_capture(&entries, &wire, &mut out)?;
        Ok(out)
    }

    /// What a conservation section over the span is made of: every block's signatures, and its account
    /// changes from `block-<slot>.bank` (`SBNK` v2) under `sbnk`.
    pub fn block_accounts(&self, sbnk: &std::path::Path) -> Result<Vec<BlockAccounts>, String> {
        (self.first..=self.tip_slot())
            .map(|slot| {
                let wire = self.at(slot).read(&format!("consensus/solcap/mainnet/block-{slot}.wire"))?;
                let bank = sbnk.join(format!("block-{slot}.bank"));
                let bank = std::fs::read(&bank).map_err(|e| format!("{}: {e}", bank.display()))?;
                Ok(BlockAccounts {
                    items: ed25519::wire_signatures(&wire).ok_or(format!("block {slot}'s wire does not parse"))?,
                    changes: parse_sbnk_v2_changes(&bank)?,
                })
            })
            .collect()
    }

    /// The span's prover: the epoch's key copies, the tip's certificate, every block's signatures
    /// in the batches for their total count, and every block's bank step.
    pub fn prover<L: Level>(&self) -> Result<SpanProver<L>, String> {
        if self.slots == 0 {
            return Err("a span has at least its tip".into());
        }
        let e = |e: dsig_sidecar::sidecar::SidecarError| format!("{e:?}");
        let ranks = self.ranks()?;
        let cert = self.certificate(ranks)?;
        let tip = self.tip();
        let epoch = BlsEpoch::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(e)?;
        let wit = tip.read(&format!("dsig-v2/crates/dsig-sidecar/circuits/alpenglow_keys_{}.wit", tip.slot / 432_000))?;
        let key_copies = dsig_sidecar::bls12381::parse_witnesses(&wit, epoch.keys.circuit.in_size).map_err(e)?;
        let (mut all, mut banks, mut link_entries) = (Vec::new(), Vec::new(), Vec::new());
        for slot in self.first..=self.tip_slot() {
            let c = self.at(slot);
            all.extend(
                ed25519::wire_signatures(&c.read(&format!("consensus/solcap/mainnet/block-{slot}.wire"))?)
                    .ok_or(format!("block {slot}'s wire is not SVMWIRE1 transactions with their signers and signatures"))?,
            );
            let b = c.bank()?;
            #[cfg(feature = "lean-native")]
            super::written_by_this_lean(slot, slot - self.first, &b.shape, &b.slcl)?;
            let key = StepKey::emitted(&b.shape, b.slcl).map_err(|e| format!("block {slot}: {e}"))?;
            banks.push(BankStep { shape: b.shape, key, values: b.values, slrn: b.slrn });
            if slot != self.tip_slot() {
                link_entries.push(self.entries(slot, |_, _| ())?);
            }
        }
        let mut start = 0;
        let mut sigs = Vec::new();
        for sc in batch_layouts::<L>(all.len())? {
            let k = sc.n;
            sigs.push((sc, all[start..start + k].to_vec()));
            start += k;
        }
        Ok(SpanProver {
            epoch,
            cert: BlsCertificate::new::<L::Bls>(ranks, L::PROFILE, Destination::Offchain).map_err(e)?,
            key_copies,
            cert_bits: cert.bits.clone(),
            cert_sig: cert.sig,
            cert_h: hash_to_g2(&cert.payload()),
            sigs,
            banks,
            link_entries,
            tip: tip.shared(&cert, |_, _| ())?,
            accounts: None,
            level: PhantomData,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_slot::Standard128;

    fn parts<'a>(signatures: usize, links: Vec<LinkParts<'a>>, tip: &'a [u8], sigs: Vec<&'a [u8]>) -> SpanParts<'a> {
        SpanParts { level: Standard128::tag(), signatures, links, tip, epoch: b"epoch", cert: b"", sigs, tip_shape: b"shape", tip_bank: b"bank step", seam: b"", partial: b"section" }
    }

    /// A span's frame reads back to the parts it was written from, whatever their lengths (no
    /// link, empty parts, no signature batch), so two different spans never share bytes; and
    /// bytes that are not exactly one frame are refused: a byte more or fewer, any length or count
    /// word moved by one, a slot receipt's tag, a level word past a byte.
    #[test]
    fn span_frame_reads_back_and_is_refused_when_not_exactly_one() {
        let entries = vec![7u8; 2 * SIGNATURE_BYTES + 3];
        let tip = vec![5u8; SIGNATURE_BYTES];
        let link = |entries: &'static [u8]| LinkParts { bank: &[9u8; 32], entries, shape: b"sh", proof: b"proof" };
        let cases = [
            parts(3, vec![LinkParts { bank: &[4u8; 32], entries: &entries, shape: b"s", proof: b"p" }, link(b"")], &tip, vec![b"a", b"", b"ccc"]),
            parts(0, vec![], &tip, vec![]),
            parts(0, vec![], b"", vec![]),
            parts(1, vec![link(b"")], &tip, vec![b""]),
        ];
        for p in &cases {
            let bytes = p.write();
            assert_eq!(SpanParts::read(&bytes).as_ref(), Ok(p));
            assert!(SpanParts::read(&[&bytes[..], &[0]].concat()).is_err(), "a byte appended");
            assert!(SpanParts::read(&bytes[..bytes.len() - 1]).is_err(), "the last byte removed");
            // Every word of the frame: the tag, the level, the signature count, the link count,
            // each link's three lengths, the lengths of the tip, the epoch and the certificate,
            // the batch count and each batch's length, the tip's shape and bank proof, the seam, the
            // conservation section.
            let mut words = vec![0, 8, 16, 24];
            let mut at = 32;
            let length = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
            for _ in &p.links {
                at += 32;
                for _ in 0..3 {
                    words.push(at);
                    at += 8 + length(at);
                }
            }
            for k in 0..3 + p.sigs.len() + 4 {
                if k == 3 {
                    words.push(at);
                    at += 8;
                }
                words.push(at);
                at += 8 + length(at);
            }
            assert_eq!(at, bytes.len());
            for &w in &words {
                for d in [1u64, u64::MAX] {
                    let mut moved = bytes.clone();
                    let v = u64::from_le_bytes(moved[w..w + 8].try_into().unwrap()).wrapping_add(d);
                    moved[w..w + 8].copy_from_slice(&v.to_le_bytes());
                    match SpanParts::read(&moved) {
                        // The level and the signature count are words of their own: a moved one
                        // that still reads is another span's, never this one's.
                        Ok(q) => assert!((w == 8 || w == 16) && q != *p, "the word at {w} moved by {}", d as i64),
                        Err(_) => {}
                    }
                }
            }
        }
        let bytes = cases[0].write();
        let mut slot = bytes.clone();
        slot[..8].copy_from_slice(b"SLOTRCP2");
        assert_eq!(SpanParts::read(&slot).unwrap_err(), "span: not SPANRCP3");
        let mut wide = bytes.clone();
        wide[8..16].copy_from_slice(&256u64.to_le_bytes());
        assert_eq!(SpanParts::read(&wide).unwrap_err(), "span: no level word");
    }

    /// The signature count sizes the receiver's batch layouts before any check: it is bounded by
    /// the entries the span holds, the links' and the tip's together, and the link count by the
    /// bytes left.
    #[test]
    fn span_counts_are_bounded_by_its_bytes() {
        let entries = vec![0u8; 2 * SIGNATURE_BYTES];
        let tip = vec![0u8; SIGNATURE_BYTES + 5];
        let link = || LinkParts { bank: &[1u8; 32], entries: &entries, shape: b"", proof: b"" };
        assert!(SpanParts::read(&parts(3, vec![link()], &tip, vec![]).write()).is_ok());
        for n in [4, 1 << 20, usize::MAX] {
            let e = SpanParts::read(&parts(n, vec![link()], &tip, vec![]).write()).unwrap_err();
            assert!(e.starts_with("span: it counts"), "{n}: {e}");
        }
        let mut bytes = parts(0, vec![link()], &tip, vec![]).write();
        bytes[24..32].copy_from_slice(&(1u64 << 40).to_le_bytes());
        assert_eq!(SpanParts::read(&bytes).unwrap_err(), "span: the link count passes the end");
    }

    /// A bank step's recorded bank hash is its last eight public words, big-endian 32-bit words.
    #[test]
    fn bank_hash_is_the_last_eight_public_words() {
        let io: Vec<u64> = (0..26).map(|j| 0x0102_0300 + j).collect();
        let h = bank_hash(&io).unwrap();
        assert_eq!(h[..4], [1, 2, 3, 18]);
        assert_eq!(h[28..], [1, 2, 3, 25]);
        assert!(bank_hash(&io[..7]).is_err());
        assert!(bank_hash(&[1 << 32; 8]).is_err());
    }
}
