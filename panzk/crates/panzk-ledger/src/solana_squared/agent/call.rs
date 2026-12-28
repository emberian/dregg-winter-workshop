// SPDX-License-Identifier: AGPL-3.0-or-later
//! An agent pins the notary quorum, HTTPS server identity (DNS name and SPKI),
//! request template and JSON path. The seats authenticate the TLS handshake.
//! A single private book checks their signatures over the relayed pqtlsn
//! statement, both record trees, traffic secrets, request and disclosure.
//! Neither the HTTP server nor the node has to sign an application message.

use dsig_binfield::{BinZkProfile, Destination};
use panzk_zktls::pqtlsn_receipt::{
    self as tls, PqtlsnKeccak, SeatSignature, SUITE_CHACHA20_POLY1305_SHA256,
    pqtlsn_wire::{Keccak as _, statement::{ENGINE_AUTHENTICATED, MAX_SEATS, Release, SHARED_LEN}},
};
use super::{Answer, Ask, Bytes, Digest, Key, Receipt, Root};
use crate::bushel_host::digest50;
use crate::sem_vm::{HashSpongeKind, SemHidingPolicy, SemProveOptions, SemVmZkProof};
use crate::witnessed_call::{notarized, CallSide, RespShape};
use crate::witnessed_response::{JsonReveal, PathSeg};
use crate::witnessed_text::layout_digest;

const MOST_CALL: usize = 1 << 14;
const MOST_PATH: usize = 32;
// Cap the receipt at 1 MiB (a 2-of-3 Standard128 notarized_call proof is ~1.033 MiB
// and still fits a 1 MiB AgentLeg); step_told also enforces the aggregate 1 MiB leg budget.
const MOST_RECEIPT: usize = 1 << 20;
const CALL: &[u8; 8] = b"SSQCALL3";
const PROOF: &[u8; 8] = b"SSQWIT02";

/// Lean `askContext`. The request digest also pins the quorum, service key, layout and reveal path.
pub fn context(me: &Key, ask: &Ask, request: &Digest, keeper: &Key) -> [u8; 32] {
    PqtlsnKeccak.hashv(&[b"solana-squared.agent-call/v1", me, &ask.episode.to_le_bytes(), &ask.place.to_le_bytes(), request, keeper])
}

pub fn answer_words(value: &[u8]) -> Vec<u64> {
    let text = value.chunks(8).map(|c| {
        let mut b = [0; 8];
        b[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(b)
    });
    std::iter::once(value.len() as u64).chain(text).collect()
}

fn policy() -> SemHidingPolicy<'static> {
    SemHidingPolicy::new(BinZkProfile::Standard128, Destination::Offchain)
}

fn layout(blocks: &[Root]) -> Root {
    layout_digest(HashSpongeKind::TurboShake12, [0; 4], blocks)
}

/// Registration pins the complete statement policy before anyone requests
/// a session. The server_id is pqtlsn's digest of the DNS name and the
/// SHA-256 of the certificate's SubjectPublicKeyInfo. Rotate by a new offer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Notary {
    pub pins: Vec<[u8; 32]>,
    pub threshold: u8,
    pub server_id: [u8; 32],
    pub group: u16,
    pub template: [u8; 32],
}

impl Notary {
    pub(super) fn valid(&self) -> bool {
        let n = self.pins.len();
        let t = usize::from(self.threshold);
        n <= usize::from(MAX_SEATS) && t <= n && 2 * t > n
            && self.pins.iter().enumerate().all(|(i, pin)| !self.pins[..i].contains(pin))
    }

    pub(super) fn check(&self, statement: &[u8], made: [u8; 32]) -> Result<(), String> {
        let st = tls::read_shared_statement(statement).map_err(|e| format!("{e:?}"))?;
        if !matches!(st.release, Release::Relayed { .. })
            || st.engine != ENGINE_AUTHENTICATED
            || st.core.suite != SUITE_CHACHA20_POLY1305_SHA256
            || usize::from(st.seats) != self.pins.len()
            || st.threshold != self.threshold
            || st.core.seat_keys != tls::seat_pins_digest(&self.pins)
            || st.core.server_id != self.server_id
            || st.core.template != self.template
            || st.core.group != self.group
            || st.core.context != made
        {
            return Err("wrong HTTPS service, quorum, template, group, release kind or offer".into());
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    notary: Notary,
    layout: Root,
    path: Vec<PathSeg>,
}

impl Call {
    /// Register the service, seat pins and threshold, the trusted template layout and a JSON path.
    pub fn new(notary: Notary, blocks: &[Root], path: Vec<PathSeg>) -> Option<Self> {
        if !notary.valid() || blocks.is_empty() || path.len() > MOST_PATH {
            return None;
        }
        Self::from_bytes(&Self { notary, layout: layout(blocks), path }.to_bytes())
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.notarized-call/v1", &[&self.to_bytes()])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = CALL.to_vec();
        self.notary.pins.put(&mut b);
        b.push(self.notary.threshold);
        self.notary.server_id.put(&mut b);
        self.notary.group.to_le_bytes().put(&mut b);
        self.notary.template.put(&mut b);
        for w in self.layout {
            w.put(&mut b);
        }
        for part in &self.path {
            match part {
                PathSeg::Key(k) => {
                    b.push(0);
                    Receipt(k.clone()).put(&mut b);
                }
                PathSeg::Idx(i) => {
                    b.push(1);
                    i.put(&mut b);
                }
            }
        }
        b
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        if b.len() > MOST_CALL || &<[u8; 8]>::take(&mut b)? != CALL {
            return None;
        }
        let notary = Notary {
            pins: Vec::take(&mut b)?,
            threshold: <[u8; 1]>::take(&mut b)?[0],
            server_id: Bytes::take(&mut b)?,
            group: u16::from_le_bytes(Bytes::take(&mut b)?),
            template: Bytes::take(&mut b)?,
        };
        if !notary.valid() {
            return None;
        }
        let layout = [u64::take(&mut b)?, u64::take(&mut b)?, u64::take(&mut b)?, u64::take(&mut b)?];
        let mut path = Vec::new();
        while !b.is_empty() {
            if path.len() == MOST_PATH {
                return None;
            }
            let (&tag, rest) = b.split_first()?;
            b = rest;
            path.push(match tag {
                0 => PathSeg::Key(Receipt::take(&mut b)?.0),
                1 => PathSeg::Idx(u64::take(&mut b)?),
                _ => return None,
            });
        }
        Some(Self { notary, layout, path })
    }

    /// Keeper only. The original receipt with both disclosed secrets
    /// stays on this machine. Validate its chain before spending prover time.
    pub fn prove_receipt(&self, made: [u8; 32], receipt: &[u8], anchors: &[Vec<u8>],
        blocks: &[Root], salts: &[[u8; 32]], entropy: [u8; 32]) -> Result<Vec<u8>, String> {
        let v = tls::verify_receipt(receipt, &self.notary.pins).map_err(|e| format!("{e:?}"))?;
        tls::verify_chain(&v, anchors).map_err(|e| format!("{e:?}"))?;
        let (_, w) = tls::witness(&v).map_err(|e| format!("{e:?}"))?;
        let seats = tls::NotarizedFact::of(&v).signatures;
        self.prove(made, &v.statement_bytes, &seats,
            CallSide { secret: &w.cats, records: &w.request_records },
            CallSide { secret: &w.sats, records: &w.response_records }, blocks, salts, entropy)
    }

    /// The signed statement and private advice, for a keeper running its own client.
    pub fn prove(&self, made: [u8; 32], statement: &[u8], seats: &[SeatSignature],
        request: CallSide<'_>, response: CallSide<'_>, blocks: &[Root], salts: &[[u8; 32]],
        entropy: [u8; 32]) -> Result<Vec<u8>, String> {
        self.notary.check(statement, made)?;
        if layout(blocks) != self.layout {
            return Err("wrong request layout".into());
        }
        let prog = notarized::program()?;
        let (execution, chains, value) = notarized::execute(&prog, &self.notary.pins,
            self.notary.threshold, statement, seats, request, response, blocks, salts, self.path.clone())?;
        let proof = prog.prove(&execution, &SemProveOptions::new(policy(), entropy)).map_err(|e| format!("{e:?}"))?;
        let mut b = PROOF.to_vec();
        made.put(&mut b);
        b.extend_from_slice(statement);
        for word in chains.into_iter().flatten() {
            word.put(&mut b);
        }
        Receipt(value).put(&mut b);
        execution.statement.ret0.put(&mut b);
        execution.statement.fuel_out.put(&mut b);
        b.extend(proof.to_bytes());
        if b.len() > MOST_RECEIPT {
            return Err(format!("oversize notarized call ({} bytes)", b.len()));
        }
        Ok(b)
    }

    /// Select the verifier and reconstruct every public input locally. No
    /// signature, key, or claim about a transcript supplied outside this
    /// proof can replace even one seat.
    pub fn read(&self, mut b: &[u8]) -> Result<(Vec<u8>, [u8; 32]), String> {
        let bad = "malformed notarized call";
        if b.len() > MOST_RECEIPT || &<[u8; 8]>::take(&mut b).ok_or(bad)? != PROOF {
            return Err(bad.into());
        }
        let made = <[u8; 32]>::take(&mut b).ok_or(bad)?;
        let statement = <[u8; SHARED_LEN]>::take(&mut b).ok_or(bad)?;
        self.notary.check(&statement, made)?;
        let mut root = || Some([u64::take(&mut b)?, u64::take(&mut b)?, u64::take(&mut b)?, u64::take(&mut b)?]);
        let chains = [root().ok_or(bad)?, root().ok_or(bad)?];
        let value = Receipt::take(&mut b).ok_or(bad)?.0;
        let shape = RespShape::Json(vec![JsonReveal::Shown { path: self.path.clone(), value: value.clone() }]);
        let expected = notarized::expected(&self.notary.pins, self.notary.threshold, &statement, chains,
            self.layout, &shape, u64::take(&mut b).ok_or(bad)?, u64::take(&mut b).ok_or(bad)?)?;
        let proof = SemVmZkProof::from_bytes(b).ok_or(bad)?;
        notarized::program()?.verify(&expected, &proof, &policy()).map_err(|e| format!("invalid notarized call: {e:?}"))?;
        Ok((value, made))
    }

    pub fn with(&self, ask: &Ask, keeper: &Key, receipt: &[u8]) -> Vec<u8> {
        let mut b = Vec::new();
        ask.put(&mut b);
        keeper.put(&mut b);
        Receipt(self.to_bytes()).put(&mut b);
        b.extend(receipt);
        b
    }
}

pub fn answered(me: &Key, shown: &[u8]) -> Result<Answer, String> {
    answered_if(me, shown, |_, _, _| true)
}

pub(super) fn answered_if(me: &Key, mut shown: &[u8], pending: impl FnOnce(&Ask, &Key, &Digest) -> bool) -> Result<Answer, String> {
    let (ask, keeper) = Ask::take(&mut shown).zip(Key::take(&mut shown)).ok_or("not a receipt")?;
    let n = usize::try_from(u64::take(&mut shown).ok_or("missing call")?).map_err(|_| "call size")?;
    let (terms, receipt) = shown.split_at_checked(n).ok_or("short call")?;
    let call = Call::from_bytes(terms).ok_or("not a witnessed call")?;
    let request = call.digest();
    if receipt.get(8..40) != Some(context(me, &ask, &request, &keeper).as_slice()) {
        return Err("the session was made for another offer or another keeper".into());
    }
    if !pending(&ask, &keeper, &request) {
        return Err("no payment waits for this offer and keeper".into());
    }
    let (value, _) = call.read(receipt)?;
    Ok(Answer { request, ask, keeper, words: answer_words(&value) })
}
