// SPDX-License-Identifier: AGPL-3.0-or-later
//! A cooperating HTTPS origin signs the offer context and the roots of both directions
//! of its own TLS session. The client proves the request layout and one JSON reveal
//! under the emitted WitnessedCall book. The payout needs both checks. A TLS client
//! knows the server traffic secret, so a record proof alone cannot authenticate a peer.
//!
//! The origin must compute the roots itself and bind the context before serving the
//! request. It must never sign a client-supplied transcript. No seat keys, traffic
//! secrets, records, template salts or request plaintext travel in a fulfilment.

use dsig_binfield::{BinZkProfile, Destination};
use ed25519_dalek::{Signature, VerifyingKey};
use panzk_zktls::pqtlsn_receipt::{PqtlsnKeccak, pqtlsn_wire::Keccak as _};

use super::{Answer, Ask, Bytes, Digest, Key, Receipt, Root};
use crate::bushel_host::digest50;
use crate::sem_vm::{HashSpongeKind, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmStatement, SemVmZkProof};
use crate::witnessed_call::{self as book, CallSide, Direction, RespShape, ResponseKind};
use crate::witnessed_response::{JsonReveal, JsonRevealSpec, PathSeg};
use crate::witnessed_text::layout_digest;

const MOST_CALL: usize = 1 << 14;
const MOST_PATH: usize = 32;
// Leave room in the node's 1 MiB AgentLeg for terms, state and the call.
const MOST_RECEIPT: usize = 768 << 10;
const CALL: &[u8; 8] = b"SSQCALL2";
const PROOF: &[u8; 8] = b"SSQWIT01";

/// Lean `askContext`. The request digest also pins the origin key, layout and reveal path.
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

fn direction(dir: Direction, side: &CallSide<'_>) -> Result<Root, String> {
    let chain = book::chain_digest(side.records).map_err(|e| format!("{e:?}"))?;
    Ok(book::settled_root(&book::secret_commitment(dir, side.secret), &chain))
}

fn signed(context: &[u8; 32], request: Root, response: Root) -> Vec<u8> {
    let mut b = b"solana-squared.origin-tls/v1".to_vec();
    context.put(&mut b);
    for w in request.into_iter().chain(response) {
        w.put(&mut b);
    }
    b
}

/// The service signs these bytes from its own session. The direction ordering is fixed.
pub fn origin_message(context: &[u8; 32], request: &CallSide<'_>, response: &CallSide<'_>) -> Result<Vec<u8>, String> {
    Ok(signed(context, direction(Direction::Request, request)?, direction(Direction::Response, response)?))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    origin: [u8; 32],
    layout: Root,
    path: Vec<PathSeg>,
}

impl Call {
    /// Register the service's application key, the trusted template layout and a JSON path.
    pub fn new(origin: [u8; 32], blocks: &[Root], path: Vec<PathSeg>) -> Option<Self> {
        if blocks.is_empty() || path.len() > MOST_PATH {
            return None;
        }
        Self::from_bytes(&Self { origin, layout: layout(blocks), path }.to_bytes())
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.witnessed-call/v1", &[&self.to_bytes()])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = CALL.to_vec();
        self.origin.put(&mut b);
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
        let origin = <[u8; 32]>::take(&mut b)?;
        if VerifyingKey::from_bytes(&origin).ok()?.is_weak() {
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
        Some(Self { origin, layout, path })
    }

    fn authenticate(&self, prefix: &[u8], signature: &[u8; 64]) -> Result<(), String> {
        let key = VerifyingKey::from_bytes(&self.origin).map_err(|_| "invalid origin key")?;
        key.verify_strict(prefix, &Signature::from_bytes(signature)).map_err(|_| "invalid origin signature".into())
    }

    /// Client only. Use fresh OS entropy. Trace size classes and remaining fuel are public.
    pub fn prove(&self, made: [u8; 32], signature: [u8; 64], request: CallSide<'_>, response: CallSide<'_>,
        blocks: &[Root], salts: &[[u8; 32]], entropy: [u8; 32]) -> Result<Vec<u8>, String> {
        if layout(blocks) != self.layout {
            return Err("wrong request layout".into());
        }
        let q = direction(Direction::Request, &request)?;
        let r = direction(Direction::Response, &response)?;
        self.authenticate(&signed(&made, q, r), &signature)?;
        let prog = book::call_program().map_err(|e| format!("{e:?}"))?;
        let kind = ResponseKind::Json(vec![JsonRevealSpec::Shown(self.path.clone())]);
        let run = book::execute_call(&prog, request, response, blocks, salts, kind).map_err(|e| format!("{e:?}"))?;
        let RespShape::Json(reveals) = &run.shape else { return Err("expected JSON".into()) };
        let [JsonReveal::Shown { path, value }] = &reveals[..] else { return Err("missing reveal".into()) };
        let s = &run.execution.statement;
        if path != &self.path || s.outcome != SemOutcome::Ok || s.settled_root != book::call_root(q, r, self.layout, &run.shape) {
            return Err("the call failed its template or JSON check".into());
        }
        let proof = prog.prove(&run.execution, &SemProveOptions::new(policy(), entropy)).map_err(|e| format!("{e:?}"))?;
        let mut b = PROOF.to_vec();
        made.put(&mut b);
        for w in q.into_iter().chain(r) {
            w.put(&mut b);
        }
        signature.put(&mut b);
        Receipt(value.clone()).put(&mut b);
        s.ret0.put(&mut b);
        s.fuel_out.put(&mut b);
        b.extend(proof.to_bytes());
        if b.len() > MOST_RECEIPT {
            return Err("oversize witnessed call".into());
        }
        Ok(b)
    }

    /// Reconstruct the entry and its entire settled root. No program, policy, statement
    /// or path is selected by the proof.
    pub fn read(&self, mut b: &[u8]) -> Result<(Vec<u8>, [u8; 32]), String> {
        let bad = "malformed witnessed call";
        if b.len() > MOST_RECEIPT || &<[u8; 8]>::take(&mut b).ok_or(bad)? != PROOF {
            return Err(bad.into());
        }
        let made = <[u8; 32]>::take(&mut b).ok_or(bad)?;
        let mut root = || Some([u64::take(&mut b)?, u64::take(&mut b)?, u64::take(&mut b)?, u64::take(&mut b)?]);
        let (q, r) = (root().ok_or(bad)?, root().ok_or(bad)?);
        let sig = <[u8; 64]>::take(&mut b).ok_or(bad)?;
        self.authenticate(&signed(&made, q, r), &sig)?;
        let value = Receipt::take(&mut b).ok_or(bad)?.0;
        let shape = RespShape::Json(vec![JsonReveal::Shown { path: self.path.clone(), value: value.clone() }]);
        let prog = book::call_program().map_err(|e| format!("{e:?}"))?;
        let statement = SemVmStatement {
            entry_region: book::region_id(&prog, "call_root", 0).map_err(|e| format!("{e:?}"))?,
            arg0: book::CALL_ADVICE, arg1: 0, fuel_limit: book::FUEL, pre_root: [0; 4],
            ret0: u64::take(&mut b).ok_or(bad)?, fuel_out: u64::take(&mut b).ok_or(bad)?,
            outcome: SemOutcome::Ok, settled_root: book::call_root(q, r, self.layout, &shape),
            args: vec![], outs: vec![],
        };
        let proof = SemVmZkProof::from_bytes(b).ok_or(bad)?;
        prog.verify(&statement, &proof, &policy()).map_err(|e| format!("invalid witnessed call: {e:?}"))?;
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
