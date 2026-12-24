// SPDX-License-Identifier: AGPL-3.0-or-later
//! Calls of services outside that an agent pays for ([`Act::Ask`](super::Act::Ask), [`Move::Fulfil`](super::Move::Fulfil)).
//!
//! An agent has no key of any service. A [`Call`] says which HTTPS call it means, which value of the answer, and whose word is taken for it: the seats of a notary
//! ([`PqTlsnOracleCaveat`], with no value expected). Anybody who can make that call has it notarized and shows the receipt. The words that the agent gets are the value's
//! ([`answer_words`]). Its secrets, an API key among them, stay with whoever made the call: the receipt shows the request with them left out.
//!
//! **A session is made for one offer.** The statement that the seats sign has 32 bytes that whoever makes the call fixes before the session's keys are there
//! (`pqtlsn_mpc::session::Config::context`). For an agent's call they are [`context`]: of the agent, the number under which it asked, the call and the keeper to be paid. So a session answers one ask of one
//! agent and pays one keeper, whatever is shown with it (Lean `SovereignCall.a_session_pays_once`).

use panzk_zktls::pqtlsn_receipt::{PqtlsnKeccak, pqtlsn_wire::Keccak as _};

use crate::zktls_oracle::{CaveatJsonSegment, PqTlsnOracleCaveat, PqTlsnOracleTranscript};

use super::{Answer, Ask, Bytes, Digest, Key};

/// The context of the session in which `keeper` makes the call `request` that the agent at `me` has asked for under the number `ask` (Lean `askContext`).
pub fn context(me: &Key, ask: &Ask, request: &Digest, keeper: &Key) -> [u8; 32] {
    PqtlsnKeccak.hashv(&[b"solana-squared.agent-call/v1", me, &ask.episode.to_le_bytes(), &ask.place.to_le_bytes(), request, keeper])
}

/// The largest call and the largest receipt that a receiver reads.
const MOST_CALL: usize = 1 << 14;
const MOST_RECEIPT: usize = 1 << 16;

/// A call of a service. Its digest is what an agent names it by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call(pub PqTlsnOracleCaveat);

/// A value as words: how many bytes it has, and then those. An agent reads as many as its terms say.
pub fn answer_words(value: &[u8]) -> Vec<u64> {
    let text = value.chunks(8).map(|c| {
        let mut b = [0; 8];
        b[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(b)
    });
    std::iter::once(value.len() as u64).chain(text).collect()
}

fn put(b: &mut Vec<u8>, x: &[u8]) {
    (x.len() as u64).put(b);
    b.extend(x);
}

fn take(b: &mut &[u8]) -> Option<Vec<u8>> {
    let n = usize::try_from(u64::take(b)?).ok()?;
    let (x, rest) = b.split_at_checked(n)?;
    *b = rest;
    Some(x.to_vec())
}

fn list<T>(b: &mut &[u8], f: impl Fn(&mut &[u8]) -> Option<T>) -> Option<Vec<T>> {
    let n = u64::take(b)?;
    (0..n).map(|_| f(b)).collect()
}

impl Call {
    pub fn digest(&self) -> Digest {
        self.0.digest()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let (c, mut b) = (&self.0, Vec::new());
        [c.notary, c.caveat_id, c.min_timestamp, c.max_timestamp].iter().for_each(|n| n.put(&mut b));
        put(&mut b, c.seat_pins.as_flattened());
        put(&mut b, &c.allowed_groups.iter().flat_map(|g| g.to_le_bytes()).collect::<Vec<_>>());
        put(&mut b, &c.sni_hostname);
        (c.trust_anchors.len() as u64).put(&mut b);
        c.trust_anchors.iter().for_each(|a| put(&mut b, a));
        put(&mut b, c.expected_request_commitment.as_ref().map_or(&[], |r| &r[..]));
        c.request_body_reveal.is_some().put(&mut b);
        if let Some((at, x)) = &c.request_body_reveal {
            at.put(&mut b);
            put(&mut b, x);
        }
        (c.json_path.len() as u64).put(&mut b);
        for s in &c.json_path {
            match s {
                CaveatJsonSegment::Key(k) => {
                    0u64.put(&mut b);
                    put(&mut b, k);
                }
                CaveatJsonSegment::Index(i) => {
                    1u64.put(&mut b);
                    i.put(&mut b);
                }
            }
        }
        c.require_peek_resistant.put(&mut b);
        b
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let r = &mut b;
        if r.len() > MOST_CALL {
            return None;
        }
        let [notary, caveat_id, min_timestamp, max_timestamp] = [u64::take(r)?, u64::take(r)?, u64::take(r)?, u64::take(r)?];
        let (pins, groups, sni_hostname) = (take(r)?, take(r)?, take(r)?);
        let ((pins, []), (groups, [])) = (pins.as_chunks::<32>(), groups.as_chunks::<2>()) else { return None };
        let trust_anchors = list(r, take)?;
        let commitment = take(r)?;
        let c = PqTlsnOracleCaveat {
            notary,
            caveat_id,
            seat_pins: pins.to_vec(),
            allowed_groups: groups.iter().map(|g| u16::from_le_bytes(*g)).collect(),
            sni_hostname,
            trust_anchors,
            min_timestamp,
            max_timestamp,
            expected_request_commitment: if commitment.is_empty() { None } else { Some(commitment.try_into().ok()?) },
            request_body_reveal: if bool::take(r)? { Some((u64::take(r)?, take(r)?)) } else { None },
            request_template: None,
            json_path: list(r, |r| Some(if bool::take(r)? { CaveatJsonSegment::Index(u64::take(r)?) } else { CaveatJsonSegment::Key(take(r)?) }))?,
            expected_value: vec![],
            require_peek_resistant: bool::take(r)?,
        };
        r.is_empty().then_some(Call(c))
    }

    /// The value that a receipt of this call shows, and the context that its session was made with.
    pub fn read(&self, receipt: &[u8]) -> Result<(Vec<u8>, [u8; 32]), String> {
        if receipt.len() > MOST_RECEIPT {
            return Err("a receipt larger than a receiver reads".into());
        }
        let t = PqTlsnOracleTranscript { receipt: receipt.to_vec() };
        self.0.answer(&t).map(|(v, value)| (value, v.statement.core.context)).map_err(|e| format!("not a receipt of the call: {e:?}"))
    }

    /// What a keeper hands in: the number and its own account, the call, and the session's receipt (Lean `hand`).
    pub fn with(&self, ask: &Ask, keeper: &Key, receipt: &[u8]) -> Vec<u8> {
        let mut b = Vec::new();
        ask.put(&mut b);
        keeper.put(&mut b);
        put(&mut b, &self.to_bytes());
        b.extend(receipt);
        b
    }
}

/// What the agent at `me` is told by what a keeper hands in ([`Call::with`]; Lean `reads`): nothing, unless the session was made for that call, number and keeper of this agent.
pub fn answered(me: &Key, shown: &[u8]) -> Result<Answer, String> {
    let mut rest = shown;
    let (ask, keeper) = Ask::take(&mut rest).zip(Key::take(&mut rest)).ok_or("not a receipt")?;
    let call = take(&mut rest).and_then(|c| Call::from_bytes(&c)).ok_or("not a call")?;
    let request = call.digest();
    let (value, made) = call.read(rest)?;
    if made != context(me, &ask, &request, &keeper) {
        return Err("the session was made for another offer or another keeper".into());
    }
    Ok(Answer { request, ask, keeper, words: answer_words(&value) })
}
