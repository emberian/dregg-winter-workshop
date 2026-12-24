// SPDX-License-Identifier: AGPL-3.0-or-later
//! Calls of services outside that an agent pays for ([`Act::Ask`](super::Act::Ask), [`Move::Fulfil`](super::Move::Fulfil)).
//!
//! An agent has no key of any service. A [`Call`] says which HTTPS call it means, which value of the answer, and whose word is taken for it: the seats of a notary
//! ([`PqTlsnOracleCaveat`], with no value expected). Anybody who can make that call has it notarized and shows the receipt. The words that the agent gets are the value's
//! ([`answer_words`]). Its secrets, an API key among them, stay with whoever made the call: the receipt shows the request with them left out.

use crate::zktls_oracle::{CaveatJsonSegment, PqTlsnOracleCaveat, PqTlsnOracleTranscript};

use super::{Bytes, Digest};

/// The largest call and the largest receipt that a receiver reads.
const MOST_CALL: usize = 1 << 14;
const MOST_RECEIPT: usize = 1 << 16;

/// A call of a service. Its digest is what an agent names it by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call(pub PqTlsnOracleCaveat);

/// A value as words: how many bytes it has, and those of them that fit into `most` words with that one.
pub fn answer_words(value: &[u8], most: usize) -> Vec<u64> {
    let text = value.chunks(8).map(|c| {
        let mut b = [0; 8];
        b[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(b)
    });
    std::iter::once(value.len() as u64).chain(text).take(most).collect()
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

    /// The value that a receipt shows, and the time of the session.
    pub fn read(&self, receipt: &[u8]) -> Result<(Vec<u8>, u64), String> {
        if receipt.len() > MOST_RECEIPT {
            return Err("a receipt larger than a receiver reads".into());
        }
        let t = PqTlsnOracleTranscript { receipt: receipt.to_vec() };
        self.0.answer(&t).map(|(v, value)| (value, v.statement.core.time_unix)).map_err(|e| format!("not a receipt of the call: {e:?}"))
    }

    /// What a keeper hands in: the call and the receipt.
    pub fn with(&self, receipt: &[u8]) -> Vec<u8> {
        let mut b = Vec::new();
        put(&mut b, &self.to_bytes());
        b.extend(receipt);
        b
    }
}

/// The time at which the call `request` was answered with `words`, if `shown` ([`Call::with`]) is a receipt of it (Lean `Host.answers`). A value too long for `most` words is
/// answered with those that fit.
pub fn answered(request: &Digest, words: &[u64], shown: &[u8], most: usize) -> Result<u64, String> {
    let mut rest = shown;
    let call = take(&mut rest).and_then(|c| Call::from_bytes(&c)).ok_or("not a call")?;
    if call.digest() != *request {
        return Err("a receipt of another call".into());
    }
    let (value, time) = call.read(rest)?;
    if answer_words(&value, most) != words {
        return Err("not the words of the answer".into());
    }
    Ok(time)
}
