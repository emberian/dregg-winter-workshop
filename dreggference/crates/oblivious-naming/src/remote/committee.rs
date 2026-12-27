// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical encodings of a request and of the seats' shares. Older
//! requests, truncated proofs and extra fields are refused before any
//! private evaluation. The committee's own bytes are
//! `ToprfPublicParams::{to_bytes, from_pinned_bytes}`.
use super::Bytes;
use crate::toprf::{
    v4, BoundRateToken, ToprfBlindRequest, ToprfSeatShare, MAX_PROOF_BYTES, MAX_SHARE_BYTES, MAX_SHARE_PROOF_BYTES,
    TOPRF_MAX_SEATS,
};

const REQUEST_MAGIC: &[u8; 8] = b"DRGBLD04";
const SHARE_MAGIC: &[u8; 8] = b"DRGSHR05";
/// Tag, seat, share, commitment and the proof's length: what precedes the proof.
const SHARE_HEAD: usize = 8 + 2 + 8 * v4::DEGREE + 32 + 4;
const _: () = assert!(SHARE_HEAD + MAX_SHARE_PROOF_BYTES == MAX_SHARE_BYTES);

fn polynomial(r: &mut Bytes<'_>) -> Option<v4::Poly> {
    let mut p = [0u64; v4::DEGREE];
    for c in &mut p {
        *c = r.u64()?;
    }
    Some(p)
}

fn put_polynomial(out: &mut Vec<u8>, p: &v4::Poly) {
    for c in p {
        out.extend(c.to_le_bytes());
    }
}

impl ToprfBlindRequest {
    pub fn to_bytes(&self) -> Vec<u8> {
        let request = &self.request;
        let mut out = REQUEST_MAGIC.to_vec();
        out.extend(self.epoch.to_le_bytes());
        for p in request.b.iter() {
            put_polynomial(&mut out, p);
        }
        out.extend(request.c);
        out.extend((request.proof.len() as u32).to_le_bytes());
        out.extend(&request.proof);
        out.extend(self.rate_token.to_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Bytes(b);
        if r.take(8)? != REQUEST_MAGIC {
            return None;
        }
        let epoch = r.u64()?;
        let mut request = Box::new([[0u64; v4::DEGREE]; v4::RANK]);
        for p in request.iter_mut() {
            *p = polynomial(&mut r)?;
        }
        let c = r.fixed()?;
        let len = r.u32()? as usize;
        if len > MAX_PROOF_BYTES {
            return None;
        }
        let proof = r.take(len)?.to_vec();
        let rate_token = BoundRateToken::from_bytes(r.0)?;
        Some(Self {
            epoch,
            request: v4::ProvenRequest { b: request, c, proof },
            rate_token,
        })
    }
}

impl ToprfSeatShare {
    /// One response: tag, seat, share, commitment, the proof's length, the proof. A quorum's
    /// responses are concatenated.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = SHARE_MAGIC.to_vec();
        out.extend(self.seat_id.to_le_bytes());
        put_polynomial(&mut out, &self.y);
        out.extend(self.proof.to_bytes());
        out
    }

    /// The length of the response at the front of `b`, when there is one: its tag is this
    /// version's and its proof is no longer than a reader takes.
    pub fn wire_len(b: &[u8]) -> Option<usize> {
        let head = b.get(..SHARE_HEAD)?;
        let len = u32::from_le_bytes(head[SHARE_HEAD - 4..].try_into().unwrap()) as usize;
        (head[..8] == SHARE_MAGIC[..] && len <= MAX_SHARE_PROOF_BYTES && b.len() - SHARE_HEAD >= len)
            .then_some(SHARE_HEAD + len)
    }

    /// Read the response at the front of `b`: the share and what follows it.
    pub fn read_one(b: &[u8]) -> Option<(Self, &[u8])> {
        let (one, rest) = b.split_at_checked(Self::wire_len(b)?)?;
        let mut r = Bytes(&one[8..]);
        let seat_id = u16::from_le_bytes(r.fixed()?);
        let y = polynomial(&mut r)?;
        let (proof, tail) = v4::ShareProof::from_prefix(r.0)?;
        tail.is_empty().then_some((Self { seat_id, y, proof }, rest))
    }

    /// Read the responses of a quorum.
    pub fn read_shares(mut b: &[u8]) -> Option<Vec<Self>> {
        let mut shares = Vec::new();
        while !b.is_empty() {
            if shares.len() == TOPRF_MAX_SEATS {
                return None;
            }
            let (share, rest) = Self::read_one(b)?;
            shares.push(share);
            b = rest;
        }
        (!shares.is_empty()).then_some(shares)
    }
}
