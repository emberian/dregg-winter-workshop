// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical encodings of a request and of the seats' shares. Older
//! requests, truncated proofs and extra fields are refused before any
//! private evaluation. The committee's own bytes are
//! `ToprfPublicParams::{to_bytes, from_pinned_bytes}`.
use super::Bytes;
use crate::toprf::{v4, BoundRateToken, ToprfBlindRequest, ToprfSeatShare, MAX_PROOF_BYTES, TOPRF_MAX_SEATS};

const REQUEST_MAGIC: &[u8; 8] = b"DRGBLD04";
const SHARE_MAGIC: &[u8; 8] = b"DRGSHR04";
/// Tag, seat, share, proof.
const SHARE_BYTES: usize = 8 + 2 + 8 * v4::DEGREE + v4::ShareProof::BYTES;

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
    /// Concatenate one fixed-width response per seat.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = SHARE_MAGIC.to_vec();
        out.extend(self.seat_id.to_le_bytes());
        put_polynomial(&mut out, &self.y);
        out.extend(self.proof.to_bytes());
        out
    }

    pub fn read_shares(b: &[u8]) -> Option<Vec<Self>> {
        if b.is_empty() || b.len() % SHARE_BYTES != 0 || b.len() > SHARE_BYTES * TOPRF_MAX_SEATS {
            return None;
        }
        let mut r = Bytes(b);
        let mut shares = Vec::new();
        while !r.0.is_empty() {
            if r.take(8)? != SHARE_MAGIC {
                return None;
            }
            let seat_id = u16::from_le_bytes(r.fixed()?);
            let y = polynomial(&mut r)?;
            let proof = v4::ShareProof::from_bytes(r.take(v4::ShareProof::BYTES)?)?;
            shares.push(Self { seat_id, y, proof });
        }
        Some(shares)
    }
}
