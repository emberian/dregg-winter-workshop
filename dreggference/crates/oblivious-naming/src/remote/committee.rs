// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical v3 encodings. Reject older requests, truncated proofs, extra
//! fields and noncanonical coefficients before any private evaluation.
use super::Bytes;
use crate::{toprf::*, tshake50};

fn u16le(r: &mut Bytes<'_>) -> Option<u16> {
    Some(u16::from_le_bytes(r.fixed()?))
}

fn polynomial(r: &mut Bytes<'_>) -> Option<RingPoly256> {
    let mut p = RingPoly256::zero();
    for c in &mut p.coeffs {
        *c = r.u64()?;
    }
    p.is_canonical().then_some(p)
}

fn read_polys<const N: usize>(r: &mut Bytes<'_>) -> Option<Box<[RingPoly256; N]>> {
    let v = (0..N).map(|_| polynomial(r)).collect::<Option<Vec<_>>>()?;
    v.into_boxed_slice().try_into().ok()
}

fn signed(r: &mut Bytes<'_>) -> Option<Signed> {
    let mut p = [0; TOPRF_RING_D];
    for c in &mut p {
        *c = i64::from_le_bytes(r.fixed()?);
    }
    Some(p)
}

fn read_proof(r: &mut Bytes<'_>, n: usize) -> Option<LinearProof> {
    let challenge = signed(r)?;
    let responses = (0..n).map(|_| signed(r)).collect::<Option<Vec<_>>>()?;
    Some(LinearProof { challenge, responses })
}

fn put_proof(out: &mut Vec<u8>, p: &LinearProof) {
    for poly in std::iter::once(&p.challenge).chain(&p.responses) {
        for c in poly {
            out.extend(c.to_le_bytes());
        }
    }
}

impl ToprfPublicParams {
    /// The CRS is uniquely derived from the epoch. Its reconstructed matrices
    /// are checked even for callers passing in-memory parameters.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"DRGVK003".to_vec();
        out.extend(self.epoch.to_le_bytes());
        out.extend(self.threshold.to_le_bytes());
        out.extend(self.total_seats.to_le_bytes());
        for p in self.master_pk.iter() {
            out.extend(p.to_le_bytes());
        }
        for (mask, pk) in &self.subshare_vks {
            out.extend(mask.to_le_bytes());
            for p in pk.iter() {
                out.extend(p.to_le_bytes());
            }
        }
        out
    }

    pub fn from_pinned_bytes(b: &[u8], pin: &[u8; 50]) -> Option<Self> {
        if b.len() > 20 + 3 * 2048 + 252 * (2 + 3 * 2048) || tshake50(&[VK_COMMIT_TAG, b]) != *pin {
            return None;
        }
        let mut r = Bytes(b);
        if r.take(8)? != b"DRGVK003" {
            return None;
        }
        let epoch = r.u64()?;
        let (threshold, total_seats) = (u16le(&mut r)?, u16le(&mut r)?);
        if threshold == 0 || threshold > total_seats || usize::from(total_seats) > TOPRF_MAX_SEATS {
            return None;
        }
        let master_pk = read_polys(&mut r)?;
        let mut subshare_vks = Vec::new();
        while !r.0.is_empty() {
            subshare_vks.push((u16le(&mut r)?, read_polys(&mut r)?));
        }
        let params = Self {
            epoch,
            threshold,
            total_seats,
            crs: derive_crs(epoch),
            master_pk,
            subshare_vks,
            toprf_key_commit: *pin,
        };
        params.validate().ok()?;
        Some(params)
    }
}

impl ToprfBlindRequest {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"DRGBLD03".to_vec();
        out.extend(self.epoch.to_le_bytes());
        for p in self.b.iter() {
            out.extend(p.to_le_bytes());
        }
        put_proof(&mut out, &self.proof);
        out.extend(&self.exact);
        out.extend(self.rate_token.to_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Bytes(b);
        if r.take(8)? != b"DRGBLD03" {
            return None;
        }
        let epoch = r.u64()?;
        let b = read_polys(&mut r)?;
        let proof = read_proof(&mut r, 15)?;
        let exact = r.take(EXACT_BYTES)?;
        let rate_token = BoundRateToken::from_bytes(r.0)?;
        Some(Self {
            epoch,
            b,
            proof,
            exact: exact.to_vec(),
            rate_token,
        })
    }
}

impl ToprfSeatShare {
    /// Concatenate one fixed-width response per seat.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"DRGSHR03".to_vec();
        out.extend(self.seat_id.to_le_bytes());
        out.extend(self.y_i.to_le_bytes());
        put_proof(&mut out, &self.proof);
        out
    }

    pub fn read_shares(b: &[u8]) -> Option<Vec<Self>> {
        const LEN: usize = 10 + 12 * TOPRF_RING_D * 8;
        if b.is_empty() || b.len() % LEN != 0 || b.len() > LEN * TOPRF_MAX_SEATS {
            return None;
        }
        let mut r = Bytes(b);
        let mut shares = Vec::new();
        while !r.0.is_empty() {
            if r.take(8)? != b"DRGSHR03" {
                return None;
            }
            let seat_id = u16le(&mut r)?;
            let y_i = polynomial(&mut r)?;
            let proof = read_proof(&mut r, 10)?;
            shares.push(Self { seat_id, y_i, proof });
        }
        Some(shares)
    }
}
