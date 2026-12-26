// SPDX-License-Identifier: AGPL-3.0-or-later
//! Binary TOPRF messages. Only the blinded request leaves the reader. The committee
//! key commitment must come from an independently authenticated directory.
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

impl ToprfPublicParams {
    /// The exact preimage following the VK commitment domain.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.epoch.to_le_bytes().to_vec();
        out.extend(self.threshold.to_le_bytes());
        out.extend(self.total_seats.to_le_bytes());
        for p in [&self.crs_a0, &self.crs_a1, &self.master_pk] {
            out.extend(p.to_le_bytes());
        }
        for (mask, p) in &self.subshare_vks {
            out.extend(mask.to_le_bytes());
            out.extend(p.to_le_bytes());
        }
        out
    }

    pub fn from_pinned_bytes(b: &[u8], pin: &[u8; 50]) -> Option<Self> {
        if b.len() > 530_000 || tshake50(&[b"DRGTOPRF/VK-COMMIT/v2", b]) != *pin {
            return None;
        }
        let mut r = Bytes(b);
        let epoch = r.u64()?;
        let (threshold, total_seats) = (u16le(&mut r)?, u16le(&mut r)?);
        if threshold == 0 || threshold > total_seats || usize::from(total_seats) > TOPRF_MAX_SEATS {
            return None;
        }
        let (crs_a0, crs_a1, master_pk) = (polynomial(&mut r)?, polynomial(&mut r)?, polynomial(&mut r)?);
        let mut sum = RingPoly256::zero();
        let mut subshare_vks = Vec::new();
        for mask in 1u16..(1u16 << total_seats) {
            if mask.count_ones() != u32::from(total_seats - threshold + 1) {
                continue;
            }
            if u16le(&mut r)? != mask {
                return None;
            }
            let p = polynomial(&mut r)?;
            sum = sum.add(&p);
            subshare_vks.push((mask, p));
        }
        (r.0.is_empty() && sum == master_pk).then_some(Self {
            epoch,
            threshold,
            total_seats,
            crs_a0,
            crs_a1,
            master_pk,
            subshare_vks,
            toprf_key_commit: *pin,
        })
    }
}

impl RateToken {
    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::PayWordTick { chain_id, tick_index, preimage } => {
                [&[0][..], chain_id, &tick_index.to_le_bytes(), preimage].concat()
            }
            Self::GgmTicket { epoch, slot, nullifier, mac_tag } => {
                [&[1][..], &epoch.to_le_bytes(), &slot.to_le_bytes(), nullifier, mac_tag].concat()
            }
        }
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Bytes(b);
        let token = match r.take(1)?[0] {
            0 => Self::PayWordTick { chain_id: r.fixed()?, tick_index: r.u64()?, preimage: r.fixed()? },
            1 => Self::GgmTicket { epoch: r.u64()?, slot: r.u64()?, nullifier: r.fixed()?, mac_tag: r.fixed()? },
            _ => return None,
        };
        r.0.is_empty().then_some(token)
    }
}

impl ToprfBlindRequest {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"DRGBLD02".to_vec();
        out.extend(self.epoch.to_le_bytes());
        out.extend(self.b0.to_le_bytes());
        out.extend(self.b1.to_le_bytes());
        out.extend(self.request_bind_tag);
        out.extend(self.rate_token.to_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Bytes(b);
        if r.take(8)? != b"DRGBLD02" {
            return None;
        }
        Some(Self {
            epoch: r.u64()?,
            b0: polynomial(&mut r)?,
            b1: polynomial(&mut r)?,
            request_bind_tag: r.fixed()?,
            rate_token: RateToken::from_bytes(r.0)?,
        })
    }
}

impl ToprfSeatShare {
    /// A response is the concatenation of one fixed-width share per seat.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.seat_id.to_le_bytes().to_vec();
        out.extend(self.y_i.to_le_bytes());
        let p = &self.proof;
        for poly in [&p.challenge, &p.s_k0, &p.s_k1, &p.s_evk, &p.s_ey] {
            for c in poly {
                out.extend(c.to_le_bytes());
            }
        }
        out
    }

    pub fn read_shares(b: &[u8]) -> Option<Vec<Self>> {
        const LEN: usize = 2 + 6 * TOPRF_RING_D * 8;
        if b.is_empty() || b.len() % LEN != 0 || b.len() > LEN * TOPRF_MAX_SEATS {
            return None;
        }
        let mut r = Bytes(b);
        let mut shares = Vec::new();
        while !r.0.is_empty() {
            let seat_id = u16le(&mut r)?;
            let y_i = polynomial(&mut r)?;
            let mut read = || {
                let mut p = [0i64; TOPRF_RING_D];
                for x in &mut p {
                    *x = i64::from_le_bytes(r.fixed()?);
                    x.checked_abs()?;
                }
                Some(p)
            };
            let proof = SeatEvalProof { challenge: read()?, s_k0: read()?, s_k1: read()?, s_evk: read()?, s_ey: read()? };
            shares.push(Self { seat_id, y_i, proof });
        }
        Some(shares)
    }
}
