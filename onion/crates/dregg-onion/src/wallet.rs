// SPDX-License-Identifier: AGPL-3.0-or-later
//! DRGHOR03 request and fixed-size, single-use dual-MAC replies. The ticket
//! bundle and request are sealed to the worker before entering the circuit.
use crate::hornet::*;

const MODE: AffineSurbMode = AffineSurbMode::DualMac;
pub const WIRE: usize = 2156;
const PAYLOAD: usize = WIRE - AFFINE_BWD_HDR_LEN_2MAC;
pub const CAPACITY: usize = PAYLOAD - SURB_E2E_TAG_LEN - 4;
const _: () = assert!(CAPACITY == 1980 && AFFINE_SURB_LEN_2MAC == 276 && COMPACT_FWD_WIRE_HDR_LEN == 132);
const BAD: HornetError = HornetError::ActiveTaggingRejected;

pub struct Pending(Vec<AffineSurbState>);
pub struct Tickets {
    first: u64,
    tickets: Vec<AffineSurbEnvelope>,
}

/// A separate reverse label and ticket for every cell, even cover.
pub fn request(c: &ClientCircuit, worker: &WorkerPublicKey, body: &[u8]) -> Result<(CompactForwardPacket, Pending), HornetError> {
    let first = u64::from(c.t_start);
    let count = c.t_end.checked_sub(c.t_start).filter(|n| (1..=4096).contains(n)).ok_or(BAD)?;
    let mut inner = zeroize::Zeroizing::new(b"SSQHOR03".to_vec());
    inner.extend(count.to_le_bytes());
    let mut states = Vec::with_capacity(count as usize);
    for i in 0..count {
        let (ticket, state) = c.build_affine_surb_envelope(MODE, first + u64::from(i), PAYLOAD);
        inner.extend(ticket.to_bytes());
        states.push(state);
    }
    inner.extend(body);
    let sealed = seal_worker_payload_anonymous(worker, first, c.cohort_id, &inner)?;
    Ok((c.build_compact_forward(first, &sealed), Pending(states)))
}

pub fn open(worker: &WorkerKeypair, first: u64, cohort: u32, sealed: &[u8]) -> Result<(Vec<u8>, Tickets), HornetError> {
    let b = zeroize::Zeroizing::new(open_worker_payload_anonymous(worker, first, cohort, sealed)?);
    let inner = b.strip_prefix(b"SSQHOR03").ok_or(BAD)?;
    let count = u32::from_le_bytes(inner.get(..4).ok_or(BAD)?.try_into().unwrap()) as usize;
    if !(1..=4096).contains(&count) || first.checked_add(count as u64).is_none() { return Err(BAD); }
    let (raw, body) = inner[4..].split_at_checked(count * AFFINE_SURB_LEN_2MAC).ok_or(BAD)?;
    let mut tickets = Vec::with_capacity(count);
    for bytes in raw.chunks_exact(AFFINE_SURB_LEN_2MAC) {
        let t = AffineSurbEnvelope::from_bytes(MODE, bytes)?;
        if t.cohort_id != cohort { return Err(BAD); }
        tickets.push(t);
    }
    Ok((body.to_vec(), Tickets { first, tickets }))
}

impl Tickets {
    pub fn capacity(&self) -> usize { self.tickets.len() * CAPACITY }

    pub fn reply(self, bytes: &[u8]) -> Result<Vec<AffineBackwardPacket>, HornetError> {
        if bytes.len() > self.capacity() { return Err(BAD); }
        let mut chunks = bytes.chunks(CAPACITY);
        self.tickets.into_iter().enumerate().map(|(i, ticket)| {
            let piece = chunks.next().unwrap_or_default();
            let mut plain = [0u8; CAPACITY + 4];
            plain[..4].copy_from_slice(&(piece.len() as u32).to_le_bytes());
            plain[4..4+piece.len()].copy_from_slice(piece);
            ticket.try_seal_reply(self.first + i as u64, PAYLOAD, &plain)
        }).collect()
    }
}

fn chunk(plain: &[u8]) -> Result<&[u8], HornetError> {
    if plain.len() != CAPACITY + 4 { return Err(BAD); }
    let n = u32::from_le_bytes(plain[..4].try_into().unwrap()) as usize;
    let (body, pad) = plain[4..].split_at_checked(n).ok_or(BAD)?;
    if pad.iter().any(|&b| b != 0) { return Err(BAD); }
    Ok(body)
}

impl Pending {
    pub fn finish(self, c: &ClientCircuit, packets: &[AffineBackwardPacket]) -> Result<Vec<u8>, HornetError> {
        if packets.len() != self.0.len() { return Err(BAD); }
        let mut out = Vec::new();
        let mut done = false;
        for (state, p) in self.0.iter().zip(packets) {
            let plain = c.open_affine_surb_reply(state, p)?;
            let b = chunk(&plain)?;
            if done && !b.is_empty() { return Err(BAD); }
            done |= b.len() < CAPACITY;
            out.extend(b);
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dual_mac_cells_reject_nonzero_padding() {
        let mut b = [0u8; CAPACITY + 4];
        assert_eq!(chunk(&b).unwrap().len(), 0);
        b[CAPACITY+3] = 1;
        assert!(chunk(&b).is_err());
        b[..4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(chunk(&b).is_err());
    }
}

/// The middle relay chooses the permutation after closing the cohort.
pub fn shuffle<T>(cohort: &mut [T]) {
    use rand::seq::SliceRandom;
    cohort.shuffle(&mut rand::rngs::OsRng);
}
