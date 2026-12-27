// SPDX-License-Identifier: AGPL-3.0-or-later
//! One Qrom128 TurboSHAKE12 wired tick for Step signatures and PayWord
//! advances. This proves the hash relations only. The caller supplies the
//! actual ledger messages, channel tags and fresh nonces, checks the
//! payment rules, and updates its state after verification.
use std::collections::BTreeSet;
use dsig_binfield::{BinTarget, BinTranscript, Destination};
use dsig_field::keccak::{State, hash_leaf, keccak_p12};
use dsig_keccak_gkr::{BatchCommitProof, Variant, prove_committed_with, verify_committed_with};
use dsig_solana_wire::ledger_run::{self as wire, Dg, KEY_DEPTH, LEG_KEYS, SIG_CHAINS, SIG_SUM, ZERO, bytes};
use crate::symphony_tick::{TickCells, TickError};
use crate::wiring::{self, Call, Seg, WiringProof};

pub const HASHES: usize = 1 + SIG_CHAINS * 4 - SIG_SUM as usize + KEY_DEPTH;

/// Digest, nonce, and actual Step verification key. One signature per
/// key and nonce in a tick, even across different messages.
#[derive(Clone, Debug)]
pub struct Claim {
    pub key: Dg,
    pub nonce: u64,
    pub message: Dg,
}

pub struct Opening<'a> {
    pub salt: u64,
    pub shown: &'a [Dg],
    pub path: &'a [Dg],
}

#[derive(Clone, Debug)]
pub struct Advance {
    pub tag: Dg,
    pub word: Dg,
    pub previous: Dg,
    pub steps: usize,
}

#[derive(Clone, Debug)]
pub struct Tick {
    pub anchor: Dg,
    pub signatures: Vec<Claim>,
    pub advances: Vec<Advance>,
}

#[derive(Clone, Debug)]
pub struct Proof {
    pub salts: Vec<u64>,
    pub batch: BatchCommitProof,
    pub wiring: WiringProof,
}

fn fixed(x: &Dg) -> Seg { Seg::Const(bytes(x).to_vec()) }

fn append(calls: &mut Vec<Call>, a: Seg, b: Seg) -> Seg {
    let at = calls.len();
    calls.push(Call { data: vec![a, b], expect: None });
    Seg::Digest(at, 32)
}

impl Tick {
    pub fn cells(&self) -> Result<TickCells, TickError> {
        let n = self.signatures.len().checked_mul(HASHES).ok_or(TickError::Rejected)?;
        let n = self.advances.iter().try_fold(n, |n, a| {
            if a.steps == 0 { return Err(TickError::Rejected); }
            n.checked_add(a.steps).ok_or(TickError::Rejected)
        })?;
        if n == 0 { return Err(TickError::Empty); }
        // Bound allocation before expanding even a single externally supplied count.
        if n > 1 << 16 { return Err(TickError::Rejected); }
        Ok(TickCells::for_active(n))
    }

    fn calls(&self, salts: &[u64]) -> Result<(Vec<Call>, BinTranscript, usize), TickError> {
        let cells = self.cells()?;
        if salts.len() != self.signatures.len() { return Err(TickError::WitnessShape(0)); }
        let mut calls = Vec::with_capacity(cells.active_permutations);
        let mut used = BTreeSet::new();
        for (i, (c, &salt)) in self.signatures.iter().zip(salts).enumerate() {
            let mut m = wire::salted(&c.message, salt);
            if wire::place_of(c.nonce) >= LEG_KEYS || !used.insert((c.key, c.nonce)) || wire::digit_sum(&m) != SIG_SUM {
                return Err(TickError::Hint { entry: i });
            }
            // Fix the public digit schedule and bind the full salted digest.
            append(&mut calls, fixed(&c.message), fixed(&[salt, 0, 0, 0]));
            calls.last_mut().unwrap().expect = Some(bytes(&m).to_vec());
            let mut acc = fixed(&wire::start_of(c.nonce));
            for _ in 0..SIG_CHAINS {
                let mut tip = Seg::Free(32);
                for _ in (m[0] & 3)..3 {
                    tip = append(&mut calls, tip, fixed(&ZERO));
                }
                acc = append(&mut calls, acc, tip);
                m = std::array::from_fn(|i| m[i] >> 2 | m.get(i + 1).copied().unwrap_or(0) << 62);
            }
            for level in 0..KEY_DEPTH {
                let sibling = Seg::Free(32);
                acc = if c.nonce >> level & 1 == 0 {
                    append(&mut calls, acc, sibling)
                } else {
                    append(&mut calls, sibling, acc)
                };
            }
            calls.last_mut().unwrap().expect = Some(bytes(&c.key).to_vec());
        }
        for a in &self.advances {
            let mut x = fixed(&a.word);
            for _ in 0..a.steps { x = append(&mut calls, x, fixed(&a.tag)); }
            calls.last_mut().unwrap().expect = Some(bytes(&a.previous).to_vec());
        }
        if calls.len() != cells.active_permutations { return Err(TickError::Rejected); }
        let mut t = BinTranscript::new(b"solana-squared/step-payword-tick/v1");
        t.absorb_header(b"anchor", &bytes(&self.anchor));
        t.absorb_count(b"signatures", self.signatures.len());
        t.absorb_count(b"advances", self.advances.len());
        t.absorb_app_digest(b"calls", &hash_leaf(&wiring::encode_calls(&calls)));
        Ok((calls, t, cells.padded_permutations))
    }

    pub fn prove(&self, openings: &[Opening<'_>]) -> Result<Proof, TickError> {
        let salts: Vec<_> = openings.iter().map(|o| o.salt).collect();
        let (calls, mut t, count) = self.calls(&salts)?;
        if openings.iter().any(|o| o.shown.len() != SIG_CHAINS || o.path.len() != KEY_DEPTH) {
            return Err(TickError::WitnessShape(0));
        }
        let mut witness = openings.iter().flat_map(|o| o.shown.iter().chain(o.path));
        let mut digests = Vec::<Dg>::with_capacity(calls.len());
        let mut inputs = Vec::with_capacity(count);
        for call in &calls {
            let mut s: State = [0; 25];
            for (i, seg) in call.data.iter().enumerate() {
                let word = match seg {
                    Seg::Free(32) => *witness.next().ok_or(TickError::Rejected)?,
                    Seg::Digest(j, 32) => digests[*j],
                    Seg::Const(b) => std::array::from_fn(|k| u64::from_le_bytes(b[8*k..8*k+8].try_into().unwrap())),
                    _ => return Err(TickError::Rejected),
                };
                s[4*i..4*i+4].copy_from_slice(&word);
            }
            s[8] = 0x1f;
            s[16] = 1 << 63;
            inputs.push(s);
            keccak_p12(&mut s);
            let digest = [s[0], s[1], s[2], s[3]];
            if call.expect.as_deref().is_some_and(|v| v != bytes(&digest)) { return Err(TickError::Rejected); }
            digests.push(digest);
        }
        inputs.resize(count, [0; 25]);
        let (_, batch, wiring) = prove_committed_with(Variant::TurboShake12, &inputs, BinTarget::Qrom128, Destination::Offchain, &mut t, |t, words, _| {
            let (proof, claim) = wiring::prove_turboshake(&calls, words, count, 0x1f, t)?;
            Ok::<_, TickError>((vec![claim], proof))
        })?;
        Ok(Proof { salts, batch, wiring })
    }

    pub fn verify(&self, proof: &Proof) -> Result<(), TickError> {
        let (calls, mut t, count) = self.calls(&proof.salts)?;
        verify_committed_with(Variant::TurboShake12, count, BinTarget::Qrom128, Destination::Offchain, &proof.batch.commitment, &proof.batch, &mut t, |t| {
            Ok::<_, TickError>(vec![wiring::verify_turboshake(&calls, count, &proof.wiring, 0x1f, t)?])
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn step_payword_tick() {
        let nonce = 25;
        let message = [3, 4, 5, 6];
        let salt = (0..).find(|&n| wire::digit_sum(&wire::salted(&message, n)) == SIG_SUM).unwrap();
        let shown: [Dg; SIG_CHAINS] = std::array::from_fn(|i| [i as u64; 4]);
        let path: [Dg; KEY_DEPTH] = std::array::from_fn(|i| [i as u64 + 123; 4]);
        let mut key = wire::start_of(nonce);
        let mut m = wire::salted(&message, salt);
        for w in &shown { wire::open_chain(&mut m, &mut key, w); }
        for (i, sib) in path.iter().enumerate() {
            key = if nonce >> i & 1 == 0 { wire::compress(&key, sib) } else { wire::compress(sib, &key) };
        }
        let claim = Claim { key, nonce, message };
        let word = [15; 4];
        let tag = [16; 4];
        let previous = (0..7).fold(word, |x, _| wire::compress(&x, &tag));
        let advance = Advance { tag, previous, word, steps: 7 };
        let mut tick = Tick { anchor: [11; 4], signatures: vec![claim], advances: vec![advance] };
        let cells = tick.cells().unwrap();
        assert_eq!(cells.active_permutations, 296);
        let start = Instant::now();
        let proof = tick.prove(&[Opening { salt, shown: &shown, path: &path }]).unwrap();
        let time = start.elapsed();
        let start = Instant::now();
        tick.verify(&proof).unwrap();
        println!("{cells:?} prove={time:?} verify={:?} batch_bytes={} wiring_bytes={} salt_bytes=8",
            start.elapsed(), proof.batch.to_bytes().len(), proof.wiring.byte_len());
        tick.advances[0].tag[1] ^= 1;
        assert!(tick.verify(&proof).is_err());
        tick.advances[0].tag[1] ^= 1;
        tick.signatures[0].nonce ^= 1;
        assert!(tick.verify(&proof).is_err());
        tick.signatures[0].nonce ^= 1;
        tick.signatures.push(tick.signatures[0].clone());
        assert!(tick.calls(&[salt, salt]).is_err());
    }
}
