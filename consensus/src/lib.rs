//! Private relay experiment. Trust the predecessor and relay policy independently.
//! The separate ethereum module validates Fulu finality updates. The
//! private relay below has no authority over the Ethereum writer.
use borsh::{BorshDeserialize, BorshSerialize};
use curve25519_dalek::edwards::CompressedEdwardsY;
use dreggference_wire::solana_fill::evidence::{self, Checkpoint, VerifiedEmpty, VerifiedFill};
use ed25519_dalek::{Signature, VerifyingKey};
use sha2::{Digest, Sha256};
use sha3::Keccak256;

#[cfg(unix)]
pub mod anvil;
#[cfg(any(not(target_arch = "wasm32"), feature = "browser-finality"))]
pub mod bank;
#[cfg(any(not(target_arch = "wasm32"), feature = "browser-finality"))]
pub mod delta;
#[cfg(any(not(target_arch = "wasm32"), feature = "browser-finality"))]
mod decision;
#[cfg(any(not(target_arch = "wasm32"), feature = "browser-finality"))]
pub mod deployment;
#[cfg(any(not(target_arch = "wasm32"), feature = "browser-finality"))]
#[path = "bin/eth_replay/mod.rs"]
pub mod ethereum;
#[cfg(any(not(target_arch = "wasm32"), feature = "browser-finality"))]
pub mod footer;
#[cfg(any(not(target_arch = "wasm32"), feature = "browser-finality"))]
pub mod paid;
pub mod query;

type Hash = [u8; 32];
type Check<T> = Result<T, &'static str>;
pub type Committee = [(Hash, u64); 4];

#[derive(Clone, Debug, PartialEq, Eq, BorshSerialize, BorshDeserialize)]
pub struct State {
    pub network: Hash,
    pub spine_scope: Hash,
    pub chain_id: u64,
    pub vault: [u8; 20],
    pub code_hash: Hash,
    pub height: u64,
    pub timestamp: u64,
    pub block: Hash,
    pub previous: Hash,
    pub committee: Committee,
}

#[derive(Clone, BorshSerialize, BorshDeserialize)]
pub struct Certificate {
    pub next: Committee,
    /// Indexed by predecessor committee. Zero means absent.
    pub votes: [[u8; 64]; 4],
}

fn validate(c: &Committee) -> Check<()> {
    if c.windows(2).any(|w| w[0].0 >= w[1].0) {
        return Err("committee order");
    }
    for &(pk, weight) in c {
        let point = CompressedEdwardsY(pk).decompress().ok_or("invalid key")?;
        if weight == 0
            || point.compress().to_bytes() != pk
            || point.is_small_order()
            || !point.is_torsion_free()
        {
            return Err("invalid member");
        }
    }
    Ok(())
}

// Only the flat Osaka header projection needed for ancestry. Evidence
// decoding, trie walks and receipt semantics remain in dreggference-wire.
fn take<'a>(input: &mut &'a [u8], list: bool) -> Check<&'a [u8]> {
    let (&tag, tail) = input.split_first().ok_or("short RLP")?;
    if (tag >= 192) != list {
        return Err("RLP type");
    }
    if tag < 128 {
        let (a, b) = input.split_at(1);
        *input = b;
        return Ok(a);
    }
    let len = usize::from(tag & 63);
    let (n, body) = if len <= 55 {
        (len, tail)
    } else {
        if len > 57 {
            return Err("large RLP");
        }
        let (size, body) = tail.split_at_checked(len - 55).ok_or("short size")?;
        let n = size.iter().fold(0usize, |a, b| 256 * a + usize::from(*b));
        if size[0] == 0 || n < 56 {
            return Err("long RLP");
        }
        (n, body)
    };
    let (item, rest) = body.split_at_checked(n).ok_or("short body")?;
    if !list && n == 1 && item[0] < 128 {
        return Err("noncanonical byte");
    }
    *input = rest;
    Ok(item)
}

fn number(b: &[u8]) -> Check<u64> {
    if b.len() > 8 || b.first() == Some(&0) {
        return Err("header integer");
    }
    Ok(b.iter().fold(0, |a, b| 256 * a + u64::from(*b)))
}

impl State {
    pub fn id(&self) -> Hash {
        Sha256::new()
            .chain_update(b"dww/relay/state/v1")
            .chain_update(borsh::to_vec(self).unwrap())
            .finalize()
            .into()
    }

    /// For preparing votes only. Signers must separately decide validity,
    /// finality, authorization of next members and durable non-equivocation.
    pub fn proposal(&self, header: &[u8], next: Committee) -> Check<Self> {
        validate(&self.committee)?;
        validate(&next)?;
        let mut raw = header;
        let mut fields = take(&mut raw, true)?;
        let mut h = [&[][..]; 21];
        for f in &mut h {
            *f = take(&mut fields, false)?;
        }
        if !raw.is_empty() || !fields.is_empty() || h[0] != self.block {
            return Err("ancestry");
        }
        let height = number(h[8])?;
        let timestamp = number(h[11])?;
        if self.height.checked_add(1) != Some(height) || timestamp <= self.timestamp {
            return Err("ordering");
        }
        Ok(Self {
            height,
            timestamp,
            block: Keccak256::digest(header).into(),
            previous: self.id(),
            committee: next,
            ..self.clone()
        })
    }

    pub fn statement(&self) -> Hash {
        Sha256::new()
            .chain_update(b"dww/relay/step/v1")
            .chain_update(self.previous)
            .chain_update(self.id())
            .finalize()
            .into()
    }

    /// Caller supplies independent local clock and maximum anchor age in seconds.
    pub fn advance(
        &self,
        header: &[u8],
        cert: &Certificate,
        now: u64,
        max_age: u64,
    ) -> Check<Self> {
        let child = self.proposal(header, cert.next)?;
        if child.timestamp > now || now - self.timestamp > max_age {
            return Err("outside trust window");
        }
        let msg = child.statement();
        let (mut yes, mut total) = (0u128, 0u128);
        for (&(key, weight), sig) in self.committee.iter().zip(&cert.votes) {
            total += u128::from(weight);
            if sig != &[0; 64] {
                VerifyingKey::from_bytes(&key)
                    .map_err(|_| "key")?
                    .verify_strict(&msg, &Signature::from_bytes(sig))
                    .map_err(|_| "vote")?;
                yes += u128::from(weight);
            }
        }
        if 3 * yes <= 2 * total {
            return Err("quorum");
        }
        Ok(child)
    }

    /// EndpointCall inputs in little-endian word order. An encoding, never authority.
    pub fn endpoints(&self) -> ([u64; 4], [u64; 4]) {
        let words = |h: Hash| {
            std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().unwrap()))
        };
        (words(self.previous), words(self.id()))
    }

    /// Legacy private relay export for comparisons. The SBF consumer only
    /// accepts DRGXCP02 from the enrolled Fulu writer.
    pub fn adapter_data(&self) -> [u8; 132] {
        let mut b = [0; 132];
        b[..8].copy_from_slice(b"DRGXCP01");
        b[8..40].copy_from_slice(&self.spine_scope);
        b[40..72].copy_from_slice(&self.block);
        b[72..80].copy_from_slice(&self.chain_id.to_be_bytes());
        b[80..100].copy_from_slice(&self.vault);
        b[100..].copy_from_slice(&self.code_hash);
        b
    }

    /// Both transitions must independently verify against this exact parent.
    /// Report the old key slots that signed different messages, even when
    /// the execution block agrees but the rotation differs.
    pub fn equivocation(
        &self,
        left: (&[u8], &Certificate),
        right: (&[u8], &Certificate),
        clock: (u64, u64),
    ) -> Check<Vec<(Hash, u64)>> {
        let a = self.advance(left.0, left.1, clock.0, clock.1)?;
        let b = self.advance(right.0, right.1, clock.0, clock.1)?;
        if a == b {
            return Err("same successor");
        }
        Ok(self
            .committee
            .iter()
            .enumerate()
            .filter_map(|(i, &member)| {
                (left.1.votes[i] != [0; 64] && right.1.votes[i] != [0; 64]).then_some(member)
            })
            .collect())
    }
}

pub enum Outcome {
    Fill(Box<VerifiedFill>),
    Empty(Box<VerifiedEmpty>),
}

/// The expected reservation and decision kind come from the caller.
pub fn consume(
    prior: &State,
    header: &[u8],
    cert: &Certificate,
    clock: (u64, u64),
    order: &[u8; 596],
    empty: bool,
    evidence: &[u8],
) -> Check<(State, Outcome)> {
    let child = prior.advance(header, cert, clock.0, clock.1)?;
    let pin = Checkpoint::decode(&child.adapter_data()[40..]).ok_or("adapter layout")?;
    let outcome = check_outcome(child.spine_scope, &pin, order, empty, evidence)?;
    Ok((child, outcome))
}

fn check_outcome(
    scope: Hash,
    pin: &Checkpoint,
    order: &[u8; 596],
    empty: bool,
    evidence: &[u8],
) -> Check<Outcome> {
    if order[156..188] != scope {
        return Err("scope");
    }
    if empty {
        let v = evidence::verify_empty(pin, evidence)?;
        if v.order != *order {
            return Err("reservation");
        }
        Ok(Outcome::Empty(Box::new(v)))
    } else {
        let v = evidence::verify(pin, evidence)?;
        if v.legacy[..596] != order[..] {
            return Err("reservation");
        }
        Ok(Outcome::Fill(Box::new(v)))
    }
}
