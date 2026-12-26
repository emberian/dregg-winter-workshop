// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private ticket delegates one lookup to a fresh ML-DSA-44 key. Only the
//! delegation, public keys and signatures cross the wire. A PayWord chain
//! instead enrolls a digest of the holder key as its id. Seats keep spent
//! state independently, including when recovering it from a durable log,
//! and each counts the evaluations it has served under the key.
use super::*;
use crate::wire::Reader;
use ml_dsa::{EncodedSignature, EncodedVerifyingKey, ExpandedSigningKey, MlDsa44, Seed};

type Hash = [u8; 32];
type Key = ExpandedSigningKey<MlDsa44>;
const VK: usize = 1312;
const SIG: usize = 2420;
const ISSUE: &[u8] = b"DRGTOPRF/ISSUE/v3";
const SPEND: &[u8] = b"DRGTOPRF/SPEND/v3";
const INVALID: ToprfError = ToprfError::RateLimitRejected("invalid or spent credential");
const EXHAUSTED: ToprfError = ToprfError::RateLimitRejected("the seat has served every evaluation of this key");

fn key(seed: &Hash) -> Key {
    Key::from_seed(&Seed::from(*seed))
}

fn public(k: &Key) -> Vec<u8> {
    k.verifying_key().encode().to_vec()
}

fn pin(pk: &[u8]) -> Hash {
    tshake32(&[b"DRGTOPRF/RATE-VK/v3", pk])
}

fn sign(k: &Key, msg: &[u8], context: &[u8]) -> Vec<u8> {
    k.sign_deterministic(msg, context)
        .expect("fixed short signing context")
        .encode()
        .to_vec()
}

fn verify(pk: &[u8], msg: &[u8], context: &[u8], sig: &[u8]) -> Option<()> {
    let pk = EncodedVerifyingKey::<MlDsa44>::try_from(pk).ok()?;
    let sig = ml_dsa::Signature::<MlDsa44>::decode(&EncodedSignature::<MlDsa44>::try_from(sig).ok()?)?;
    ml_dsa::VerifyingKey::decode(&pk)
        .verify_with_context(msg, context, &sig)
        .then_some(())
}

pub fn hash_payword_steps(mut cur: Hash, chain_id: &Hash, steps: u64) -> Hash {
    for _ in 0..steps {
        cur = tshake32(&[b"DRGTOPRF/PAYWORD/v3", chain_id, &cur]);
    }
    cur
}

/// Provision the issuer separately from the committee. Only issuer_pin goes to seats.
pub struct RateIssuer(Zeroizing<Hash>);

impl RateIssuer {
    pub fn new(seed: Hash) -> Self {
        Self(Zeroizing::new(seed))
    }

    pub fn issuer_pin(&self) -> Hash {
        pin(&public(&key(&self.0)))
    }

    /// Give the result to the reader over a private channel. Never reuse a nullifier.
    pub fn issue(&self, epoch: u64, quorum: &[u16], nullifier: Hash) -> Result<RateToken, ToprfError> {
        let mask = mask(quorum)?;
        if nullifier == [0; 32] {
            return Err(INVALID);
        }
        let issuer = key(&self.0);
        let seed = Zeroizing::new(tshake32(&[
            b"DRGTOPRF/DELEGATE/v3",
            &self.0[..],
            &epoch.to_le_bytes(),
            &mask.to_le_bytes(),
            &nullifier,
        ]));
        let mut grant = header(1, epoch, mask, &public(&key(&seed)));
        grant.extend(nullifier);
        grant.extend(public(&issuer));
        grant.extend(sign(&issuer, &grant, ISSUE));
        Ok(RateToken { grant, seed })
    }
}

fn mask(seats: &[u16]) -> Result<u16, ToprfError> {
    let mut bits = 0u16;
    for &i in seats {
        if usize::from(i) >= TOPRF_MAX_SEATS || bits & (1 << i) != 0 {
            return Err(INVALID);
        }
        bits |= 1 << i;
    }
    (bits != 0).then_some(bits).ok_or(INVALID)
}

fn header(kind: u8, epoch: u64, mask: u16, holder: &[u8]) -> Vec<u8> {
    [&b"RT03"[..], &[kind], &epoch.to_le_bytes(), &mask.to_le_bytes(), holder].concat()
}

fn grant_len(kind: u8) -> Option<usize> {
    Some(
        15 + VK
            + match kind {
                0 => 40,
                1 => 32 + VK + SIG,
                _ => return None,
            },
    )
}

/// Client-only credential. Its secret never appears in a ToprfBlindRequest.
pub struct RateToken {
    grant: Vec<u8>,
    seed: Zeroizing<Hash>,
}

impl RateToken {
    pub fn payword_id(seed: &Hash) -> Hash {
        pin(&public(&key(seed)))
    }

    pub fn payword(epoch: u64, quorum: &[u16], seed: Hash, tick: u64, preimage: Hash) -> Result<Self, ToprfError> {
        let mut grant = header(0, epoch, mask(quorum)?, &public(&key(&seed)));
        grant.extend(tick.to_le_bytes());
        grant.extend(preimage);
        Ok(Self {
            grant,
            seed: Zeroizing::new(seed),
        })
    }

    /// Private import/export for delivery to a browser, never for delivery to seats.
    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        Zeroizing::new([&self.grant[..], &self.seed[..]].concat())
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let grant = r.take(grant_len(*b.get(4)?)?)?.to_vec();
        let seed = Zeroizing::new(r.fixed()?);
        (r.0.is_empty() && grant.starts_with(b"RT03") && grant[15..15 + VK] == public(&key(&seed)))
            .then_some(Self { grant, seed })
    }

    pub(super) fn bind(self, epoch: u64, digest: Hash) -> Result<BoundRateToken, ToprfError> {
        let mut r = Reader(&self.grant[5..]);
        if r.u64() != Some(epoch) {
            return Err(INVALID);
        }
        let bits = u16::from_le_bytes(r.fixed().ok_or(INVALID)?);
        if bits == 0 || bits >> TOPRF_MAX_SEATS != 0 {
            return Err(INVALID);
        }
        let mut bytes = self.grant;
        bytes.extend(digest);
        let binding = tshake32(&[SPEND, &bytes]);
        let sk = key(&self.seed);
        for i in 0..TOPRF_MAX_SEATS as u16 {
            if bits & (1 << i) != 0 {
                bytes.extend(sign(&sk, &[&binding[..], &i.to_le_bytes()].concat(), SPEND));
            }
        }
        Ok(BoundRateToken(bytes))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundRateToken(Vec<u8>);

impl BoundRateToken {
    /// Routing hint only. Admission verifies both the mask and the
    /// signature specific to the receiving seat before accepting it.
    pub fn seats(&self) -> Vec<u16> {
        let mask = u16::from_le_bytes([self.0[13], self.0[14]]);
        (0..TOPRF_MAX_SEATS as u16).filter(|i| mask & (1 << i) != 0).collect()
    }

    pub const MAX_BYTES: usize = 15 + 2 * VK + 64 + (1 + TOPRF_MAX_SEATS) * SIG;
    pub fn to_bytes(&self) -> Vec<u8> {
        self.0.clone()
    }
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if !b.starts_with(b"RT03") {
            return None;
        }
        let len = grant_len(*b.get(4)?)?;
        let bits = u16::from_le_bytes(b.get(13..15)?.try_into().ok()?);
        (bits != 0 && bits >> TOPRF_MAX_SEATS == 0 && b.len() == len + 32 + SIG * bits.count_ones() as usize)
            .then(|| Self(b.to_vec()))
    }
}

#[derive(Clone)]
pub struct RateTokenAdmission {
    epoch: u64,
    issuer_pin: Hash,
    chains: BTreeMap<(u16, Hash), (Hash, u64, u64)>,
    spent: BTreeSet<(u16, Hash)>,
    /// Credentials consumed at each seat, those restored from its log included.
    served: BTreeMap<u16, u64>,
    /// How many a seat may consume under one key ([`v4::MAX_EVALUATIONS`]).
    pub(super) limit: u64,
}

impl RateTokenAdmission {
    pub fn new(epoch: u64, issuer_pin: Hash) -> Self {
        Self {
            epoch,
            issuer_pin,
            chains: BTreeMap::new(),
            spent: BTreeSet::new(),
            served: BTreeMap::new(),
            limit: v4::MAX_EVALUATIONS,
        }
    }

    /// Credentials consumed at `seat` under this key.
    pub fn served(&self, seat: u16) -> u64 {
        self.served.get(&seat).copied().unwrap_or(0)
    }

    pub fn enroll_payword_chain(&mut self, id: Hash, tip: Hash, max: u64) {
        for seat in 0..TOPRF_MAX_SEATS as u16 {
            self.chains.entry((seat, id)).or_insert((tip, 0, max));
        }
    }

    /// Restore an already consumed credential from the seat's log.
    pub fn restore(&mut self, token: &BoundRateToken, seat: u16, quorum: &[u16]) -> Result<(), ToprfError> {
        self.count(token, seat, mask(quorum)?, None)
    }

    pub(super) fn spend(
        &mut self,
        token: &BoundRateToken,
        seat: u16,
        quorum: u16,
        digest: Hash,
    ) -> Result<(), ToprfError> {
        self.count(token, seat, quorum, Some(digest))
    }

    /// Consume a credential at a seat that has evaluations left, and count it.
    fn count(&mut self, token: &BoundRateToken, seat: u16, quorum: u16, want: Option<Hash>) -> Result<(), ToprfError> {
        if self.served(seat) >= self.limit {
            return Err(EXHAUSTED);
        }
        self.consume(token, seat, quorum, want).ok_or(INVALID)?;
        *self.served.entry(seat).or_default() += 1;
        Ok(())
    }

    fn consume(&mut self, token: &BoundRateToken, seat: u16, quorum: u16, want: Option<Hash>) -> Option<()> {
        if seat as usize >= TOPRF_MAX_SEATS || quorum & (1 << seat) == 0 {
            return None;
        }
        let b = &token.0;
        let mut r = Reader(b);
        if r.take(4)? != b"RT03" {
            return None;
        }
        let kind = r.take(1)?[0];
        let len = grant_len(kind)?;
        if r.u64()? != self.epoch || u16::from_le_bytes(r.fixed()?) != quorum {
            return None;
        }
        let holder = r.take(VK)?;
        let digest: Hash = b.get(len..len + 32)?.try_into().ok()?;
        if want.is_some_and(|d| d != digest) {
            return None;
        }
        let binding = tshake32(&[SPEND, &b[..len + 32]]);
        let offset = len + 32 + SIG * (quorum & ((1 << seat) - 1)).count_ones() as usize;
        verify(
            holder,
            &[&binding[..], &seat.to_le_bytes()].concat(),
            SPEND,
            b.get(offset..offset + SIG)?,
        )?;
        if kind == 1 {
            let id: Hash = r.fixed()?;
            let pk = r.take(VK)?;
            if id == [0; 32] || pin(pk) != self.issuer_pin {
                return None;
            }
            verify(pk, &b[..len - SIG], ISSUE, r.take(SIG)?)?;
            self.spent.insert((seat, id)).then_some(())
        } else {
            let id = pin(holder);
            let (tip, at, max) = self.chains.get_mut(&(seat, id))?;
            let tick = r.u64()?;
            let preimage = r.fixed()?;
            let delta = tick.checked_sub(*at)?;
            if tick > *max
                || !(1..=1024).contains(&delta)
                || !ct_eq_32(&hash_payword_steps(preimage, &id, delta), tip)
            {
                return None;
            }
            *at = tick;
            *tip = preimage;
            Some(())
        }
    }
}
