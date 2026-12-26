// SPDX-License-Identifier: AGPL-3.0-or-later
//! Flow key generation and key-preserving resharing between independent operators.
//!
//! Pin each operator's Ed25519 identity and exchange signed [registrations](Operator::registration).
//! Agree on a [Plan] including an instance, unique attempt, slot window and ordered registrations.
//! Broadcast one signed deal per dealer. Each deal carries public coefficient proofs, subset seed
//! commitments and one ML-KEM-768 / ChaCha20-Poly1305 ciphertext per recipient. Each recipient
//! opens just its own column, checks its evaluation against every dealer polynomial and signs a
//! receipt over the ordered transcript, its new signing key and its own slot prover root.
//!
//! Publish [Public::digest] by the same agreement that installs the epoch keys. A receipt attests
//! to a local check. It does not prove honest construction of a seat's slot rows. An opening fault
//! identifies the signed packet and the observing seat, not public evidence for slashing. Abort on
//! disagreement or missing messages and start a new attempt. Only the selected old quorum and all
//! new seats need participate. The old epoch stays usable until the caller installs the new one.
//! FLOWSEC3 seats support ordinary, slot-proved and quorum-folded decryption. They use this
//! protocol for later epochs. They carry neither legacy dealer backups nor the optional
//! two-tier context escrow. A legacy key without a pinned public polynomial needs a fresh deal.

use super::*;
use super::super::flow_share_proof::{FlowShareKeys, MOST_SLOTS};
use chacha20poly1305::{ChaCha20Poly1305, KeyInit, Nonce, aead::AeadInPlace};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use libcrux_ml_kem::mlkem768 as kem;
use zeroize::Zeroizing;

type Hash = [u8; 32];
type Rows = Box<[CrtPoly; FLOW_VSS_ROWS]>;
type Polynomial = Vec<Rows>;
const PK: usize = 1184;
const CT: usize = 1088;
const POLY: usize = FLOW_DEGREE * 16;
const DEAL: &[u8; 8] = b"FLOWDL01";
const ACK: &[u8; 8] = b"FLOWOK01";
/// The node's non-interactive PRSS committees have at most 252 zero sets.
pub const MAX_SEATS: usize = 10;
/// Upper bound on any v1 message, including a ten-of-ten deal.
pub const MAX_FRAME: usize = 6 << 20;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    Parameters,
    Registration,
    LocalKey,
    Malformed,
    /// No verified signer. The claimed seat must not be blamed.
    Unauthenticated,
    WrongRound,
    MissingDealer(u16),
    MissingReceipt(u16),
    Duplicate(u16),
    Equivocation(u16),
    Commitment(u16),
    Opening { dealer: u16, recipient: u16, packet: Hash },
    Disagreement(u16),
    Local(FlowError),
}

impl From<FlowError> for Fault {
    fn from(e: FlowError) -> Self { Self::Local(e) }
}

fn hash(label: &[u8], parts: &[&[u8]]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("solana-squared/flow-ceremony/v1");
    for p in std::iter::once(&label).chain(parts) {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p);
    }
    *h.finalize().as_bytes()
}

fn sign(sk: &SigningKey, out: &mut Vec<u8>) {
    out.extend(sk.sign(&hash(b"signature", &[out])).to_bytes());
}

fn authentic<'a>(pk: &Hash, wire: &'a [u8]) -> Result<&'a [u8], Fault> {
    let (body, sig) = wire.split_last_chunk::<64>().ok_or(Fault::Malformed)?;
    let vk = VerifyingKey::from_bytes(pk).map_err(|_| Fault::Unauthenticated)?;
    vk.verify_strict(&hash(b"signature", &[body]), &Signature::from_bytes(sig)).map_err(|_| Fault::Unauthenticated)?;
    Ok(body)
}

fn take<const N: usize>(b: &mut &[u8]) -> Result<[u8; N], Fault> {
    let (a, rest) = b.split_first_chunk::<N>().ok_or(Fault::Malformed)?;
    *b = rest;
    Ok(*a)
}

fn write_rows(out: &mut Vec<u8>, rows: &[CrtPoly]) {
    for x in rows.iter().flatten().flatten() { out.extend(x.to_le_bytes()); }
}

fn rows<const N: usize>(b: &mut &[u8]) -> Result<Box<[CrtPoly; N]>, Fault> {
    let mut r = vec![[[0; 2]; FLOW_DEGREE]; N].into_boxed_slice();
    for x in r.iter_mut().flatten() {
        *x = [u64::from_le_bytes(take(b)?), u64::from_le_bytes(take(b)?)];
        if x[0] >= Q0 || x[1] >= Q1 { return Err(Fault::Malformed); }
    }
    r.try_into().map_err(|_| Fault::Malformed)
}

fn signed<const N: usize>(b: &mut &[u8]) -> Result<Box<[[i64; FLOW_DEGREE]; N]>, Fault> {
    let mut r = vec![[0; FLOW_DEGREE]; N].into_boxed_slice();
    for x in r.iter_mut().flatten() { *x = i64::from_le_bytes(take(b)?); }
    r.try_into().map_err(|_| Fault::Malformed)
}

/// The operator keeps both inputs private. Use fresh independent random transport entropy per attempt.
pub struct Operator {
    identity: SigningKey,
    seed: Zeroizing<Hash>,
    keys: kem::MlKem768KeyPair,
}

impl Operator {
    pub fn new(identity: SigningKey, seed: Hash) -> Self {
        let mut coins = Zeroizing::new([0; 64]);
        shake256_xof(&[b"ssq/flow-ceremony/transport/v1", &seed], &mut *coins);
        Self { identity, seed: Zeroizing::new(seed), keys: kem::generate_key_pair(*coins) }
    }

    pub fn registration(&self) -> Vec<u8> {
        let mut out = b"FLOWREG1".to_vec();
        out.extend(self.identity.verifying_key().to_bytes());
        out.extend_from_slice(self.keys.pk());
        sign(&self.identity, &mut out);
        out
    }
}

pub struct Member {
    identity: Hash,
    transport: [u8; PK],
}

impl Member {
    /// The expected identity comes from the ordered committee, independently of the transport.
    pub fn verify(expected: Hash, registration: &[u8]) -> Result<Self, Fault> {
        if registration.len() != 8 + 32 + PK + 64 { return Err(Fault::Registration); }
        let mut b = authentic(&expected, registration)?;
        if take::<8>(&mut b)? != *b"FLOWREG1" || take::<32>(&mut b)? != expected {
            return Err(Fault::Registration);
        }
        let transport = take(&mut b)?;
        if !kem::validate_public_key(&kem::MlKem768PublicKey::from(transport)) {
            return Err(Fault::Registration);
        }
        Ok(Self { identity: expected, transport })
    }
}

/// Public state to pin for the next reshare. The constant's first 25 rows are the encryption key.
pub struct Public {
    instance: Hash,
    epoch: u64,
    transcript: Hash,
    key: FlowEpochKey,
    checks: FlowShareKeys,
    polynomial: Polynomial,
}

impl Public {
    pub fn key(&self) -> &FlowEpochKey { &self.key }
    pub fn checks(&self) -> &FlowShareKeys { &self.checks }
    pub fn digest(&self) -> Hash { hash(b"public", &[&self.to_bytes()]) }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"FLOWPUB1".to_vec();
        out.extend(self.instance);
        out.extend(self.epoch.to_le_bytes());
        out.extend(self.transcript);
        out.extend((self.key.num_seats() as u16).to_le_bytes());
        out.extend(self.key.to_bytes());
        out.extend(self.checks.to_bytes());
        write_rows(&mut out, &self.polynomial[0][FLOW_RANK..]);
        for p in &self.polynomial[1..] { write_rows(&mut out, &p[..]); }
        out
    }

    pub fn from_bytes(pin: Hash, wire: &[u8]) -> Result<Self, Fault> {
        if wire.len() > MAX_FRAME || hash(b"public", &[wire]) != pin { return Err(Fault::WrongRound); }
        let mut b = wire.strip_prefix(b"FLOWPUB1").ok_or(Fault::Malformed)?;
        let instance = take(&mut b)?;
        let epoch = u64::from_le_bytes(take(&mut b)?);
        let transcript = take(&mut b)?;
        let n = usize::from(u16::from_le_bytes(take(&mut b)?));
        if !(1..=MAX_SEATS).contains(&n) { return Err(Fault::Malformed); }
        let (key, rest) = b.split_at_checked(52 + FLOW_RANK * POLY + n * 40).ok_or(Fault::Malformed)?;
        let (checks, mut b) = rest.split_at_checked(24 + n * 32).ok_or(Fault::Malformed)?;
        let key = FlowEpochKey::from_bytes(key)?;
        let checks = FlowShareKeys::from_bytes(checks)?;
        if key.seat_weights != vec![1; n] || checks.keys.len() != n { return Err(Fault::Malformed); }
        let mut constant = empty_rows();
        constant[..FLOW_RANK].copy_from_slice(&key.b_agg[..]);
        constant[FLOW_RANK] = rows::<1>(&mut b)?[0];
        let mut polynomial = vec![constant];
        for _ in 1..key.threshold_weight { polynomial.push(rows(&mut b)?); }
        if !b.is_empty() { return Err(Fault::Malformed); }
        Ok(Self { instance, epoch, transcript, key, checks, polynomial })
    }
}

/// Configured before sending a share. A reshare takes exactly the pinned parent's threshold
/// in strictly increasing old-seat order. New seat numbers are independent of those numbers.
pub struct Plan<'a> {
    instance: Hash,
    epoch: u64,
    first: u64,
    slots: u32,
    threshold: usize,
    members: Vec<Member>,
    dealers: Vec<u16>,
    previous: Option<&'a Public>,
    matrix: Hash,
    id: Hash,
    sets: Vec<Vec<usize>>,
}

impl<'a> Plan<'a> {
    pub fn new(instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        members: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>) -> Result<Self, Fault> {
        let n = members.len();
        if !(1..=MAX_SEATS).contains(&n) || !(1..=n).contains(&threshold)
            || !(1..=MOST_SLOTS).contains(&slots) || first.checked_add(u64::from(slots)).is_none()
            || members.iter().map(|m| m.identity).collect::<BTreeSet<_>>().len() != n
            || members.iter().map(|m| &m.transport).collect::<BTreeSet<_>>().len() != n {
            return Err(Fault::Parameters);
        }
        let (previous, epoch, parent, dealers) = if let Some((old, ids)) = reshare {
            if old.instance != instance || ids.len() != old.polynomial.len()
                || !ids.windows(2).all(|w| w[0] < w[1]) || ids.iter().any(|&i| i as usize >= old.key.num_seats())
                || first != old.checks.first + u64::from(old.checks.slots) { return Err(Fault::Parameters); }
            (Some(old), old.epoch.checked_add(1).ok_or(Fault::Parameters)?, old.digest(), ids)
        } else {
            (None, 0, [0; 32], (0..n as u16).collect())
        };
        let mut roster = Vec::new();
        for m in &members { roster.extend(m.identity); roster.extend_from_slice(&m.transport); }
        let quorum: Vec<_> = dealers.iter().flat_map(|d| d.to_le_bytes()).collect();
        let id = hash(b"plan", &[&instance, &epoch.to_le_bytes(), &attempt, &parent, &first.to_le_bytes(),
            &slots.to_le_bytes(), &(threshold as u16).to_le_bytes(), &roster, &quorum]);
        let matrix = previous.map_or_else(|| hash(b"matrix", &[&id]), |p| p.key.matrix_seed);
        Ok(Self { instance, epoch, first, slots, threshold, members, dealers, previous, matrix, id,
            sets: enumerate_combinations(n, threshold - 1) })
    }

    pub fn id(&self) -> Hash { self.id }
    pub fn dealers(&self) -> &[u16] { &self.dealers }
    pub fn recipients(&self) -> usize { self.members.len() }

    fn check_member(&self, i: u16, op: &Operator) -> Result<(), Fault> {
        let m = self.members.get(i as usize).ok_or(Fault::LocalKey)?;
        if m.identity != op.identity.verifying_key().to_bytes() || &m.transport != op.keys.pk() {
            return Err(Fault::LocalKey);
        }
        Ok(())
    }

    fn dealer_key(&self, d: u16) -> Hash {
        match self.previous {
            Some(old) => old.key.seat_pubkeys[d as usize],
            None => self.members[d as usize].identity,
        }
    }


    /// A fresh dealer uses only its own operator credentials.
    pub fn deal(&self, dealer: u16, op: &Operator) -> Result<Vec<u8>, Fault> {
        if self.previous.is_some() { return Err(Fault::Parameters); }
        self.check_member(dealer, op)?;
        let seed = Zeroizing::new(hash(b"fresh", &[&op.seed[..], &self.id, &dealer.to_le_bytes()]));
        let deal = SeatDeltaAnnouncement::deal_entering_seat(
            &self.matrix, *seed, dealer, self.recipients(), self.threshold, 1)?;
        let a = &deal.announcement;
        let mut out = header(DEAL, self.id, dealer);
        out.extend(a.seat_pubkey);
        write_rows(&mut out, &a.v3s_cert.b_dealer_ntt);
        for v in a.v3s_cert.projection_v0 { out.extend(v.to_le_bytes()); }
        let p = &a.degree0_pok;
        write_rows(&mut out, std::slice::from_ref(&p.b_extra_row0_ntt));
        out.extend(p.challenge_seed);
        for v in p.z_s_coeffs.iter().chain(p.z_e_plus_coeffs.iter()).flatten() { out.extend(v.to_le_bytes()); }
        self.seal(out, &op.identity, &seed, &a.vss_higher_commits, &a.backup_evals_ntt, &deal.backup_noise_evals_ntt)
    }

    /// Reshare *one* old evaluation, weighted at zero. Its constant commitment is already
    /// determined by the old public polynomial. No participant reconstructs the constant secret.
    pub fn reshare(&self, old: &FlowSeatSecret, entropy: Hash) -> Result<Vec<u8>, Fault> {
        let parent = self.previous.ok_or(Fault::Parameters)?;
        let d = old.seat;
        if !old.is_of(&parent.key) || !self.dealers.contains(&d) { return Err(Fault::LocalKey); }
        let seed = Zeroizing::new(hash(b"refresh", &[&entropy, &self.id, &d.to_le_bytes(), &old.signing_secret]));
        let mut constant = self.old_constant(parent, d);
        let mut s = old.s_shamir_ntt.clone();
        scale(&mut s[..], self.weight(d));
        let mut product = apply(&self.matrix, &s);
        for (e, a) in constant.iter_mut().zip(product.iter()) { *e = crt_poly_sub(e, a); }
        wipe(&mut product[..]);
        let (higher, mut shares, mut noise) = SeatDeltaAnnouncement::share_constant(
            &self.matrix, *seed, d, self.recipients(), self.threshold, 1, self.dealer_key(d), &s, &constant);
        wipe(&mut s[..]);
        wipe(&mut constant[..]);
        let result = self.seal(header(DEAL, self.id, d), &SigningKey::from_bytes(&old.signing_secret),
            &seed, &higher, &shares, &noise);
        for x in &mut shares { wipe(x); }
        for x in &mut noise { wipe(&mut x[..]); }
        result
    }

    fn weight(&self, d: u16) -> [u64; 2] {
        lagrange_at_zero_crt(&self.dealers)[self.dealers.binary_search(&d).expect("selected dealer")]
    }

    fn old_constant(&self, old: &Public, d: u16) -> Rows {
        let mut p = evaluate(&old.polynomial, d);
        scale(&mut p[..], self.weight(d));
        p
    }

    fn seal(&self, mut out: Vec<u8>, signer: &SigningKey, seed: &Hash,
        higher: &[VssCoeffCommitPok], shares: &[[CrtPoly; FLOW_RANK]], noise: &[Rows]) -> Result<Vec<u8>, Fault> {
        for p in higher {
            write_rows(&mut out, &p.b_plus_ntt[..]);
            out.extend(p.challenge_seed);
            write_rows(&mut out, &p.z_c_ntt[..]);
            for v in p.z_e_plus_coeffs.iter().flatten() { out.extend(v.to_le_bytes()); }
        }
        let seeds = Zeroizing::new((0..self.sets.len())
            .map(|k| hash(b"subset", &[seed, &(k as u16).to_le_bytes()])).collect::<Vec<_>>());
        for contribution in seeds.iter() { out.extend(hash(b"commit", &[contribution])); }
        let context = hash(b"commitments", &[&out]);
        for (i, m) in self.members.iter().enumerate() {
            let mut body = Zeroizing::new(Vec::with_capacity(self.body_size(i)));
            write_rows(&mut body, &shares[i]);
            write_rows(&mut body, &noise[i][..]);
            for (set, contribution) in self.sets.iter().zip(seeds.iter()) {
                if !set.contains(&i) { body.extend_from_slice(contribution); }
            }
            let aad = hash(b"column", &[&context, &(i as u16).to_le_bytes()]);
            // A retry of identical bytes is idempotent. Changed inputs get independent KEM coins.
            let coins = Zeroizing::new(hash(b"coins", &[seed, &aad, &body]));
            let (enc, shared) = kem::encapsulate(&kem::MlKem768PublicKey::from(m.transport), *coins);
            let key = Zeroizing::new(hash(b"key", &[&Zeroizing::new(shared)[..], &aad]));
            let tag = ChaCha20Poly1305::new((&*key).into())
                .encrypt_in_place_detached(&Nonce::default(), &aad, &mut body).map_err(|_| Fault::LocalKey)?;
            out.extend_from_slice(enc.as_ref());
            out.extend_from_slice(&body);
            out.extend_from_slice(&tag);
        }
        sign(signer, &mut out);
        Ok(out)
    }

    fn body_size(&self, i: usize) -> usize {
        POLY * (FLOW_RANK + FLOW_VSS_ROWS) + self.sets.iter().filter(|s| !s.contains(&i)).count() * 32
    }

    fn commitments(&self, d: u16, b: &mut &[u8]) -> Result<Polynomial, Fault> {
        let mut fresh = if self.previous.is_none() {
            let seat_pubkey = take(b)?;
            let b_dealer_ntt = rows(b)?;
            let mut projection_v0 = [0; 64];
            for x in &mut projection_v0 { *x = i64::from_le_bytes(take(b)?); }
            Some(SeatDeltaAnnouncement {
                new_seat: d, seat_weight: 1, seat_pubkey,
                v3s_cert: FlowV3sShortnessCert { dealer_seat: d, b_dealer_ntt: *b_dealer_ntt, projection_v0 },
                degree0_pok: EnteringShortnessPok {
                    b_extra_row0_ntt: rows::<1>(b)?[0], challenge_seed: take(b)?,
                    z_s_coeffs: signed(b)?, z_e_plus_coeffs: signed(b)?,
                },
                vss_higher_commits: vec![], backup_evals_ntt: vec![],
            })
        } else { None };
        let mut higher = Vec::new();
        for _ in 1..self.threshold {
            higher.push(VssCoeffCommitPok {
                b_plus_ntt: rows(b)?, challenge_seed: take(b)?, z_c_ntt: rows(b)?, z_e_plus_coeffs: signed(b)?,
            });
        }
        let constant = if let Some(old) = self.previous {
            SeatDeltaAnnouncement::verify_higher(&self.matrix, self.recipients(), self.threshold, d, 1, &self.dealer_key(d), &higher)?;
            self.old_constant(old, d)
        } else {
            let a = fresh.as_mut().expect("fresh deal");
            a.vss_higher_commits = higher;
            a.verify_commitments(&self.matrix, d, self.recipients(), self.threshold)?;
            higher = std::mem::take(&mut a.vss_higher_commits);
            let mut p = empty_rows();
            p[..FLOW_RANK].copy_from_slice(&a.v3s_cert.b_dealer_ntt);
            p[FLOW_RANK] = a.degree0_pok.b_extra_row0_ntt;
            p
        };
        Ok(std::iter::once(constant).chain(higher.into_iter().map(|p| p.b_plus_ntt)).collect())
    }

    /// Verify exactly one broadcast per expected dealer. Delivery order is immaterial.
    pub fn collect<'p>(&'p self, messages: &'p [Vec<u8>]) -> Result<Transcript<'p>, Fault> {
        let packets = ordered(messages, DEAL, self.id, &self.dealers, |d| self.dealer_key(d))?;
        let mut deals = Vec::new();
        let mut ids = Vec::new();
        for (d, packet) in packets {
            let mut b = &packet[32..];
            let polynomial = self.commitments(d, &mut b).map_err(|_| Fault::Commitment(d))?;
            let seeds = (0..self.sets.len()).map(|_| take(&mut b)).collect::<Result<Vec<Hash>, _>>()
                .map_err(|_| Fault::Commitment(d))?;
            let prefix = header(DEAL, self.id, d);
            let mut public = prefix;
            public.extend_from_slice(&packet[32..packet.len()-b.len()]);
            let context = hash(b"commitments", &[&public]);
            let mut boxes = vec![];
            for i in 0..self.recipients() {
                let (part, rest) = b.split_at_checked(CT + self.body_size(i) + 16).ok_or(Fault::Commitment(d))?;
                boxes.push(part);
                b = rest;
            }
            if !b.is_empty() { return Err(Fault::Commitment(d)); }
            let digest = hash(b"packet", &[&d.to_le_bytes(), packet]);
            ids.extend(digest);
            deals.push(Verified { dealer: d, polynomial, seeds, context, boxes, digest });
        }
        Ok(Transcript { plan: self, deals, id: hash(b"transcript", &[&self.id, &ids]) })
    }
}

fn header(tag: &[u8; 8], id: Hash, seat: u16) -> Vec<u8> {
    [tag.as_slice(), &seat.to_le_bytes(), &id].concat()
}

fn ordered<'a>(messages: &'a [Vec<u8>], tag: &[u8; 8], round: Hash, expected: &[u16], key: impl Fn(u16) -> Hash)
    -> Result<std::collections::BTreeMap<u16, &'a [u8]>, Fault> {
    let mut found = std::collections::BTreeMap::new();
    for wire in messages {
        if wire.len() > MAX_FRAME || wire.len() < 42 + 64 || &wire[..8] != tag { return Err(Fault::Malformed); }
        let seat = u16::from_le_bytes([wire[8], wire[9]]);
        if !expected.contains(&seat) { return Err(Fault::Unauthenticated); }
        let packet = &authentic(&key(seat), wire)?[10..];
        if packet[..32] != round {
            return Err(if tag == DEAL { Fault::WrongRound } else { Fault::Disagreement(seat) });
        }
        if let Some(previous) = found.insert(seat, packet) {
            return Err(if previous == packet { Fault::Duplicate(seat) } else { Fault::Equivocation(seat) });
        }
    }
    for &d in expected {
        if !found.contains_key(&d) {
            return Err(if tag == DEAL { Fault::MissingDealer(d) } else { Fault::MissingReceipt(d) });
        }
    }
    Ok(found)
}


fn empty_rows() -> Rows {
    vec![[[0; 2]; FLOW_DEGREE]; FLOW_VSS_ROWS].into_boxed_slice().try_into().unwrap()
}

fn apply(matrix: &Hash, s: &[CrtPoly; FLOW_RANK]) -> Rows {
    apply_vss_matrix_ntt(&expand_flow_matrix_ntt(matrix), &expand_handover_vss_extra_row_ntt(matrix), s)
}

fn scale(rows: &mut [CrtPoly], k: [u64; 2]) {
    for x in rows.iter_mut().flatten() {
        *x = [mul_mod(x[0], k[0], Q0), mul_mod(x[1], k[1], Q1)];
    }
}

fn wipe(rows: &mut [CrtPoly]) {
    rows.as_flattened_mut().as_flattened_mut().zeroize();
}

fn evaluate(poly: &Polynomial, seat: u16) -> Rows {
    let mut out = empty_rows();
    for p in poly.iter().rev() {
        scale(&mut out[..], [u64::from(seat) + 1; 2]);
        for (x, y) in out.iter_mut().zip(p.iter()) { *x = crt_poly_add(x, y); }
    }
    out
}

struct Verified<'a> {
    dealer: u16,
    polynomial: Polynomial,
    seeds: Vec<Hash>,
    context: Hash,
    boxes: Vec<&'a [u8]>,
    digest: Hash,
}

pub struct Transcript<'a> {
    plan: &'a Plan<'a>,
    deals: Vec<Verified<'a>>,
    id: Hash,
}

pub struct Pending {
    receipt: Vec<u8>,
    secret: FlowSeatSecret,
    root: Hash,
    transcript: Hash,
}

impl Pending {
    pub fn receipt(&self) -> &[u8] { &self.receipt }

    pub fn activate(self, public: &Public) -> Result<FlowSeatSecret, Fault> {
        if public.transcript != self.transcript || !self.secret.is_of(&public.key)
            || public.checks.keys[self.secret.seat as usize] != self.root {
            return Err(Fault::LocalKey);
        }
        Ok(self.secret)
    }
}

impl Transcript<'_> {
    /// Sum verified openings at this seat only. The seed of a PRSS term is available
    /// only to seats outside its zero set. Commitments make each dealer's input common.
    pub fn receive(&self, seat: u16, op: &Operator) -> Result<Pending, Fault> {
        let plan = self.plan;
        plan.check_member(seat, op)?;
        let i = seat as usize;
        let local = |tag: &[u8]| hash(tag, &[&op.seed[..], &self.id, &seat.to_le_bytes()]);
        let mut secret = FlowSeatSecret {
            releases: Default::default(), seat, num_seats: plan.recipients() as u16, threshold: plan.threshold as u16,
            s_shamir_ntt: zero_crt_vec(), s_additive_ntt: zero_crt_vec(), backup_from_dealer_ntt: vec![],
            local_flood_seed: local(b"flood"), prss_terms: vec![], hint_slab: None,
            signing_secret: local(b"signing"), escrow: None,
        };
        let mut seeds = Zeroizing::new(vec![[0; 32]; plan.sets.len()]);
        for deal in &self.deals {
            let fault = Fault::Opening { dealer: deal.dealer, recipient: seat, packet: deal.digest };
            let aad = hash(b"column", &[&deal.context, &seat.to_le_bytes()]);
            let (c, rest) = deal.boxes[i].split_at(CT);
            let c = kem::MlKem768Ciphertext::try_from(c).map_err(|_| fault)?;
            let shared = Zeroizing::new(kem::decapsulate(op.keys.private_key(), &c));
            let key = Zeroizing::new(hash(b"key", &[&shared[..], &aad]));
            let (encrypted, tag) = rest.split_at(plan.body_size(i));
            let mut body = Zeroizing::new(encrypted.to_vec());
            ChaCha20Poly1305::new((&*key).into()).decrypt_in_place_detached(&Nonce::default(), &aad,
                &mut body, tag.into()).map_err(|_| fault)?;
            let mut b = body.as_slice();
            let mut share = rows(&mut b).map_err(|_| fault)?;
            let mut noise = rows(&mut b).map_err(|_| fault)?;
            let ok = self.check_evaluation(deal, seat, &share, &noise);
            if ok {
                for (x, y) in secret.s_shamir_ntt.iter_mut().zip(share.iter()) { *x = crt_poly_add(x, y); }
            }
            wipe(&mut share[..]);
            wipe(&mut noise[..]);
            if !ok { return Err(fault); }
            for (k, set) in plan.sets.iter().enumerate() {
                if set.contains(&i) { continue; }
                let contribution = Zeroizing::new(take::<32>(&mut b).map_err(|_| fault)?);
                if hash(b"commit", &[&contribution[..]]) != deal.seeds[k] { return Err(fault); }
                seeds[k] = hash(b"combine", &[&self.id, &seeds[k], &contribution[..]]);
            }
            if !b.is_empty() { return Err(fault); }
        }
        for (k, set) in plan.sets.iter().enumerate() {
            if set.contains(&i) { continue; }
            // Z_A(x) = product (x - a)/(0 - a).
            let z_at_seat = [Q0, Q1].map(|q| set.iter().fold(1, |acc, &a| {
                let factor = mul_mod(sub_mod(i as u64, a as u64, q), inv_mod_prime(neg_mod(a as u64 + 1, q), q), q);
                mul_mod(acc, factor, q)
            }));
            secret.prss_terms.push(PrssTerm { seed: seeds[k], z_at_seat });
        }
        let root = secret.share_prover(plan.first, plan.slots)?.key();
        let mut receipt = header(ACK, self.id, seat);
        receipt.extend(derive_seat_pubkey_and_sign(&secret.signing_secret, None).0);
        receipt.extend(root);
        sign(&op.identity, &mut receipt);
        Ok(Pending { receipt, secret, root, transcript: self.id })
    }

    fn check_evaluation(&self, deal: &Verified, seat: u16, share: &[CrtPoly; FLOW_RANK], noise: &Rows) -> bool {
        let mut product = apply(&self.plan.matrix, share);
        let want = evaluate(&deal.polynomial, seat);
        let matches = product.iter().zip(noise.iter()).zip(want.iter()).all(|((a, e), b)| crt_poly_add(a, e) == *b);
        wipe(&mut product[..]);
        if !matches { return false; }

        // A reshare constant contains lambda_d * E_old(d). Clear its Lagrange
        // denominator before testing the centered integer bound. Higher coefficients
        // are fresh at every transition, so the bound does not grow with epoch count.
        let higher = |i: u16, t: usize| (1..t).map(|j| (i as u128 + 1).pow(j as u32)
            * HANDOVER_VSS_NOISE_BOUND as u128).sum::<u128>();
        let (den, base) = if let Some(old) = self.plan.previous {
            let d = deal.dealer;
            let mut num = 1u128;
            let mut den = 1u64;
            for &j in &self.plan.dealers {
                if d != j {
                    num *= u128::from(j) + 1;
                    den *= u64::from(d.abs_diff(j));
                }
            }
            (den, num * MAX_SEATS as u128 * (FLOW_SHORT_BOUND as u128 + higher(d, old.polynomial.len())))
        } else { (1, FLOW_SHORT_BOUND as u128) };
        let bound = base + u128::from(den) * higher(seat, self.plan.threshold);
        debug_assert!(bound < FLOW_MODULUS_Q / 8);
        noise.iter().all(|e| {
            let mut scaled = *e;
            scale(std::slice::from_mut(&mut scaled), [den; 2]);
            crt_intt256(&scaled).iter().all(|&x| crt_reconstruct_centered(x).unsigned_abs() <= bound)
        })
    }

    /// No installation until every new operator has signed the same ordered deal transcript.
    pub fn finish(&self, receipts: &[Vec<u8>]) -> Result<Public, Fault> {
        let plan = self.plan;
        let n = plan.recipients();
        let seats = (0..n as u16).collect::<Vec<_>>();
        let packets = ordered(receipts, ACK, self.id, &seats, |i| plan.members[i as usize].identity)?;
        let mut keys = Vec::new();
        let mut seat_pubkeys = Vec::new();
        for (i, mut packet) in packets {
            if packet.len() != 96 { return Err(Fault::Disagreement(i)); }
            packet = &packet[32..];
            let public = take(&mut packet)?;
            let root = take(&mut packet)?;
            if VerifyingKey::from_bytes(&public).map_or(true, |pk| pk.is_weak()) || root == [0; 32] || seat_pubkeys.contains(&public) {
                return Err(Fault::Disagreement(i));
            }
            seat_pubkeys.push(public);
            keys.push(root);
        }
        let mut polynomial = (0..plan.threshold).map(|_| empty_rows()).collect::<Polynomial>();
        for deal in &self.deals {
            for (sum, term) in polynomial.iter_mut().zip(&deal.polynomial) {
                for (x, y) in sum.iter_mut().zip(term.iter()) { *x = crt_poly_add(x, y); }
            }
        }
        if plan.previous.is_some_and(|old| old.polynomial[0] != polynomial[0]) { return Err(Fault::WrongRound); }
        let mut b_agg = zero_crt_vec();
        b_agg.copy_from_slice(&polynomial[0][..FLOW_RANK]);
        let key = FlowEpochKey { matrix_seed: plan.matrix, b_agg, threshold_weight: plan.threshold as u64, seat_weights: vec![1; n], seat_pubkeys };
        key.check_shape()?;
        let checks = FlowShareKeys { first: plan.first, slots: plan.slots, keys };
        Ok(Public { instance: plan.instance, epoch: plan.epoch, transcript: self.id, key, checks, polynomial })
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::{
        flow_curve::{FlowSide, encrypt_flow_limit_order, reconstruct_excess_demand, reconstruct_excess_demand_quorum_folded, sum_flow_batch},
        flow_share_proof::verify_flow_share,
    };

    fn operators(n: u8, offset: u8) -> Vec<Operator> {
        (0..n).map(|i| Operator::new(SigningKey::from_bytes(&[offset + i; 32]), [offset + i + 64; 32])).collect()
    }

    fn roster(ops: &[Operator]) -> Vec<Member> {
        ops.iter().map(|op| Member::verify(op.identity.verifying_key().to_bytes(), &op.registration()).unwrap()).collect()
    }

    fn complete(plan: &Plan, ops: &[Operator], messages: &[Vec<u8>]) -> (Public, Vec<FlowSeatSecret>) {
        let transcript = plan.collect(messages).unwrap();
        let pending = ops.iter().enumerate().map(|(i, op)| transcript.receive(i as u16, op).unwrap()).collect::<Vec<_>>();
        let receipts = pending.iter().rev().map(|p| p.receipt().to_vec()).collect::<Vec<_>>();
        assert_eq!(transcript.finish(&receipts[1..]).err(), Some(Fault::MissingReceipt(ops.len() as u16 - 1)));
        let public = transcript.finish(&receipts).unwrap();
        let wire = public.to_bytes();
        assert_eq!(Public::from_bytes([0; 32], &wire).err(), Some(Fault::WrongRound));
        let public = Public::from_bytes(public.digest(), &wire).unwrap();
        let secrets = pending.into_iter().map(|p| {
            let bytes = p.activate(&public).unwrap().to_bytes().unwrap();
            assert_eq!(&bytes[..8], b"FLOWSEC3");
            let s = FlowSeatSecret::from_bytes(&bytes).unwrap();
            let mut short = bytes.clone();
            let count = u16::from_le_bytes(short[16..18].try_into().unwrap());
            short[16..18].copy_from_slice(&(count - 1).to_le_bytes());
            short.truncate(bytes.len() - 48);
            assert_eq!(FlowSeatSecret::from_bytes(&short).err(), Some(FlowError::InvalidParameters));
            assert!(s.is_of(public.key()));
            s
        }).collect();
        eprintln!("flow t={} n={} dealers={} broadcast={} receipts={} state={}", plan.threshold, ops.len(),
            messages.len(), messages.iter().map(Vec::len).sum::<usize>(), receipts.iter().map(Vec::len).sum::<usize>(), wire.len());
        (public, secrets)
    }

    #[test]
    fn independent_seats_reshare_a_live_ciphertext_and_prove_their_new_shares() {
        let ops = operators(4, 1);
        let plan = Plan::new([1; 32], [2; 32], 0, 1, 3, roster(&ops), None).unwrap();
        let messages: Vec<_> = ops.iter().enumerate().rev().map(|(i, op)| plan.deal(i as u16, op).unwrap()).collect();
        let (old, seats) = complete(&plan, &ops, &messages);
        let venue = [7; 32];
        let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 42, limit_tick: 64 };
        let payee = FlowPayee { money_owner: [5; 32], goods_owner: [6; 32], salt: [7; 24] };
        let note = DrgPool5Note { amount: 42, owner_root: [8; 32], asset_id: [9; 32], salt: [10; 24],
            app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1) };
        let (ct, _) = encrypt_flow_limit_order(old.key(), venue, spec, 1, note, payee, &[11; 32]).unwrap();
        let sum = sum_flow_batch(&[ct]);
        let before = seats.iter().map(|s| s.partial_decrypt(&sum, 0).unwrap()).collect::<Vec<_>>();
        assert!(matches!(reconstruct_excess_demand(old.key(), &sum, 0, &before[..2]), Err(FlowError::InsufficientQuorumWeight { .. })));
        let curve = reconstruct_excess_demand(old.key(), &sum, 0, &before).unwrap();
        assert_eq!(curve.buy_demand_by_tick[64], 42);

        // Old seat 2 absent. This quorum has fractional Lagrange weights.
        let next = operators(3, 20);
        for bad in [vec![0, 1], vec![0, 0, 3], vec![0, 1, 4]] {
            assert_eq!(Plan::new([1; 32], [3; 32], 1, 1, 2, roster(&next), Some((&old, bad))).err(), Some(Fault::Parameters));
        }
        let roll = Plan::new([1; 32], [3; 32], 1, 1, 2, roster(&next), Some((&old, vec![0, 1, 3]))).unwrap();
        assert_eq!(roll.reshare(&seats[2], [1; 32]).err(), Some(Fault::LocalKey));
        let packets = roll.dealers().iter().map(|&d| roll.reshare(&seats[d as usize], [d as u8 + 1; 32]).unwrap()).collect::<Vec<_>>();
        // A signed, correctly encrypted opening must still agree with the old polynomial.
        let mut off = seats[0].clone();
        off.s_shamir_ntt[0][0][0] = add_mod(off.s_shamir_ntt[0][0][0], 1, Q0);
        let mut inconsistent = packets.clone();
        inconsistent[0] = roll.reshare(&off, [55; 32]).unwrap();
        let bad = roll.collect(&inconsistent).unwrap();
        assert!(matches!(bad.receive(1, &next[1]), Err(Fault::Opening { dealer: 0, recipient: 1, .. })));
        let (new, new_seats) = complete(&roll, &next, &packets);
        assert_eq!(new.key.matrix_seed, old.key.matrix_seed);
        assert_eq!(new.key.b_agg, old.key.b_agg);
        assert!(!seats[0].is_of(new.key()));
        let after = new_seats.iter().map(|s| {
            let prover = s.share_prover(1, 1).unwrap();
            let share = s.partial_decrypt_in_slot(&prover, &sum, 1).unwrap();
            let proof = s.prove_share(&prover, &sum, &share).unwrap();
            assert!(verify_flow_share(new.checks(), &sum, &share, &proof));
            assert!(!verify_flow_share(old.checks(), &sum, &share, &proof));
            share
        }).collect::<Vec<_>>();
        for pair in [[0, 1], [0, 2], [1, 2]] {
            let replies = pair.map(|i| after[i].clone());
            assert_eq!(reconstruct_excess_demand(new.key(), &sum, 1, &replies).unwrap().buy_demand_by_tick, curve.buy_demand_by_tick);
        }
        let folded = [0, 2].map(|i| new_seats[i].partial_decrypt_for_quorum(&sum, 2, &[0, 2]).unwrap());
        assert_eq!(reconstruct_excess_demand_quorum_folded(new.key(), &sum, 2, &folded).unwrap().buy_demand_by_tick, curve.buy_demand_by_tick);
    }

    #[test]
    fn signed_faults_missing_dealers_and_different_transcripts_are_distinct() {
        let ops = operators(2, 1);
        let plan = Plan::new([1; 32], [2; 32], 0, 1, 2, roster(&ops), None).unwrap();
        let mut messages = vec![plan.deal(0, &ops[0]).unwrap(), plan.deal(1, &ops[1]).unwrap()];
        assert_eq!(plan.deal(1, &ops[0]).err(), Some(Fault::LocalKey));
        assert_eq!(plan.collect(&messages[..1]).err(), Some(Fault::MissingDealer(1)));
        messages.push(messages[0].clone());
        assert_eq!(plan.collect(&messages).err(), Some(Fault::Duplicate(0)));
        messages.pop();
        let other = Plan::new([1; 32], [3; 32], 0, 1, 2, roster(&ops), None).unwrap();
        assert_eq!(other.collect(&messages).err(), Some(Fault::WrongRound));
        messages.push(other.deal(0, &ops[0]).unwrap());
        assert_eq!(plan.collect(&messages).err(), Some(Fault::WrongRound));
        messages.pop();
        let transcript = plan.collect(&messages).unwrap();
        assert_eq!(transcript.receive(0, &ops[1]).err(), Some(Fault::LocalKey));
        let p = transcript.receive(0, &ops[0]).unwrap();
        let clean = messages[1].clone();
        messages[1][100] ^= 1;
        assert_eq!(plan.collect(&messages).err(), Some(Fault::Unauthenticated));
        let resign = |m: &mut Vec<u8>| { m.truncate(m.len()-64); sign(&ops[1].identity, m); };
        resign(&mut messages[1]);
        assert_eq!(plan.collect(&messages).err(), Some(Fault::Commitment(1)));
        messages[1] = clean.clone();
        let tag = messages[1].len() - 65;
        messages[1][tag] ^= 1;
        resign(&mut messages[1]);
        let different = plan.collect(&messages).unwrap();
        assert!(matches!(different.receive(1, &ops[1]), Err(Fault::Opening { dealer: 1, recipient: 1, .. })));
        let mut receipts = vec![p.receipt().to_vec(), header(ACK, different.id, 1)];
        receipts[1].extend([0; 64]);
        sign(&ops[1].identity, &mut receipts[1]);
        assert_eq!(different.finish(&receipts).err(), Some(Fault::Disagreement(0)));
        messages.push(clean);
        assert_eq!(plan.collect(&messages).err(), Some(Fault::Equivocation(1)));
    }
}
