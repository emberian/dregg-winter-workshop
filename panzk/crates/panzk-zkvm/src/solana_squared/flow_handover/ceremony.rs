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
use super::super::flow_curve::{FLOW_MAX_DECRYPT_NOISE, crt_ntt_dot};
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
/// Maximum Flow seats supported by the operator ceremony (PRSS for `N <= 10`, Shamir slot pads for `11..=128`).
pub const MAX_SEATS: usize = 128;
/// Hard upper bound on any ceremony wire frame, scaling up to 128-seat deals and slot-pad windows.
pub const MAX_FRAME: usize = 128 << 20;
/// Upper bound on any receipt frame (96-byte base receipt, plus up to two 4,096-byte verification shares).
pub const MAX_RECEIPT: usize = 256 + 2 * POLY;

/// Tight wire frame limit proportional to `(n, threshold, slots)`, bounded by [`MAX_FRAME`].
pub fn max_frame(n: usize, threshold: usize, slots: u32) -> usize {
    let n = n.clamp(1, MAX_SEATS);
    let threshold = threshold.clamp(1, n);
    let vss_per_deg = POLY * (FLOW_VSS_ROWS + FLOW_RANK) + 32 + FLOW_VSS_ROWS * FLOW_DEGREE * 8;
    let deg0 = 32 + FLOW_RANK * POLY + 64 * 8 + POLY + 32 + (FLOW_RANK + FLOW_VSS_ROWS) * FLOW_DEGREE * 8;
    let vss = deg0 + threshold.saturating_sub(1) * vss_per_deg;
    let col_base = CT + POLY * (FLOW_RANK + FLOW_VSS_ROWS) + 16;
    let extra = if n <= 10 {
        252 * 32 * (n + 1)
    } else {
        let base_len = threshold.saturating_sub(1);
        let ext_len = n.saturating_sub(base_len);
        base_len * 32 + ext_len.saturating_mul(slots as usize + 2).saturating_mul(POLY)
    };
    vss.saturating_add(n.saturating_mul(col_base))
        .saturating_add(extra)
        .saturating_add(4096)
        .min(MAX_FRAME)
}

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

#[derive(Clone)]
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
    pub fn instance(&self) -> Hash { self.instance }
    pub fn epoch(&self) -> u64 { self.epoch }
    pub fn key(&self) -> &FlowEpochKey { &self.key }
    pub fn checks(&self) -> &FlowShareKeys { &self.checks }
    pub fn digest(&self) -> Hash { hash(b"public", &[&self.to_bytes()]) }

    /// Derive a venue-specific `(σ_{k_v}(A), σ_{k_v}(b))` public key for `venue_id` (`0` extra rounds).
    pub fn derive_venue(&self, venue_id: &[u8; 32]) -> VenueFlowKey {
        self.key.derive_venue_key(venue_id)
    }

    /// Derive a venue-specific public key at an explicit odd cyclotomic exponent (`galois_exp_pow5(0..128)`).
    pub fn derive_venue_with_exp(&self, venue_id: [u8; 32], galois_exp: u16) -> Result<VenueFlowKey, FlowError> {
        self.key.derive_venue_key_with_exp(venue_id, galois_exp)
    }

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
        if key.num_seats() != n || checks.keys.len() != n { return Err(Fault::Malformed); }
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
    use_prss: bool,
    /// True whenever `finish()` must run the transcript-bound test-ciphertext Reed-Solomon + noise check:
    /// both for `N > 10` (Shamir slot pads) and for large-to-small reshares (`old_N > 10 -> new_N <= 10`)
    /// where `check_evaluation`'s unreduced Lagrange integer bound wraps `Q`.
    needs_verify_share: bool,
    sets: Vec<Vec<usize>>,
}

impl<'a> Plan<'a> {
    pub fn new(instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        members: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>) -> Result<Self, Fault> {
        let n = members.len();
        if !(1..=MAX_SEATS).contains(&n)
            || members.iter().map(|m| m.identity).collect::<BTreeSet<_>>().len() != n
            || members.iter().map(|m| &m.transport).collect::<BTreeSet<_>>().len() != n {
            return Err(Fault::Parameters);
        }
        Self::build(instance, attempt, first, slots, threshold, members, reshare)
    }

    /// Configure a stake-weighted ceremony where operator `m` holds `seating[m]` virtual Shamir
    /// seats (e.g. from `Seating::by_stake`, summing to `1..=MAX_SEATS`). Operators with `0`
    /// seats hold no Shamir share; operators with `k > 1` seats reuse their verified identity
    /// and ML-KEM transport key across their assigned seat range while deriving distinct per-seat
    /// Flow signing keys and slot-prover roots.
    pub fn new_seated(
        instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        seating: &[u32], operators: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>,
    ) -> Result<Self, Fault> {
        let m = operators.len();
        if m == 0 || seating.len() != m
            || operators.iter().map(|op| op.identity).collect::<BTreeSet<_>>().len() != m
            || operators.iter().map(|op| &op.transport).collect::<BTreeSet<_>>().len() != m {
            return Err(Fault::Parameters);
        }
        let total: usize = seating.iter().try_fold(0usize, |acc, &k| acc.checked_add(k as usize))
            .ok_or(Fault::Parameters)?;
        if !(1..=MAX_SEATS).contains(&total) {
            return Err(Fault::Parameters);
        }
        let mut expanded = Vec::with_capacity(total);
        for (op, &count) in operators.into_iter().zip(seating) {
            for _ in 0..count {
                expanded.push(op.clone());
            }
        }
        Self::build(instance, attempt, first, slots, threshold, expanded, reshare)
    }

    fn build(
        instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        members: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>,
    ) -> Result<Self, Fault> {
        let n = members.len();
        if !(1..=MAX_SEATS).contains(&n) || !(1..=n).contains(&threshold)
            || !(1..=MOST_SLOTS).contains(&slots) || first.checked_add(u64::from(slots)).is_none() {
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
        let use_prss = n <= 10;
        let needs_verify_share = !use_prss || previous.is_some_and(|old| old.key.num_seats() > 10);
        let sets = if use_prss { enumerate_combinations(n, threshold - 1) } else { Vec::new() };
        Ok(Self { instance, epoch, first, slots, threshold, members, dealers, previous, matrix, id, use_prss, needs_verify_share, sets })
    }

    pub fn id(&self) -> Hash { self.id }
    pub fn dealers(&self) -> &[u16] { &self.dealers }
    pub fn recipients(&self) -> usize { self.members.len() }
    pub fn threshold(&self) -> usize { self.threshold }
    pub fn frame_limit(&self) -> usize { max_frame(self.recipients(), self.threshold, self.slots) }

    fn deals_pads(&self, dealer: u16) -> bool {
        !self.use_prss && (self.previous.is_some() || usize::from(dealer) < self.threshold)
    }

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
        self.seal(dealer, out, &op.identity, &seed, &a.vss_higher_commits, &a.backup_evals_ntt, &deal.backup_noise_evals_ntt)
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
        let result = self.seal(d, header(DEAL, self.id, d), &SigningKey::from_bytes(&old.signing_secret),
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

    fn seal(&self, dealer: u16, mut out: Vec<u8>, signer: &SigningKey, seed: &Hash,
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
        let mut shamir_pads = if self.deals_pads(dealer) {
            let pad_seed = Zeroizing::new(hash(b"shamir-pads", &[seed, &dealer.to_le_bytes()]));
            Some(deal_dealer_slot_pads_ext(
                &pad_seed,
                self.first,
                self.slots,
                2,
                self.recipients(),
                self.threshold,
            ))
        } else {
            None
        };
        let context = hash(b"commitments", &[&out]);
        let base_len = self.threshold - 1;
        for (i, m) in self.members.iter().enumerate() {
            let mut body = Zeroizing::new(Vec::with_capacity(self.body_size(dealer, i)));
            write_rows(&mut body, &shares[i]);
            write_rows(&mut body, &noise[i][..]);
            if self.use_prss {
                for (set, contribution) in self.sets.iter().zip(seeds.iter()) {
                    if !set.contains(&i) { body.extend_from_slice(contribution); }
                }
            } else if let Some((base_seeds, ext_evals)) = &shamir_pads {
                if i < base_len {
                    body.extend_from_slice(&base_seeds[i]);
                } else {
                    write_rows(&mut body, &ext_evals[i - base_len]);
                }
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
        if let Some((mut base_seeds, mut ext_evals)) = shamir_pads.take() {
            for s in &mut base_seeds { s.zeroize(); }
            for row in &mut ext_evals { wipe(row); }
        }
        sign(signer, &mut out);
        if out.len() > MAX_FRAME { return Err(Fault::Parameters); }
        Ok(out)
    }

    fn body_size(&self, dealer: u16, i: usize) -> usize {
        let base = POLY * (FLOW_RANK + FLOW_VSS_ROWS);
        if self.use_prss {
            base + self.sets.iter().filter(|s| !s.contains(&i)).count() * 32
        } else if self.deals_pads(dealer) {
            if i < self.threshold - 1 {
                base + 32
            } else {
                base + (self.slots as usize + 2) * POLY
            }
        } else {
            base
        }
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
                let (part, rest) = b.split_at_checked(CT + self.body_size(d, i) + 16).ok_or(Fault::Commitment(d))?;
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

fn poly_from_bytes(b: &mut &[u8]) -> Result<CrtPoly, Fault> {
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for x in &mut out {
        *x = [u64::from_le_bytes(take(b)?), u64::from_le_bytes(take(b)?)];
        if x[0] >= Q0 || x[1] >= Q1 { return Err(Fault::Malformed); }
    }
    Ok(out)
}

/// Deterministic uncompressed dummy zero-schedule ciphertext `(u_test_hat, w_test)` bound to the
/// ceremony transcript, used when `N > 10` to verify Reed-Solomon codeword consistency and exact
/// bounded-noise reconstruction across all `N` seats before installing the epoch key.
fn verify_ciphertext_parts(matrix: &Hash, transcript_id: &Hash, b_agg: Option<&[CrtPoly; FLOW_RANK]>)
    -> (Box<[CrtPoly; FLOW_RANK]>, Option<CrtPoly>)
{
    let enc_seed = hash(b"verify-ct", &[transcript_id]);
    let a_hat = expand_flow_matrix_ntt(matrix);
    let mut r_hat = zero_crt_vec();
    let mut u_test_hat = zero_crt_vec();
    for j in 0..FLOW_RANK {
        let r_o = sample_short_poly(b"ssq/flow-ceremony/vct-r/v1", &enc_seed, j as u16);
        r_hat[j] = crt_ntt256(&signed_poly_to_crt(&r_o));
    }
    for i in 0..FLOW_RANK {
        let e_1 = sample_short_poly(b"ssq/flow-ceremony/vct-e1/v1", &enc_seed, (FLOW_RANK + i) as u16);
        let e1_hat = crt_ntt256(&signed_poly_to_crt(&e_1));
        let ar_hat = crt_ntt_dot(|j| &a_hat[i][j], &r_hat);
        u_test_hat[i] = crt_poly_add(&ar_hat, &e1_hat);
    }
    let w_test = b_agg.map(|b| {
        let e_2 = sample_short_poly(b"ssq/flow-ceremony/vct-e2/v1", &enc_seed, (2 * FLOW_RANK) as u16);
        let br_hat = crt_ntt_dot(|j| &b[j], &r_hat);
        crt_poly_add(&crt_intt256(&br_hat), &signed_poly_to_crt(&e_2))
    });
    (u_test_hat, w_test)
}

/// Deterministic challenges drawn from the ceremony transcript ID (unknown when dealers seal deals)
/// to authenticate EVERY real slot `0..slots`:
/// - `rs_alphas`: uniform full-field CRT scalars `(Q0, Q1)` for Schwartz–Zippel degree-`(t-1)` RS check (`2^-122`);
/// - `bound_cs`: uniform non-zero 16-bit scalars `1..=65535` for bounded constant-term check across all real slots.
fn pad_audit_challenges(transcript_id: &Hash, slots: usize) -> (Vec<[u64; 2]>, Vec<u64>) {
    let mut rs_sampler = XofModSampler::new(b"ssq/flow-ceremony/pad-rs-alpha/v1", &[transcript_id]);
    let rs_alphas = (0..slots)
        .map(|_| [rs_sampler.next_mod(Q0), rs_sampler.next_mod(Q1)])
        .collect();
    let mut c_bytes = vec![0u8; slots * 2];
    shake256_xof(&[b"ssq/flow-ceremony/pad-bound-c/v1", transcript_id], &mut c_bytes);
    let bound_cs = c_bytes
        .chunks_exact(2)
        .map(|b| (u16::from_le_bytes([b[0], b[1]]) % 65_535) as u64 + 1)
        .collect();
    (rs_alphas, bound_cs)
}

/// Maximum centered residual allowed on `w_test - LagrangeAtZero(test_share)` when `!use_prss`:
/// `<= 128 * 2^88` (smudging mask) `+ slots * 65535 * 128 * 2^64` (real slots) `+ 2^25` (LWE) `< 2^112 < Q / 8`.
const PAD_AUDIT_MAX_NOISE: i128 = 1i128 << 112;

impl Transcript<'_> {
    /// Sum verified openings at this seat only. For `N <= 10`, PRSS subset seeds are combined
    /// across all dealers. For `11 <= N <= 128`, degree-`(t-1)` Shamir slot pads are summed
    /// directly without CNF subset enumeration, and the receipt includes both a transcript-bound
    /// test-ciphertext share covering all real slot bounds and a full-field Schwartz–Zippel RS check
    /// authenticating every real slot `0..slots`.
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
        let pad_len = if plan.use_prss { 0 } else { plan.slots as usize + 2 };
        let mut pad_evals = vec![[[0u64; 2]; FLOW_DEGREE]; pad_len];
        let base_len = plan.threshold - 1;
        for deal in &self.deals {
            let fault = Fault::Opening { dealer: deal.dealer, recipient: seat, packet: deal.digest };
            let aad = hash(b"column", &[&deal.context, &seat.to_le_bytes()]);
            let (c, rest) = deal.boxes[i].split_at(CT);
            let c = kem::MlKem768Ciphertext::try_from(c).map_err(|_| fault)?;
            let shared = Zeroizing::new(kem::decapsulate(op.keys.private_key(), &c));
            let key = Zeroizing::new(hash(b"key", &[&shared[..], &aad]));
            let (encrypted, tag) = rest.split_at(plan.body_size(deal.dealer, i));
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
            if plan.use_prss {
                for (k, set) in plan.sets.iter().enumerate() {
                    if set.contains(&i) { continue; }
                    let contribution = Zeroizing::new(take::<32>(&mut b).map_err(|_| fault)?);
                    if hash(b"commit", &[&contribution[..]]) != deal.seeds[k] { return Err(fault); }
                    seeds[k] = hash(b"combine", &[&self.id, &seeds[k], &contribution[..]]);
                }
            } else if plan.deals_pads(deal.dealer) {
                if i < base_len {
                    let base_seed = Zeroizing::new(take::<32>(&mut b).map_err(|_| fault)?);
                    for (k, acc) in pad_evals.iter_mut().enumerate() {
                        let p = expand_base_slot_pad(&base_seed, plan.first.wrapping_add(k as u64));
                        *acc = crt_poly_add(acc, &p);
                    }
                } else {
                    for acc in &mut pad_evals {
                        let p = poly_from_bytes(&mut b).map_err(|_| fault)?;
                        *acc = crt_poly_add(acc, &p);
                    }
                }
            }
            if !b.is_empty() { return Err(fault); }
        }
        let mut test_share = None;
        let mut pad_check = None;
        if plan.use_prss {
            for (k, set) in plan.sets.iter().enumerate() {
                if set.contains(&i) { continue; }
                // Z_A(x) = product (x - a)/(0 - a).
                let z_at_seat = [Q0, Q1].map(|q| set.iter().fold(1, |acc, &a| {
                    let factor = mul_mod(sub_mod(i as u64, a as u64, q), inv_mod_prime(neg_mod(a as u64 + 1, q), q), q);
                    mul_mod(acc, factor, q)
                }));
                secret.prss_terms.push(PrssTerm { seed: seeds[k], z_at_seat });
            }
            if plan.needs_verify_share {
                // Large-to-small reshare (`old_N > 10 -> new_N <= 10`): emit one PRSS-masked
                // test-ciphertext share so `finish()` enforces full RS + bounded-noise verification.
                let (u_test_hat, _) = verify_ciphertext_parts(&plan.matrix, &self.id, None);
                let dot = crt_ntt_dot(|r| &u_test_hat[r], &secret.s_shamir_ntt);
                let mut ts = crt_intt256(&dot);
                let test_seq = plan.first.wrapping_add(u64::from(plan.slots));
                for term in &secret.prss_terms {
                    let flood = sample_hint_flood_poly(&term.seed, &self.id, test_seq, &[0; 32], 0x5643_5431);
                    for (x, f) in ts.iter_mut().zip(flood) {
                        let fc = i128_to_crt(f);
                        x[0] = add_mod(x[0], mul_mod(fc[0], term.z_at_seat[0], Q0), Q0);
                        x[1] = add_mod(x[1], mul_mod(fc[1], term.z_at_seat[1], Q1), Q1);
                    }
                }
                test_share = Some(ts);
            }
        } else {
            let mut test_pad_rs = pad_evals.pop().expect("reserved RS mask slot");
            let mut test_pad_short = pad_evals.pop().expect("reserved boundedness mask slot");
            let (rs_alphas, bound_cs) = pad_audit_challenges(&self.id, pad_evals.len());
            let mut rs_comb = test_pad_rs;
            let mut short_comb = test_pad_short;
            for ((pad, &alpha), &ck) in pad_evals.iter().zip(&rs_alphas).zip(&bound_cs) {
                for c in 0..FLOW_DEGREE {
                    rs_comb[c][0] = add_mod(rs_comb[c][0], mul_mod(alpha[0], pad[c][0], Q0), Q0);
                    rs_comb[c][1] = add_mod(rs_comb[c][1], mul_mod(alpha[1], pad[c][1], Q1), Q1);
                    short_comb[c][0] = add_mod(short_comb[c][0], mul_mod(ck, pad[c][0], Q0), Q0);
                    short_comb[c][1] = add_mod(short_comb[c][1], mul_mod(ck, pad[c][1], Q1), Q1);
                }
            }
            secret.hint_slab = Some(FlowHintSlabShare {
                first_log_seq: plan.first,
                hint_evals: pad_evals,
            });
            let (u_test_hat, _) = verify_ciphertext_parts(&plan.matrix, &self.id, None);
            let dot = crt_ntt_dot(|r| &u_test_hat[r], &secret.s_shamir_ntt);
            test_share = Some(crt_poly_add(&crt_intt256(&dot), &short_comb));
            pad_check = Some(rs_comb);
            test_pad_rs.as_flattened_mut().zeroize();
            test_pad_short.as_flattened_mut().zeroize();
            short_comb.as_flattened_mut().zeroize();
        }
        let root = secret.share_prover(plan.first, plan.slots)?.key();
        let mut receipt = header(ACK, self.id, seat);
        receipt.extend(derive_seat_pubkey_and_sign(&secret.signing_secret, None).0);
        receipt.extend(root);
        if let Some(ts) = &test_share {
            write_rows(&mut receipt, std::slice::from_ref(ts));
        }
        if let Some(pc) = &pad_check {
            write_rows(&mut receipt, std::slice::from_ref(pc));
        }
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
        // denominator before testing the centered integer bound whenever the unreduced
        // integer bound fits `< Q / 8`. Whenever the bound overflows `Q / 8`, `needs_verify_share`
        // guarantees `finish()` enforces full Reed-Solomon + bounded test-ciphertext verification;
        // never fail open if `needs_verify_share` is false.
        let higher = |i: u16, t: usize| -> Option<u128> {
            let mut sum = 0u128;
            let mut pow = 1u128;
            let alpha = u128::from(i) + 1;
            for _ in 1..t {
                pow = pow.checked_mul(alpha)?;
                let term = pow.checked_mul(HANDOVER_VSS_NOISE_BOUND as u128)?;
                sum = sum.checked_add(term)?;
            }
            Some(sum)
        };
        let checked_bound = (|| -> Option<(u64, u128)> {
            let (den, base) = if let Some(old) = self.plan.previous {
                let d = deal.dealer;
                let mut num = 1u128;
                let mut den = 1u64;
                for &j in &self.plan.dealers {
                    if d != j {
                        num = num.checked_mul(u128::from(j) + 1)?;
                        den = den.checked_mul(u64::from(d.abs_diff(j)))?;
                    }
                }
                let h_old = higher(d, old.polynomial.len())?;
                let inner = (FLOW_SHORT_BOUND as u128).checked_add(h_old)?;
                let scaled = num.checked_mul(old.key.num_seats() as u128)?.checked_mul(inner)?;
                (den, scaled)
            } else {
                (1u64, FLOW_SHORT_BOUND as u128)
            };
            let h_new = higher(seat, self.plan.threshold)?;
            let bound = base.checked_add(u128::from(den).checked_mul(h_new)?)?;
            (bound < FLOW_MODULUS_Q / 8).then_some((den, bound))
        })();
        if let Some((den, bound)) = checked_bound {
            return noise.iter().all(|e| {
                let mut scaled = *e;
                scale(std::slice::from_mut(&mut scaled), [den; 2]);
                crt_intt256(&scaled).iter().all(|&x| crt_reconstruct_centered(x).unsigned_abs() <= bound)
            });
        }
        self.plan.needs_verify_share
    }

    /// No installation until every new operator has signed the same ordered deal transcript.
    pub fn finish(&self, receipts: &[Vec<u8>]) -> Result<Public, Fault> {
        let plan = self.plan;
        let n = plan.recipients();
        let seats = (0..n as u16).collect::<Vec<_>>();
        let packets = ordered(receipts, ACK, self.id, &seats, |i| plan.members[i as usize].identity)?;
        let expected_len = 96
            + if plan.needs_verify_share { POLY } else { 0 }
            + if !plan.use_prss { POLY } else { 0 };
        let mut keys = Vec::with_capacity(n);
        let mut seat_pubkeys = Vec::with_capacity(n);
        let mut test_shares = Vec::with_capacity(if plan.needs_verify_share { n } else { 0 });
        let mut pad_checks = Vec::with_capacity(if !plan.use_prss { n } else { 0 });
        for (i, mut packet) in packets {
            if packet.len() != expected_len { return Err(Fault::Disagreement(i)); }
            packet = &packet[32..];
            let public = take(&mut packet)?;
            let root = take(&mut packet)?;
            if VerifyingKey::from_bytes(&public).map_or(true, |pk| pk.is_weak()) || root == [0; 32] || seat_pubkeys.contains(&public) {
                return Err(Fault::Disagreement(i));
            }
            if plan.needs_verify_share {
                let ts = poly_from_bytes(&mut packet).map_err(|_| Fault::Disagreement(i))?;
                test_shares.push(ts);
            }
            if !plan.use_prss {
                let pc = poly_from_bytes(&mut packet).map_err(|_| Fault::Disagreement(i))?;
                pad_checks.push(pc);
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
        if plan.needs_verify_share {
            let base: Vec<u16> = (0..plan.threshold as u16).collect();
            let check_rs = |vals: &[CrtPoly]| -> Result<(), Fault> {
                for extra in plan.threshold..n {
                    let w_at = lagrange_at_point_crt(&base, extra as u16);
                    for c in 0..FLOW_DEGREE {
                        let (mut exp0, mut exp1) = (0u64, 0u64);
                        for (sh, lw) in vals[..plan.threshold].iter().zip(&w_at) {
                            exp0 = add_mod(exp0, mul_mod(lw[0], sh[c][0], Q0), Q0);
                            exp1 = add_mod(exp1, mul_mod(lw[1], sh[c][1], Q1), Q1);
                        }
                        if [exp0, exp1] != vals[extra][c] {
                            return Err(Fault::Disagreement(extra as u16));
                        }
                    }
                }
                Ok(())
            };
            check_rs(&test_shares)?;
            if !plan.use_prss {
                // Full-field Schwartz-Zippel RS verification authenticating ALL `slots` real slot pads.
                check_rs(&pad_checks)?;
            }
            let lambdas = lagrange_at_zero_crt(&base);
            let mut su_plus_pad = [[0u64; 2]; FLOW_DEGREE];
            for (sh, lw) in test_shares[..plan.threshold].iter().zip(&lambdas) {
                for c in 0..FLOW_DEGREE {
                    su_plus_pad[c][0] = add_mod(su_plus_pad[c][0], mul_mod(lw[0], sh[c][0], Q0), Q0);
                    su_plus_pad[c][1] = add_mod(su_plus_pad[c][1], mul_mod(lw[1], sh[c][1], Q1), Q1);
                }
            }
            let (_, w_test) = verify_ciphertext_parts(&plan.matrix, &self.id, Some(&b_agg));
            let rem = crt_poly_sub(&w_test.expect("b_agg supplied"), &su_plus_pad);
            let max_noise = if plan.use_prss { FLOW_MAX_DECRYPT_NOISE } else { PAD_AUDIT_MAX_NOISE };
            if rem.iter().any(|&x| crt_reconstruct_centered(x).abs() > max_noise) {
                return Err(Fault::WrongRound);
            }
        }
        let key = FlowEpochKey { matrix_seed: plan.matrix, b_agg, threshold_weight: plan.threshold as u64, seat_weights: vec![1; n], seat_pubkeys };
        key.check_shape()?;
        let checks = FlowShareKeys { first: plan.first, slots: plan.slots, keys };
        Ok(Public { instance: plan.instance, epoch: plan.epoch, transcript: self.id, key, checks, polynomial })
    }
}

/// Complete a zero-redeal continuing-seat delta handover (`FlowSilentHandover`: `R_e = C ⊔ X -> R_{e+1} = C ⊔ E`,
/// supporting arbitrary size changes `|R_{e+1}| != |R_e|` up to [`MAX_SEATS`]) and commit per-seat
/// `FlowShareKeys` over `first_log_seq..first_log_seq + slots` for all online seats.
#[allow(clippy::too_many_arguments)]
pub fn delta_handover_with_checks(
    prev_key: &FlowEpochKey,
    prev_dealer_b: &[[CrtPoly; FLOW_RANK]],
    continuing_old_seats: &[u16],
    exiting_old_seats: &[u16],
    entering_deals: &[EnteringSeatDeal],
    online_quorum_packets: &[ContinuingSeatResharePacket],
    new_threshold: usize,
    continuing_online_secrets: &[Option<&FlowSeatSecret>],
    first_log_seq: u64,
    slots: u32,
) -> Result<(HandoverOutcome, FlowShareKeys), Fault> {
    let new_n = continuing_old_seats.len() + entering_deals.len();
    if !(1..=MAX_SEATS).contains(&new_n) || !(1..=MOST_SLOTS).contains(&slots) {
        return Err(Fault::Parameters);
    }
    let outcome = apply_epoch_handover_with_window(
        prev_key,
        prev_dealer_b,
        continuing_old_seats,
        exiting_old_seats,
        entering_deals,
        online_quorum_packets,
        new_threshold,
        continuing_online_secrets,
        Some((first_log_seq, slots)),
    )?;
    let keys = std::thread::scope(|scope| {
        let work: Vec<_> = outcome
            .new_seat_secrets
            .iter()
            .map(|opt| {
                scope.spawn(move || match opt {
                    Some(s) => s.share_prover(first_log_seq, slots).map(|p| p.key()),
                    None => Ok([0u8; 32]),
                })
            })
            .collect();
        work.into_iter()
            .map(|w| w.join().unwrap_or(Err(FlowError::InvalidParameters)))
            .collect::<Result<Vec<_>, _>>()
    })?;
    Ok((outcome, FlowShareKeys { first: first_log_seq, slots, keys }))
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::{
        flow_curve::{FlowSide, encrypt_flow_limit_order, reconstruct_excess_demand, reconstruct_excess_demand_quorum_folded, sum_flow_batch},
        flow_share_proof::{verify_flow_share, verify_flow_share_for_venue, verify_flow_share_venue},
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

    fn run_parallel_ceremony(plan: &Plan, ops: &[Operator], owners: &[usize], old_seats: Option<&[FlowSeatSecret]>) -> (Public, Vec<FlowSeatSecret>) {
        let messages: Vec<Vec<u8>> = std::thread::scope(|s| {
            let deals: Vec<_> = plan.dealers().iter().enumerate().map(|(idx, &d)| {
                std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || {
                    match old_seats {
                        None => plan.deal(d, &ops[owners[d as usize]]),
                        Some(seats) => plan.reshare(&seats[d as usize], [0x40u8.wrapping_add(idx as u8); 32]),
                    }
                }).unwrap()
            }).collect();
            deals.into_iter().map(|h| h.join().unwrap().unwrap()).collect()
        });
        let transcript = plan.collect(&messages).unwrap();
        let pending: Vec<Pending> = std::thread::scope(|s| {
            let work: Vec<_> = owners.iter().enumerate().map(|(seat_idx, &op_idx)| {
                let transcript = &transcript;
                std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || {
                    transcript.receive(seat_idx as u16, &ops[op_idx])
                }).unwrap()
            }).collect();
            work.into_iter().map(|h| h.join().unwrap().unwrap()).collect()
        });
        let receipts: Vec<Vec<u8>> = pending.iter().map(|p| p.receipt().to_vec()).collect();
        let public = transcript.finish(&receipts).unwrap();
        let wire = public.to_bytes();
        assert!(wire.len() <= MAX_FRAME);
        let public = Public::from_bytes(public.digest(), &wire).unwrap();
        let secrets = pending.into_iter().map(|p| {
            let sec = p.activate(&public).unwrap();
            let bytes = sec.to_bytes().unwrap();
            assert_eq!(&bytes[..8], b"FLOWSEC3");
            let round = FlowSeatSecret::from_bytes(&bytes).unwrap();
            assert!(round.is_of(public.key()));
            assert_eq!(round.uses_predealt_hints(), plan.recipients() > 10);
            round
        }).collect();
        (public, secrets)
    }

    #[test]
    fn twenty_seven_and_thirty_two_seat_unequal_stake_clearing_and_reshare() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            // Parameter boundary: 1..=128 accepted, 129 rejected (zero CNF combinations above 10).
            assert_eq!(MAX_SEATS, 128);
            let ops_129: Vec<Operator> = (0..129u16).map(|i| {
                let mut sk = [0u8; 32];
                sk[..2].copy_from_slice(&(i + 1).to_le_bytes());
                let mut sd = [0xA5u8; 32];
                sd[..2].copy_from_slice(&(i + 1).to_le_bytes());
                Operator::new(SigningKey::from_bytes(&sk), sd)
            }).collect();
            let reg_129 = roster(&ops_129);
            assert_eq!(Plan::new([9; 32], [1; 32], 0, 2, 86, reg_129, None).err(), Some(Fault::Parameters));
            let reg_128 = roster(&ops_129[..128]);
            let plan_128 = Plan::new([9; 32], [1; 32], 0, 2, 86, reg_128, None).unwrap();
            assert!(!plan_128.use_prss && plan_128.sets.is_empty());
            assert!(plan_128.frame_limit() <= MAX_FRAME);

            // 1) 27-seat committee (n = 27, t = 19) with ZERO CNF PRSS combinations.
            let ops_27 = operators(27, 1);
            let owners_27: Vec<usize> = (0..27).collect();
            let plan_27 = Plan::new([0x27; 32], [1; 32], 10, 3, 19, roster(&ops_27), None).unwrap();
            assert!(!plan_27.use_prss && plan_27.sets.is_empty());
            let (pub_27, seats_27) = run_parallel_ceremony(&plan_27, &ops_27, &owners_27, None);
            assert_eq!((pub_27.key().num_seats(), pub_27.key().threshold_weight), (27, 19));

            // Encrypt orders on base venue AND Galois-derived venue, decrypt with slot-proved shares!
            let venue_base = [0x11; 32];
            let buy_spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 120, limit_tick: 70 };
            let sell_spec = FlowOrderSpec { side: FlowSide::Sell, lot_qty: 85, limit_tick: 50 };
            let payee = FlowPayee { money_owner: [5; 32], goods_owner: [6; 32], salt: [7; 24] };
            let mk_note = |v: [u8; 32], s: FlowOrderSpec, k: u8| DrgPool5Note {
                amount: s.lot_qty, owner_root: [k; 32], asset_id: [9; 32], salt: [k ^ 0x33; 24],
                app_tag: flow_escrow_app_tag(&v, &flow_terms(&s, &payee), 1),
            };
            let (ct_buy, _) = encrypt_flow_limit_order(pub_27.key(), venue_base, buy_spec, 1, mk_note(venue_base, buy_spec, 1), payee, &[0x21; 32]).unwrap();
            let (ct_sell, _) = encrypt_flow_limit_order(pub_27.key(), venue_base, sell_spec, 1, mk_note(venue_base, sell_spec, 2), payee, &[0x22; 32]).unwrap();
            let sum_base = sum_flow_batch(&[ct_buy, ct_sell]);

            let shares_27: Vec<_> = (0..20).map(|i| {
                let prover = seats_27[i].share_prover(10, 3).unwrap();
                let sh = seats_27[i].partial_decrypt_in_slot(&prover, &sum_base, 10).unwrap();
                let prf = seats_27[i].prove_share(&prover, &sum_base, &sh).unwrap();
                assert!(verify_flow_share(pub_27.checks(), &sum_base, &sh, &prf));
                sh
            }).collect();
            assert!(matches!(reconstruct_excess_demand(pub_27.key(), &sum_base, 10, &shares_27[..18]), Err(FlowError::InsufficientQuorumWeight { .. })));
            let curve_27 = reconstruct_excess_demand(pub_27.key(), &sum_base, 10, &shares_27).unwrap();
            assert_eq!((curve_27.buy_demand_by_tick[70], curve_27.sell_supply_by_tick[50]), (120, 85));

            // Galois-derived venue using the SINGLE base FlowShareKeys (slot 11)!
            let venue_gal = [0x44; 32];
            let vk_gal = pub_27.derive_venue(&venue_gal);
            let (g_buy, _) = vk_gal.encrypt_limit_order(buy_spec, 1, mk_note(venue_gal, buy_spec, 3), payee, &[0x31; 32]).unwrap();
            let (g_sell, _) = vk_gal.encrypt_limit_order(sell_spec, 1, mk_note(venue_gal, sell_spec, 4), payee, &[0x32; 32]).unwrap();
            let sum_gal = sum_flow_batch(&[g_buy, g_sell]);
            let gal_shares: Vec<_> = (8..27).map(|i| {
                let prover = seats_27[i].share_prover(10, 3).unwrap();
                let sh = seats_27[i].partial_decrypt_in_slot_venue(&prover, &sum_gal, 11).unwrap();
                let prf = seats_27[i].prove_share_venue(&prover, &sum_gal, &sh).unwrap();
                assert!(verify_flow_share_venue(pub_27.checks(), &sum_gal, &sh, &prf));
                // Wrong exponent rejected!
                assert!(!verify_flow_share_for_venue(pub_27.checks(), &sum_gal, &sh, 1, &prf));
                sh
            }).collect();
            let curve_gal = reconstruct_excess_demand(&vk_gal.epoch_key, &sum_gal, 11, &gal_shares).unwrap();
            assert_eq!((curve_gal.buy_demand_by_tick[70], curve_gal.sell_supply_by_tick[50]), (120, 85));

            // 2) Key-preserving reshare 27 -> 32 seats (crossing the 27-seat QAx boundary!) with 19 old dealers.
            let ops_32 = operators(32, 80);
            let owners_32: Vec<usize> = (0..32).collect();
            let dealers_19: Vec<u16> = (0..19).map(|i| if i < 10 { i } else { i + 8 }).collect();
            let roll_32 = Plan::new([0x27; 32], [2; 32], 13, 3, 22, roster(&ops_32), Some((&pub_27, dealers_19.clone()))).unwrap();
            let (pub_32, seats_32) = run_parallel_ceremony(&roll_32, &ops_32, &owners_32, Some(&seats_27));
            assert_eq!(pub_32.key().b_agg, pub_27.key().b_agg);
            assert_eq!((pub_32.key().num_seats(), pub_32.key().threshold_weight), (32, 22));

            // Live ciphertext encrypted under 27-seat key still decrypts & slot-proves under 32-seat key!
            let shares_32: Vec<_> = (0..23).map(|i| {
                let prover = seats_32[i].share_prover(13, 3).unwrap();
                let sh = seats_32[i].partial_decrypt_in_slot(&prover, &sum_base, 13).unwrap();
                let prf = seats_32[i].prove_share(&prover, &sum_base, &sh).unwrap();
                assert!(verify_flow_share(pub_32.checks(), &sum_base, &sh, &prf));
                assert!(!verify_flow_share(pub_27.checks(), &sum_base, &sh, &prf));
                sh
            }).collect();
            assert!(matches!(reconstruct_excess_demand(pub_32.key(), &sum_base, 13, &shares_32[..21]), Err(FlowError::InsufficientQuorumWeight { .. })));
            let curve_32 = reconstruct_excess_demand(pub_32.key(), &sum_base, 13, &shares_32).unwrap();
            assert_eq!((curve_32.buy_demand_by_tick[70], curve_32.sell_supply_by_tick[50]), (120, 85));
            let qf_seats: Vec<u16> = (10..32).collect();
            let folded: Vec<_> = qf_seats.iter().map(|&i| seats_32[i as usize].partial_decrypt_for_quorum(&sum_base, 14, &qf_seats).unwrap()).collect();
            assert_eq!(reconstruct_excess_demand_quorum_folded(pub_32.key(), &sum_base, 14, &folded).unwrap().buy_demand_by_tick, curve_27.buy_demand_by_tick);

            // Tampered dealer share at N = 32 is caught before key installation!
            let mut bad_seat0 = seats_27[0].clone();
            bad_seat0.s_shamir_ntt[0][0][0] = add_mod(bad_seat0.s_shamir_ntt[0][0][0], 1, Q0);
            let mut tampered_msgs: Vec<Vec<u8>> = std::thread::scope(|s| {
                let roll_32_ref = &roll_32;
                let deals: Vec<_> = roll_32_ref.dealers().iter().enumerate().map(|(idx, &d)| {
                    let src = if idx == 0 { &bad_seat0 } else { &seats_27[d as usize] };
                    std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || {
                        roll_32_ref.reshare(src, [0x70u8.wrapping_add(idx as u8); 32])
                    }).unwrap()
                }).collect();
                deals.into_iter().map(|h| h.join().unwrap().unwrap()).collect()
            });
            let bad_tr = roll_32.collect(&tampered_msgs).unwrap();
            let mut opened_any_err = false;
            let mut bad_receipts = Vec::new();
            for i in 0..32 {
                match bad_tr.receive(i as u16, &ops_32[i]) {
                    Ok(p) => bad_receipts.push(p.receipt().to_vec()),
                    Err(_) => { opened_any_err = true; break; }
                }
            }
            if !opened_any_err {
                assert!(bad_tr.finish(&bad_receipts).is_err(), "tampered 32-seat reshare must never install");
            }
            tampered_msgs.clear();

            // 3) Skewed unequal-stake Seating via Plan::new_seated on 32 unequal-stake operators (40 virtual seats, threshold 28):
            //    - Top 2 operators hold 5 seats each (10), next 6 hold 2 each (12), next 18 hold 1 each (18), bottom 6 passive hold 0 seats -> 40 virtual seats.
            //    - All 18 small operators + 6 passive operators hold only 18 < 28 virtual seats (cannot decrypt!).
            //    - Any > 2/3 stake coalition holds >= 28 virtual seats and clears cleanly!
            let mut seating_32 = vec![0u32; 32];
            for i in 0..2 { seating_32[i] = 5; }
            for i in 2..8 { seating_32[i] = 2; }
            for i in 8..26 { seating_32[i] = 1; }
            // Operators 26..32 have 0 virtual seats (passive/below threshold).
            let owners_seated: Vec<usize> = seating_32.iter().enumerate().flat_map(|(op, &k)| std::iter::repeat_n(op, k as usize)).collect();
            assert_eq!(owners_seated.len(), 40);
            let plan_seated = Plan::new_seated([0x32; 32], [3; 32], 0, 2, 28, &seating_32, roster(&ops_32), None).unwrap();
            let (pub_seated, seats_seated) = run_parallel_ceremony(&plan_seated, &ops_32, &owners_seated, None);
            assert_eq!((pub_seated.key().num_seats(), pub_seated.key().threshold_weight), (40, 28));
            let (s_buy, _) = encrypt_flow_limit_order(pub_seated.key(), venue_base, buy_spec, 1, mk_note(venue_base, buy_spec, 5), payee, &[0x51; 32]).unwrap();
            let (s_sell, _) = encrypt_flow_limit_order(pub_seated.key(), venue_base, sell_spec, 1, mk_note(venue_base, sell_spec, 6), payee, &[0x52; 32]).unwrap();
            let sum_seated = sum_flow_batch(&[s_buy, s_sell]);
            // Small operators 8..26 (18 seats total) cannot open!
            let small_shares: Vec<_> = (22..40).map(|i| {
                let prover = seats_seated[i].share_prover(0, 2).unwrap();
                seats_seated[i].partial_decrypt_in_slot(&prover, &sum_seated, 0).unwrap()
            }).collect();
            assert!(matches!(reconstruct_excess_demand(pub_seated.key(), &sum_seated, 0, &small_shares), Err(FlowError::InsufficientQuorumWeight { .. })));
            // Top 2 (10) + next 6 (12) + 6 of the small ones (6) = 28 virtual seats opens with slot proofs!
            let quorum_shares: Vec<_> = (0..28).map(|i| {
                let prover = seats_seated[i].share_prover(0, 2).unwrap();
                let sh = seats_seated[i].partial_decrypt_in_slot(&prover, &sum_seated, 0).unwrap();
                let prf = seats_seated[i].prove_share(&prover, &sum_seated, &sh).unwrap();
                assert!(verify_flow_share(pub_seated.checks(), &sum_seated, &sh, &prf));
                sh
            }).collect();
            let curve_seated = reconstruct_excess_demand(pub_seated.key(), &sum_seated, 0, &quorum_shares).unwrap();
            assert_eq!((curve_seated.buy_demand_by_tick[70], curve_seated.sell_supply_by_tick[50]), (120, 85));
        }).unwrap().join().unwrap();
    }

    #[test]
    fn delta_handover_zero_redeal_grows_over_10_and_shrinks_with_slot_proofs() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            // Start at N=7 (t=5), grow via 0-redeal delta handover to N=16 (t=11, >10 -> Shamir slot pads!),
            // then shrink to N=12 (t=9, still >10), with offline continuing seats and Galois multi-venue slot proofs!
            let deal0 = crate::solana_squared::flow_curve::FlowKeyDeal::deal_seeded([0x91; 32], 7, 5, 0, 0).unwrap();
            let b0: Vec<[CrtPoly; FLOW_RANK]> = deal0.v3s_certs.iter().map(|c| c.b_dealer_ntt).collect();
            let cont_0 = vec![0u16, 1, 2, 3, 4]; // 5 continuing (0,1 offline!)
            let exit_0 = vec![5u16, 6];
            let q_0 = vec![2u16, 3, 4, 5, 6];
            let entering_16: Vec<EnteringSeatDeal> = (0..11u16).map(|off| {
                SeatDeltaAnnouncement::deal_entering_seat(&deal0.epoch_key.matrix_seed, [0xA0 + off as u8; 32], 5 + off, 16, 11, 1).unwrap()
            }).collect();
            let pkts_16: Vec<ContinuingSeatResharePacket> = q_0.iter().map(|&m| {
                ContinuingSeatResharePacket::build_with_slot_window(
                    &deal0.seat_secrets[usize::from(m)], &q_0, &cont_0, 16, 11, [0xB0 + m as u8; 32], 100, 2,
                ).unwrap()
            }).collect();
            let online_0: Vec<Option<&FlowSeatSecret>> = vec![
                None, None,
                Some(&deal0.seat_secrets[2]), Some(&deal0.seat_secrets[3]), Some(&deal0.seat_secrets[4]),
            ];
            let (out_16, checks_16) = delta_handover_with_checks(
                &deal0.epoch_key, &b0, &cont_0, &exit_0, &entering_16, &pkts_16, 11, &online_0, 100, 2,
            ).unwrap();
            assert_eq!((out_16.new_epoch_key.num_seats(), out_16.new_epoch_key.threshold_weight), (16, 11));
            assert!(out_16.new_seat_secrets[0].is_none() && out_16.new_seat_secrets[1].is_none());

            // Clear a Galois-derived venue batch on the 16-seat epoch with 11 online seats (skipping offline 0, 1)!
            let venue = [0x77; 32];
            let vk = out_16.new_epoch_key.derive_venue_key(&venue);
            let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 77, limit_tick: 40 };
            let payee = FlowPayee { money_owner: [1; 32], goods_owner: [2; 32], salt: [3; 24] };
            let note = DrgPool5Note {
                amount: 77, owner_root: [4; 32], asset_id: [5; 32], salt: [6; 24],
                app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1),
            };
            let (ct, _) = vk.encrypt_limit_order(spec, 1, note, payee, &[0x88; 32]).unwrap();
            let sum = sum_flow_batch(&[ct]);
            let shares_16: Vec<_> = (2..14).map(|i| {
                let s = out_16.new_seat_secrets[i].as_ref().unwrap();
                let prover = s.share_prover(100, 2).unwrap();
                let sh = s.partial_decrypt_in_slot_venue(&prover, &sum, 100).unwrap();
                let prf = s.prove_share_venue(&prover, &sum, &sh).unwrap();
                assert!(verify_flow_share_venue(&checks_16, &sum, &sh, &prf));
                sh
            }).collect();
            assert_eq!(reconstruct_excess_demand(&vk.epoch_key, &sum, 100, &shares_16).unwrap().buy_demand_by_tick[40], 77);

            // Now shrink 16 -> 12 (t = 9): continuing seats 2..12 (10 seats), exiting 0,1,12,13,14,15 (6 seats), entering 2 new seats!
            let cont_1: Vec<u16> = (2..12).collect();
            let exit_1 = vec![0u16, 1, 12, 13, 14, 15];
            let q_1: Vec<u16> = (2..13).collect(); // 11 online old seats
            let entering_12: Vec<EnteringSeatDeal> = (0..2u16).map(|off| {
                SeatDeltaAnnouncement::deal_entering_seat(&out_16.new_epoch_key.matrix_seed, [0xD0 + off as u8; 32], 10 + off, 12, 9, 1).unwrap()
            }).collect();
            let pkts_12: Vec<ContinuingSeatResharePacket> = q_1.iter().map(|&m| {
                ContinuingSeatResharePacket::build_with_slot_window(
                    out_16.new_seat_secrets[usize::from(m)].as_ref().unwrap(), &q_1, &cont_1, 12, 9, [0xE0 + m as u8; 32], 102, 2,
                ).unwrap()
            }).collect();
            let online_1: Vec<Option<&FlowSeatSecret>> = cont_1.iter().map(|&c| out_16.new_seat_secrets[usize::from(c)].as_ref()).collect();
            let (out_12, checks_12) = delta_handover_with_checks(
                &out_16.new_epoch_key, &out_16.new_dealer_b, &cont_1, &exit_1, &entering_12, &pkts_12, 9, &online_1, 102, 2,
            ).unwrap();
            assert_eq!((out_12.new_epoch_key.num_seats(), out_12.new_epoch_key.threshold_weight), (12, 9));
            let (ct12, _) = encrypt_flow_limit_order(&out_12.new_epoch_key, venue, spec, 1, note, payee, &[0x89; 32]).unwrap();
            let sum12 = sum_flow_batch(&[ct12]);
            let shares_12: Vec<_> = (0..10).map(|i| {
                let s = out_12.new_seat_secrets[i].as_ref().unwrap();
                let prover = s.share_prover(102, 2).unwrap();
                let sh = s.partial_decrypt_in_slot(&prover, &sum12, 102).unwrap();
                let prf = s.prove_share(&prover, &sum12, &sh).unwrap();
                assert!(verify_flow_share(&checks_12, &sum12, &sh, &prf));
                sh
            }).collect();
            assert_eq!(reconstruct_excess_demand(&out_12.new_epoch_key, &sum12, 102, &shares_12).unwrap().buy_demand_by_tick[40], 77);
        }).unwrap().join().unwrap();
    }

    /// Regression tests for independent review findings #3, #4, #6:
    /// - Tampering ONLY a real slot's pad (while keeping verification slots intact) at `N=11, t=8` is caught in `finish()`.
    /// - Large-to-small reshare (`12 -> 4`) carries a verification share (`needs_verify_share == true`) and rejects tampered openings.
    /// - Low-threshold `N=11, t=2` PRSS `FLOWSEC3` round-trips cleanly through `to_bytes`/`from_bytes`.
    #[test]
    fn real_slot_pad_tampering_and_large_to_small_reshare_and_low_t_prss_roundtrip() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            // 1) Low-threshold N=11, t=2 PRSS FLOWSEC3 roundtrip (Finding #6).
            let ops_11 = operators(11, 1);
            let plan_11 = Plan::new([0x61; 32], [1; 32], 0, 1, 8, roster(&ops_11), None).unwrap();
            let (pub_11, seats_11) = run_parallel_ceremony(&plan_11, &ops_11, &(0..11).collect::<Vec<_>>(), None);
            // Construct a synthetic N=11, t=2 FLOWSEC3 PRSS secret (binom(10,1)=10 terms) and check roundtrip!
            let mut low_t = seats_11[0].clone();
            low_t.threshold = 2;
            low_t.hint_slab = None;
            low_t.prss_terms = (0..10u8).map(|k| PrssTerm { seed: [k; 32], z_at_seat: [1, 1] }).collect();
            let raw_low_t = low_t.to_bytes().unwrap();
            let dec_low_t = FlowSeatSecret::from_bytes(&raw_low_t).unwrap();
            assert_eq!((dec_low_t.num_seats, dec_low_t.threshold, dec_low_t.prss_terms.len()), (11, 2, 10));

            // 2) Finding #3: tamper real slot 0 of non-base seat 7 in dealer 0's deal while leaving check slots intact!
            let plan_tamper = Plan::new([0x62; 32], [2; 32], 0, 1, 8, roster(&ops_11), None).unwrap();
            let mut msgs: Vec<Vec<u8>> = (0..11).map(|i| plan_tamper.deal(i as u16, &ops_11[i]).unwrap()).collect();
            // Rebuild dealer 0's deal with a corrupted real slot 0 on seat 7 (first non-base seat, i = t-1 = 7).
            let seed0 = Zeroizing::new(hash(b"fresh", &[&ops_11[0].seed[..], &plan_tamper.id, &0u16.to_le_bytes()]));
            let deal0 = SeatDeltaAnnouncement::deal_entering_seat(&plan_tamper.matrix, *seed0, 0, 11, 8, 1).unwrap();
            let a = &deal0.announcement;
            let mut out = header(DEAL, plan_tamper.id, 0);
            out.extend(a.seat_pubkey);
            write_rows(&mut out, &a.v3s_cert.b_dealer_ntt);
            for v in a.v3s_cert.projection_v0 { out.extend(v.to_le_bytes()); }
            let p = &a.degree0_pok;
            write_rows(&mut out, std::slice::from_ref(&p.b_extra_row0_ntt));
            out.extend(p.challenge_seed);
            for v in p.z_s_coeffs.iter().chain(p.z_e_plus_coeffs.iter()).flatten() { out.extend(v.to_le_bytes()); }
            for hp in &a.vss_higher_commits {
                write_rows(&mut out, &hp.b_plus_ntt[..]);
                out.extend(hp.challenge_seed);
                write_rows(&mut out, &hp.z_c_ntt[..]);
                for v in hp.z_e_plus_coeffs.iter().flatten() { out.extend(v.to_le_bytes()); }
            }
            let pad_seed = Zeroizing::new(hash(b"shamir-pads", &[&seed0[..], &0u16.to_le_bytes()]));
            let (base_seeds, mut ext_evals) = deal_dealer_slot_pads_ext(&pad_seed, 0, 1, 2, 11, 8);
            // Corrupt ONLY real slot 0 for seat 7, leaving check slots 1 and 2 untouched!
            ext_evals[0][0][0][0] = add_mod(ext_evals[0][0][0][0], Q0 / 4, Q0);
            let context = hash(b"commitments", &[&out]);
            for (i, m) in plan_tamper.members.iter().enumerate() {
                let mut body = Zeroizing::new(Vec::with_capacity(plan_tamper.body_size(0, i)));
                write_rows(&mut body, &a.backup_evals_ntt[i]);
                write_rows(&mut body, &deal0.backup_noise_evals_ntt[i][..]);
                if i < 7 {
                    body.extend_from_slice(&base_seeds[i]);
                } else {
                    write_rows(&mut body, &ext_evals[i - 7]);
                }
                let aad = hash(b"column", &[&context, &(i as u16).to_le_bytes()]);
                let coins = Zeroizing::new(hash(b"coins", &[&seed0[..], &aad, &body]));
                let (enc, shared) = kem::encapsulate(&kem::MlKem768PublicKey::from(m.transport), *coins);
                let key = Zeroizing::new(hash(b"key", &[&Zeroizing::new(shared)[..], &aad]));
                let tag = ChaCha20Poly1305::new((&*key).into()).encrypt_in_place_detached(&Nonce::default(), &aad, &mut body).unwrap();
                out.extend_from_slice(enc.as_ref());
                out.extend_from_slice(&body);
                out.extend_from_slice(&tag);
            }
            sign(&ops_11[0].identity, &mut out);
            msgs[0] = out;
            let tr_bad = plan_tamper.collect(&msgs).unwrap();
            let bad_receipts: Vec<_> = (0..11).map(|i| tr_bad.receive(i as u16, &ops_11[i]).unwrap().receipt().to_vec()).collect();
            assert!(tr_bad.finish(&bad_receipts).is_err(), "tampering real slot 0 MUST fail finish()");

            // 3) Finding #4: Large-to-small reshare (11 -> 4) sets needs_verify_share=true and catches tampering!
            let ops_4 = operators(4, 90);
            let dealers_8: Vec<u16> = (0..8).collect();
            let roll_4 = Plan::new([0x61; 32], [3; 32], 1, 1, 3, roster(&ops_4), Some((&pub_11, dealers_8))).unwrap();
            assert!(roll_4.use_prss && roll_4.needs_verify_share);
            let (pub_4, seats_4) = run_parallel_ceremony(&roll_4, &ops_4, &(0..4).collect::<Vec<_>>(), Some(&seats_11));
            assert_eq!(pub_4.key().b_agg, pub_11.key().b_agg);
            assert_eq!(seats_4.len(), 4);
            // Tampering dealer 0's reshare into the 4-seat PRSS committee MUST be refused!
            let mut bad_old = seats_11[0].clone();
            bad_old.s_shamir_ntt[0][0][0] = add_mod(bad_old.s_shamir_ntt[0][0][0], 1, Q0);
            let bad_msgs: Vec<_> = roll_4.dealers().iter().enumerate().map(|(idx, &d)| {
                let s = if idx == 0 { &bad_old } else { &seats_11[d as usize] };
                roll_4.reshare(s, [0x50 + idx as u8; 32]).unwrap()
            }).collect();
            let bad_tr = roll_4.collect(&bad_msgs).unwrap();
            let mut rec = Vec::new();
            let mut early_err = false;
            for i in 0..4 {
                match bad_tr.receive(i as u16, &ops_4[i]) {
                    Ok(p) => rec.push(p.receipt().to_vec()),
                    Err(_) => { early_err = true; break; }
                }
            }
            if !early_err {
                assert!(bad_tr.finish(&rec).is_err(), "large-to-small tampered reshare must fail finish()");
            }
        }).unwrap().join().unwrap();
    }
}
