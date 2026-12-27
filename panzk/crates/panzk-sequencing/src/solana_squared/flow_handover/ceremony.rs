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
const SUBSET_RESHARE: &[u8; 8] = b"FLOWRS02";
const COMPLAINT: &[u8; 8] = b"FLOWCMP1";
const RELAY_ANSWER: &[u8; 8] = b"FLOWANS1";
const ESCALATION: &[u8; 8] = b"FLOWESC1";
const WITNESS: &[u8; 8] = b"FLOWWIT1";
const ACK: &[u8; 8] = b"FLOWOK01";
/// Maximum Flow seats supported by the operator ceremony (PRSS for `N <= 10`, Shamir slot pads for `11..=128`).
pub const MAX_SEATS: usize = 128;
/// Hard upper bound on any ceremony wire frame, scaling up to 128-seat deals and slot-pad windows.
pub const MAX_FRAME: usize = 128 << 20;
/// Upper bound on any receipt frame (160-byte base receipt incl. 64B seat PoP, plus up to two 4,096-byte verification shares).
pub const MAX_RECEIPT: usize = 320 + 2 * POLY;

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
        n * 32 + base_len * 32 + ext_len.saturating_mul(slots as usize + 2).saturating_mul(POLY)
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
    InsufficientQuorum { got: usize, need: usize },
    Local(FlowError),
}

/// Quorum requirement for subset-activating dealing and receipts (`>= N - f` and `> 2/3` stake when staked).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumPolicy {
    pub min_seats: usize,
    pub stakes: Vec<u64>,
}

impl QuorumPolicy {
    /// Standard equal-weight BFT supermajority: requires `3 * f < n` and at least `n - f` seats.
    pub fn supermajority(n: usize, f: usize) -> Result<Self, Fault> {
        if n == 0 || f.saturating_mul(3) >= n {
            return Err(Fault::Parameters);
        }
        Ok(Self { min_seats: n - f, stakes: Vec::new() })
    }

    /// Stake-weighted supermajority: requires at least `min_seats` seats AND strictly `> 2/3` of total stake.
    pub fn by_stake(min_seats: usize, stakes: Vec<u64>) -> Result<Self, Fault> {
        if min_seats == 0 || stakes.is_empty() || stakes.contains(&0) {
            return Err(Fault::Parameters);
        }
        let total = stakes.iter().try_fold(0u128, |a, &s| a.checked_add(u128::from(s))).ok_or(Fault::Parameters)?;
        if total == 0 || min_seats > stakes.len() {
            return Err(Fault::Parameters);
        }
        Ok(Self { min_seats, stakes })
    }

    /// Whether the unique seat set `seats` satisfies both the seat-count floor and (when staked) strict `> 2/3` stake.
    pub fn satisfied(&self, seats: &[u16]) -> bool {
        let unique: BTreeSet<u16> = seats.iter().copied().collect();
        if unique.len() < self.min_seats {
            return false;
        }
        if self.stakes.is_empty() {
            return true;
        }
        let mut total = 0u128;
        for &s in &self.stakes {
            total = total.saturating_add(u128::from(s));
        }
        let mut active = 0u128;
        for s in unique {
            let Some(&w) = self.stakes.get(usize::from(s)) else { return false; };
            active = active.saturating_add(u128::from(w));
        }
        active.saturating_mul(3) > total.saturating_mul(2)
    }
}

/// Deterministic public verdict of a sealed `Relay` complaint between `(dealer, recipient)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DisputeVerdict {
    /// Dealer answered once sealed to recipient's committed `FLOWREG1` key and recipient did not escalate (zero share leakage).
    ResolvedSealed { dealer: u16, recipient: u16 },
    /// External verifier deterministically attributed deviation to `dealer` (excluded from `Qual`).
    DealerDeviated { dealer: u16, recipient: u16 },
    /// External verifier proved `dealer`'s sealed `Relay` deterministically encrypts a valid share to `recipient`'s `FLOWREG1` key (`recipient` lied).
    RecipientDeviated { dealer: u16, recipient: u16 },
}

/// Deterministically activated qualified dealer set `Qual` (`|dealers| >= N - f`, `> 2/3` stake) and dispute outcomes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumQual {
    pub dealers: Vec<u16>,
    pub verdicts: Vec<DisputeVerdict>,
    pub excluded_dealers: Vec<u16>,
    pub convicted_recipients: Vec<u16>,
}

/// Outcome of admitting one signed post onto a [`PublicBoard`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoardEvent {
    Deal(u16),
    Complaint { dealer: u16, recipient: u16 },
    RelayAnswer { dealer: u16, recipient: u16 },
    Escalation { dealer: u16, recipient: u16 },
    Witness { dealer: u16, recipient: u16 },
    Receipt(u16),
    Duplicate,
    DealerExcluded(u16),
    RecipientExcluded(u16),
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
    /// True for non-interactive subset-activating public-board dealing (`>= N - f` / `> 2/3` stake):
    /// every dealer contributes Shamir slot pads when `N > 10`, and reshares accept `>= t_old` candidate dealers.
    subset_mode: bool,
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
        Self::build(instance, attempt, first, slots, threshold, members, reshare, false)
    }

    /// Configure a fault-tolerant subset-activating public-board ceremony (`>= N - f` / `> 2/3` stake).
    /// For a reshare, `reshare.1` may list any candidate pool of `>= old.threshold` old seats (up to all `old_N`),
    /// so up to `old_N - old.threshold` offline or Byzantine old dealers never stall epoch rotation.
    pub fn new_subset(instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        members: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>) -> Result<Self, Fault> {
        let n = members.len();
        if !(1..=MAX_SEATS).contains(&n)
            || members.iter().map(|m| m.identity).collect::<BTreeSet<_>>().len() != n
            || members.iter().map(|m| &m.transport).collect::<BTreeSet<_>>().len() != n {
            return Err(Fault::Parameters);
        }
        Self::build(instance, attempt, first, slots, threshold, members, reshare, true)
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
        Self::new_seated_mode(instance, attempt, first, slots, threshold, seating, operators, reshare, false)
    }

    /// Stake-weighted subset-activating public-board ceremony (`>= N - f` / `> 2/3` stake).
    pub fn new_seated_subset(
        instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        seating: &[u32], operators: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>,
    ) -> Result<Self, Fault> {
        Self::new_seated_mode(instance, attempt, first, slots, threshold, seating, operators, reshare, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn new_seated_mode(
        instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        seating: &[u32], operators: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>,
        subset_mode: bool,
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
        Self::build(instance, attempt, first, slots, threshold, expanded, reshare, subset_mode)
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        instance: Hash, attempt: Hash, first: u64, slots: u32, threshold: usize,
        members: Vec<Member>, reshare: Option<(&'a Public, Vec<u16>)>,
        subset_mode: bool,
    ) -> Result<Self, Fault> {
        let n = members.len();
        if !(1..=MAX_SEATS).contains(&n) || !(1..=n).contains(&threshold)
            || !(1..=MOST_SLOTS).contains(&slots) || first.checked_add(u64::from(slots)).is_none() {
            return Err(Fault::Parameters);
        }
        let (previous, epoch, parent, dealers) = if let Some((old, ids)) = reshare {
            let valid_len = if subset_mode {
                ids.len() >= old.polynomial.len() && ids.len() <= old.key.num_seats()
            } else {
                ids.len() == old.polynomial.len()
            };
            if old.instance != instance || !valid_len
                || !ids.windows(2).all(|w| w[0] < w[1]) || ids.iter().any(|&i| i as usize >= old.key.num_seats())
                || first != old.checks.first + u64::from(old.checks.slots) { return Err(Fault::Parameters); }
            (Some(old), old.epoch.checked_add(1).ok_or(Fault::Parameters)?, old.digest(), ids)
        } else {
            (None, 0, [0; 32], (0..n as u16).collect())
        };
        let mut roster = Vec::new();
        for m in &members { roster.extend(m.identity); roster.extend_from_slice(&m.transport); }
        let quorum: Vec<_> = dealers.iter().flat_map(|d| d.to_le_bytes()).collect();
        let mode_tag: &[u8] = if subset_mode { b"subset-v1" } else { b"" };
        let id = hash(b"plan", &[&instance, &epoch.to_le_bytes(), &attempt, &parent, &first.to_le_bytes(),
            &slots.to_le_bytes(), &(threshold as u16).to_le_bytes(), &roster, &quorum, mode_tag]);
        let matrix = previous.map_or_else(|| hash(b"matrix", &[&id]), |p| p.key.matrix_seed);
        let use_prss = n <= 10;
        let needs_verify_share = !use_prss || previous.is_some_and(|old| old.key.num_seats() > 10);
        let sets = if use_prss { enumerate_combinations(n, threshold - 1) } else { Vec::new() };
        Ok(Self { instance, epoch, first, slots, threshold, members, dealers, previous, matrix, id, use_prss, needs_verify_share, subset_mode, sets })
    }

    pub fn id(&self) -> Hash { self.id }
    pub fn dealers(&self) -> &[u16] { &self.dealers }
    pub fn recipients(&self) -> usize { self.members.len() }
    pub fn threshold(&self) -> usize { self.threshold }
    pub fn is_subset_mode(&self) -> bool { self.subset_mode }
    pub fn frame_limit(&self) -> usize { max_frame(self.recipients(), self.threshold, self.slots) }

    fn deals_pads(&self, dealer: u16) -> bool {
        if self.use_prss {
            return false;
        }
        self.subset_mode || self.previous.is_some() || usize::from(dealer) < self.threshold
    }

    /// True when deals carry per-recipient 32-byte Shamir slot-pad commitments in their public header
    /// so `Relay` dispute verification (`verify_relay_answer` / `resolve_dispute`) authenticates the
    /// exact pad column delivered to each recipient.
    fn has_pad_commits(&self, dealer: u16) -> bool {
        self.subset_mode && !self.use_prss && self.deals_pads(dealer)
    }

    fn pad_commit(&self, dealer: u16, recipient: u16, pad_bytes: &[u8]) -> Hash {
        hash(b"pad-commit", &[&self.id, &dealer.to_le_bytes(), &recipient.to_le_bytes(), pad_bytes])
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
        if self.subset_mode {
            return self.reshare_subset(old, entropy);
        }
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

    /// Non-interactive subset-activating reshare (`FLOWRS02`): shares `old.s_shamir_ntt` UNWEIGHTED
    /// under constant commitment `P_old(d)`, so any `old.threshold` valid unrefuted old dealers
    /// deterministically form `Qual` at cutoff and recipients apply Lagrange weights `lambda_d(Qual)`.
    pub fn reshare_subset(&self, old: &FlowSeatSecret, entropy: Hash) -> Result<Vec<u8>, Fault> {
        if !self.subset_mode { return Err(Fault::Parameters); }
        let parent = self.previous.ok_or(Fault::Parameters)?;
        let d = old.seat;
        if !old.is_of(&parent.key) || !self.dealers.contains(&d) { return Err(Fault::LocalKey); }
        let seed = Zeroizing::new(hash(b"refresh-subset", &[&entropy, &self.id, &d.to_le_bytes(), &old.signing_secret]));
        let mut constant = evaluate(&parent.polynomial, d);
        let s = old.s_shamir_ntt.clone();
        let mut product = apply(&self.matrix, &s);
        for (e, a) in constant.iter_mut().zip(product.iter()) { *e = crt_poly_sub(e, a); }
        wipe(&mut product[..]);
        let (higher, mut shares, mut noise) = SeatDeltaAnnouncement::share_constant(
            &self.matrix, *seed, d, self.recipients(), self.threshold, 1, self.dealer_key(d), &s, &constant);
        wipe(&mut constant[..]);
        let result = self.seal(d, header(SUBSET_RESHARE, self.id, d), &SigningKey::from_bytes(&old.signing_secret),
            &seed, &higher, &shares, &noise);
        for x in &mut shares { wipe(x); }
        for x in &mut noise { wipe(&mut x[..]); }
        result
    }

    fn build_column_body(
        &self,
        dealer: u16,
        recipient: usize,
        seed: &Hash,
        share: &[CrtPoly; FLOW_RANK],
        noise: &Rows,
    ) -> Zeroizing<Vec<u8>> {
        let mut body = Zeroizing::new(Vec::with_capacity(self.body_size(dealer, recipient)));
        write_rows(&mut body, share);
        write_rows(&mut body, &noise[..]);
        if self.use_prss {
            for (k, set) in self.sets.iter().enumerate() {
                if !set.contains(&recipient) {
                    let contrib = Zeroizing::new(hash(b"subset", &[seed, &(k as u16).to_le_bytes()]));
                    body.extend_from_slice(&contrib[..]);
                }
            }
        } else if self.deals_pads(dealer) {
            let pad_seed = Zeroizing::new(hash(b"shamir-pads", &[seed, &dealer.to_le_bytes()]));
            let (mut base_seeds, mut ext_evals) = deal_dealer_slot_pads_ext(
                &pad_seed, self.first, self.slots, 2, self.recipients(), self.threshold,
            );
            let base_len = self.threshold - 1;
            if recipient < base_len {
                body.extend_from_slice(&base_seeds[recipient]);
            } else {
                write_rows(&mut body, &ext_evals[recipient - base_len]);
            }
            for s in &mut base_seeds { s.zeroize(); }
            for row in &mut ext_evals { wipe(row); }
        }
        body
    }

    fn fresh_column_for(&self, dealer: u16, op: &Operator, recipient: u16) -> Result<(Zeroizing<Hash>, Zeroizing<Vec<u8>>), Fault> {
        if self.previous.is_some() || usize::from(recipient) >= self.recipients() { return Err(Fault::Parameters); }
        self.check_member(dealer, op)?;
        let seed = Zeroizing::new(hash(b"fresh", &[&op.seed[..], &self.id, &dealer.to_le_bytes()]));
        let deal = SeatDeltaAnnouncement::deal_entering_seat(
            &self.matrix, *seed, dealer, self.recipients(), self.threshold, 1)?;
        let i = usize::from(recipient);
        let body = self.build_column_body(dealer, i, &seed, &deal.announcement.backup_evals_ntt[i], &deal.backup_noise_evals_ntt[i]);
        Ok((seed, body))
    }

    fn reshare_column_for(&self, old: &FlowSeatSecret, entropy: Hash, recipient: u16) -> Result<(Zeroizing<Hash>, Zeroizing<Vec<u8>>), Fault> {
        let parent = self.previous.ok_or(Fault::Parameters)?;
        let d = old.seat;
        if !old.is_of(&parent.key) || !self.dealers.contains(&d) || usize::from(recipient) >= self.recipients() {
            return Err(Fault::LocalKey);
        }
        let seed = Zeroizing::new(hash(
            if self.subset_mode { b"refresh-subset" } else { b"refresh" },
            &[&entropy, &self.id, &d.to_le_bytes(), &old.signing_secret],
        ));
        let mut constant = if self.subset_mode { evaluate(&parent.polynomial, d) } else { self.old_constant(parent, d) };
        let mut s = old.s_shamir_ntt.clone();
        if !self.subset_mode { scale(&mut s[..], self.weight(d)); }
        let mut product = apply(&self.matrix, &s);
        for (e, a) in constant.iter_mut().zip(product.iter()) { *e = crt_poly_sub(e, a); }
        wipe(&mut product[..]);
        let (_, mut shares, mut noise) = SeatDeltaAnnouncement::share_constant(
            &self.matrix, *seed, d, self.recipients(), self.threshold, 1, self.dealer_key(d), &s, &constant);
        wipe(&mut s[..]);
        wipe(&mut constant[..]);
        let i = usize::from(recipient);
        let body = self.build_column_body(d, i, &seed, &shares[i], &noise[i]);
        for x in &mut shares { wipe(x); }
        for x in &mut noise { wipe(&mut x[..]); }
        Ok((seed, body))
    }

    fn parse_deal<'w>(&self, wire: &'w [u8]) -> Result<Verified<'w>, Fault> {
        let want_tag = if self.subset_mode && self.previous.is_some() { SUBSET_RESHARE } else { DEAL };
        if wire.len() > MAX_FRAME || wire.len() < 42 + 64 || &wire[..8] != want_tag {
            return Err(Fault::Malformed);
        }
        let d = u16::from_le_bytes([wire[8], wire[9]]);
        if !self.dealers.contains(&d) {
            return Err(Fault::Unauthenticated);
        }
        let packet = &authentic(&self.dealer_key(d), wire)?[10..];
        if packet[..32] != self.id {
            return Err(Fault::WrongRound);
        }
        let mut b = &packet[32..];
        let polynomial = self.commitments(d, &mut b).map_err(|_| Fault::Commitment(d))?;
        let seeds = (0..self.sets.len()).map(|_| take(&mut b)).collect::<Result<Vec<Hash>, _>>()
            .map_err(|_| Fault::Commitment(d))?;
        let pad_commits = if self.has_pad_commits(d) {
            (0..self.recipients()).map(|_| take(&mut b)).collect::<Result<Vec<Hash>, _>>()
                .map_err(|_| Fault::Commitment(d))?
        } else {
            Vec::new()
        };
        let mut public = header(want_tag, self.id, d);
        public.extend_from_slice(&packet[32..packet.len() - b.len()]);
        let context = hash(b"commitments", &[&public]);
        let mut boxes = Vec::with_capacity(self.recipients());
        for i in 0..self.recipients() {
            let (part, rest) = b.split_at_checked(CT + self.body_size(d, i) + 16).ok_or(Fault::Commitment(d))?;
            boxes.push(part);
            b = rest;
        }
        if !b.is_empty() {
            return Err(Fault::Commitment(d));
        }
        let digest = hash(b"packet", &[&d.to_le_bytes(), packet]);
        Ok(Verified { dealer: d, polynomial, seeds, pad_commits, context, boxes, relay_boxes: std::collections::BTreeMap::new(), digest })
    }

    /// Parse a deal packet and return its canonical transcript digest (for filing a [`Self::complain`] message).
    pub fn deal_digest(&self, deal_wire: &[u8]) -> Result<Hash, Fault> {
        Ok(self.parse_deal(deal_wire)?.digest)
    }

    /// Recipient `recipient` posts a signed opening complaint (`FLOWCMP1`) against `dealer`'s deal `deal_digest`.
    pub fn complain(&self, recipient: u16, op: &Operator, dealer: u16, deal_digest: Hash) -> Result<Vec<u8>, Fault> {
        self.check_member(recipient, op)?;
        if !self.dealers.contains(&dealer) { return Err(Fault::Parameters); }
        let mut out = header(COMPLAINT, self.id, recipient);
        out.extend(dealer.to_le_bytes());
        out.extend(deal_digest);
        sign(&op.identity, &mut out);
        Ok(out)
    }

    /// Dealer `dealer` (fresh keygen) answers a complaint ONCE sealed to `recipient`'s committed `FLOWREG1` ML-KEM-768 public key (`FLOWANS1`).
    pub fn answer_complaint(&self, dealer: u16, op: &Operator, recipient: u16, deal_wire: &[u8]) -> Result<Vec<u8>, Fault> {
        let verified = self.parse_deal(deal_wire)?;
        if verified.dealer != dealer { return Err(Fault::LocalKey); }
        let (seed, body) = self.fresh_column_for(dealer, op, recipient)?;
        self.seal_relay_answer(dealer, &op.identity, recipient, verified.digest, &seed, &body)
    }

    /// Old dealer `old` (reshare) answers a complaint ONCE sealed to `recipient`'s committed `FLOWREG1` ML-KEM-768 public key (`FLOWANS1`).
    pub fn answer_reshare_complaint(&self, old: &FlowSeatSecret, entropy: Hash, recipient: u16, deal_wire: &[u8]) -> Result<Vec<u8>, Fault> {
        let verified = self.parse_deal(deal_wire)?;
        if verified.dealer != old.seat { return Err(Fault::LocalKey); }
        let (seed, body) = self.reshare_column_for(old, entropy, recipient)?;
        self.seal_relay_answer(old.seat, &SigningKey::from_bytes(&old.signing_secret), recipient, verified.digest, &seed, &body)
    }

    fn relay_aad(&self, deal_digest: &Hash, dealer: u16, recipient: u16) -> Hash {
        hash(b"relay-answer", &[&self.id, deal_digest, &dealer.to_le_bytes(), &recipient.to_le_bytes()])
    }

    fn seal_relay_answer(
        &self,
        dealer: u16,
        signer: &SigningKey,
        recipient: u16,
        deal_digest: Hash,
        seed: &Hash,
        plaintext: &[u8],
    ) -> Result<Vec<u8>, Fault> {
        let m = self.members.get(usize::from(recipient)).ok_or(Fault::Parameters)?;
        if plaintext.len() != self.body_size(dealer, usize::from(recipient)) {
            return Err(Fault::Parameters);
        }
        let aad = self.relay_aad(&deal_digest, dealer, recipient);
        let coins = Zeroizing::new(hash(b"relay-coins", &[seed, &aad, plaintext]));
        let (enc, shared) = kem::encapsulate(&kem::MlKem768PublicKey::from(m.transport), *coins);
        let key = Zeroizing::new(hash(b"key", &[&Zeroizing::new(shared)[..], &aad]));
        let mut body = Zeroizing::new(plaintext.to_vec());
        let tag = ChaCha20Poly1305::new((&*key).into())
            .encrypt_in_place_detached(&Nonce::default(), &aad, &mut body)
            .map_err(|_| Fault::LocalKey)?;
        let mut out = header(RELAY_ANSWER, self.id, dealer);
        out.extend(recipient.to_le_bytes());
        out.extend(deal_digest);
        out.extend_from_slice(enc.as_ref());
        out.extend_from_slice(&body);
        out.extend_from_slice(&tag);
        sign(signer, &mut out);
        Ok(out)
    }

    fn parse_relay_answer<'w>(&self, wire: &'w [u8]) -> Result<(u16, u16, Hash, &'w [u8], Hash), Fault> {
        if wire.len() > MAX_FRAME || wire.len() < 42 + 34 + CT + 16 + 64 || &wire[..8] != RELAY_ANSWER {
            return Err(Fault::Malformed);
        }
        let dealer = u16::from_le_bytes([wire[8], wire[9]]);
        if !self.dealers.contains(&dealer) { return Err(Fault::Unauthenticated); }
        let packet = &authentic(&self.dealer_key(dealer), wire)?[10..];
        if packet[..32] != self.id { return Err(Fault::WrongRound); }
        let recipient = u16::from_le_bytes([packet[32], packet[33]]);
        if usize::from(recipient) >= self.recipients() { return Err(Fault::Malformed); }
        let deal_digest: Hash = packet[34..66].try_into().map_err(|_| Fault::Malformed)?;
        let sealed_box = &packet[66..];
        if sealed_box.len() != CT + self.body_size(dealer, usize::from(recipient)) + 16 {
            return Err(Fault::Malformed);
        }
        let answer_digest = hash(b"relay-packet", &[&dealer.to_le_bytes(), packet]);
        Ok((dealer, recipient, deal_digest, sealed_box, answer_digest))
    }

    /// Recipient `recipient` privately opens and verifies `dealer`'s sealed `Relay` answer (`FLOWANS1`).
    /// Returns `Ok(true)` if the answer opens to a valid share/noise/PRSS/pad column matching `deal_wire`.
    pub fn verify_relay_answer(&self, recipient: u16, op: &Operator, deal_wire: &[u8], answer_wire: &[u8]) -> Result<bool, Fault> {
        self.check_member(recipient, op)?;
        let deal = self.parse_deal(deal_wire)?;
        let Ok((dealer, to, deal_digest, sealed_box, _)) = self.parse_relay_answer(answer_wire) else {
            return Ok(false);
        };
        if dealer != deal.dealer || to != recipient || deal_digest != deal.digest {
            return Ok(false);
        }
        let aad = self.relay_aad(&deal_digest, dealer, recipient);
        let (c, rest) = sealed_box.split_at(CT);
        let Ok(c) = kem::MlKem768Ciphertext::try_from(c) else { return Ok(false); };
        let shared = Zeroizing::new(kem::decapsulate(op.keys.private_key(), &c));
        let key = Zeroizing::new(hash(b"key", &[&shared[..], &aad]));
        let (encrypted, tag) = rest.split_at(self.body_size(dealer, usize::from(recipient)));
        let mut body = Zeroizing::new(encrypted.to_vec());
        if ChaCha20Poly1305::new((&*key).into())
            .decrypt_in_place_detached(&Nonce::default(), &aad, &mut body, tag.into())
            .is_err()
        {
            return Ok(false);
        }
        Ok(self.verify_plaintext_column(&deal, recipient, &body))
    }

    /// Recipient `recipient` posts a signed dispute escalation (`FLOWESC1`) asserting `answer_wire` failed opening or VSS checks.
    pub fn escalate_complaint(&self, recipient: u16, op: &Operator, dealer: u16, answer_wire: &[u8]) -> Result<Vec<u8>, Fault> {
        self.check_member(recipient, op)?;
        let (ans_dealer, ans_recipient, _, _, answer_digest) = self.parse_relay_answer(answer_wire)?;
        if ans_dealer != dealer || ans_recipient != recipient {
            return Err(Fault::Parameters);
        }
        let mut out = header(ESCALATION, self.id, recipient);
        out.extend(dealer.to_le_bytes());
        out.extend(answer_digest);
        sign(&op.identity, &mut out);
        Ok(out)
    }

    /// Fresh dealer publishes its deterministic `(enc_coins, plaintext_body)` opening proof (`FLOWWIT1`) in response to a false escalation.
    pub fn opening_witness(&self, dealer: u16, op: &Operator, recipient: u16, deal_wire: &[u8], answer_wire: &[u8]) -> Result<Vec<u8>, Fault> {
        let verified = self.parse_deal(deal_wire)?;
        let (ans_dealer, ans_recipient, ans_deal_digest, _, answer_digest) = self.parse_relay_answer(answer_wire)?;
        if verified.dealer != dealer || ans_dealer != dealer || ans_recipient != recipient || ans_deal_digest != verified.digest {
            return Err(Fault::LocalKey);
        }
        let (seed, body) = self.fresh_column_for(dealer, op, recipient)?;
        self.encode_opening_witness(dealer, &op.identity, recipient, verified.digest, answer_digest, &seed, &body)
    }

    /// Old dealer publishes its deterministic `(enc_coins, plaintext_body)` opening proof (`FLOWWIT1`) in response to a false escalation.
    pub fn reshare_opening_witness(&self, old: &FlowSeatSecret, entropy: Hash, recipient: u16, deal_wire: &[u8], answer_wire: &[u8]) -> Result<Vec<u8>, Fault> {
        let verified = self.parse_deal(deal_wire)?;
        let (ans_dealer, ans_recipient, ans_deal_digest, _, answer_digest) = self.parse_relay_answer(answer_wire)?;
        if verified.dealer != old.seat || ans_dealer != old.seat || ans_recipient != recipient || ans_deal_digest != verified.digest {
            return Err(Fault::LocalKey);
        }
        let (seed, body) = self.reshare_column_for(old, entropy, recipient)?;
        self.encode_opening_witness(old.seat, &SigningKey::from_bytes(&old.signing_secret), recipient, verified.digest, answer_digest, &seed, &body)
    }

    #[allow(clippy::too_many_arguments)]
    fn encode_opening_witness(
        &self,
        dealer: u16,
        signer: &SigningKey,
        recipient: u16,
        deal_digest: Hash,
        answer_digest: Hash,
        seed: &Hash,
        plaintext: &[u8],
    ) -> Result<Vec<u8>, Fault> {
        let aad = self.relay_aad(&deal_digest, dealer, recipient);
        let coins = Zeroizing::new(hash(b"relay-coins", &[seed, &aad, plaintext]));
        let mut out = header(WITNESS, self.id, dealer);
        out.extend(recipient.to_le_bytes());
        out.extend(answer_digest);
        out.extend(&coins[..]);
        out.extend_from_slice(plaintext);
        sign(signer, &mut out);
        Ok(out)
    }

    fn verify_plaintext_column(&self, deal: &Verified, seat: u16, plaintext: &[u8]) -> bool {
        let i = usize::from(seat);
        if plaintext.len() != self.body_size(deal.dealer, i) {
            return false;
        }
        let mut b = plaintext;
        let Ok(mut share) = rows(&mut b) else { return false; };
        let Ok(mut noise) = rows(&mut b) else {
            wipe(&mut share[..]);
            return false;
        };
        let ok = self.check_evaluation_for_deal(deal, seat, &share, &noise);
        wipe(&mut share[..]);
        wipe(&mut noise[..]);
        if !ok {
            return false;
        }
        if self.use_prss {
            for (k, set) in self.sets.iter().enumerate() {
                if set.contains(&i) { continue; }
                let Ok(contribution) = take::<32>(&mut b) else { return false; };
                if hash(b"commit", &[&contribution[..]]) != deal.seeds[k] {
                    return false;
                }
            }
        } else if self.deals_pads(deal.dealer) {
            let pad_slice = b;
            let base_len = self.threshold - 1;
            if i < base_len {
                if take::<32>(&mut b).is_err() { return false; }
            } else {
                for _ in 0..(self.slots as usize + 2) {
                    if poly_from_bytes(&mut b).is_err() { return false; }
                }
            }
            if !b.is_empty() {
                return false;
            }
            if self.has_pad_commits(deal.dealer) {
                let Some(&want) = deal.pad_commits.get(i) else { return false; };
                if self.pad_commit(deal.dealer, seat, pad_slice) != want {
                    return false;
                }
            }
        }
        b.is_empty()
    }

    fn check_evaluation_for_deal(&self, deal: &Verified, seat: u16, share: &[CrtPoly; FLOW_RANK], noise: &Rows) -> bool {
        let mut product = apply(&self.matrix, share);
        let want = evaluate(&deal.polynomial, seat);
        let matches = product.iter().zip(noise.iter()).zip(want.iter()).all(|((a, e), b)| crt_poly_add(a, e) == *b);
        wipe(&mut product[..]);
        if !matches { return false; }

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
            let (den, base) = if let Some(old) = self.previous {
                let d = deal.dealer;
                let h_old = higher(d, old.polynomial.len())?;
                let inner = (FLOW_SHORT_BOUND as u128).checked_add(h_old)?;
                if self.subset_mode {
                    let scaled = (old.key.num_seats() as u128).checked_mul(inner)?;
                    (1u64, scaled)
                } else {
                    let mut num = 1u128;
                    let mut den = 1u64;
                    for &j in &self.dealers {
                        if d != j {
                            num = num.checked_mul(u128::from(j) + 1)?;
                            den = den.checked_mul(u64::from(d.abs_diff(j)))?;
                        }
                    }
                    let scaled = num.checked_mul(old.key.num_seats() as u128)?.checked_mul(inner)?;
                    (den, scaled)
                }
            } else {
                (1u64, FLOW_SHORT_BOUND as u128)
            };
            let h_new = higher(seat, self.threshold)?;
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
        self.needs_verify_share
    }

    /// External verifier (holds ZERO secrets!) deterministically resolves a signed opening complaint
    /// between `(dealer, recipient)`, proving which party deviated.
    pub fn resolve_dispute(
        &self,
        deal_wire: &[u8],
        complaint_wire: &[u8],
        answer_wire: Option<&[u8]>,
        escalation_wire: Option<&[u8]>,
        witness_wire: Option<&[u8]>,
    ) -> Result<DisputeVerdict, Fault> {
        let deal = self.parse_deal(deal_wire)?;
        if complaint_wire.len() != 8 + 2 + 32 + 2 + 32 + 64 || &complaint_wire[..8] != COMPLAINT {
            return Err(Fault::Malformed);
        }
        let recipient = u16::from_le_bytes([complaint_wire[8], complaint_wire[9]]);
        let member = self.members.get(usize::from(recipient)).ok_or(Fault::Unauthenticated)?;
        let c_pkt = &authentic(&member.identity, complaint_wire)?[10..];
        if c_pkt[..32] != self.id { return Err(Fault::WrongRound); }
        let dealer = u16::from_le_bytes([c_pkt[32], c_pkt[33]]);
        let c_digest: Hash = c_pkt[34..66].try_into().map_err(|_| Fault::Malformed)?;
        if dealer != deal.dealer || c_digest != deal.digest {
            return Err(Fault::Parameters);
        }

        // Step 1: Did dealer post a valid sealed RelayAnswer?
        let Some(ans_wire) = answer_wire else {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        };
        let Ok((ans_d, ans_r, ans_dd, sealed_box, answer_digest)) = self.parse_relay_answer(ans_wire) else {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        };
        if ans_d != dealer || ans_r != recipient || ans_dd != deal.digest {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        }

        // Step 2: Did recipient escalate after inspecting the sealed RelayAnswer?
        let Some(esc_wire) = escalation_wire else {
            return Ok(DisputeVerdict::ResolvedSealed { dealer, recipient });
        };
        if esc_wire.len() != 8 + 2 + 32 + 2 + 32 + 64 || &esc_wire[..8] != ESCALATION {
            return Err(Fault::Malformed);
        }
        let esc_r = u16::from_le_bytes([esc_wire[8], esc_wire[9]]);
        if esc_r != recipient { return Err(Fault::Unauthenticated); }
        let esc_pkt = &authentic(&member.identity, esc_wire)?[10..];
        if esc_pkt[..32] != self.id { return Err(Fault::WrongRound); }
        let esc_d = u16::from_le_bytes([esc_pkt[32], esc_pkt[33]]);
        let esc_ad: Hash = esc_pkt[34..66].try_into().map_err(|_| Fault::Malformed)?;
        if esc_d != dealer || esc_ad != answer_digest {
            return Err(Fault::Parameters);
        }

        // Step 3: Verify dealer's deterministic ML-KEM-768 + AEAD + VSS OpeningWitness against FLOWREG1 key.
        let Some(wit_wire) = witness_wire else {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        };
        let want_body = self.body_size(dealer, usize::from(recipient));
        if wit_wire.len() != 8 + 2 + 32 + 2 + 32 + 32 + want_body + 64 || &wit_wire[..8] != WITNESS {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        }
        let wit_d = u16::from_le_bytes([wit_wire[8], wit_wire[9]]);
        if wit_d != dealer {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        }
        let Ok(wit_auth) = authentic(&self.dealer_key(dealer), wit_wire) else {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        };
        let wit_pkt = &wit_auth[10..];
        if wit_pkt[..32] != self.id {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        }
        let wit_r = u16::from_le_bytes([wit_pkt[32], wit_pkt[33]]);
        let wit_ad: Hash = wit_pkt[34..66].try_into().expect("32");
        if wit_r != recipient || wit_ad != answer_digest {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        }
        let enc_coins: Hash = wit_pkt[66..98].try_into().expect("32");
        let plaintext = &wit_pkt[98..];

        // Deterministically re-encapsulate to recipient's committed FLOWREG1 ML-KEM-768 public key!
        let aad = self.relay_aad(&deal.digest, dealer, recipient);
        let (re_ct, re_shared) = kem::encapsulate(&kem::MlKem768PublicKey::from(member.transport), enc_coins);
        let re_key = Zeroizing::new(hash(b"key", &[&Zeroizing::new(re_shared)[..], &aad]));
        let mut re_body = Zeroizing::new(plaintext.to_vec());
        let Ok(re_tag) = ChaCha20Poly1305::new((&*re_key).into())
            .encrypt_in_place_detached(&Nonce::default(), &aad, &mut re_body)
        else {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        };
        let (ans_ct, ans_rest) = sealed_box.split_at(CT);
        let (ans_enc, ans_tag) = ans_rest.split_at(want_body);
        if re_ct.as_ref() != ans_ct || re_body.as_slice() != ans_enc || re_tag.as_slice() != ans_tag {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        }
        if !self.verify_plaintext_column(&deal, recipient, plaintext) {
            return Ok(DisputeVerdict::DealerDeviated { dealer, recipient });
        }
        Ok(DisputeVerdict::RecipientDeviated { dealer, recipient })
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
        let base_len = self.threshold - 1;
        if self.has_pad_commits(dealer)
            && let Some((base_seeds, ext_evals)) = &shamir_pads
        {
            for i in 0..self.recipients() {
                let commit = if i < base_len {
                    self.pad_commit(dealer, i as u16, &base_seeds[i])
                } else {
                    let mut pad_buf = Zeroizing::new(Vec::with_capacity((self.slots as usize + 2) * POLY));
                    write_rows(&mut pad_buf, &ext_evals[i - base_len]);
                    self.pad_commit(dealer, i as u16, &pad_buf)
                };
                out.extend_from_slice(&commit);
            }
        }
        let context = hash(b"commitments", &[&out]);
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
            if self.subset_mode { evaluate(&old.polynomial, d) } else { self.old_constant(old, d) }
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
            let pad_commits = if self.has_pad_commits(d) {
                (0..self.recipients()).map(|_| take(&mut b)).collect::<Result<Vec<Hash>, _>>()
                    .map_err(|_| Fault::Commitment(d))?
            } else {
                Vec::new()
            };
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
            deals.push(Verified { dealer: d, polynomial, seeds, pad_commits, context, boxes, relay_boxes: std::collections::BTreeMap::new(), digest });
        }
        Ok(Transcript { plan: self, deals, weights: None, id: hash(b"transcript", &[&self.id, &ids]) })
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
    pad_commits: Vec<Hash>,
    context: Hash,
    boxes: Vec<&'a [u8]>,
    /// Optional per-recipient sealed RelayAnswer boxes (`FLOWANS1`) that resolved a complaint.
    relay_boxes: std::collections::BTreeMap<u16, &'a [u8]>,
    digest: Hash,
}

pub struct Transcript<'a> {
    plan: &'a Plan<'a>,
    deals: Vec<Verified<'a>>,
    /// Per-deal Lagrange weights at zero for non-interactive subset resharing (`None` => weight 1).
    weights: Option<Vec<[u64; 2]>>,
    id: Hash,
}

/// Deterministic, permutation-invariant public board collecting Flow ceremony deals, sealed `Relay`
/// complaints/answers/escalations/witnesses, and receipts over gossip or ZODA batch metadata.
/// Activates once `>= N - f` (`> 2/3` stake) valid unrefuted deals and receipts accumulate.
pub struct PublicBoard<'a> {
    plan: &'a Plan<'a>,
    dealer_policy: QuorumPolicy,
    receipt_policy: QuorumPolicy,
    deals: std::collections::BTreeMap<u16, Vec<u8>>,
    excluded_dealers: BTreeSet<u16>,
    /// Keyed by `(dealer, deal_digest, recipient)` so wrong-digest complaints never shadow matching ones.
    complaints: std::collections::BTreeMap<(u16, Hash, u16), Vec<u8>>,
    /// Keyed by `(dealer, recipient)`: two distinct signed answers from a dealer permanently exclude that dealer.
    answers: std::collections::BTreeMap<(u16, u16), Vec<u8>>,
    /// Keyed by `(dealer, answer_digest, recipient)` so malformed/decoy escalations never erase a real escalation.
    escalations: std::collections::BTreeMap<(u16, Hash, u16), Vec<u8>>,
    /// Tracks first observed `answer_digest` per `(dealer, recipient)` to detect recipient escalation equivocation.
    escalation_digests: std::collections::BTreeMap<(u16, u16), Hash>,
    /// Keyed by `(dealer, answer_digest, recipient)`.
    witnesses: std::collections::BTreeMap<(u16, Hash, u16), Vec<u8>>,
    /// Tracks first observed `answer_digest` per `(dealer, recipient)` to detect dealer witness equivocation.
    witness_digests: std::collections::BTreeMap<(u16, u16), Hash>,
    /// Keyed by `(transcript_id, recipient)` so honest recipients recomputing receipts after a `Qual` update are never excluded.
    receipts: std::collections::BTreeMap<(Hash, u16), Vec<u8>>,
    /// Recipients that signed two distinct receipts for the *same* `transcript_id`.
    equivocated_receipts: BTreeSet<(Hash, u16)>,
    /// Recipients convicted of dispute-protocol equivocation (two conflicting signed complaints/escalations).
    convicted_equivocators: BTreeSet<u16>,
    /// Optional frozen pre-receipt `Qual` snapshot established at the dealing cutoff.
    frozen_qual: Option<QuorumQual>,
}

impl<'a> PublicBoard<'a> {
    pub fn new(plan: &'a Plan<'a>, dealer_policy: QuorumPolicy, receipt_policy: QuorumPolicy) -> Result<Self, Fault> {
        if !plan.subset_mode {
            return Err(Fault::Parameters);
        }
        Ok(Self {
            plan,
            dealer_policy,
            receipt_policy,
            deals: std::collections::BTreeMap::new(),
            excluded_dealers: BTreeSet::new(),
            complaints: std::collections::BTreeMap::new(),
            answers: std::collections::BTreeMap::new(),
            escalations: std::collections::BTreeMap::new(),
            escalation_digests: std::collections::BTreeMap::new(),
            witnesses: std::collections::BTreeMap::new(),
            witness_digests: std::collections::BTreeMap::new(),
            receipts: std::collections::BTreeMap::new(),
            equivocated_receipts: BTreeSet::new(),
            convicted_equivocators: BTreeSet::new(),
            frozen_qual: None,
        })
    }

    pub fn plan(&self) -> &'a Plan<'a> { self.plan }
    pub fn deal_bytes(&self, dealer: u16) -> Option<&[u8]> { self.deals.get(&dealer).map(Vec::as_slice) }
    pub fn answer_bytes(&self, dealer: u16, recipient: u16) -> Option<&[u8]> { self.answers.get(&(dealer, recipient)).map(Vec::as_slice) }
    pub fn excluded_dealers(&self) -> &BTreeSet<u16> { &self.excluded_dealers }

    /// Freeze `Qual` at the dealing/dispute cutoff so subsequent late deals do not churn the receipt transcript ID.
    pub fn freeze_qual(&mut self) -> Result<QuorumQual, Fault> {
        if let Some(q) = &self.frozen_qual {
            return Ok(q.clone());
        }
        let q = self.qual()?;
        self.frozen_qual = Some(q.clone());
        Ok(q)
    }

    /// Admit one signed board message (deal, complaint, sealed Relay answer, escalation, opening witness, or receipt).
    /// Permutation-invariant and idempotent on duplicates; equivocators and malformed dealers are excluded rather than aborting.
    pub fn admit(&mut self, wire: &[u8]) -> Result<BoardEvent, Fault> {
        if wire.len() < 10 || wire.len() > MAX_FRAME {
            return Err(Fault::Malformed);
        }
        let tag: &[u8; 8] = wire[..8].try_into().expect("8");
        match tag {
            t if t == DEAL || t == SUBSET_RESHARE => {
                let d = u16::from_le_bytes([wire[8], wire[9]]);
                if !self.plan.dealers.contains(&d) { return Err(Fault::Unauthenticated); }
                let _ = authentic(&self.plan.dealer_key(d), wire)?;
                if self.excluded_dealers.contains(&d) {
                    return Ok(BoardEvent::DealerExcluded(d));
                }
                if let Some(prev) = self.deals.get(&d) {
                    if prev.as_slice() == wire {
                        return Ok(BoardEvent::Duplicate);
                    }
                    // Signed equivocation: permanently exclude dealer without stalling the ceremony.
                    self.deals.remove(&d);
                    self.excluded_dealers.insert(d);
                    return Ok(BoardEvent::DealerExcluded(d));
                }
                match self.plan.parse_deal(wire) {
                    Ok(_) => {
                        self.deals.insert(d, wire.to_vec());
                        Ok(BoardEvent::Deal(d))
                    }
                    Err(Fault::WrongRound) => Err(Fault::WrongRound),
                    Err(_) => {
                        self.excluded_dealers.insert(d);
                        Ok(BoardEvent::DealerExcluded(d))
                    }
                }
            }
            t if t == COMPLAINT => {
                if wire.len() != 8 + 2 + 32 + 2 + 32 + 64 { return Err(Fault::Malformed); }
                let r = u16::from_le_bytes([wire[8], wire[9]]);
                let m = self.plan.members.get(usize::from(r)).ok_or(Fault::Unauthenticated)?;
                let pkt = &authentic(&m.identity, wire)?[10..];
                if pkt[..32] != self.plan.id { return Err(Fault::WrongRound); }
                let d = u16::from_le_bytes([pkt[32], pkt[33]]);
                if !self.plan.dealers.contains(&d) { return Err(Fault::Parameters); }
                let digest: Hash = pkt[34..66].try_into().expect("32");
                let key = (d, digest, r);
                if let Some(prev) = self.complaints.get(&key) {
                    if prev.as_slice() == wire {
                        return Ok(BoardEvent::Duplicate);
                    }
                    self.convicted_equivocators.insert(r);
                    return Ok(BoardEvent::RecipientExcluded(r));
                }
                self.complaints.insert(key, wire.to_vec());
                Ok(BoardEvent::Complaint { dealer: d, recipient: r })
            }
            t if t == RELAY_ANSWER => {
                let (d, r, _, _, _) = self.plan.parse_relay_answer(wire)?;
                if self.excluded_dealers.contains(&d) { return Ok(BoardEvent::DealerExcluded(d)); }
                if let Some(prev) = self.answers.get(&(d, r)) {
                    if prev.as_slice() == wire {
                        return Ok(BoardEvent::Duplicate);
                    }
                    // Dealer answered twice with different bytes -> equivocation -> permanently exclude dealer.
                    self.deals.remove(&d);
                    self.excluded_dealers.insert(d);
                    return Ok(BoardEvent::DealerExcluded(d));
                }
                self.answers.insert((d, r), wire.to_vec());
                Ok(BoardEvent::RelayAnswer { dealer: d, recipient: r })
            }
            t if t == ESCALATION => {
                if wire.len() != 8 + 2 + 32 + 2 + 32 + 64 { return Err(Fault::Malformed); }
                let r = u16::from_le_bytes([wire[8], wire[9]]);
                let m = self.plan.members.get(usize::from(r)).ok_or(Fault::Unauthenticated)?;
                let pkt = &authentic(&m.identity, wire)?[10..];
                if pkt[..32] != self.plan.id { return Err(Fault::WrongRound); }
                let d = u16::from_le_bytes([pkt[32], pkt[33]]);
                if !self.plan.dealers.contains(&d) { return Err(Fault::Parameters); }
                let ans_digest: Hash = pkt[34..66].try_into().expect("32");
                let key = (d, ans_digest, r);
                if let Some(prev) = self.escalations.get(&key) {
                    if prev.as_slice() == wire {
                        return Ok(BoardEvent::Duplicate);
                    }
                    self.convicted_equivocators.insert(r);
                    return Ok(BoardEvent::RecipientExcluded(r));
                }
                // Check if recipient posted a conflicting escalation for a different answer_digest on the same (d, r):
                // record equivocation deterministically WITHOUT erasing the genuine escalation!
                if let Some(&prev_ad) = self.escalation_digests.get(&(d, r)) {
                    if prev_ad != ans_digest {
                        self.convicted_equivocators.insert(r);
                    }
                } else {
                    self.escalation_digests.insert((d, r), ans_digest);
                }
                self.escalations.insert(key, wire.to_vec());
                Ok(BoardEvent::Escalation { dealer: d, recipient: r })
            }
            t if t == WITNESS => {
                if wire.len() < 42 + 66 + 64 { return Err(Fault::Malformed); }
                let d = u16::from_le_bytes([wire[8], wire[9]]);
                if !self.plan.dealers.contains(&d) { return Err(Fault::Unauthenticated); }
                let pkt = &authentic(&self.plan.dealer_key(d), wire)?[10..];
                if pkt[..32] != self.plan.id { return Err(Fault::WrongRound); }
                let r = u16::from_le_bytes([pkt[32], pkt[33]]);
                if usize::from(r) >= self.plan.recipients() { return Err(Fault::Malformed); }
                let want_body = self.plan.body_size(d, usize::from(r));
                if wire.len() != 8 + 2 + 32 + 2 + 32 + 32 + want_body + 64 {
                    return Err(Fault::Malformed);
                }
                if self.excluded_dealers.contains(&d) { return Ok(BoardEvent::DealerExcluded(d)); }
                let ans_digest: Hash = pkt[34..66].try_into().expect("32");
                let key = (d, ans_digest, r);
                if let Some(prev) = self.witnesses.get(&key) {
                    if prev.as_slice() == wire {
                        return Ok(BoardEvent::Duplicate);
                    }
                    self.deals.remove(&d);
                    self.excluded_dealers.insert(d);
                    return Ok(BoardEvent::DealerExcluded(d));
                }
                if let Some(&prev_ad) = self.witness_digests.get(&(d, r)) {
                    if prev_ad != ans_digest {
                        self.deals.remove(&d);
                        self.excluded_dealers.insert(d);
                        return Ok(BoardEvent::DealerExcluded(d));
                    }
                } else {
                    self.witness_digests.insert((d, r), ans_digest);
                }
                self.witnesses.insert(key, wire.to_vec());
                Ok(BoardEvent::Witness { dealer: d, recipient: r })
            }
            t if t == ACK => {
                if wire.len() > MAX_RECEIPT || wire.len() < 42 + 64 { return Err(Fault::Malformed); }
                let r = u16::from_le_bytes([wire[8], wire[9]]);
                let m = self.plan.members.get(usize::from(r)).ok_or(Fault::Unauthenticated)?;
                let auth = authentic(&m.identity, wire)?;
                let transcript_id: Hash = auth[10..42].try_into().expect("32");
                let key = (transcript_id, r);
                if self.equivocated_receipts.contains(&key) {
                    return Ok(BoardEvent::RecipientExcluded(r));
                }
                if let Some(prev) = self.receipts.get(&key) {
                    if prev.as_slice() == wire {
                        return Ok(BoardEvent::Duplicate);
                    }
                    // Signed two distinct receipts for the SAME transcript_id -> equivocation for that transcript.
                    self.receipts.remove(&key);
                    self.equivocated_receipts.insert(key);
                    return Ok(BoardEvent::RecipientExcluded(r));
                }
                self.receipts.insert(key, wire.to_vec());
                Ok(BoardEvent::Receipt(r))
            }
            _ => Err(Fault::Malformed),
        }
    }

    /// Deterministically resolve all complaints (permutation-invariant over the signed post set)
    /// and compute the qualified dealer set `Qual` (`>= N - f` / `> 2/3` stake).
    pub fn qual(&self) -> Result<QuorumQual, Fault> {
        if let Some(frozen) = &self.frozen_qual {
            return Ok(frozen.clone());
        }
        let mut excluded = self.excluded_dealers.clone();
        let mut convicted_recipients = self.convicted_equivocators.clone();
        let mut verdicts = Vec::new();
        for (&d, deal_wire) in &self.deals {
            if excluded.contains(&d) { continue; }
            let Ok(deal_digest) = self.plan.deal_digest(deal_wire) else {
                excluded.insert(d);
                continue;
            };
            for (&(_, _, r), cmp_wire) in self.complaints.range((d, deal_digest, 0)..=(d, deal_digest, u16::MAX)) {
                if excluded.contains(&d) { break; }
                let ans = self.answers.get(&(d, r)).map(Vec::as_slice);
                let ans_digest = ans
                    .and_then(|a| self.plan.parse_relay_answer(a).ok())
                    .filter(|(ad, ar, dd, _, _)| *ad == d && *ar == r && *dd == deal_digest)
                    .map(|(_, _, _, _, digest)| digest);
                let esc = ans_digest.and_then(|ad| self.escalations.get(&(d, ad, r)).map(Vec::as_slice));
                let wit = ans_digest.and_then(|ad| self.witnesses.get(&(d, ad, r)).map(Vec::as_slice));
                match self.plan.resolve_dispute(deal_wire, cmp_wire, ans, esc, wit) {
                    Ok(v @ DisputeVerdict::DealerDeviated { .. }) => {
                        excluded.insert(d);
                        verdicts.push(v);
                    }
                    Ok(v @ DisputeVerdict::RecipientDeviated { .. }) => {
                        convicted_recipients.insert(r);
                        verdicts.push(v);
                    }
                    Ok(v @ DisputeVerdict::ResolvedSealed { .. }) => {
                        verdicts.push(v);
                    }
                    Err(_) => {}
                }
            }
        }
        let mut valid_dealers: Vec<u16> = self.deals.keys().copied().filter(|d| !excluded.contains(d)).collect();
        if let Some(old) = self.plan.previous {
            let need = old.polynomial.len();
            if valid_dealers.len() < need {
                return Err(Fault::InsufficientQuorum { got: valid_dealers.len(), need: need.max(self.dealer_policy.min_seats) });
            }
            if !self.dealer_policy.stakes.is_empty() {
                // Stake-weighted reshare: prioritize highest-stake valid dealers (tie-break ascending seat index)
                // BEFORE selecting the `need = t_old` Lagrange basis, then verify `dealer_policy` AFTER truncation!
                valid_dealers.sort_by_key(|&d| (
                    std::cmp::Reverse(self.dealer_policy.stakes.get(usize::from(d)).copied().unwrap_or(0)),
                    d,
                ));
                valid_dealers.truncate(need);
                valid_dealers.sort_unstable();
            } else {
                valid_dealers.truncate(need);
            }
            if !self.dealer_policy.satisfied(&valid_dealers) {
                return Err(Fault::InsufficientQuorum { got: valid_dealers.len(), need: need.max(self.dealer_policy.min_seats) });
            }
        } else if !self.dealer_policy.satisfied(&valid_dealers) {
            return Err(Fault::InsufficientQuorum { got: valid_dealers.len(), need: self.dealer_policy.min_seats });
        }
        Ok(QuorumQual {
            dealers: valid_dealers,
            verdicts,
            excluded_dealers: excluded.into_iter().collect(),
            convicted_recipients: convicted_recipients.into_iter().collect(),
        })
    }

    /// Build the deterministic `Transcript` for the activated dealer subset `Qual` (substituting any
    /// `ResolvedSealed` `RelayAnswer` boxes so recipients open cleanly without aborting).
    pub fn collect_qual<'b>(&'b self) -> Result<(QuorumQual, Transcript<'b>), Fault>
    where
        'a: 'b,
    {
        let qual = self.qual()?;
        let mut deals = Vec::with_capacity(qual.dealers.len());
        let mut ids = Vec::new();
        for &d in &qual.dealers {
            let wire = self.deals.get(&d).ok_or(Fault::MissingDealer(d))?;
            let mut verified = self.plan.parse_deal(wire)?;
            ids.extend(d.to_le_bytes());
            ids.extend(verified.digest);
            for (&(ad, r), ans_wire) in self.answers.range((d, 0)..=(d, u16::MAX)) {
                if ad != d || !self.complaints.contains_key(&(d, verified.digest, r)) { continue; }
                let (ans_d, ans_r, ans_dd, sealed_box, ans_digest) = self.plan.parse_relay_answer(ans_wire)?;
                if ans_d == d && ans_r == r && ans_dd == verified.digest {
                    verified.relay_boxes.insert(r, sealed_box);
                    ids.extend(r.to_le_bytes());
                    ids.extend(ans_digest);
                }
            }
            deals.push(verified);
        }
        let weights = if self.plan.subset_mode && self.plan.previous.is_some() {
            Some(lagrange_at_zero_crt(&qual.dealers))
        } else {
            None
        };
        let transcript = Transcript {
            plan: self.plan,
            deals,
            weights,
            id: hash(b"transcript-qual", &[&self.plan.id, &ids]),
        };
        Ok((qual, transcript))
    }

    /// Complete subset activation from all admitted deals, dispute resolutions, and `>= N - f` (`> 2/3` stake) receipts
    /// matching the activated `Transcript::id`.
    pub fn finish(&self) -> Result<(Public, QuorumQual, Vec<u16>), Fault> {
        let (qual, transcript) = self.collect_qual()?;
        let receipts: Vec<Vec<u8>> = self
            .receipts
            .range((transcript.id, 0)..=(transcript.id, u16::MAX))
            .filter(|&(&(tid, r), _)| !self.equivocated_receipts.contains(&(tid, r)))
            .map(|(_, wire)| wire.clone())
            .collect();
        let (public, active) = transcript.finish_subset(&receipts, &self.receipt_policy)?;
        Ok((public, qual, active))
    }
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
        for (deal_idx, deal) in self.deals.iter().enumerate() {
            let fault = Fault::Opening { dealer: deal.dealer, recipient: seat, packet: deal.digest };
            let (raw_box, aad) = if let Some(relay_box) = deal.relay_boxes.get(&seat) {
                (*relay_box, plan.relay_aad(&deal.digest, deal.dealer, seat))
            } else {
                (deal.boxes[i], hash(b"column", &[&deal.context, &seat.to_le_bytes()]))
            };
            let (c, rest) = raw_box.split_at(CT);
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
                if let Some(weights) = &self.weights {
                    scale(&mut share[..], weights[deal_idx]);
                }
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
                if plan.has_pad_commits(deal.dealer) {
                    let want = deal.pad_commits.get(i).ok_or(fault)?;
                    if plan.pad_commit(deal.dealer, seat, b) != *want {
                        return Err(fault);
                    }
                }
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
        let (seat_pk, _) = derive_seat_pubkey_and_sign(&secret.signing_secret, None);
        let pop_sig = SigningKey::from_bytes(&secret.signing_secret)
            .sign(&seat_pop_msg(&self.id, seat, &seat_pk, &root))
            .to_bytes();
        let mut receipt = header(ACK, self.id, seat);
        receipt.extend(seat_pk);
        receipt.extend(root);
        receipt.extend(pop_sig);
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
        self.plan.check_evaluation_for_deal(deal, seat, share, noise)
    }

    fn aggregate_polynomial(&self) -> Result<(Polynomial, Box<[CrtPoly; FLOW_RANK]>), Fault> {
        let plan = self.plan;
        let mut polynomial = (0..plan.threshold).map(|_| empty_rows()).collect::<Polynomial>();
        for (deal_idx, deal) in self.deals.iter().enumerate() {
            let w = self.weights.as_ref().map(|ws| ws[deal_idx]);
            for (sum, term) in polynomial.iter_mut().zip(&deal.polynomial) {
                if let Some(k) = w {
                    let mut scaled = term.clone();
                    scale(&mut scaled[..], k);
                    for (x, y) in sum.iter_mut().zip(scaled.iter()) { *x = crt_poly_add(x, y); }
                } else {
                    for (x, y) in sum.iter_mut().zip(term.iter()) { *x = crt_poly_add(x, y); }
                }
            }
        }
        if plan.previous.is_some_and(|old| old.polynomial[0] != polynomial[0]) { return Err(Fault::WrongRound); }
        let mut b_agg = zero_crt_vec();
        b_agg.copy_from_slice(&polynomial[0][..FLOW_RANK]);
        Ok((polynomial, b_agg))
    }

    fn verify_active_shares(
        &self,
        b_agg: &[CrtPoly; FLOW_RANK],
        active: &[u16],
        test_shares: &[CrtPoly],
        pad_checks: &[CrtPoly],
    ) -> Result<(), Fault> {
        let plan = self.plan;
        if !plan.needs_verify_share {
            return Ok(());
        }
        if active.len() < plan.threshold {
            return Err(Fault::InsufficientQuorum { got: active.len(), need: plan.threshold });
        }
        let base = &active[..plan.threshold];
        let check_rs = |vals: &[CrtPoly]| -> Result<(), Fault> {
            for (pos, &extra_seat) in active.iter().enumerate().skip(plan.threshold) {
                let w_at = lagrange_at_point_crt(base, extra_seat);
                for c in 0..FLOW_DEGREE {
                    let (mut exp0, mut exp1) = (0u64, 0u64);
                    for (sh, lw) in vals[..plan.threshold].iter().zip(&w_at) {
                        exp0 = add_mod(exp0, mul_mod(lw[0], sh[c][0], Q0), Q0);
                        exp1 = add_mod(exp1, mul_mod(lw[1], sh[c][1], Q1), Q1);
                    }
                    if [exp0, exp1] != vals[pos][c] {
                        return Err(Fault::Disagreement(extra_seat));
                    }
                }
            }
            Ok(())
        };
        check_rs(test_shares)?;
        if !plan.use_prss {
            // Full-field Schwartz-Zippel RS verification authenticating ALL `slots` real slot pads.
            check_rs(pad_checks)?;
        }
        let lambdas = lagrange_at_zero_crt(base);
        let mut su_plus_pad = [[0u64; 2]; FLOW_DEGREE];
        for (sh, lw) in test_shares[..plan.threshold].iter().zip(&lambdas) {
            for c in 0..FLOW_DEGREE {
                su_plus_pad[c][0] = add_mod(su_plus_pad[c][0], mul_mod(lw[0], sh[c][0], Q0), Q0);
                su_plus_pad[c][1] = add_mod(su_plus_pad[c][1], mul_mod(lw[1], sh[c][1], Q1), Q1);
            }
        }
        let (_, w_test) = verify_ciphertext_parts(&plan.matrix, &self.id, Some(b_agg));
        let rem = crt_poly_sub(&w_test.expect("b_agg supplied"), &su_plus_pad);
        let max_noise = if plan.use_prss { FLOW_MAX_DECRYPT_NOISE } else { PAD_AUDIT_MAX_NOISE };
        if rem.iter().any(|&x| crt_reconstruct_centered(x).abs() > max_noise) {
            return Err(Fault::WrongRound);
        }
        Ok(())
    }

    /// Byzantine-resilient consistent-subset selection over active receipts:
    /// finds the maximal subset of receipts agreeing on a single degree-`(t-1)` polynomial for BOTH
    /// `test_shares` and `pad_checks` AND satisfying `|w_test - P(0)| <= max_noise` and `policy`,
    /// so up to `f` Byzantine recipients posting corrupted verification shares never stall activation.
    fn select_consistent_active_shares(
        &self,
        b_agg: &[CrtPoly; FLOW_RANK],
        active: &[u16],
        test_shares: &[CrtPoly],
        pad_checks: &[CrtPoly],
        policy: &QuorumPolicy,
    ) -> Result<Vec<usize>, Fault> {
        let plan = self.plan;
        let m = active.len();
        let t = plan.threshold;
        if !plan.needs_verify_share {
            return Ok((0..m).collect());
        }
        if m < t {
            return Err(Fault::InsufficientQuorum { got: m, need: policy.min_seats.max(t) });
        }
        let (_, w_test_opt) = verify_ciphertext_parts(&plan.matrix, &self.id, Some(b_agg));
        let w_test = w_test_opt.expect("b_agg supplied");
        let max_noise = if plan.use_prss { FLOW_MAX_DECRYPT_NOISE } else { PAD_AUDIT_MAX_NOISE };

        // Fast path: all `m` receipts agree and pass bounded reconstruction.
        if self.verify_active_shares(b_agg, active, test_shares, pad_checks).is_ok() {
            return Ok((0..m).collect());
        }

        // Expand any candidate `t`-element base index set into all consistent receipts in `0..m`.
        let expand_base = |base_idxs: &[usize]| -> Option<Vec<usize>> {
            let base_seats: Vec<u16> = base_idxs.iter().map(|&idx| active[idx]).collect();
            let lambdas = lagrange_at_zero_crt(&base_seats);
            // O(t) coeff-0 noise prefilter rejects off-polynomial bases with probability > 1 - 2^-10.
            let (mut s0, mut s1) = (0u64, 0u64);
            for (&idx, lw) in base_idxs.iter().zip(&lambdas) {
                s0 = add_mod(s0, mul_mod(lw[0], test_shares[idx][0][0], Q0), Q0);
                s1 = add_mod(s1, mul_mod(lw[1], test_shares[idx][0][1], Q1), Q1);
            }
            let r0 = [sub_mod(w_test[0][0], s0, Q0), sub_mod(w_test[0][1], s1, Q1)];
            if crt_reconstruct_centered(r0).abs() > max_noise {
                return None;
            }
            // Full 256-coeff noise check against w_test.
            for c in 1..FLOW_DEGREE {
                let (mut a0, mut a1) = (0u64, 0u64);
                for (&idx, lw) in base_idxs.iter().zip(&lambdas) {
                    a0 = add_mod(a0, mul_mod(lw[0], test_shares[idx][c][0], Q0), Q0);
                    a1 = add_mod(a1, mul_mod(lw[1], test_shares[idx][c][1], Q1), Q1);
                }
                let rc = [sub_mod(w_test[c][0], a0, Q0), sub_mod(w_test[c][1], a1, Q1)];
                if crt_reconstruct_centered(rc).abs() > max_noise {
                    return None;
                }
            }
            // Collect every seat in `0..m` whose `test_share` (and `pad_check`) lies on this exact degree-(t-1) polynomial.
            let mut good = Vec::with_capacity(m);
            for pos in 0..m {
                if base_idxs.contains(&pos) {
                    good.push(pos);
                    continue;
                }
                let w_at = lagrange_at_point_crt(&base_seats, active[pos]);
                let mut ok = true;
                for c in 0..FLOW_DEGREE {
                    let (mut e0, mut e1) = (0u64, 0u64);
                    for (&b_idx, lw) in base_idxs.iter().zip(&w_at) {
                        e0 = add_mod(e0, mul_mod(lw[0], test_shares[b_idx][c][0], Q0), Q0);
                        e1 = add_mod(e1, mul_mod(lw[1], test_shares[b_idx][c][1], Q1), Q1);
                    }
                    if [e0, e1] != test_shares[pos][c] {
                        ok = false;
                        break;
                    }
                }
                if ok && !plan.use_prss {
                    for c in 0..FLOW_DEGREE {
                        let (mut e0, mut e1) = (0u64, 0u64);
                        for (&b_idx, lw) in base_idxs.iter().zip(&w_at) {
                            e0 = add_mod(e0, mul_mod(lw[0], pad_checks[b_idx][c][0], Q0), Q0);
                            e1 = add_mod(e1, mul_mod(lw[1], pad_checks[b_idx][c][1], Q1), Q1);
                        }
                        if [e0, e1] != pad_checks[pos][c] {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    good.push(pos);
                }
            }
            let good_seats: Vec<u16> = good.iter().map(|&idx| active[idx]).collect();
            if good.len() >= t && policy.satisfied(&good_seats) {
                Some(good)
            } else {
                None
            }
        };

        // Path 2: Deterministic Welch-Berlekamp RS decoding over GF(Q0) for e = 1..=(m - t) / 2.
        let max_wb = m.saturating_sub(t) / 2;
        if max_wb >= 1 {
            let gamma_hash = hash(b"wb-gamma", &[&self.id]);
            let gamma = (u64::from_le_bytes(gamma_hash[..8].try_into().expect("8")) % (Q0 - 1)) + 1;
            let xs: Vec<u64> = active.iter().map(|&s| u64::from(s) + 1).collect();
            let ys: Vec<u64> = test_shares
                .iter()
                .map(|sh| {
                    let mut acc = 0u64;
                    for c in (0..FLOW_DEGREE).rev() {
                        acc = add_mod(mul_mod(acc, gamma, Q0), sh[c][0], Q0);
                    }
                    acc
                })
                .collect();
            for e in 1..=max_wb {
                if let Some(inliers) = welch_berlekamp_inliers_q0(&xs, &ys, t, e)
                    && inliers.len() >= t
                    && let Some(good) = expand_base(&inliers[..t])
                {
                    return Ok(good);
                }
            }
        }

        // Path 3: Exact deterministic drop-enumeration for small-redundancy regimes (m - t < 2e,
        // e.g. m = t + 1 with 1 Byzantine receipt or m = t + 3 with 3 Byzantine receipts).
        let mut drop_buf = Vec::new();
        for drop_k in 1..=(m - t).min(3) {
            if binomial_le(m, drop_k, 4096) {
                drop_buf.clear();
                if let Some(good) = find_base_by_drops(m, t, drop_k, 0, &mut drop_buf, &expand_base) {
                    return Ok(good);
                }
            }
        }

        Err(Fault::InsufficientQuorum { got: 0, need: policy.min_seats.max(t) })
    }

    /// Subset-activating finalization: installs the epoch key once `>= N - f` (`> 2/3` stake)
    /// active recipients have signed valid PoP-bound receipts over `self.id` agreeing on the
    /// degree-`(t-1)` verification shares, without stalling on up to `f` offline or Byzantine seats.
    pub fn finish_subset(&self, receipts: &[Vec<u8>], policy: &QuorumPolicy) -> Result<(Public, Vec<u16>), Fault> {
        let plan = self.plan;
        let n = plan.recipients();
        let expected_len = 160
            + if plan.needs_verify_share { POLY } else { 0 }
            + if !plan.use_prss { POLY } else { 0 };
        let mut seen: std::collections::BTreeMap<u16, &[u8]> = std::collections::BTreeMap::new();
        let mut equivocated = BTreeSet::new();
        for wire in receipts {
            if wire.len() > MAX_RECEIPT || wire.len() < 42 + 64 || &wire[..8] != ACK {
                continue;
            }
            let seat = u16::from_le_bytes([wire[8], wire[9]]);
            let Some(m) = plan.members.get(usize::from(seat)) else { continue; };
            let Ok(auth) = authentic(&m.identity, wire) else { continue; };
            let packet = &auth[10..];
            if packet[..32] != self.id || packet.len() != expected_len {
                continue;
            }
            if equivocated.contains(&seat) {
                continue;
            }
            if let Some(&prev) = seen.get(&seat) {
                if prev != packet {
                    seen.remove(&seat);
                    equivocated.insert(seat);
                }
                continue;
            }
            seen.insert(seat, packet);
        }
        let mut active = Vec::with_capacity(seen.len());
        let mut active_pubkeys: std::collections::BTreeMap<u16, Hash> = std::collections::BTreeMap::new();
        let mut active_roots: std::collections::BTreeMap<u16, Hash> = std::collections::BTreeMap::new();
        let mut used_pks = BTreeSet::new();
        let mut test_shares = Vec::with_capacity(if plan.needs_verify_share { seen.len() } else { 0 });
        let mut pad_checks = Vec::with_capacity(if !plan.use_prss { seen.len() } else { 0 });
        for (i, mut packet) in seen {
            packet = &packet[32..];
            let Ok(public) = take::<32>(&mut packet) else { continue; };
            let Ok(root) = take::<32>(&mut packet) else { continue; };
            let Ok(pop_sig) = take::<64>(&mut packet) else { continue; };
            if root == [0; 32] {
                continue;
            }
            // Verify Proof of Possession bound to `(transcript_id, seat, public, root)` BEFORE `used_pks`
            // so a lower-indexed Byzantine seat copying an honest seat's public key can NEVER displace it.
            let Ok(vk) = VerifyingKey::from_bytes(&public) else { continue; };
            if vk.is_weak()
                || vk.verify_strict(&seat_pop_msg(&self.id, i, &public, &root), &Signature::from_bytes(&pop_sig)).is_err()
                || used_pks.contains(&public)
            {
                continue;
            }
            let ts = if plan.needs_verify_share {
                match poly_from_bytes(&mut packet) {
                    Ok(v) => Some(v),
                    Err(_) => continue,
                }
            } else {
                None
            };
            let pc = if !plan.use_prss {
                match poly_from_bytes(&mut packet) {
                    Ok(v) => Some(v),
                    Err(_) => continue,
                }
            } else {
                None
            };
            used_pks.insert(public);
            active.push(i);
            active_pubkeys.insert(i, public);
            active_roots.insert(i, root);
            if let Some(v) = ts { test_shares.push(v); }
            if let Some(v) = pc { pad_checks.push(v); }
        }
        if active.len() < plan.threshold || !policy.satisfied(&active) {
            return Err(Fault::InsufficientQuorum { got: active.len(), need: policy.min_seats.max(plan.threshold) });
        }
        let (polynomial, b_agg) = self.aggregate_polynomial()?;
        let good_idxs = self.select_consistent_active_shares(&b_agg, &active, &test_shares, &pad_checks, policy)?;
        let good_seats: BTreeSet<u16> = good_idxs.iter().map(|&idx| active[idx]).collect();
        let active: Vec<u16> = good_seats.iter().copied().collect();

        let mut seat_pubkeys = Vec::with_capacity(n);
        let mut keys = Vec::with_capacity(n);
        let mut final_used_pks: BTreeSet<Hash> = active.iter().map(|s| active_pubkeys[s]).collect();
        for i in 0..n as u16 {
            if good_seats.contains(&i) {
                seat_pubkeys.push(active_pubkeys[&i]);
                keys.push(active_roots[&i]);
            } else {
                // Offline or inconsistent seat gets a deterministic unspendable domain-separated placeholder pubkey and zero check root.
                let mut nonce = 0u64;
                let placeholder = loop {
                    let cand = hash(b"offline-seat-pk", &[&self.id, &i.to_le_bytes(), &nonce.to_le_bytes()]);
                    if cand != [0; 32] && final_used_pks.insert(cand) {
                        break cand;
                    }
                    nonce += 1;
                };
                seat_pubkeys.push(placeholder);
                keys.push([0; 32]);
            }
        }
        let key = FlowEpochKey { matrix_seed: plan.matrix, b_agg, threshold_weight: plan.threshold as u64, seat_weights: vec![1; n], seat_pubkeys };
        key.check_shape()?;
        let checks = FlowShareKeys { first: plan.first, slots: plan.slots, keys };
        Ok((Public { instance: plan.instance, epoch: plan.epoch, transcript: self.id, key, checks, polynomial }, active))
    }

    /// No installation until every new operator has signed the same ordered deal transcript.
    pub fn finish(&self, receipts: &[Vec<u8>]) -> Result<Public, Fault> {
        let plan = self.plan;
        let n = plan.recipients();
        let seats = (0..n as u16).collect::<Vec<_>>();
        let packets = ordered(receipts, ACK, self.id, &seats, |i| plan.members[i as usize].identity)?;
        let expected_len = 160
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
            let pop_sig = take::<64>(&mut packet)?;
            let Ok(vk) = VerifyingKey::from_bytes(&public) else { return Err(Fault::Disagreement(i)); };
            if vk.is_weak()
                || root == [0; 32]
                || seat_pubkeys.contains(&public)
                || vk.verify_strict(&seat_pop_msg(&self.id, i, &public, &root), &Signature::from_bytes(&pop_sig)).is_err()
            {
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
        let (polynomial, b_agg) = self.aggregate_polynomial()?;
        self.verify_active_shares(&b_agg, &seats, &test_shares, &pad_checks)?;
        let key = FlowEpochKey { matrix_seed: plan.matrix, b_agg, threshold_weight: plan.threshold as u64, seat_weights: vec![1; n], seat_pubkeys };
        key.check_shape()?;
        let checks = FlowShareKeys { first: plan.first, slots: plan.slots, keys };
        Ok(Public { instance: plan.instance, epoch: plan.epoch, transcript: self.id, key, checks, polynomial })
    }
}

fn seat_pop_msg(transcript: &Hash, seat: u16, public: &Hash, root: &Hash) -> Hash {
    hash(b"seat-pop", &[transcript, &seat.to_le_bytes(), public, root])
}

fn binomial_le(n: usize, k: usize, limit: usize) -> bool {
    if k > n { return false; }
    let k = k.min(n - k);
    let mut num = 1u128;
    for i in 1..=k {
        num = num.saturating_mul((n - k + i) as u128) / (i as u128);
        if num > limit as u128 {
            return false;
        }
    }
    true
}

fn find_base_by_drops<F>(
    m: usize,
    t: usize,
    drop_k: usize,
    start: usize,
    dropped: &mut Vec<usize>,
    expand_base: &F,
) -> Option<Vec<usize>>
where
    F: Fn(&[usize]) -> Option<Vec<usize>>,
{
    if dropped.len() == drop_k {
        let base: Vec<usize> = (0..m).filter(|i| !dropped.contains(i)).take(t).collect();
        return expand_base(&base);
    }
    let need = drop_k - dropped.len();
    for i in start..=(m - need) {
        dropped.push(i);
        if let Some(found) = find_base_by_drops(m, t, drop_k, i + 1, dropped, expand_base) {
            return Some(found);
        }
        dropped.pop();
    }
    None
}

/// Deterministic Welch-Berlekamp Reed-Solomon inlier finder over `GF(Q0)`:
/// solves `Q(x_j) - y_j * E(x_j) = 0` (`deg(Q) < t + e`, `deg(E) <= e`) via Gaussian elimination
/// and returns all indices `j` where `E(x_j) != 0` and `Q(x_j) == y_j * E(x_j)`.
fn welch_berlekamp_inliers_q0(xs: &[u64], ys: &[u64], t: usize, e: usize) -> Option<Vec<usize>> {
    let m = xs.len();
    let q_len = t + e;
    let e_len = e + 1;
    let cols = q_len + e_len;
    if m < t + 2 * e {
        return None;
    }
    let mut mat = vec![vec![0u64; cols]; m];
    for j in 0..m {
        let mut xpow = 1u64;
        for k in 0..q_len {
            mat[j][k] = xpow;
            xpow = mul_mod(xpow, xs[j], Q0);
        }
        let neg_y = neg_mod(ys[j], Q0);
        let mut xpow = 1u64;
        for k in 0..e_len {
            mat[j][q_len + k] = mul_mod(neg_y, xpow, Q0);
            xpow = mul_mod(xpow, xs[j], Q0);
        }
    }
    let mut pivot_cols = Vec::new();
    let mut row = 0usize;
    for col in 0..cols {
        if row >= m { break; }
        let Some(piv) = (row..m).find(|&r| mat[r][col] != 0) else { continue; };
        mat.swap(row, piv);
        let inv = inv_mod_prime(mat[row][col], Q0);
        for c in col..cols {
            mat[row][c] = mul_mod(mat[row][c], inv, Q0);
        }
        for r in 0..m {
            if r == row || mat[r][col] == 0 { continue; }
            let factor = mat[r][col];
            for c in col..cols {
                let prod = mul_mod(factor, mat[row][c], Q0);
                mat[r][c] = sub_mod(mat[r][c], prod, Q0);
            }
        }
        pivot_cols.push((row, col));
        row += 1;
    }
    let pivot_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    // Pick a free column in the E block (preferring highest degree) so E(x) is non-zero.
    let free_col = (q_len..cols).rev().find(|c| !pivot_set.contains(c))?;
    let mut sol = vec![0u64; cols];
    sol[free_col] = 1;
    for &(r, pc) in &pivot_cols {
        sol[pc] = neg_mod(mat[r][free_col], Q0);
    }
    let q_coeffs = &sol[..q_len];
    let e_coeffs = &sol[q_len..];
    if e_coeffs.iter().all(|&c| c == 0) {
        return None;
    }
    let eval_poly = |coeffs: &[u64], x: u64| -> u64 {
        let mut acc = 0u64;
        for &c in coeffs.iter().rev() {
            acc = add_mod(mul_mod(acc, x, Q0), c, Q0);
        }
        acc
    };
    let inliers: Vec<usize> = (0..m)
        .filter(|&j| {
            let ev = eval_poly(e_coeffs, xs[j]);
            ev != 0 && eval_poly(q_coeffs, xs[j]) == mul_mod(ys[j], ev, Q0)
        })
        .collect();
    Some(inliers)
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

    #[test]
    fn twenty_seven_seat_subset_dealing_survives_eight_offline_and_byzantine_operators_and_reshares() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            // N = 27, f = 8, t = 19 (>= N - f):
            // - 5 operators completely offline (22..27: no deal, no receipt)
            // - 1 Byzantine dealer (19) equivocates (posts two different signed deals)
            // - 1 Byzantine dealer (20) posts bad VSS commitment
            // - 1 Byzantine dealer (21) corrupts recipient 0's column & fails sealed Relay complaint resolution
            // -> Remaining 19 honest dealers (0..19) deterministically activate Qual (`|Qual| = 19 >= 27 - 8`),
            //    and 22 online recipients (0..22) activate without waiting on the 5 offline seats!
            let ops = operators(27, 1);
            let plan = Plan::new_subset([0x5A; 32], [1; 32], 10, 3, 19, roster(&ops), None).unwrap();
            let policy = QuorumPolicy::supermajority(27, 8).unwrap();
            let mut board = PublicBoard::new(&plan, policy.clone(), policy.clone()).unwrap();

            // 19 honest deals (0..19) in parallel.
            let plan_ref = &plan;
            let ops_ref = &ops;
            let honest_deals: Vec<Vec<u8>> = std::thread::scope(|s| {
                let hs: Vec<_> = (0..19usize).map(|i| {
                    std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || {
                        plan_ref.deal(i as u16, &ops_ref[i]).unwrap()
                    }).unwrap()
                }).collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            for (i, d) in honest_deals.iter().enumerate() {
                assert_eq!(board.admit(d).unwrap(), BoardEvent::Deal(i as u16));
                assert_eq!(board.admit(d).unwrap(), BoardEvent::Duplicate);
            }

            // Dealer 19 equivocates: first valid deal, then a modified signed deal -> excluded, never aborts!
            let d19_a = plan.deal(19, &ops[19]).unwrap();
            let mut d19_b = d19_a.clone();
            let len19 = d19_b.len();
            d19_b[len19 - 70] ^= 1;
            d19_b.truncate(len19 - 64);
            sign(&ops[19].identity, &mut d19_b);
            assert_eq!(board.admit(&d19_a).unwrap(), BoardEvent::Deal(19));
            assert_eq!(board.admit(&d19_b).unwrap(), BoardEvent::DealerExcluded(19));

            // Dealer 20 posts signed invalid VSS commitment -> excluded!
            let mut d20 = plan.deal(20, &ops[20]).unwrap();
            d20[100] ^= 1;
            let len20 = d20.len();
            d20.truncate(len20 - 64);
            sign(&ops[20].identity, &mut d20);
            assert_eq!(board.admit(&d20).unwrap(), BoardEvent::DealerExcluded(20));

            // Dealer 21 posts deal with corrupted AEAD tag for recipient 0, then fails to answer complaint -> DealerDeviated!
            let mut d21 = plan.deal(21, &ops[21]).unwrap();
            let d21_parsed_before = plan.parse_deal(&d21).unwrap();
            let box0_offset = d21.len() - 64 - (0..27).map(|i| CT + plan.body_size(21, i) + 16).sum::<usize>();
            let _ = d21_parsed_before;
            d21[box0_offset + CT + plan.body_size(21, 0)] ^= 1; // flip AEAD tag byte of recipient 0's box
            let len21 = d21.len();
            d21.truncate(len21 - 64);
            sign(&ops[21].identity, &mut d21);
            assert_eq!(board.admit(&d21).unwrap(), BoardEvent::Deal(21));
            let d21_digest = plan.parse_deal(&d21).unwrap().digest;
            let cmp21 = plan.complain(0, &ops[0], 21, d21_digest).unwrap();
            assert_eq!(board.admit(&cmp21).unwrap(), BoardEvent::Complaint { dealer: 21, recipient: 0 });
            // Dealer 21 posts NO RelayAnswer by cutoff -> excluded deterministically!

            // Activate Qual and verify b_agg == sum_{d in Qual} b_d!
            let (qual, transcript) = board.collect_qual().unwrap();
            assert_eq!(qual.dealers, (0..19u16).collect::<Vec<_>>());
            assert_eq!(qual.excluded_dealers, vec![19, 20, 21]);
            assert_eq!(qual.verdicts, vec![DisputeVerdict::DealerDeviated { dealer: 21, recipient: 0 }]);

            // Only the 22 online recipients (0..22) compute receipts; 5 offline seats (22..27) send NOTHING!
            let pending: Vec<Pending> = std::thread::scope(|s| {
                let tr = &transcript;
                let ws: Vec<_> = (0..22usize).map(|i| {
                    std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || {
                        tr.receive(i as u16, &ops_ref[i]).unwrap()
                    }).unwrap()
                }).collect();
                ws.into_iter().map(|h| h.join().unwrap()).collect()
            });
            drop(transcript);
            for (i, p) in pending.iter().enumerate() {
                assert_eq!(board.admit(p.receipt()).unwrap(), BoardEvent::Receipt(i as u16));
            }
            let (pub_27, qual_done, active_27) = board.finish().unwrap();
            assert_eq!(qual_done.dealers, (0..19u16).collect::<Vec<_>>());
            assert_eq!(active_27, (0..22u16).collect::<Vec<_>>());
            assert_eq!(pub_27.checks().keys[22..27], [[0u8; 32]; 5]);

            let seats_27: Vec<FlowSeatSecret> = pending.into_iter().map(|p| p.activate(&pub_27).unwrap()).collect();

            // Encrypt an order on base venue + Galois-derived venue and clear with 19 of the 22 active seats!
            let venue = [0x5B; 32];
            let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 99, limit_tick: 60 };
            let payee = FlowPayee { money_owner: [5; 32], goods_owner: [6; 32], salt: [7; 24] };
            let note = DrgPool5Note {
                amount: 99, owner_root: [8; 32], asset_id: [9; 32], salt: [10; 24],
                app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1),
            };
            let (ct, _) = encrypt_flow_limit_order(pub_27.key(), venue, spec, 1, note, payee, &[0x21; 32]).unwrap();
            let sum = sum_flow_batch(&[ct]);
            let shares_27: Vec<_> = (3..22).map(|i| {
                let prover = seats_27[i].share_prover(10, 3).unwrap();
                let sh = seats_27[i].partial_decrypt_in_slot(&prover, &sum, 10).unwrap();
                let prf = seats_27[i].prove_share(&prover, &sum, &sh).unwrap();
                assert!(verify_flow_share(pub_27.checks(), &sum, &sh, &prf));
                sh
            }).collect();
            assert_eq!(reconstruct_excess_demand(pub_27.key(), &sum, 10, &shares_27).unwrap().buy_demand_by_tick[60], 99);

            // Non-interactive subset reshare 27 -> 21 (t_old = 19, t_new = 15) with ALL 27 old seats as candidates,
            // 8 old seats offline (only 19 post FLOWRS02!), and 2 of 21 new seats offline!
            let next_ops = operators(21, 90);
            let all_old: Vec<u16> = (0..27).collect();
            let roll = Plan::new_subset([0x5A; 32], [2; 32], 13, 3, 15, roster(&next_ops), Some((&pub_27, all_old))).unwrap();
            let old_policy = QuorumPolicy::supermajority(27, 8).unwrap();
            let new_policy = QuorumPolicy::supermajority(21, 6).unwrap();
            let mut rboard = PublicBoard::new(&roll, old_policy, new_policy).unwrap();
            // Only 19 of the 22 active old seats participate (seats 0, 1, 2 dropped offline too!).
            let roll_ref = &roll;
            let rdeals: Vec<Vec<u8>> = std::thread::scope(|s| {
                let hs: Vec<_> = (3..22usize).map(|idx| {
                    let secret = &seats_27[idx];
                    std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || {
                        roll_ref.reshare_subset(secret, [0x40 + idx as u8; 32]).unwrap()
                    }).unwrap()
                }).collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            for d in &rdeals {
                rboard.admit(d).unwrap();
            }
            let (rqual, rtr) = rboard.collect_qual().unwrap();
            assert_eq!(rqual.dealers, (3..22u16).collect::<Vec<_>>());
            // Only 19 of 21 new seats online (seats 19 and 20 offline!).
            let next_ops_ref = &next_ops;
            let rpending: Vec<Pending> = std::thread::scope(|s| {
                let tr = &rtr;
                let ws: Vec<_> = (0..19usize).map(|i| {
                    std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || {
                        tr.receive(i as u16, &next_ops_ref[i]).unwrap()
                    }).unwrap()
                }).collect();
                ws.into_iter().map(|h| h.join().unwrap()).collect()
            });
            drop(rtr);
            for p in &rpending {
                rboard.admit(p.receipt()).unwrap();
            }
            let (pub_21, _, active_21) = rboard.finish().unwrap();
            assert_eq!(pub_21.key().b_agg, pub_27.key().b_agg, "subset reshare MUST preserve b_agg exactly!");
            assert_eq!(active_21, (0..19u16).collect::<Vec<_>>());
            let seats_21: Vec<FlowSeatSecret> = rpending.into_iter().map(|p| p.activate(&pub_21).unwrap()).collect();
            let shares_21: Vec<_> = (4..19).map(|i| {
                let prover = seats_21[i].share_prover(13, 3).unwrap();
                let sh = seats_21[i].partial_decrypt_in_slot(&prover, &sum, 13).unwrap();
                let prf = seats_21[i].prove_share(&prover, &sum, &sh).unwrap();
                assert!(verify_flow_share(pub_21.checks(), &sum, &sh, &prf));
                sh
            }).collect();
            assert_eq!(reconstruct_excess_demand(pub_21.key(), &sum, 13, &shares_21).unwrap().buy_demand_by_tick[60], 99);
        }).unwrap().join().unwrap();
    }

    #[test]
    fn sealed_relay_complaint_resolution_identifies_deviator_and_blocks_griefing() {
        let ops = operators(4, 30);
        let plan = Plan::new_subset([0x77; 32], [1; 32], 0, 2, 3, roster(&ops), None).unwrap();
        let deals: Vec<Vec<u8>> = (0..4).map(|i| plan.deal(i as u16, &ops[i]).unwrap()).collect();

        // Case 1: Honest dealer 0, honest recipient 1 complains -> dealer 0 answers once sealed to 1's FLOWREG1 key ->
        // recipient 1 verifies privately, no escalation -> ResolvedSealed (zero share leakage!).
        let d0_digest = plan.parse_deal(&deals[0]).unwrap().digest;
        let cmp01 = plan.complain(1, &ops[1], 0, d0_digest).unwrap();
        let ans01 = plan.answer_complaint(0, &ops[0], 1, &deals[0]).unwrap();
        assert!(plan.verify_relay_answer(1, &ops[1], &deals[0], &ans01).unwrap());
        assert_eq!(
            plan.resolve_dispute(&deals[0], &cmp01, Some(&ans01), None, None).unwrap(),
            DisputeVerdict::ResolvedSealed { dealer: 0, recipient: 1 }
        );

        // Case 2: Corrupt recipient 1 tries to grief honest dealer 0 by filing a false Escalation ->
        // dealer 0 publishes deterministic OpeningWitness -> external verifier (zero secrets!) convicts RecipientDeviated(1)
        // and keeps honest dealer 0 inside Qual!
        let esc01 = plan.escalate_complaint(1, &ops[1], 0, &ans01).unwrap();
        let wit01 = plan.opening_witness(0, &ops[0], 1, &deals[0], &ans01).unwrap();
        assert_eq!(
            plan.resolve_dispute(&deals[0], &cmp01, Some(&ans01), Some(&esc01), Some(&wit01)).unwrap(),
            DisputeVerdict::RecipientDeviated { dealer: 0, recipient: 1 }
        );

        // Case 3: Corrupt dealer 3 sends a bad RelayAnswer (flipped ciphertext byte) -> recipient 2 verifies false,
        // escalates -> even with witness bytes, re-encryption fails -> external verifier deterministically convicts DealerDeviated(3)!
        let d3_digest = plan.parse_deal(&deals[3]).unwrap().digest;
        let cmp32 = plan.complain(2, &ops[2], 3, d3_digest).unwrap();
        let mut bad_ans32 = plan.answer_complaint(3, &ops[3], 2, &deals[3]).unwrap();
        let l32 = bad_ans32.len();
        bad_ans32[l32 - 80] ^= 0xff;
        bad_ans32.truncate(l32 - 64);
        sign(&ops[3].identity, &mut bad_ans32);
        assert!(!plan.verify_relay_answer(2, &ops[2], &deals[3], &bad_ans32).unwrap());
        let esc32 = plan.escalate_complaint(2, &ops[2], 3, &bad_ans32).unwrap();
        let wit32 = plan.opening_witness(3, &ops[3], 2, &deals[3], &bad_ans32).unwrap();
        assert_eq!(
            plan.resolve_dispute(&deals[3], &cmp32, Some(&bad_ans32), Some(&esc32), Some(&wit32)).unwrap(),
            DisputeVerdict::DealerDeviated { dealer: 3, recipient: 2 }
        );

        // Case 4: Full PublicBoard with both griefing recipient 1 (against honest dealer 0) and corrupt dealer 3:
        // Dealer 0 stays in Qual, dealer 3 is excluded, Qual = {0, 1, 2} activates cleanly!
        let policy = QuorumPolicy::supermajority(4, 1).unwrap();
        let mut board = PublicBoard::new(&plan, policy.clone(), policy).unwrap();
        for d in &deals { board.admit(d).unwrap(); }
        for post in [&cmp01, &ans01, &esc01, &wit01, &cmp32, &bad_ans32, &esc32, &wit32] {
            board.admit(post).unwrap();
        }
        let (qual, tr) = board.collect_qual().unwrap();
        assert_eq!(qual.dealers, vec![0, 1, 2]);
        assert_eq!(qual.excluded_dealers, vec![3]);
        assert_eq!(qual.convicted_recipients, vec![1]);
        // Even with recipient 3 offline, seats 0, 1, 2 complete!
        let receipts: Vec<Vec<u8>> = (0..3).map(|i| tr.receive(i as u16, &ops[i]).unwrap().receipt().to_vec()).collect();
        drop(tr);
        for r in &receipts {
            board.admit(r).unwrap();
        }
        let (public, _, active) = board.finish().unwrap();
        assert_eq!(active, vec![0, 1, 2]);
        assert_eq!(public.key().num_seats(), 4);
    }

    #[test]
    fn stake_weighted_subset_quorum_enforces_two_thirds_stake() {
        let ops = operators(4, 50);
        let plan = Plan::new_subset([0x88; 32], [1; 32], 0, 1, 3, roster(&ops), None).unwrap();
        // Total stake = 100: [40, 25, 20, 15]. Seats {1, 2, 3} have 3 seats but only 60/100 <= 2/3 -> MUST NOT activate!
        let policy = QuorumPolicy::by_stake(3, vec![40, 25, 20, 15]).unwrap();
        let mut board = PublicBoard::new(&plan, policy.clone(), policy).unwrap();
        for i in [1usize, 2, 3] {
            board.admit(&plan.deal(i as u16, &ops[i]).unwrap()).unwrap();
        }
        assert!(matches!(board.qual(), Err(Fault::InsufficientQuorum { .. })));
        // Once seat 0 (stake 40) joins, stake is 100 > 2/3 -> activates!
        board.admit(&plan.deal(0, &ops[0]).unwrap()).unwrap();
        assert_eq!(board.qual().unwrap().dealers, vec![0, 1, 2, 3]);
    }

    #[test]
    fn bad_extra_and_base_receipts_cannot_abort_when_n_minus_f_honest_receipts_exist() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            // N = 11, f = 3, t = 8, N - f = 8.
            let ops = operators(11, 60);
            let plan = Plan::new_subset([0x61; 32], [1; 32], 0, 1, 8, roster(&ops), None).unwrap();
            let policy = QuorumPolicy::supermajority(11, 3).unwrap();
            let deals: Vec<Vec<u8>> = (0..10u16).map(|i| plan.deal(i, &ops[i as usize]).unwrap()).collect();

            // Case A: 8 honest receipts (0..8) + 1 corrupt extra receipt (seat 8 zeroes test_share) -> activates 0..8!
            let mut board = PublicBoard::new(&plan, policy.clone(), policy.clone()).unwrap();
            for d in &deals { board.admit(d).unwrap(); }
            let (_, tr) = board.collect_qual().unwrap();
            let pending: Vec<_> = (0..10u16).map(|i| tr.receive(i, &ops[i as usize]).unwrap()).collect();
            for p in &pending[..8] { board.admit(p.receipt()).unwrap(); }
            // Receipt layout: header(42) || pk(32) || root(32) || pop(64) || test_share(POLY) || pad_check(POLY) || sig(64).
            let corrupt_ts = |seat: usize| {
                let mut bad = pending[seat].receipt().to_vec();
                bad[170..170 + POLY].fill(0);
                let len = bad.len();
                bad.truncate(len - 64);
                sign(&ops[seat].identity, &mut bad);
                bad
            };
            assert_eq!(board.admit(&corrupt_ts(8)).unwrap(), BoardEvent::Receipt(8));
            assert_eq!(board.finish().unwrap().2, (0..8u16).collect::<Vec<_>>());

            // Case B: Corrupt BASE seat 0 (first seat!) + 8 honest seats (1..9) -> activates 1..9 without framing honest extra seat!
            let mut board_b = PublicBoard::new(&plan, policy.clone(), policy.clone()).unwrap();
            for d in &deals { board_b.admit(d).unwrap(); }
            assert_eq!(board_b.admit(&corrupt_ts(0)).unwrap(), BoardEvent::Receipt(0));
            for p in &pending[1..9] { board_b.admit(p.receipt()).unwrap(); }
            assert_eq!(board_b.finish().unwrap().2, (1..9u16).collect::<Vec<_>>());

            // Case C: Welch-Berlekamp path (m = 10 >= t + 2*1 = 10): 9 honest + 1 corrupt seat 2 -> activates all 9 honest!
            let mut board_c = PublicBoard::new(&plan, policy.clone(), policy).unwrap();
            for d in &deals { board_c.admit(d).unwrap(); }
            for i in 0..10usize {
                if i == 2 {
                    board_c.admit(&corrupt_ts(2)).unwrap();
                } else {
                    board_c.admit(pending[i].receipt()).unwrap();
                }
            }
            assert_eq!(board_c.finish().unwrap().2, vec![0, 1, 3, 4, 5, 6, 7, 8, 9]);
        }).unwrap().join().unwrap();
    }

    #[test]
    fn receipt_public_key_copy_cannot_displace_honest_seat() {
        let ops = operators(4, 61);
        let plan = Plan::new_subset([0x62; 32], [1; 32], 0, 1, 3, roster(&ops), None).unwrap();
        let policy = QuorumPolicy::supermajority(4, 1).unwrap();
        let mut board = PublicBoard::new(&plan, policy.clone(), policy).unwrap();
        for i in 0..4u16 { board.admit(&plan.deal(i, &ops[i as usize]).unwrap()).unwrap(); }
        let (_, tr) = board.collect_qual().unwrap();
        let pending: Vec<_> = (0..4u16).map(|i| tr.receive(i, &ops[i as usize]).unwrap()).collect();
        let honest3 = pending[3].receipt();

        // Byzantine seat 0 copies seat 3's proposed public key (and even seat 3's PoP signature) into its own receipt!
        let mut bad0 = pending[0].receipt().to_vec();
        bad0[42..74].copy_from_slice(&honest3[42..74]);
        bad0[106..170].copy_from_slice(&honest3[106..170]);
        let len = bad0.len();
        bad0.truncate(len - 64);
        sign(&ops[0].identity, &mut bad0);

        board.admit(&bad0).unwrap();
        board.admit(pending[1].receipt()).unwrap();
        board.admit(pending[2].receipt()).unwrap();
        board.admit(honest3).unwrap();

        let (public, _, active) = board.finish().unwrap();
        // PoP binds `(transcript_id, seat, pk, root)` -> seat 0 is rejected and honest seat 3 is preserved!
        assert_eq!(active, vec![1, 2, 3]);
        assert_eq!(public.checks().keys[0], [0; 32]);
        assert_ne!(public.checks().keys[3], [0; 32]);
        pending.into_iter().nth(3).unwrap().activate(&public).unwrap();
    }

    #[test]
    fn relay_witness_rejects_modified_shamir_pad_and_convicts_dealer() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            let ops = operators(11, 62);
            let plan = Plan::new_subset([0x63; 32], [1; 32], 0, 1, 8, roster(&ops), None).unwrap();
            let deal = plan.deal(1, &ops[1]).unwrap();
            let deal_digest = plan.deal_digest(&deal).unwrap();
            let (seed, body) = plan.fresh_column_for(1, &ops[1], 0).unwrap();

            let mut bad = body.to_vec();
            let pad_at = {
                let mut b = &bad[..];
                rows::<FLOW_RANK>(&mut b).unwrap();
                rows::<FLOW_VSS_ROWS>(&mut b).unwrap();
                bad.len() - b.len()
            };
            assert_eq!(bad.len() - pad_at, 32);
            bad[pad_at..].fill(0);

            let answer = plan.seal_relay_answer(1, &ops[1].identity, 0, deal_digest, &seed, &bad).unwrap();
            // Per-recipient pad_commit in deal header catches the modified Shamir pad!
            assert!(!plan.verify_relay_answer(0, &ops[0], &deal, &answer).unwrap());

            let complaint = plan.complain(0, &ops[0], 1, deal_digest).unwrap();
            let escalation = plan.escalate_complaint(0, &ops[0], 1, &answer).unwrap();
            let answer_digest = plan.parse_relay_answer(&answer).unwrap().4;
            let witness = plan.encode_opening_witness(1, &ops[1].identity, 0, deal_digest, answer_digest, &seed, &bad).unwrap();
            assert_eq!(
                plan.resolve_dispute(&deal, &complaint, Some(&answer), Some(&escalation), Some(&witness)).unwrap(),
                DisputeVerdict::DealerDeviated { dealer: 1, recipient: 0 }
            );
        }).unwrap().join().unwrap();
    }

    #[test]
    fn public_board_is_permutation_invariant_and_blocks_escalation_erasure() {
        let ops = operators(4, 63);
        let plan = Plan::new_subset([0x64; 32], [1; 32], 0, 1, 3, roster(&ops), None).unwrap();
        let deals: Vec<Vec<u8>> = (0..4u16).map(|i| plan.deal(i, &ops[i as usize]).unwrap()).collect();

        // Part 1: wrong-digest complaint before vs after real complaint yields identical Qual!
        let digest0 = plan.deal_digest(&deals[0]).unwrap();
        let good_cmp = plan.complain(1, &ops[1], 0, digest0).unwrap();
        let mut wrong_digest = digest0;
        wrong_digest[0] ^= 1;
        let wrong_cmp = plan.complain(1, &ops[1], 0, wrong_digest).unwrap();

        let run_cmp = |wrong_first: bool| {
            let policy = QuorumPolicy::supermajority(4, 1).unwrap();
            let mut board = PublicBoard::new(&plan, policy.clone(), policy).unwrap();
            for d in &deals { board.admit(d).unwrap(); }
            if wrong_first {
                board.admit(&wrong_cmp).unwrap();
                board.admit(&good_cmp).unwrap();
            } else {
                board.admit(&good_cmp).unwrap();
                board.admit(&wrong_cmp).unwrap();
            }
            board.qual().unwrap().dealers
        };
        assert_eq!(run_cmp(false), vec![1, 2, 3]);
        assert_eq!(run_cmp(true), vec![1, 2, 3]);

        // Part 2: Convicted Byzantine recipient 1 posts a 2nd signed escalation with wrong answer_digest
        // trying to overwrite the real escalation and erase its conviction -> conviction persists in BOTH orders!
        let ans0 = plan.answer_complaint(0, &ops[0], 1, &deals[0]).unwrap();
        let real_esc = plan.escalate_complaint(1, &ops[1], 0, &ans0).unwrap();
        let wit0 = plan.opening_witness(0, &ops[0], 1, &deals[0], &ans0).unwrap();
        let mut fake_esc = header(ESCALATION, plan.id(), 1);
        fake_esc.extend(0u16.to_le_bytes());
        fake_esc.extend([0xee; 32]); // wrong answer_digest!
        sign(&ops[1].identity, &mut fake_esc);

        let run_esc = |fake_after: bool| {
            let policy = QuorumPolicy::supermajority(4, 1).unwrap();
            let mut board = PublicBoard::new(&plan, policy.clone(), policy).unwrap();
            for d in &deals { board.admit(d).unwrap(); }
            board.admit(&good_cmp).unwrap();
            board.admit(&ans0).unwrap();
            board.admit(&wit0).unwrap();
            if fake_after {
                board.admit(&real_esc).unwrap();
                board.admit(&fake_esc).unwrap();
            } else {
                board.admit(&fake_esc).unwrap();
                board.admit(&real_esc).unwrap();
            }
            board.qual().unwrap()
        };
        let q_after = run_esc(true);
        let q_before = run_esc(false);
        assert_eq!(q_after, q_before);
        assert_eq!(q_after.dealers, vec![0, 1, 2, 3]);
        assert!(q_after.convicted_recipients.contains(&1));
        assert_eq!(q_after.verdicts, vec![DisputeVerdict::RecipientDeviated { dealer: 0, recipient: 1 }]);
    }

    #[test]
    fn honest_receipt_update_after_late_deal_and_freeze_qual() {
        let ops = operators(4, 64);
        let plan = Plan::new_subset([0x65; 32], [1; 32], 0, 1, 3, roster(&ops), None).unwrap();
        let policy = QuorumPolicy::supermajority(4, 1).unwrap();
        let mut board = PublicBoard::new(&plan, policy.clone(), policy).unwrap();

        for i in 0..3u16 { board.admit(&plan.deal(i, &ops[i as usize]).unwrap()).unwrap(); }
        let first = {
            let (_, tr) = board.collect_qual().unwrap();
            tr.receive(0, &ops[0]).unwrap().receipt().to_vec()
        };
        assert_eq!(board.admit(&first).unwrap(), BoardEvent::Receipt(0));

        // Late valid dealer 3 changes Qual and transcript ID; honest seat 0 reposts for the NEW transcript ID!
        board.admit(&plan.deal(3, &ops[3]).unwrap()).unwrap();
        let (_, tr2) = board.collect_qual().unwrap();
        let p2: Vec<_> = (0..3u16).map(|i| tr2.receive(i, &ops[i as usize]).unwrap()).collect();
        assert_ne!(first, p2[0].receipt());
        assert_eq!(board.admit(p2[0].receipt()).unwrap(), BoardEvent::Receipt(0));
        assert_eq!(board.admit(p2[1].receipt()).unwrap(), BoardEvent::Receipt(1));
        assert_eq!(board.admit(p2[2].receipt()).unwrap(), BoardEvent::Receipt(2));
        let (public, qual, active) = board.finish().unwrap();
        assert_eq!(qual.dealers, vec![0, 1, 2, 3]);
        assert_eq!(active, vec![0, 1, 2]);
        for p in p2 { p.activate(&public).unwrap(); }
    }

    #[test]
    fn reshare_truncation_prioritizes_stake_and_enforces_dealer_policy_after_truncation() {
        let ops = operators(4, 65);
        let plan0 = Plan::new_subset([0x66; 32], [1; 32], 0, 1, 3, roster(&ops), None).unwrap();
        let p0 = QuorumPolicy::supermajority(4, 1).unwrap();
        let mut b0 = PublicBoard::new(&plan0, p0.clone(), p0).unwrap();
        for i in 0..4u16 { b0.admit(&plan0.deal(i, &ops[i as usize]).unwrap()).unwrap(); }
        let (_, tr0) = b0.collect_qual().unwrap();
        let pend0: Vec<_> = (0..4u16).map(|i| tr0.receive(i, &ops[i as usize]).unwrap()).collect();
        for p in &pend0 { b0.admit(p.receipt()).unwrap(); }
        let (pub0, _, _) = b0.finish().unwrap();
        let secrets0: Vec<_> = pend0.into_iter().map(|p| p.activate(&pub0).unwrap()).collect();

        // Reshare to next epoch with unequal old stakes [10, 10, 10, 70]:
        // Lowest-index truncation `[0, 1, 2]` has only 30/100 <= 2/3 stake!
        // Stake-prioritized truncation MUST keep seat 3 (70 stake) -> e.g. `[0, 1, 3]` with 90/100 > 2/3 stake!
        let next_ops = operators(4, 75);
        let roll = Plan::new_subset([0x66; 32], [2; 32], 1, 1, 3, roster(&next_ops), Some((&pub0, vec![0, 1, 2, 3]))).unwrap();
        let old_policy = QuorumPolicy::by_stake(3, vec![10, 10, 10, 70]).unwrap();
        let new_policy = QuorumPolicy::supermajority(4, 1).unwrap();
        let mut rb = PublicBoard::new(&roll, old_policy, new_policy.clone()).unwrap();
        for (i, s) in secrets0.iter().enumerate() {
            rb.admit(&roll.reshare_subset(s, [0x20 + i as u8; 32]).unwrap()).unwrap();
        }
        let q = rb.qual().unwrap();
        assert_eq!(q.dealers, vec![0, 1, 3]);
        // And if `min_seats > t_old` (e.g. min_seats = 4, t_old = 3), checking AFTER truncation refuses rather than lying!
        let strict_policy = QuorumPolicy { min_seats: 4, stakes: vec![] };
        let mut rb_strict = PublicBoard::new(&roll, strict_policy, new_policy).unwrap();
        for (i, s) in secrets0.iter().enumerate() {
            rb_strict.admit(&roll.reshare_subset(s, [0x30 + i as u8; 32]).unwrap()).unwrap();
        }
        assert!(matches!(rb_strict.qual(), Err(Fault::InsufficientQuorum { .. })));
    }
}
