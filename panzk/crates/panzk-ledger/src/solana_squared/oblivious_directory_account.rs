// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state of an account that is a directory of names, and what may be done to it (Lean `PanZk.Zkvm.ObliviousDirectoryAccount`).
//!
//! The account's commitment ([`Directory::commitment`]) binds:
//! * `gap_root`: depth-32 `SortedGapTree` (`TurboShake12`, `DOMAIN_LEAF=26`, `DOMAIN_NODE=27`) over
//!   all registered 400-bit name keys;
//! * `record_root`: depth-32 `SparseTree400` (`DOMAIN_NODE=27`, empty leaf `0^50`) storing
//!   `directory_entry_leaf` (`"DRGDIR/REC/v3"`) at slot `i` (`1..=N`), aligned with `gap[i].lo == entry.name_key`;
//! * `wheel_commitment`: zero (`0^50`); global-handle lease expiry is enforced at read and update time
//!   against `slot`, so `AdvanceClock` never mutates `gap_root` or `record_root`;
//! * `queue_head`: zero when empty, else `TurboSHAKE256("DRGDIR/QUEUE/v3" || queue_tree_root || head || tail || oldest_slot, 0x1F, 50)`
//!   over a depth-32 `SparseTree400` of `"DRGDIR/FORCE/v3"` leaves;
//! * `toprf_key`, `epoch`, `batch_seq`;
//! * `nullifier_root`: 256-level `TurboShake12` sparse Merkle root (`step::h`, spent leaf `[1, 0, 0, 0]`,
//!   zero-padded to 50 bytes);
//! * `receipts_root`: oldest-first `O(1)` rolling `"DRGDIR/RECEIPT/v3"` chain;
//! * `slot`, `window`.
//!
//! [`Directory::step`] is the only way from one state to the next. Every root updates in `O(log N)`
//! / `O(1)` hashes, matching both `oblivious_naming::vpir::Index` and `DirectoryEditChild.lean`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::sync::{Arc, OnceLock};

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_field::keccak::turboshake256;
use dsig_sheetpan::sorted_gap_nft::GapLeaf;
use oblivious_naming::vpir::{SparseTree400, directory_entry_leaf};
use oblivious_naming::{PrincipalPin, principal_pin};

use super::Digest;
use super::step::{Root, ZERO, h, wide};

type Hash = [u8; 32];

const STATE: &[u8] = b"DRGDIR/STATE/v3";
const QUEUE: &[u8] = b"DRGDIR/QUEUE/v3";
const FORCE: &[u8] = b"DRGDIR/FORCE/v3";
const RECEIPT_TAG: &[u8] = b"DRGDIR/RECEIPT/v3";
/// The ends of the keys' domain, neither of which is a name's.
const LEAST: Digest = [0; 50];
const MOST: Digest = [0xff; 50];
/// Bytes under [`Directory::commitment`].
pub const PREIMAGE: usize = 15 + 7 * 50 + 4 * 8;
/// Slots that an entry of the queue may wait.
pub const FORCE_WINDOW: u64 = 16;

/// ML-DSA-44 contexts for notaryless registration proofs (`NotarylessJudge` & `DirectoryEditChild`).
pub const SSEC_REGISTER_CONTEXT: &[u8] = b"DRGNAME/SSEC/REGISTER/v3";
pub const SPUB_REGISTER_CONTEXT: &[u8] = b"DRGNAME/SPUB/REGISTER/v3";
pub const GLOBAL_REGISTER_CONTEXT: &[u8] = b"DRGNAME/GLOBAL/REGISTER/v1";
/// ML-DSA-44 context and magic for `DRGCER04` threshold TOPRF issuance receipts (`v4::issuance`).
pub const RECEIPT_SIGN_CONTEXT: &[u8] = b"DRGTOPRF/ISSUED/v4";
pub const RECEIPT_CERT_MAGIC: &[u8; 8] = b"DRGCER04";
pub const MAX_RECEIPT_SEATS: usize = 10;

/// Pinned TOPRF seat receipt-key roster (`2 <= threshold <= keys.len() <= 10`, pairwise distinct
/// 1,312-byte ML-DSA-44 public keys) committed into `dirAuthority` (`DirectoryEditChild.lean`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReceiptRoster {
    pub threshold: u16,
    pub keys: Vec<Vec<u8>>,
}

impl ReceiptRoster {
    pub const EMPTY: Self = Self {
        threshold: 0,
        keys: Vec::new(),
    };

    /// Build a validated roster (`2 <= threshold <= keys.len() <= 10`, pairwise distinct 1,312-byte keys).
    pub fn new(threshold: u16, keys: Vec<Vec<u8>>) -> Option<Self> {
        let roster = Self { threshold, keys };
        roster.is_valid().then_some(roster)
    }

    /// Build a roster directly from pinned `ToprfPublicParams` (whose hash is `toprf_key`).
    pub fn from_params(params: &oblivious_naming::toprf::ToprfPublicParams) -> Option<Self> {
        if !params.certifies() {
            return None;
        }
        Self::new(params.threshold(), params.receipt_keys().to_vec())
    }

    pub fn is_valid(&self) -> bool {
        let n = self.keys.len();
        if self.threshold < 2 || usize::from(self.threshold) > n || n > MAX_RECEIPT_SEATS {
            return false;
        }
        if self.keys.iter().any(|k| k.len() != MLDSA44_PK_LEN) {
            return false;
        }
        self.keys.iter().collect::<BTreeSet<_>>().len() == n
    }

    /// Per-seat 32-byte TurboSHAKE12 key hashes (`ts12Perm32(0x1F, pk[i])`), zero-padded to 10 slots.
    pub fn key_hashes(&self) -> [Root; MAX_RECEIPT_SEATS] {
        let mut out = [ZERO; MAX_RECEIPT_SEATS];
        for (slot, pk) in out.iter_mut().zip(self.keys.iter().take(MAX_RECEIPT_SEATS)) {
            let mut dig = [0u8; 32];
            turboshake256(pk, 0x1f, &mut dig);
            *slot = hash_to_root(&dig);
        }
        out
    }

    /// Canonical 11-block `chain` commitment matching `DirectoryEditChild::ReceiptRosterVal.commit`.
    pub fn commitment(&self) -> Root {
        let hdr = if self.threshold == 0 && self.keys.is_empty() {
            ZERO
        } else {
            [u64::from(self.threshold), self.keys.len() as u64, 0, 0]
        };
        let hashes = self.key_hashes();
        let mut blocks = [ZERO; MAX_RECEIPT_SEATS + 1];
        blocks[0] = hdr;
        blocks[1..].copy_from_slice(&hashes);
        super::step::chain(&blocks)
    }

    /// Exact `v4::issuance::receipt` 32-byte digest signed by each TOPRF seat under `RECEIPT_SIGN_CONTEXT`.
    pub fn receipt_message(
        toprf_key: &Digest,
        q: u16,
        name_key: &Digest,
        pk: &[u8],
        digest: &Hash,
    ) -> Hash {
        let mut out = [0u8; 32];
        turboshake256(
            &[
                RECEIPT_SIGN_CONTEXT,
                toprf_key.as_slice(),
                &q.to_le_bytes(),
                name_key.as_slice(),
                pk,
                digest.as_slice(),
            ]
            .concat(),
            0x1f,
            &mut out,
        );
        out
    }

    /// Parse a `DRGCER04` certificate into `(q_mask, proof_digest, concatenated_signatures)`.
    pub fn parse_cert(cert: &[u8]) -> Option<(u16, Hash, &[u8])> {
        let (hdr, replies) = cert.split_at_checked(42)?;
        if &hdr[..8] != RECEIPT_CERT_MAGIC {
            return None;
        }
        let q = u16::from_le_bytes([hdr[8], hdr[9]]);
        let digest: Hash = hdr[10..42].try_into().ok()?;
        Some((q, digest, replies))
    }

    /// Verify a `DRGCER04` threshold issuance certificate against this roster (bit-for-bit identical
    /// to `oblivious_naming::toprf::v4::issuance::certified`).
    pub fn verify_cert(&self, toprf_key: &Digest, name_key: &Digest, pk: &[u8], cert: &[u8]) -> bool {
        if !self.is_valid() || pk.len() != MLDSA44_PK_LEN {
            return false;
        }
        let Some((q, digest, replies)) = Self::parse_cert(cert) else {
            return false;
        };
        let n = self.keys.len();
        if (q >> n) != 0 || q.count_ones() < u32::from(self.threshold) {
            return false;
        }
        if replies.len() != q.count_ones() as usize * MLDSA44_SIG_LEN {
            return false;
        }
        let msg = Self::receipt_message(toprf_key, q, name_key, pk, &digest);
        self.keys
            .iter()
            .enumerate()
            .filter(|(i, _)| q & (1 << i) != 0)
            .zip(replies.chunks_exact(MLDSA44_SIG_LEN))
            .all(|((_, seat_pk), sig)| mldsa44_verify(seat_pk, &msg, RECEIPT_SIGN_CONTEXT, sig))
    }
}

/// Pinned global-handle lease policy committed inside `dirAuthority` (`DirectoryEditChild.lean`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LeasePolicy {
    pub treasury: Root,
    pub price: u64,
    pub max_term: u64,
    pub grace_slots: u64,
}

impl LeasePolicy {
    pub const DISABLED: Self = Self {
        treasury: ZERO,
        price: 0,
        max_term: 0,
        grace_slots: 0,
    };
}

fn hash(parts: &[&[u8]]) -> Digest {
    let mut out = [0; 50];
    turboshake256(&parts.concat(), 0x1f, &mut out);
    out
}

fn clamp_open_domain(mut out: Digest) -> Digest {
    if out == LEAST {
        out[49] = 1;
    } else if out == MOST {
        out[49] = 0xfe;
    }
    out
}

/// A key as a big-endian number so `BTreeMap` / `BTreeSet` orders keys identically to 400-bit
/// little-endian integers (`cmp_digest50`).
fn number(k: &Digest) -> Digest {
    let mut n = *k;
    n.reverse();
    n
}

fn hash_to_root(x: &Hash) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().unwrap()))
}

const SPENT_LEAF: Root = [1, 0, 0, 0];

fn empty_nf_roots() -> &'static [Root; 257] {
    static ROOTS: OnceLock<[Root; 257]> = OnceLock::new();
    ROOTS.get_or_init(|| {
        let mut a = [ZERO; 257];
        for i in 0..256 {
            a[i + 1] = h(a[i], a[i]);
        }
        a
    })
}

fn nf_bit(key: Root, level: usize) -> usize {
    ((key[level / 64] >> (level % 64)) & 1) as usize
}

fn nf_split(a: Root, b: Root) -> Option<usize> {
    (0..4)
        .rev()
        .find(|&i| a[i] != b[i])
        .map(|i| 64 * i + 63 - (a[i] ^ b[i]).leading_zeros() as usize)
}

#[derive(Clone, Debug)]
struct NfNode {
    key: Root,
    height: usize,
    digest: Root,
    fork: Option<Arc<[NfNode; 2]>>,
}

impl NfNode {
    fn leaf(key: Root) -> Self {
        Self { key, height: 0, digest: SPENT_LEAF, fork: None }
    }

    fn at(&self, height: usize) -> Root {
        (self.height..height).fold(self.digest, |root, level| {
            let other = empty_nf_roots()[level];
            if nf_bit(self.key, level) == 0 { h(root, other) } else { h(other, root) }
        })
    }

    fn lookup(&self, key: Root, path: &mut [Root; 256]) -> bool {
        if self.height == 0 {
            if self.key == key {
                return true;
            }
            let top = nf_split(self.key, key).expect("distinct keys");
            path[top] = self.at(top);
            return false;
        }
        if let Some(top) = nf_split(self.key, key) {
            if top >= self.height {
                path[top] = self.at(top);
                return false;
            }
        }
        let level = self.height - 1;
        let children = self.fork.as_ref().expect("fork at positive height");
        let side = nf_bit(key, level);
        path[level] = children[side ^ 1].at(level);
        children[side].lookup(key, path)
    }

    fn add(&self, key: Root) -> Self {
        let top = nf_split(self.key, key).expect("fresh nullifier");
        let (level, other, child) = if top >= self.height {
            (top, self, Self::leaf(key))
        } else {
            let level = self.height - 1;
            let children = self.fork.as_ref().expect("fork at positive height");
            let side = nf_bit(key, level);
            (level, &children[side ^ 1], children[side].add(key))
        };
        let other_at = other.at(level);
        let new_at = child.at(level);
        let (digest, pair) = if nf_bit(key, level) == 0 {
            (h(new_at, other_at), [child, other.clone()])
        } else {
            (h(other_at, new_at), [other.clone(), child])
        };
        Self { key: self.key, height: level + 1, digest, fork: Some(Arc::new(pair)) }
    }
}

/// 256-level `TurboShake12` sparse Merkle tree for spent registration fee nullifiers.
/// Unspent leaf is `ZERO`; spent leaf is `[1, 0, 0, 0]`, supporting all `2^256` nullifiers.
#[derive(Clone, Debug, Default)]
struct NullifierTree256(Option<NfNode>);

impl PartialEq for NullifierTree256 {
    fn eq(&self, other: &Self) -> bool {
        self.root() == other.root()
    }
}

impl Eq for NullifierTree256 {}

impl NullifierTree256 {
    fn root(&self) -> Root {
        self.0.as_ref().map_or_else(|| empty_nf_roots()[256], |n| n.at(256))
    }

    fn insert(&mut self, fee: &Hash) {
        let key = hash_to_root(fee);
        let next = match &self.0 {
            Some(node) => node.add(key),
            None => NfNode::leaf(key),
        };
        self.0 = Some(next);
    }

    fn path_of(&self, fee: &Hash) -> (bool, Box<[Root; 256]>) {
        let key = hash_to_root(fee);
        let mut path = Box::new(std::array::from_fn(|i| empty_nf_roots()[i]));
        let present = self.0.as_ref().is_some_and(|node| node.lookup(key, &mut path));
        (present, path)
    }
}

/// How a name is found, and so whether its lease runs out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Mode {
    ScopedSecret = 0,
    ScopedPublic = 1,
    GlobalHandle = 2,
    WebAttested = 3,
}

/// What somebody registers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Registration {
    pub name_key: Digest,
    pub mode: Mode,
    pub owner_pin: PrincipalPin,
    pub ciphertext_digest: Hash,
    pub blob_digest: Hash,
    pub lease_expiry: u64,
    pub fee_nullifier: Hash,
}

/// A name's record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub name_key: Digest,
    pub mode: Mode,
    /// 1 for the first, and one more with each change or post-grace replacement.
    pub seq: u64,
    pub owner_pin: PrincipalPin,
    pub ciphertext_digest: Hash,
    pub blob_digest: Hash,
    pub lease_expiry: u64,
}

impl Entry {
    pub fn leaf_hash(&self) -> Digest {
        directory_entry_leaf(
            &self.name_key,
            self.mode as u8,
            self.seq,
            &self.owner_pin,
            &self.ciphertext_digest,
            &self.blob_digest,
            self.lease_expiry,
        )
    }
}

/// A registration that L1 ordered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forced {
    pub enqueued_slot: u64,
    pub of: Registration,
    /// What L1's entry commits to: of the payload with the proof.
    pub payload_digest: Hash,
}

/// A change of a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Update {
    pub name_key: Digest,
    pub seq: u64,
    pub owner_pin: PrincipalPin,
    pub ciphertext_digest: Hash,
    pub blob_digest: Hash,
    pub lease_expiry: u64,
}

#[derive(Clone, Debug)]
pub enum Action {
    /// Register a new name or replace a lapsed global handle past grace; `bool` indicates
    /// whether the pinned L1 lease payment accompanied this transaction.
    Register(Registration, Vec<u8>, bool),
    /// Update or renew a record with the previous owner's canonical ML-DSA-44 key and signature;
    /// `bool` indicates whether the pinned L1 lease renewal payment accompanied this transaction.
    Update(Update, Vec<u8>, bool),
    /// L1 ordered this in the present slot, validated at enqueue time against its payload and payment.
    EnqueueForced(Forced, Vec<u8>, bool),
    /// Take the oldest entry of the queue, with the payload that it commits to.
    DrainForced(Vec<u8>),
    AdvanceClock(u64),
    SealBatch(u64),
}

/// Verifier fixed by the directory program. The returned pair must be the
/// mode and key derived from the *same* locator inside the verified proof.
/// The public statement includes the directory and current TOPRF commitment.
/// A submitter supplies only certificate bytes, never a verifier.
pub trait Judge {
    fn home(&self) -> Digest;
    fn certified_key(&self, toprf_key: &Digest, statement: &Digest, payload: &[u8]) -> Option<(Mode, Digest)>;
    fn certifies(&self, toprf_key: &Digest, reg: &Registration, payload: &[u8]) -> bool {
        let statement = reg.statement(&self.home(), toprf_key);
        self.certified_key(toprf_key, &statement, payload) == Some((reg.mode, reg.name_key))
    }
    fn max_lease_term(&self) -> u64 { 0 }
    fn grace_slots(&self) -> u64 { 0 }
}

/// Notaryless ML-DSA-44 registration verifier matching `DirectoryEditChild.lean` bit-for-bit
/// for `ScopedSecret` (`0`), `ScopedPublic` (`1`), and `GlobalHandle` (`2` with `DRGCER04`
/// threshold TOPRF issuance certificates). Refuses `WebAttested` (`3`).
///
/// Wire formats:
/// * Mode `0` (`ScopedSecret`): `[0] || ssec_pk (1312) || ssec_sig (2420)` (`3733 B`)
/// * Mode `1` (`ScopedPublic`): `[1] || owner_pk (1312) || owner_sig (2420) || path (50)` (`3783 B`)
/// * Mode `2` (`GlobalHandle`): `[2] || global_pk (1312) || global_sig (2420) || "DRGCER04" (8) || q (2) || digest (32) || replies (|q| * 2420)`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotarylessJudge {
    home: Digest,
    lease: LeasePolicy,
    roster: ReceiptRoster,
}

impl NotarylessJudge {
    pub const fn new(home: Digest) -> Self {
        Self { home, lease: LeasePolicy::DISABLED, roster: ReceiptRoster::EMPTY }
    }

    pub const fn with_lease(home: Digest, lease: LeasePolicy) -> Self {
        Self { home, lease, roster: ReceiptRoster::EMPTY }
    }

    pub fn with_lease_and_roster(home: Digest, lease: LeasePolicy, roster: ReceiptRoster) -> Self {
        Self { home, lease, roster }
    }

    pub const fn lease_policy(&self) -> LeasePolicy {
        self.lease
    }

    pub fn roster(&self) -> &ReceiptRoster {
        &self.roster
    }

    pub fn scoped_secret_key(pk: &[u8]) -> Digest {
        clamp_open_domain(hash(&[b"DRGNAME/SSEC/KEY/v3", pk]))
    }

    pub fn scoped_public_key(owner_pin: &PrincipalPin, path: &Digest) -> Digest {
        clamp_open_domain(hash(&[b"DRGNAME/SPUB/KEY/v3", owner_pin, path]))
    }

    /// Global handle locator (`v2`, matching `oblivious_naming::toprf::GlobalToken::index`).
    pub fn global_handle_key_v2(toprf_key: &Digest, tag: &[u8; 32]) -> Digest {
        clamp_open_domain(hash(&[b"DRGNAME/GLOBAL/LOCATOR/v2", toprf_key, tag]))
    }

    /// Encode a Mode 0 (`ScopedSecret`) registration certificate (`[0] || pk || sig`).
    pub fn encode_scoped_secret(pk: &[u8], sig: &[u8]) -> Vec<u8> {
        debug_assert_eq!(pk.len(), MLDSA44_PK_LEN);
        debug_assert_eq!(sig.len(), MLDSA44_SIG_LEN);
        let mut out = Vec::with_capacity(1 + MLDSA44_PK_LEN + MLDSA44_SIG_LEN);
        out.push(Mode::ScopedSecret as u8);
        out.extend_from_slice(pk);
        out.extend_from_slice(sig);
        out
    }

    /// Encode a Mode 1 (`ScopedPublic`) registration certificate (`[1] || pk || sig || path`).
    pub fn encode_scoped_public(pk: &[u8], sig: &[u8], path: &Digest) -> Vec<u8> {
        debug_assert_eq!(pk.len(), MLDSA44_PK_LEN);
        debug_assert_eq!(sig.len(), MLDSA44_SIG_LEN);
        let mut out = Vec::with_capacity(1 + MLDSA44_PK_LEN + MLDSA44_SIG_LEN + 50);
        out.push(Mode::ScopedPublic as u8);
        out.extend_from_slice(pk);
        out.extend_from_slice(sig);
        out.extend_from_slice(path);
        out
    }

    /// Encode a Mode 2 (`GlobalHandle`) registration certificate (`[2] || GlobalToken::authorize`).
    pub fn encode_global_handle(attestation: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + attestation.len());
        out.push(Mode::GlobalHandle as u8);
        out.extend_from_slice(attestation);
        out
    }

    /// Encode a Mode 2 (`GlobalHandle`) registration certificate from explicit parts (`[2] || pk || sig || cert`).
    pub fn encode_global_handle_parts(pk: &[u8], sig: &[u8], cert: &[u8]) -> Vec<u8> {
        debug_assert_eq!(pk.len(), MLDSA44_PK_LEN);
        debug_assert_eq!(sig.len(), MLDSA44_SIG_LEN);
        let mut out = Vec::with_capacity(1 + MLDSA44_PK_LEN + MLDSA44_SIG_LEN + cert.len());
        out.push(Mode::GlobalHandle as u8);
        out.extend_from_slice(pk);
        out.extend_from_slice(sig);
        out.extend_from_slice(cert);
        out
    }
}

impl Judge for NotarylessJudge {
    fn home(&self) -> Digest {
        self.home
    }

    fn certified_key(&self, _toprf_key: &Digest, statement: &Digest, payload: &[u8]) -> Option<(Mode, Digest)> {
        let (&mode_byte, rest) = payload.split_first()?;
        let (pk, tail) = rest.split_at_checked(MLDSA44_PK_LEN)?;
        let (sig, extra) = tail.split_at_checked(MLDSA44_SIG_LEN)?;
        match mode_byte {
            0 if extra.is_empty() => {
                mldsa44_verify(pk, statement, SSEC_REGISTER_CONTEXT, sig)
                    .then(|| (Mode::ScopedSecret, Self::scoped_secret_key(pk)))
            }
            1 if extra.len() == 50 => {
                let path: Digest = extra.try_into().ok()?;
                let pin = principal_pin(pk);
                mldsa44_verify(pk, statement, SPUB_REGISTER_CONTEXT, sig)
                    .then(|| (Mode::ScopedPublic, Self::scoped_public_key(&pin, &path)))
            }
            _ => None,
        }
    }

    fn certifies(&self, toprf_key: &Digest, reg: &Registration, payload: &[u8]) -> bool {
        let statement = reg.statement(&self.home, toprf_key);
        match reg.mode {
            Mode::ScopedSecret | Mode::ScopedPublic => {
                self.certified_key(toprf_key, &statement, payload) == Some((reg.mode, reg.name_key))
            }
            Mode::GlobalHandle => {
                let Some((&2, rest)) = payload.split_first() else { return false };
                let Some((pk, tail)) = rest.split_at_checked(MLDSA44_PK_LEN) else { return false };
                let Some((sig, cert)) = tail.split_at_checked(MLDSA44_SIG_LEN) else { return false };
                mldsa44_verify(pk, &statement, GLOBAL_REGISTER_CONTEXT, sig)
                    && self.roster.verify_cert(toprf_key, &reg.name_key, pk, cert)
            }
            Mode::WebAttested => false,
        }
    }

    fn max_lease_term(&self) -> u64 {
        self.lease.max_term
    }

    fn grace_slots(&self) -> u64 {
        self.lease.grace_slots
    }
}

impl Registration {
    pub fn statement(&self, home: &Digest, toprf_key: &Digest) -> Digest {
        hash(&[
            b"DRGDIR/REGISTER/v3", home, toprf_key, &self.name_key, &[self.mode as u8], &self.owner_pin,
            &self.ciphertext_digest, &self.blob_digest, &self.lease_expiry.to_le_bytes(), &self.fee_nullifier,
        ])
    }

    fn certified(&self, judge: &impl Judge, top: &Digest, payload: &[u8]) -> bool {
        judge.certifies(top, self, payload)
    }
}

impl Forced {
    pub fn digest(payload: &[u8]) -> Hash {
        hash(&[b"DRGDIR/PAYLOAD/v3", payload])[..32].try_into().expect("32-byte prefix")
    }

    pub fn leaf_hash(&self) -> Digest {
        let r = &self.of;
        hash(&[
            FORCE,
            &self.enqueued_slot.to_le_bytes(),
            &r.name_key,
            &[r.mode as u8],
            &r.fee_nullifier,
            &r.owner_pin,
            &r.ciphertext_digest,
            &r.blob_digest,
            &r.lease_expiry.to_le_bytes(),
            &self.payload_digest,
        ])
    }
}

/// ML-DSA-44 context for the signature on the replacement record.
pub const UPDATE_CONTEXT: &[u8] = b"DRGDIR/UPDATE/v3";

impl Update {
    pub fn digest(&self, home: &Digest) -> Digest {
        hash(&[
            UPDATE_CONTEXT, home, &self.name_key, &self.seq.to_le_bytes(), &self.owner_pin,
            &self.ciphertext_digest, &self.blob_digest, &self.lease_expiry.to_le_bytes(),
        ])
    }

    /// Canonical public key followed by the complete signature, with no trailing data.
    fn authorized(&self, home: &Digest, old: &PrincipalPin, shown: &[u8]) -> bool {
        let Some((pk, signature)) = shown.split_at_checked(MLDSA44_PK_LEN) else { return false };
        signature.len() == MLDSA44_SIG_LEN && principal_pin(pk) == *old
            && mldsa44_verify(pk, &self.digest(home), UPDATE_CONTEXT, signature)
    }
}

/// Why something was not registered. The order is the one in which they are looked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Refusal {
    Proof = 0,
    KeyOutOfDomain = 1,
    KeyTaken = 2,
    FeeSpent = 3,
    LeaseOver = 4,
}

/// An entry of the queue that was not registered, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub enqueued_slot: u64,
    pub settled_slot: u64,
    pub name_key: Digest,
    pub fee_nullifier: Hash,
    pub reason: Refusal,
}

impl Receipt {
    fn fold_onto(&self, acc: &Digest) -> Digest {
        hash(&[
            RECEIPT_TAG,
            acc,
            &self.enqueued_slot.to_le_bytes(),
            &self.settled_slot.to_le_bytes(),
            &self.name_key,
            &self.fee_nullifier,
            &[self.reason as u8],
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum No {
    Refused(Refusal),
    NoSuchName,
    /// The caller does not act for the owner.
    NotTheOwners,
    /// The record has another number than the one before the update's, or reached `u64::MAX`.
    Seq { now: u64 },
    LeaseOver,
    /// Global-handle lease requires payment, bounded term, or valid renewal/grace window.
    LeaseTermOrPay,
    /// An entry of another slot than the present one.
    NotNow,
    QueueEmpty,
    /// Not the payload that the oldest entry commits to.
    AnotherPayload,
    SlotGoesBack,
    /// An entry of the queue has waited for as long as it may.
    Overdue { enqueued_slot: u64 },
}

impl fmt::Display for No {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            No::Refused(r) => write!(f, "not registered: {r:?}"),
            No::NoSuchName => write!(f, "nobody has this name"),
            No::NotTheOwners => write!(f, "the caller does not act for the name's owner"),
            No::Seq { now } => write!(f, "the record has the number {now}"),
            No::LeaseOver => write!(f, "a lease that is over"),
            No::LeaseTermOrPay => write!(f, "global lease requires payment and a valid term or grace window"),
            No::NotNow => write!(f, "an entry of another slot"),
            No::QueueEmpty => write!(f, "nothing waits in the queue"),
            No::AnotherPayload => write!(f, "not the payload of the queue's oldest entry"),
            No::SlotGoesBack => write!(f, "a slot before the present one"),
            No::Overdue { enqueued_slot } => write!(f, "a registration that L1 ordered in slot {enqueued_slot} is due"),
        }
    }
}

/// A directory between two steps. Every commitment root in [`Self::preimage`] is backed by an
/// `O(log N)` / `O(1)` authenticated data structure kept directly in `Directory`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Directory {
    entries: Vec<Entry>,
    /// Slot-indexed sorted-gap leaves: slot `0` starts as `(LEAST, MOST)`, and slot `i` (`1..=N`)
    /// has `gaps[i].lo == entries[i - 1].name_key`.
    gaps: Vec<GapLeaf>,
    /// `number(gaps[slot].lo) -> slot`, enabling `O(log N)` membership and gap lookup.
    by_lo: BTreeMap<Digest, u64>,
    gap_tree: SparseTree400,
    rec_tree: SparseTree400,
    queue: VecDeque<Forced>,
    queue_head_idx: u64,
    queue_tree: SparseTree400,
    spent: BTreeSet<Hash>,
    nf_tree: NullifierTree256,
    receipts: Vec<Receipt>,
    receipts_root: Digest,
    toprf_key: Digest,
    window: u64,
    slot: u64,
    pub epoch: u64,
    batch_seq: u64,
}

impl Directory {
    /// The directory of nobody.
    pub fn genesis(toprf_key: Digest, window: u64) -> Self {
        let sentinel = GapLeaf { lo: LEAST, hi: MOST };
        let mut gap_tree = SparseTree400::new(GapLeaf::EMPTY.hash());
        gap_tree.set_leaf(0, sentinel.hash());
        let mut by_lo = BTreeMap::new();
        by_lo.insert(number(&LEAST), 0);
        Directory {
            entries: vec![],
            gaps: vec![sentinel],
            by_lo,
            gap_tree,
            rec_tree: SparseTree400::new(LEAST),
            queue: VecDeque::new(),
            queue_head_idx: 0,
            queue_tree: SparseTree400::new(LEAST),
            spent: BTreeSet::new(),
            nf_tree: NullifierTree256::default(),
            receipts: vec![],
            receipts_root: LEAST,
            toprf_key,
            window: window.max(1),
            slot: 0,
            epoch: 0,
            batch_seq: 0,
        }
    }

    pub fn slot(&self) -> u64 {
        self.slot
    }

    pub fn window(&self) -> u64 {
        self.window
    }

    pub fn toprf_key(&self) -> &Digest {
        &self.toprf_key
    }

    pub(super) fn top(&self) -> &Digest {
        &self.toprf_key
    }

    pub fn has_spent(&self, fee: &Hash) -> bool {
        self.spent.contains(fee)
    }

    /// True for any key ever registered in `gap_tree` (including expired global handles).
    pub fn has_key(&self, name_key: &Digest) -> bool {
        *name_key != LEAST && self.by_lo.contains_key(&number(name_key))
    }

    /// True if `entry` is a `GlobalHandle` strictly past its post-expiry grace period
    /// (`entry.lease_expiry.saturating_add(grace_slots) < self.slot`).
    pub fn is_lapsed_global(&self, entry: &Entry, grace_slots: u64) -> bool {
        entry.mode == Mode::GlobalHandle && entry.lease_expiry.saturating_add(grace_slots) < self.slot
    }

    /// True if `name_key` blocks registration of `mode` at `self.slot` under `grace_slots`.
    /// Lapsed global handles (`lease_expiry + grace_slots < slot`) may be replaced in place by
    /// another `GlobalHandle` registration.
    pub fn is_taken_for_registration(&self, name_key: &Digest, mode: Mode, grace_slots: u64) -> bool {
        match self.entry_raw(name_key) {
            None => false,
            Some(old) => !(old.mode == Mode::GlobalHandle
                && mode == Mode::GlobalHandle
                && self.is_lapsed_global(old, grace_slots)),
        }
    }

    /// Dense 1-based Merkle slot of `name_key` in both `gap_tree` and `rec_tree`.
    pub fn slot_of(&self, name_key: &Digest) -> Option<u64> {
        if *name_key == LEAST {
            return None;
        }
        self.by_lo.get(&number(name_key)).copied()
    }

    /// Last reachable clock, including it. A deadline beyond the word
    /// range permits the whole remaining interval. Since `slot` never decreases and
    /// `EnqueueForced` requires `enqueued_slot == slot`, the queue front is always the oldest.
    pub fn last_clock(&self) -> u64 {
        self.queue
            .front()
            .map_or(u64::MAX, |f| f.enqueued_slot.saturating_add(self.window - 1))
    }

    pub fn batch_seq(&self) -> u64 {
        self.batch_seq
    }

    /// Raw stored entry at `name_key`, even if it is an expired `GlobalHandle`.
    pub fn entry_raw(&self, name_key: &Digest) -> Option<&Entry> {
        let idx = self.slot_of(name_key)?;
        self.entries.get((idx - 1) as usize)
    }

    /// Active entry at `name_key`. Expired `GlobalHandle` leases (`lease_expiry <= slot`)
    /// stop resolving at read time while remaining in the gap and record trees.
    pub fn entry(&self, name_key: &Digest) -> Option<&Entry> {
        let e = self.entry_raw(name_key)?;
        if e.mode == Mode::GlobalHandle && e.lease_expiry <= self.slot {
            None
        } else {
            Some(e)
        }
    }

    /// All registered entries in insertion order (`1..=N`), matching `vpir::Index`.
    pub fn live_entries(&self) -> &[Entry] {
        &self.entries
    }

    /// Total registered slot count (`gap_tree` tail is `len() + 1`).
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// What L1 ordered and nobody has taken yet, the oldest first.
    pub fn queue(&self) -> impl Iterator<Item = &Forced> {
        self.queue.iter()
    }

    /// Current `(head, tail)` indices into `queue_tree` (`(0, 0)` when empty).
    pub fn queue_indices(&self) -> (u64, u64) {
        if self.queue.is_empty() {
            (0, 0)
        } else {
            (self.queue_head_idx, self.queue_head_idx + self.queue.len() as u64)
        }
    }

    pub fn queue_tree_root(&self) -> Digest {
        self.queue_tree.root()
    }

    pub fn queue_path(&self, slot: u64) -> [Digest; 32] {
        self.queue_tree.merkle_path(slot)
    }

    pub fn gap_leaf(&self, slot: u64) -> GapLeaf {
        self.gaps.get(slot as usize).copied().unwrap_or(GapLeaf::EMPTY)
    }

    /// Locate the unique gap `(slot, leaf)` with `leaf.lo < name_key < leaf.hi` (non-membership).
    pub fn find_containing_gap(&self, name_key: &Digest) -> Option<(u64, GapLeaf)> {
        if *name_key == LEAST || *name_key == MOST {
            return None;
        }
        let target = number(name_key);
        let (_, &slot) = self.by_lo.range(..=target).next_back()?;
        let leaf = self.gaps[slot as usize];
        if number(&leaf.lo) < target && target < number(&leaf.hi) {
            Some((slot, leaf))
        } else {
            None
        }
    }

    pub fn gap_path(&self, slot: u64) -> [Digest; 32] {
        self.gap_tree.merkle_path(slot)
    }

    pub fn rec_path(&self, slot: u64) -> [Digest; 32] {
        self.rec_tree.merkle_path(slot)
    }

    pub fn nf_path(&self, fee: &Hash) -> (bool, Box<[Root; 256]>) {
        self.nf_tree.path_of(fee)
    }

    /// Depth-32 `SortedGapTree` root.
    pub fn gap_root(&self) -> Digest {
        self.gap_tree.root()
    }

    /// Depth-32 record Merkle root over `"DRGDIR/REC/v3"` leaves at slots `1..=N`.
    pub fn record_root(&self) -> Digest {
        self.rec_tree.root()
    }

    /// Constant zero: lease expiry is evaluated at read/update time against `slot`.
    pub fn wheel_commitment(&self) -> Digest {
        LEAST
    }

    /// Queue commitment: zero when empty, else `TurboSHAKE256("DRGDIR/QUEUE/v3" || root || head || tail || oldest_slot)`.
    pub fn queue_head(&self) -> Digest {
        let Some(front) = self.queue.front() else {
            return LEAST;
        };
        let tail = self.queue_head_idx + self.queue.len() as u64;
        hash(&[
            QUEUE,
            &self.queue_tree.root(),
            &self.queue_head_idx.to_le_bytes(),
            &tail.to_le_bytes(),
            &front.enqueued_slot.to_le_bytes(),
        ])
    }

    /// 256-level `TurboShake12` sparse Merkle root of spent fee nullifiers, zero-padded to 50 bytes.
    pub fn nullifier_root(&self) -> Digest {
        wide(&self.nf_tree.root())
    }

    pub fn receipts(&self) -> &[Receipt] {
        &self.receipts
    }

    /// Oldest-first `O(1)` rolling `"DRGDIR/RECEIPT/v3"` chain.
    pub fn receipts_root(&self) -> Digest {
        self.receipts_root
    }

    /// What [`Self::commitment`] is of.
    pub fn preimage(&self) -> [u8; PREIMAGE] {
        let parts: [&[u8]; 12] = [
            STATE, &self.gap_root(), &self.record_root(), &self.wheel_commitment(), &self.queue_head(),
            &self.toprf_key, &self.epoch.to_le_bytes(), &self.batch_seq.to_le_bytes(),
            &self.nullifier_root(), &self.receipts_root(), &self.slot.to_le_bytes(), &self.window.to_le_bytes(),
        ];
        parts.concat().try_into().expect("parts of fixed lengths")
    }

    /// The account's commitment.
    pub fn commitment(&self) -> Digest {
        hash(&[&self.preimage()])
    }

    fn refusal(&self, grace_slots: u64, good: bool, r: &Registration) -> Option<Refusal> {
        if !good {
            Some(Refusal::Proof)
        } else if r.name_key == LEAST || r.name_key == MOST {
            Some(Refusal::KeyOutOfDomain)
        } else if self.is_taken_for_registration(&r.name_key, r.mode, grace_slots) {
            Some(Refusal::KeyTaken)
        } else if self.spent.contains(&r.fee_nullifier) {
            Some(Refusal::FeeSpent)
        } else if r.mode == Mode::GlobalHandle && r.lease_expiry <= self.slot {
            Some(Refusal::LeaseOver)
        } else {
            None
        }
    }

    fn has_seq_room(&self, name_key: &Digest) -> Result<(), No> {
        if let Some(old) = self.entry_raw(name_key) {
            if old.seq == u64::MAX {
                return Err(No::Seq { now: old.seq });
            }
        }
        Ok(())
    }

    /// Whether the clock may come to `slot`: it does not go back, and nothing in the queue is due by then.
    fn may_reach(&self, slot: u64) -> Result<(), No> {
        if slot < self.slot {
            return Err(No::SlotGoesBack);
        }
        match self.queue.iter().find(|f| slot.saturating_sub(f.enqueued_slot) >= self.window) {
            Some(f) => Err(No::Overdue { enqueued_slot: f.enqueued_slot }),
            None => Ok(()),
        }
    }

    fn insert_or_replace(&mut self, r: &Registration) {
        if let Some(idx) = self.slot_of(&r.name_key) {
            // Post-grace in-place replacement of a lapsed global handle: gap_tree stays unchanged,
            // record_seq advances by 1, and fee_nullifier is spent.
            self.spent.insert(r.fee_nullifier);
            self.nf_tree.insert(&r.fee_nullifier);
            let e = &mut self.entries[(idx - 1) as usize];
            e.mode = r.mode;
            e.seq += 1;
            e.owner_pin = r.owner_pin;
            e.ciphertext_digest = r.ciphertext_digest;
            e.blob_digest = r.blob_digest;
            e.lease_expiry = r.lease_expiry;
            let leaf = e.leaf_hash();
            self.rec_tree.set_leaf(idx, leaf);
            return;
        }
        let (split_slot, old_gap) = self
            .find_containing_gap(&r.name_key)
            .expect("validated open-domain fresh key lies in a gap");
        let tail_slot = self.gaps.len() as u64;
        let lo_gap = GapLeaf { lo: old_gap.lo, hi: r.name_key };
        let hi_gap = GapLeaf { lo: r.name_key, hi: old_gap.hi };
        self.gaps[split_slot as usize] = lo_gap;
        self.gaps.push(hi_gap);
        self.by_lo.insert(number(&r.name_key), tail_slot);
        self.gap_tree.set_leaf(split_slot, lo_gap.hash());
        self.gap_tree.set_leaf(tail_slot, hi_gap.hash());

        self.spent.insert(r.fee_nullifier);
        self.nf_tree.insert(&r.fee_nullifier);

        let entry = Entry {
            name_key: r.name_key,
            mode: r.mode,
            seq: 1,
            owner_pin: r.owner_pin,
            ciphertext_digest: r.ciphertext_digest,
            blob_digest: r.blob_digest,
            lease_expiry: r.lease_expiry,
        };
        self.rec_tree.set_leaf(tail_slot, entry.leaf_hash());
        self.entries.push(entry);
    }

    /// Do `action`, or leave everything as it was. A receipt is of an entry of the queue that was taken and not registered.
    pub fn step(&mut self, judge: &impl Judge, action: &Action) -> Result<Option<Receipt>, No> {
        let max_term = judge.max_lease_term();
        let grace_slots = judge.grace_slots();
        match action {
            Action::Register(r, proof, paid) => {
                if r.mode == Mode::GlobalHandle
                    && (!*paid || max_term == 0 || r.lease_expiry > self.slot.saturating_add(max_term))
                {
                    return Err(No::LeaseTermOrPay);
                }
                self.has_seq_room(&r.name_key)?;
                if let Some(why) = self.refusal(grace_slots, r.certified(judge, &self.toprf_key, proof), r) {
                    return Err(No::Refused(why));
                }
                self.insert_or_replace(r);
            }
            Action::Update(u, shown, paid) => {
                let slot = self.slot;
                let idx = self.slot_of(&u.name_key).ok_or(No::NoSuchName)?;
                let e = &mut self.entries[(idx - 1) as usize];
                if !u.authorized(&judge.home(), &e.owner_pin, shown) {
                    return Err(No::NotTheOwners);
                }
                if e.seq.checked_add(1) != Some(u.seq) {
                    return Err(No::Seq { now: e.seq });
                }
                if e.mode == Mode::GlobalHandle {
                    if *paid {
                        if max_term == 0
                            || slot > e.lease_expiry.saturating_add(grace_slots)
                            || u.lease_expiry <= slot
                            || u.lease_expiry > slot.saturating_add(max_term)
                        {
                            return Err(No::LeaseTermOrPay);
                        }
                    } else {
                        if e.lease_expiry <= slot {
                            return Err(No::LeaseOver);
                        }
                        if u.lease_expiry != e.lease_expiry {
                            return Err(No::LeaseTermOrPay);
                        }
                    }
                }
                (e.seq, e.owner_pin, e.ciphertext_digest, e.blob_digest, e.lease_expiry) =
                    (u.seq, u.owner_pin, u.ciphertext_digest, u.blob_digest, u.lease_expiry);
                let leaf = e.leaf_hash();
                self.rec_tree.set_leaf(idx, leaf);
            }
            Action::EnqueueForced(f, payload, paid) => {
                if f.enqueued_slot != self.slot {
                    return Err(No::NotNow);
                }
                if Forced::digest(payload) != f.payload_digest {
                    return Err(No::AnotherPayload);
                }
                if !f.of.certified(judge, &self.toprf_key, payload) {
                    return Err(No::Refused(Refusal::Proof));
                }
                if f.of.name_key == LEAST || f.of.name_key == MOST {
                    return Err(No::Refused(Refusal::KeyOutOfDomain));
                }
                if f.of.mode == Mode::GlobalHandle
                    && (!*paid
                        || max_term == 0
                        || f.of.lease_expiry <= self.slot
                        || f.of.lease_expiry > self.slot.saturating_add(max_term))
                {
                    return Err(No::LeaseTermOrPay);
                }
                let tail = self.queue_head_idx + self.queue.len() as u64;
                self.queue_tree.set_leaf(tail, f.leaf_hash());
                self.queue.push_back(f.clone());
            }
            Action::DrainForced(payload) => {
                let f = self.queue.front().ok_or(No::QueueEmpty)?;
                if Forced::digest(payload) != f.payload_digest {
                    return Err(No::AnotherPayload);
                }
                if f.of.mode == Mode::GlobalHandle
                    && f.of.lease_expiry > f.enqueued_slot.saturating_add(max_term)
                {
                    return Err(No::LeaseTermOrPay);
                }
                let good = f.of.certified(judge, &self.toprf_key, payload);
                let why = self.refusal(grace_slots, good, &f.of);
                if why.is_none() {
                    self.has_seq_room(&f.of.name_key)?;
                }
                let f = self.queue.pop_front().expect("it was there");
                let head_idx = self.queue_head_idx;
                self.queue_tree.set_leaf(head_idx, LEAST);
                if self.queue.is_empty() {
                    self.queue_head_idx = 0;
                } else {
                    self.queue_head_idx += 1;
                }
                match why {
                    None => self.insert_or_replace(&f.of),
                    Some(reason) => {
                        let receipt = Receipt {
                            enqueued_slot: f.enqueued_slot,
                            settled_slot: self.slot,
                            name_key: f.of.name_key,
                            fee_nullifier: f.of.fee_nullifier,
                            reason,
                        };
                        self.receipts_root = receipt.fold_onto(&self.receipts_root);
                        self.receipts.push(receipt.clone());
                        return Ok(Some(receipt));
                    }
                }
            }
            Action::AdvanceClock(to) => {
                self.may_reach(*to)?;
                self.slot = *to;
            }
            Action::SealBatch(at) => {
                self.may_reach(*at)?;
                self.slot = *at;
                self.batch_seq = self.batch_seq.wrapping_add(1);
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};
    use dsig_sheetpan::sorted_gap_nft::SortedGapTree;

    // This fixture models a trusted certificate issuer with a pinned lease policy.
    struct Issuer;
    const HOME: Digest = [11; 50];
    const TOP: Digest = [1; 50];
    const CERT: &[u8] = b"test/locator/v3";
    const TEST_MAX_TERM: u64 = 1_000;
    const TEST_GRACE: u64 = 10;

    fn sign(key: u8, msg: &[u8], ctx: &[u8]) -> Vec<u8> {
        let (mut pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[key; 32]);
        pk.extend(ml_dsa_sign_deterministic(&sk, msg, ctx).unwrap());
        pk
    }

    fn pin(key: u8) -> PrincipalPin {
        principal_pin(&ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[key; 32]).0)
    }

    impl Judge for Issuer {
        fn home(&self) -> Digest { HOME }

        fn certified_key(&self, top: &Digest, statement: &Digest, proof: &[u8]) -> Option<(Mode, Digest)> {
            let (derived, signed) = proof.split_at_checked(51)?;
            let (pk, sig) = signed.split_at_checked(MLDSA44_PK_LEN)?;
            let mode = match derived[0] {
                0 => Mode::ScopedSecret,
                1 => Mode::ScopedPublic,
                2 => Mode::GlobalHandle,
                3 => Mode::WebAttested,
                _ => return None,
            };
            let msg = hash(&[top, statement, derived]);
            (principal_pin(pk) == pin(77) && mldsa44_verify(pk, &msg, CERT, sig))
                .then(|| (mode, derived[1..].try_into().unwrap()))
        }

        fn max_lease_term(&self) -> u64 { TEST_MAX_TERM }
        fn grace_slots(&self) -> u64 { TEST_GRACE }
    }

    fn certificate(r: &Registration, mode: Mode, key: Digest) -> Vec<u8> {
        let mut derived = vec![mode as u8];
        derived.extend(key);
        derived.extend(sign(77, &hash(&[&TOP, &r.statement(&HOME, &TOP), &derived]), CERT));
        derived
    }

    fn signed(u: Update, owner: u8, paid: bool) -> Action {
        let shown = sign(owner, &u.digest(&HOME), UPDATE_CONTEXT);
        Action::Update(u, shown, paid)
    }

    fn reg(k: u8, mode: Mode, lease_expiry: u64) -> Registration {
        let mut name_key = [0; 50];
        name_key[49] = k;
        Registration {
            name_key,
            mode,
            owner_pin: [k; 32],
            ciphertext_digest: [k ^ 1; 32],
            blob_digest: [k ^ 2; 32],
            lease_expiry,
            fee_nullifier: [k ^ 3; 32],
        }
    }

    fn register(r: &Registration) -> Action {
        Action::Register(r.clone(), certificate(r, r.mode, r.name_key), r.mode == Mode::GlobalHandle)
    }

    fn forced(enqueued_slot: u64, of: Registration) -> (Forced, Vec<u8>) {
        let payload = certificate(&of, of.mode, of.name_key);
        let payload_digest = Forced::digest(&payload);
        (Forced { enqueued_slot, of, payload_digest }, payload)
    }

    fn update(r: &Registration, seq: u64, owner_pin: Hash, lease_expiry: u64) -> Update {
        Update { name_key: r.name_key, seq, owner_pin, ciphertext_digest: [8; 32], blob_digest: [9; 32], lease_expiry }
    }

    /// Nothing changes where a step is refused.
    fn refused(d: &mut Directory, a: &Action) -> No {
        let before = d.clone();
        let no = d.step(&Issuer, a).unwrap_err();
        assert_eq!(*d, before);
        no
    }

    /// Directory roots agree bit-for-bit with `SortedGapTree`, `vpir::VpirSnapshot`,
    /// and oldest-first receipt folding.
    #[test]
    fn the_commitment_matches_sorted_gap_and_vpir_genesis() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        let mut sgt = SortedGapTree::new(32).unwrap();
        assert_eq!(d.gap_root(), sgt.root());
        assert_eq!(d.nullifier_root(), oblivious_naming::vpir::empty_nullifier_root());
        assert_eq!(d.wheel_commitment(), LEAST);
        let ctx = oblivious_naming::vpir::EpochContext {
            queue_head: LEAST,
            toprf_key_commit: [1; 50],
            batch_seq: 0,
        };
        let snap = oblivious_naming::vpir::VpirSnapshot::living([2; 32], 0, ctx, vec![]).unwrap();
        assert_eq!(d.commitment(), snap.dir_state_commit().unwrap());

        let r9 = reg(9, Mode::GlobalHandle, 500);
        let r5 = reg(5, Mode::WebAttested, 0);
        d.step(&Issuer, &register(&r9)).unwrap();
        sgt.apply_batch(&[r9.name_key]).unwrap();
        assert_eq!(d.gap_root(), sgt.root());
        d.step(&Issuer, &register(&r5)).unwrap();
        sgt.apply_batch(&[r5.name_key]).unwrap();
        assert_eq!(d.gap_root(), sgt.root());

        d.step(&Issuer, &Action::SealBatch(7)).unwrap();
        // Queue a duplicate key with valid cert (F1 enforces valid cert at enqueue).
        let r_dup = Registration { fee_nullifier: [88; 32], lease_expiry: 900, ..r9.clone() };
        let (f, payload) = forced(7, r_dup);
        d.step(&Issuer, &Action::EnqueueForced(f, payload.clone(), true)).unwrap();
        assert_ne!(d.queue_head(), LEAST);
        let receipt = d.step(&Issuer, &Action::DrainForced(payload)).unwrap().unwrap();
        assert_eq!(d.queue_head(), LEAST);
        assert_eq!(d.queue_tree.root(), SparseTree400::new(LEAST).root());
        assert_eq!(d.receipts_root(), d.receipts.iter().fold(LEAST, |acc, r| r.fold_onto(&acc)));
        assert_eq!(receipt.reason, Refusal::KeyTaken);
    }

    #[test]
    fn notaryless_judge_verifies_modes_0_1_2_and_rejects_forgeries() {
        let policy = LeasePolicy { treasury: [55; 4], price: 1_000, max_term: 500, grace_slots: 10 };
        let seats: Vec<(Vec<u8>, _)> = (0u8..3)
            .map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[80 + i; 32]))
            .collect();
        let roster = ReceiptRoster::new(2, seats.iter().map(|(pk, _)| pk.clone()).collect()).unwrap();
        // Duplicate seat keys or threshold < 2 must be rejected.
        assert!(ReceiptRoster::new(1, seats.iter().map(|(pk, _)| pk.clone()).collect()).is_none());
        assert!(ReceiptRoster::new(2, vec![seats[0].0.clone(), seats[0].0.clone()]).is_none());
        let judge = NotarylessJudge::with_lease_and_roster(HOME, policy, roster);
        let mut d = Directory::genesis(TOP, FORCE_WINDOW);
        let (pk0, sk0) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[10; 32]);
        let (pk1, sk1) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[11; 32]);
        let (pk2, sk2) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[12; 32]);

        let r0 = Registration {
            name_key: NotarylessJudge::scoped_secret_key(&pk0),
            mode: Mode::ScopedSecret,
            owner_pin: principal_pin(&pk0),
            ciphertext_digest: [1; 32],
            blob_digest: [2; 32],
            lease_expiry: 0,
            fee_nullifier: [3; 32],
        };
        let sig0 = ml_dsa_sign_deterministic(&sk0, &r0.statement(&HOME, &TOP), SSEC_REGISTER_CONTEXT).unwrap();
        let cert0 = NotarylessJudge::encode_scoped_secret(&pk0, &sig0);
        d.step(&judge, &Action::Register(r0.clone(), cert0.clone(), false)).unwrap();

        let path = [0x42; 50];
        let pin1 = principal_pin(&pk1);
        let r1 = Registration {
            name_key: NotarylessJudge::scoped_public_key(&pin1, &path),
            mode: Mode::ScopedPublic,
            owner_pin: pin1,
            ciphertext_digest: [4; 32],
            blob_digest: [5; 32],
            lease_expiry: 0,
            fee_nullifier: [6; 32],
        };
        let sig1 = ml_dsa_sign_deterministic(&sk1, &r1.statement(&HOME, &TOP), SPUB_REGISTER_CONTEXT).unwrap();
        let cert1 = NotarylessJudge::encode_scoped_public(&pk1, &sig1, &path);
        d.step(&judge, &Action::Register(r1.clone(), cert1.clone(), false)).unwrap();

        let tag = [0x99u8; 32];
        let r2 = Registration {
            name_key: NotarylessJudge::global_handle_key_v2(&TOP, &tag),
            mode: Mode::GlobalHandle,
            owner_pin: principal_pin(&pk2),
            ciphertext_digest: [7; 32],
            blob_digest: [8; 32],
            lease_expiry: 100,
            fee_nullifier: [9; 32],
        };
        let sig2 = ml_dsa_sign_deterministic(&sk2, &r2.statement(&HOME, &TOP), GLOBAL_REGISTER_CONTEXT).unwrap();
        let make_drcer = |q: u16, digest: [u8; 32], signers: &[usize]| -> Vec<u8> {
            let msg = ReceiptRoster::receipt_message(&TOP, q, &r2.name_key, &pk2, &digest);
            let mut cert = RECEIPT_CERT_MAGIC.to_vec();
            cert.extend_from_slice(&q.to_le_bytes());
            cert.extend_from_slice(&digest);
            for &s in signers {
                cert.extend_from_slice(&ml_dsa_sign_deterministic(&seats[s].1, &msg, RECEIPT_SIGN_CONTEXT).unwrap());
            }
            cert
        };
        let good_drcer = make_drcer(0b101, [0x77; 32], &[0, 2]);
        let cert2 = NotarylessJudge::encode_global_handle_parts(&pk2, &sig2, &good_drcer);
        // Unpaid mode-2 registration refused; below-threshold & out-of-range mask refused!
        assert_eq!(d.step(&judge, &Action::Register(r2.clone(), cert2.clone(), false)), Err(No::LeaseTermOrPay));
        let under_cert = NotarylessJudge::encode_global_handle_parts(&pk2, &sig2, &make_drcer(0b001, [0x77; 32], &[0]));
        assert_eq!(d.step(&judge, &Action::Register(r2.clone(), under_cert, true)), Err(No::Refused(Refusal::Proof)));
        let highbit_cert = NotarylessJudge::encode_global_handle_parts(&pk2, &sig2, &make_drcer(0b1011, [0x77; 32], &[0, 1, 2]));
        assert_eq!(d.step(&judge, &Action::Register(r2.clone(), highbit_cert, true)), Err(No::Refused(Refusal::Proof)));
        d.step(&judge, &Action::Register(r2.clone(), cert2.clone(), true)).unwrap();

        // Tampering any byte of a fresh registration cert (auth sig or DRGCER04 receipt sig) fails at Register & EnqueueForced (F1).
        let r_bad = Registration { fee_nullifier: [99; 32], ..r2.clone() };
        let mut bad_cert = cert2.clone();
        bad_cert[1350] ^= 1;
        assert_eq!(d.step(&judge, &Action::Register(r_bad.clone(), bad_cert.clone(), true)), Err(No::Refused(Refusal::Proof)));
        let bad_forced = Forced { enqueued_slot: 0, of: r_bad.clone(), payload_digest: Forced::digest(&bad_cert) };
        assert_eq!(d.step(&judge, &Action::EnqueueForced(bad_forced, bad_cert, true)), Err(No::Refused(Refusal::Proof)));
        let mut bad_rcpt = cert2;
        *bad_rcpt.last_mut().unwrap() ^= 1;
        assert_eq!(d.step(&judge, &Action::Register(r_bad, bad_rcpt, true)), Err(No::Refused(Refusal::Proof)));
        assert_eq!(d.len(), 3);
    }

    #[test]
    fn a_key_is_registered_once_and_changed_by_its_owner_under_the_next_number() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        let r = Registration { owner_pin: pin(5), ..reg(5, Mode::WebAttested, 0) };
        assert_eq!(refused(&mut d, &Action::Register(r.clone(), vec![], false)), No::Refused(Refusal::Proof));
        d.step(&Issuer, &register(&r)).unwrap();
        assert_eq!(refused(&mut d, &register(&r)), No::Refused(Refusal::KeyTaken));
        let twice = Registration { fee_nullifier: r.fee_nullifier, ..reg(6, Mode::WebAttested, 0) };
        assert_eq!(refused(&mut d, &register(&twice)), No::Refused(Refusal::FeeSpent));
        for name_key in [LEAST, MOST] {
            let end = Registration { name_key, ..reg(7, Mode::WebAttested, 0) };
            assert_eq!(refused(&mut d, &register(&end)), No::Refused(Refusal::KeyOutOfDomain));
        }
        for seq in [0, 1, 3] {
            assert_eq!(refused(&mut d, &signed(update(&r, seq, r.owner_pin, 0), 5, false)), No::Seq { now: 1 });
        }
        let u = update(&r, 2, pin(6), 0);
        assert_eq!(refused(&mut d, &signed(u.clone(), 6, false)), No::NotTheOwners);
        let shown = sign(5, &u.digest(&HOME), UPDATE_CONTEXT);
        for changed in [
            Update { seq: 3, ..u.clone() },
            Update { owner_pin: pin(7), ..u.clone() },
            Update { ciphertext_digest: [11; 32], ..u.clone() },
            Update { blob_digest: [12; 32], ..u.clone() },
            Update { lease_expiry: 1, ..u.clone() },
        ] {
            assert_eq!(refused(&mut d, &Action::Update(changed, shown.clone(), false)), No::NotTheOwners);
        }
        let mut extended = shown.clone();
        extended.push(0);
        for wrong in [r.owner_pin.to_vec(), extended, sign(5, &u.digest(&[0; 50]), UPDATE_CONTEXT)] {
            assert_eq!(refused(&mut d, &Action::Update(u.clone(), wrong, false)), No::NotTheOwners);
        }
        let mut alias = d.clone();
        alias.entries[0].owner_pin[31] ^= 1;
        assert_eq!(refused(&mut alias, &Action::Update(u.clone(), shown.clone(), false)), No::NotTheOwners);
        d.step(&Issuer, &Action::Update(u.clone(), shown, false)).unwrap();
        assert_eq!(refused(&mut d, &signed(update(&r, 3, r.owner_pin, 0), 5, false)), No::NotTheOwners);
        d.step(&Issuer, &signed(update(&r, 3, pin(6), 0), 6, false)).unwrap();
        assert_eq!(d.entry(&r.name_key).unwrap().seq, 3);
    }

    #[test]
    fn registration_certifies_the_exact_derivation_and_payload() {
        let mut d = Directory::genesis(TOP, FORCE_WINDOW);
        let r = reg(3, Mode::GlobalHandle, 32);
        let proof = certificate(&r, r.mode, r.name_key);
        for changed in [
            Registration { mode: Mode::ScopedPublic, ..r.clone() },
            Registration { owner_pin: pin(4), ..r.clone() },
            Registration { fee_nullifier: [45; 32], ..r.clone() },
            Registration { name_key: [9; 50], ..r.clone() },
            Registration { ciphertext_digest: [1; 32], ..r.clone() },
            Registration { blob_digest: [8; 32], ..r.clone() },
            Registration { lease_expiry: 33, ..r.clone() },
        ] {
            assert_eq!(refused(&mut d, &Action::Register(changed, proof.clone(), true)), No::Refused(Refusal::Proof));
        }
        for other in [certificate(&r, Mode::ScopedSecret, r.name_key), certificate(&r, r.mode, [9; 50])] {
            assert_eq!(refused(&mut d, &Action::Register(r.clone(), other, true)), No::Refused(Refusal::Proof));
        }
        let mut other = Directory::genesis([3; 50], FORCE_WINDOW);
        assert_eq!(refused(&mut other, &Action::Register(r.clone(), proof, true)), No::Refused(Refusal::Proof));
    }

    #[test]
    fn spent_fees_receipts_slot_and_deadline_change_the_commitment() {
        let mut d = Directory::genesis(TOP, FORCE_WINDOW);
        let base = d.commitment();
        assert_ne!(base, Directory::genesis(TOP, FORCE_WINDOW + 1).commitment());
        d.step(&Issuer, &Action::AdvanceClock(1)).unwrap();
        assert_ne!(base, d.commitment());
        let r = reg(2, Mode::GlobalHandle, 2);
        d.step(&Issuer, &register(&r)).unwrap();
        d.step(&Issuer, &Action::AdvanceClock(2)).unwrap();
        assert!(d.entry(&r.name_key).is_none());
        let mut clean = Directory::genesis(TOP, FORCE_WINDOW);
        clean.step(&Issuer, &Action::AdvanceClock(2)).unwrap();
        assert_ne!(clean.commitment(), d.commitment());
        let before = d.commitment();
        let r_fresh_key = Registration { name_key: [77; 50], lease_expiry: 10, ..r };
        let (f, payload) = forced(2, r_fresh_key);
        d.step(&Issuer, &Action::EnqueueForced(f, payload.clone(), true)).unwrap();
        let receipt = d.step(&Issuer, &Action::DrainForced(payload)).unwrap().unwrap();
        assert_eq!(receipt.reason, Refusal::FeeSpent);
        assert_eq!(d.receipts(), &[receipt]);
        assert_ne!(d.commitment(), before);
        let after = d.commitment();
        d.receipts[0].reason = Refusal::Proof;
        d.receipts_root = d.receipts[0].fold_onto(&LEAST);
        assert_ne!(d.commitment(), after);
    }

    #[test]
    fn no_batch_is_sealed_while_an_entry_is_due() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        d.step(&Issuer, &Action::SealBatch(100)).unwrap();
        let (good, with) = forced(100, reg(5, Mode::GlobalHandle, 1_000));
        assert_eq!(refused(&mut d, &Action::EnqueueForced(Forced { enqueued_slot: 84, ..good.clone() }, with.clone(), true)), No::NotNow);
        d.step(&Issuer, &Action::EnqueueForced(good.clone(), with.clone(), true)).unwrap();
        let (again, with_again) = forced(100, Registration { fee_nullifier: [77; 32], ..good.of.clone() });
        // F1: forged payload refused at enqueue time, never blocks the queue!
        let (mut bad, mut with_bad) = forced(100, reg(6, Mode::GlobalHandle, 1_000));
        with_bad[40] ^= 1;
        bad.payload_digest = Forced::digest(&with_bad);
        assert_eq!(refused(&mut d, &Action::EnqueueForced(bad, with_bad.clone(), true)), No::Refused(Refusal::Proof));
        // Enqueue a registration whose lease expires before drain (slot 110 < drain slot 115).
        let (expiring, with_exp) = forced(100, reg(6, Mode::GlobalHandle, 110));
        d.step(&Issuer, &Action::EnqueueForced(again, with_again.clone(), true)).unwrap();
        d.step(&Issuer, &Action::EnqueueForced(expiring, with_exp.clone(), true)).unwrap();
        d.step(&Issuer, &Action::SealBatch(115)).unwrap();
        assert_eq!(refused(&mut d, &Action::SealBatch(116)), No::Overdue { enqueued_slot: 100 });
        assert_eq!(refused(&mut d, &Action::AdvanceClock(1_000)), No::Overdue { enqueued_slot: 100 });
        assert_eq!(refused(&mut d, &Action::DrainForced(with_bad)), No::AnotherPayload);
        assert_eq!(d.step(&Issuer, &Action::DrainForced(with)), Ok(None));
        assert_eq!(d.entry(&good.of.name_key).unwrap().seq, 1);
        assert_eq!(refused(&mut d, &Action::SealBatch(116)), No::Overdue { enqueued_slot: 100 });
        let why = |r: Option<Receipt>| r.map(|r| (r.enqueued_slot, r.settled_slot, r.reason)).unwrap();
        assert_eq!(why(d.step(&Issuer, &Action::DrainForced(with_again)).unwrap()), (100, 115, Refusal::KeyTaken));
        assert_eq!(why(d.step(&Issuer, &Action::DrainForced(with_exp)).unwrap()), (100, 115, Refusal::LeaseOver));
        d.step(&Issuer, &Action::SealBatch(116)).unwrap();
        assert_eq!(refused(&mut d, &Action::DrainForced(vec![])), No::QueueEmpty);
    }

    /// Two queues that differ in anything that decides what an entry does have two heads.
    #[test]
    fn the_queue_is_committed_with_all_that_an_entry_has() {
        let head = |f: Forced, p: Vec<u8>| {
            let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
            let paid = f.of.mode == Mode::GlobalHandle;
            d.step(&Issuer, &Action::EnqueueForced(f, p, paid)).unwrap();
            (d.queue_head(), d.commitment())
        };
        let r = reg(5, Mode::GlobalHandle, 1_000);
        let (f, p) = forced(0, r.clone());
        let with = |g: &dyn Fn(&mut Registration)| {
            let mut x = r.clone();
            g(&mut x);
            let (fx, px) = forced(0, x);
            head(fx, px)
        };
        let all = [
            head(f.clone(), p),
            with(&|x| x.owner_pin[0] ^= 1),
            with(&|x| x.ciphertext_digest[0] ^= 1),
            with(&|x| x.blob_digest[0] ^= 1),
            with(&|x| x.lease_expiry -= 1),
            with(&|x| x.fee_nullifier[0] ^= 1),
            with(&|x| x.name_key[0] ^= 1),
            with(&|x| x.mode = Mode::WebAttested),
        ];
        assert_eq!(all.iter().collect::<BTreeSet<_>>().len(), all.len());
    }

    #[test]
    fn global_lease_grace_renewal_and_post_grace_replacement_boundaries() {
        let mut d = Directory::genesis([1; 50], FORCE_WINDOW);
        let handle = Registration { owner_pin: pin(5), ..reg(5, Mode::GlobalHandle, 50) };
        let web = reg(4, Mode::WebAttested, 50);
        d.step(&Issuer, &register(&web)).unwrap();
        // Unpaid or over-term mode-2 registration refused.
        assert_eq!(refused(&mut d, &Action::Register(handle.clone(), certificate(&handle, Mode::GlobalHandle, handle.name_key), false)), No::LeaseTermOrPay);
        let over = Registration { lease_expiry: TEST_MAX_TERM + 1, ..handle.clone() };
        assert_eq!(refused(&mut d, &register(&over)), No::LeaseTermOrPay);
        d.step(&Issuer, &register(&handle)).unwrap();

        // Unpaid active update keeping lease_expiry = 50 succeeds; unpaid update lengthening lease fails!
        assert_eq!(refused(&mut d, &signed(update(&handle, 2, handle.owner_pin, 60), 5, false)), No::LeaseTermOrPay);
        d.step(&Issuer, &signed(update(&handle, 2, handle.owner_pin, 50), 5, false)).unwrap();

        // Advance to slot 50 (expired, inside grace [50..=60]): read-time hidden, unpaid update fails,
        // replacement during grace fails (KeyTaken).
        d.step(&Issuer, &Action::AdvanceClock(50)).unwrap();
        assert!(d.entry(&handle.name_key).is_none());
        assert!(d.entry(&web.name_key).is_some());
        assert_eq!(refused(&mut d, &signed(update(&handle, 3, handle.owner_pin, 50), 5, false)), No::LeaseOver);
        let repl_early = Registration { fee_nullifier: [70; 32], owner_pin: pin(6), lease_expiry: 120, ..handle.clone() };
        assert_eq!(refused(&mut d, &register(&repl_early)), No::Refused(Refusal::KeyTaken));

        // Last slot of grace (50 + TEST_GRACE = 60): paid renewal succeeds; replacement still 1 slot too early!
        d.step(&Issuer, &Action::AdvanceClock(60)).unwrap();
        assert_eq!(refused(&mut d, &register(&repl_early)), No::Refused(Refusal::KeyTaken));
        let mut d_renew = d.clone();
        d_renew.step(&Issuer, &signed(update(&handle, 3, handle.owner_pin, 160), 5, true)).unwrap();
        assert_eq!(d_renew.entry(&handle.name_key).unwrap().lease_expiry, 160);
        assert_eq!(d_renew.entry(&handle.name_key).unwrap().seq, 3);

        // One slot past grace (slot 61): renewal fails; unpaid replacement fails; paid replacement succeeds in place!
        d.step(&Issuer, &Action::AdvanceClock(61)).unwrap();
        assert_eq!(refused(&mut d, &signed(update(&handle, 3, handle.owner_pin, 160), 5, true)), No::LeaseTermOrPay);
        let repl_ok = Registration { fee_nullifier: [71; 32], owner_pin: pin(6), lease_expiry: 200, ..handle.clone() };
        let repl_cert = certificate(&repl_ok, Mode::GlobalHandle, repl_ok.name_key);
        assert_eq!(refused(&mut d, &Action::Register(repl_ok.clone(), repl_cert.clone(), false)), No::LeaseTermOrPay);
        let (gaps_before, len_before) = (d.gap_root(), d.len());
        d.step(&Issuer, &Action::Register(repl_ok.clone(), repl_cert, true)).unwrap();
        assert_eq!((d.gap_root(), d.len()), (gaps_before, len_before));
        let entry = d.entry(&handle.name_key).unwrap();
        assert_eq!((entry.seq, entry.owner_pin, entry.lease_expiry), (3, pin(6), 200));

        // Old owner's update signed before lapse (seq 3, old key 5) fails after replacement!
        assert_eq!(refused(&mut d, &signed(update(&handle, 3, handle.owner_pin, 200), 5, false)), No::NotTheOwners);
        assert_eq!(refused(&mut d, &signed(update(&handle, 4, handle.owner_pin, 200), 5, false)), No::NotTheOwners);

        // Drain of queued registration whose key lapses vs is renewed between enqueue and drain:
        let queued_reg = Registration { fee_nullifier: [72; 32], owner_pin: pin(7), lease_expiry: 300, ..handle.clone() };
        // Enqueue at slot 205 (inside grace [200..=210] of repl_ok)
        d.step(&Issuer, &Action::AdvanceClock(205)).unwrap();
        let (f_q, p_q) = forced(205, queued_reg.clone());
        d.step(&Issuer, &Action::EnqueueForced(f_q, p_q.clone(), true)).unwrap();
        // Branch A: owner renews at slot 208 -> drain at 211 returns KeyTaken!
        let mut d_a = d.clone();
        d_a.step(&Issuer, &Action::AdvanceClock(208)).unwrap();
        d_a.step(&Issuer, &signed(update(&handle, 4, pin(6), 400), 6, true)).unwrap();
        d_a.step(&Issuer, &Action::AdvanceClock(211)).unwrap();
        assert_eq!(d_a.step(&Issuer, &Action::DrainForced(p_q.clone())).unwrap().unwrap().reason, Refusal::KeyTaken);
        // Branch B: owner lets it lapse -> drain at slot 211 (200 + 10 < 211) replaces in place!
        let mut d_b = d.clone();
        d_b.step(&Issuer, &Action::AdvanceClock(211)).unwrap();
        assert_eq!(d_b.step(&Issuer, &Action::DrainForced(p_q)).unwrap(), None);
        assert_eq!((d_b.entry(&handle.name_key).unwrap().seq, d_b.entry(&handle.name_key).unwrap().owner_pin), (4, pin(7)));
    }
}
