// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private guardian enrollment and proof-only recovery.
//!
//! Freeze the wallet, call [`Enrollment::new`], then send its [`Invitation`] to each
//! guardian: the wallet's home and one digest of what only the owner holds. A guardian
//! keeps a [`GuardianBook`], which derives the sixteen events from the two and commits
//! to them under the wallet it was named. Keep the [`SaltedGuardianTree`] off the
//! ledger. At recovery each guardian releases by the wallet's home, the prover collects
//! the releases privately, and the request reaches the ledger with its [`Pqtr16Proof`]
//! in one turn.

mod pqtr16;
pub use pqtr16::Pqtr16Proof;

use std::collections::{BTreeMap, BTreeSet};
use dsig_field::{keccak::turboshake256, rng::XofRng};
use panzk_zkvm::solana_squared::guarded_wallet::Formula;
use pqtr_core::Slot;
use pqtr_sched::{Commitment, FraudProof, Master, Release, Tag};
use zeroize::Zeroizing;

use crate::floor::State;
use crate::policy::{Charter, Keys};
use crate::quorum::Gate;
use crate::{Digest, Refusal};

/// Exact wire byte length of a `pqtr_sched::Commitment` (`4 + 8 + 8 + 4 + 32 = 56 B`).
pub const GUARDIAN_COMMITMENT_BYTES: usize = 56;

/// RFC 9861 `TurboSHAKE256` domain byte (`0x1F`) shared with `ObliviousNamingCircuits.lean`.
const WA_TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Single-block (`11 + 32 + 4 + 56 = 103 B <= 135 B`) salted guardian leaf domain tag.
pub const WA_GUARDIAN_LEAF_TAG: &[u8; 11] = b"WA/GLEAF/v1";
/// Single-block (`11 + 50 + 50 = 111 B <= 135 B`) guardian Merkle internal node domain tag.
pub const WA_GUARDIAN_NODE_TAG: &[u8; 11] = b"WA/GNODE/v1";
pub const WA_GUARDIAN_POLICY_ROOT_TAG: &[u8; 12] = b"WA/GPROOT/v2";
const WIDTH: usize = 8;

fn ts256<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Zeroizing::new(Vec::with_capacity(total));
    for p in parts {
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; N];
    turboshake256(&buf, WA_TURBOSHAKE_DOMAIN, &mut out);
    out
}

/// Canonical 56-byte serialization of a guardian's `pqtr_sched::Commitment`.
pub fn encode_guardian_commitment(c: &Commitment) -> [u8; GUARDIAN_COMMITMENT_BYTES] {
    let mut out = [0u8; GUARDIAN_COMMITMENT_BYTES];
    out[0..4].copy_from_slice(&c.member.to_le_bytes());
    out[4..12].copy_from_slice(&c.chain_id.to_le_bytes());
    out[12..20].copy_from_slice(&c.epoch.to_le_bytes());
    out[20..24].copy_from_slice(&c.count.to_le_bytes());
    out[24..56].copy_from_slice(&c.root);
    out
}

/// Decode a 56-byte `pqtr_sched::Commitment`.
pub fn decode_guardian_commitment(bytes: &[u8; GUARDIAN_COMMITMENT_BYTES]) -> Commitment {
    Commitment {
        member: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        chain_id: u64::from_le_bytes(bytes[4..12].try_into().unwrap()),
        epoch: u64::from_le_bytes(bytes[12..20].try_into().unwrap()),
        count: u32::from_le_bytes(bytes[20..24].try_into().unwrap()),
        root: bytes[24..56].try_into().unwrap(),
    }
}

/// Single-block (`103 B <= 135 B`) 50-byte salted guardian leaf digest matching
/// `ObliviousNamingCircuits.leafHash` (`WA/GLEAF/v1 || leaf_salt32 || u32_le(seat_idx) || commitment56B`).
pub fn salted_guardian_leaf_digest(
    leaf_salt: &[u8; 32],
    seat_idx: u32,
    commitment_bytes: &[u8; GUARDIAN_COMMITMENT_BYTES],
) -> Digest {
    let idx_le = seat_idx.to_le_bytes();
    debug_assert_eq!(
        WA_GUARDIAN_LEAF_TAG.len() + leaf_salt.len() + idx_le.len() + commitment_bytes.len(),
        103
    );
    ts256::<50>(&[WA_GUARDIAN_LEAF_TAG, leaf_salt, &idx_le, commitment_bytes])
}

/// Single-block (`111 B <= 135 B`) 50-byte guardian Merkle internal node digest matching
/// `ObliviousNamingCircuits.nodeHash` (`WA/GNODE/v1 || left50 || right50`).
pub fn guardian_merkle_node_digest(left: &Digest, right: &Digest) -> Digest {
    debug_assert_eq!(WA_GUARDIAN_NODE_TAG.len() + left.len() + right.len(), 111);
    ts256::<50>(&[WA_GUARDIAN_NODE_TAG, left, right])
}

/// One 110-byte preimage, including the actual number of leaves.
pub fn compute_guardian_policy_root(salt: &[u8; 32], width: u64, spec: u64, tree: &Digest) -> Digest {
    ts256(&[WA_GUARDIAN_POLICY_ROOT_TAG, salt, &width.to_le_bytes(), &spec.to_le_bytes(), tree])
}

/// The whole public guardian policy. No signer, mask, gate or salt is serialized.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonymousGuardianCharter {
    pub guardian_policy_root: Digest,
}

impl AnonymousGuardianCharter {
    pub(crate) fn validate(&self) -> Result<(), Refusal> {
        if self.guardian_policy_root == [0; 50] {
            return Err(Refusal::Charter("missing anonymous guardian root"));
        }
        Ok(())
    }

    pub(crate) fn bind(&self, home: &Digest, address: &[u8; 32]) -> Digest {
        let assigned: Digest = ts256(&[b"WA/GADDR/v2", address, &self.guardian_policy_root]);
        ts256(&[b"WA/GCHART/v2", home, &assigned])
    }
}

/// What a guardian is sent. `home` is the wallet: its charter before enrollment, which
/// the guardian compares with the wallet it is asked to guard. `inner` commits to the
/// charter salt and the gate and tells the guardian neither.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Invitation {
    pub home: Digest,
    pub inner: Digest,
}

impl Invitation {
    fn of(home: &Digest, salt: &[u8; 32], spec: u64) -> Self {
        Self { home: *home, inner: ts256(&[b"WA/GINNER/v3", salt, &spec.to_le_bytes()]) }
    }

    /// The events of the wallet `home`. Whoever holds the invitation computes them;
    /// nobody is handed a schedule to take on trust.
    pub fn schedule(&self) -> GuardianSchedule {
        let scope: Digest = ts256(&[b"WA/GSCOPE/v3", &self.home, &self.inner]);
        let word = |i| u64::from_le_bytes(scope[i..i + 8].try_into().unwrap());
        GuardianSchedule { chain_id: word(0), epoch: word(8), lane_mask: word(16) }
    }
}

/// All tags of one PQTR epoch share the same chain and epoch.
/// XOR is a permutation of u64, so no two requests in a wallet share a round.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct GuardianSchedule {
    chain_id: u64,
    epoch: u64,
    lane_mask: u64,
}

impl GuardianSchedule {

    pub fn event(&self, lane: u64) -> Tag {
        Tag::round(Slot {
            chain_id: self.chain_id,
            epoch: self.epoch,
            round: self.lane_mask ^ lane,
            outcome: 0,
        })
    }

    /// Pass these tags to `pqtr_sched::Master::commit`. The sorted position of
    /// the event is independent of its claim lane.
    pub fn tags(&self) -> [Tag; 16] {
        std::array::from_fn(|i| self.event(i as u64))
    }

    fn matches(&self, c: &Commitment) -> bool {
        c.chain_id == self.chain_id && c.epoch == self.epoch && c.count == 16
    }
}

fn random_salt() -> Result<[u8; 32], Refusal> {
    let mut salt = [0; 32];
    XofRng::from_os().map_err(|_| Refusal::Recovery("guardian salt entropy unavailable"))?.fill(&mut salt);
    Ok(salt)
}

/// Private, single-use enrollment. The charter salt and every leaf salt are
/// sampled independently from the OS, never derived from each other.
pub struct Enrollment {
    home: Digest,
    salt: Zeroizing<[u8; 32]>,
    spec: u64,
}

impl Enrollment {
    pub fn new(charter: &Charter, gate: &Gate) -> Result<Self, Refusal> {
        if charter.anonymous_guardians.is_some() || !charter.recovery.guardians.is_empty() {
            return Err(Refusal::Charter("guardian policy already present"));
        }
        let mut draft = charter.clone();
        draft.recovery.recovery = Formula::Threshold(1, vec![]);
        Ok(Self {
            home: draft.guardian_home(),
            salt: Zeroizing::new(random_salt()?),
            spec: pqtr16::packed(gate)?,
        })
    }

    /// What each guardian is sent.
    pub fn invitation(&self) -> Invitation {
        Invitation::of(&self.home, &self.salt, self.spec)
    }

    pub fn schedule(&self) -> GuardianSchedule {
        self.invitation().schedule()
    }

    /// Install only the public root. The unused public formula is cleared.
    /// Check the frozen charter, count and schedule domain. A commitment alone
    /// cannot show that the issuer included every requested round.
    pub fn finish(self, charter: &mut Charter, guardians: [Commitment; WIDTH]) -> Result<SaltedGuardianTree, Refusal> {
        let mut draft = charter.clone();
        draft.recovery.recovery = Formula::Threshold(1, vec![]);
        if draft.anonymous_guardians.is_some() || draft.guardian_home() != self.home {
            return Err(Refusal::Charter("wallet changed during enrollment"));
        }
        let schedule = self.schedule();
        if guardians.iter().any(|c| !schedule.matches(c)) {
            return Err(Refusal::Charter("expected this wallet's 16-event schedule"));
        }
        if guardians.iter().map(|c| c.root).collect::<BTreeSet<_>>().len() != WIDTH {
            return Err(Refusal::Charter("a guardian twice"));
        }
        let mut salts = Zeroizing::new([[0; 32]; WIDTH]);
        for salt in salts.iter_mut() {
            *salt = random_salt()?;
        }
        let tree = SaltedGuardianTree { enrollment: self, salts, guardians };
        draft.anonymous_guardians = Some(AnonymousGuardianCharter { guardian_policy_root: tree.policy_root() });
        draft.validate()?;
        *charter = draft;
        Ok(tree)
    }
}

/// Private prover material. There is no opening or serialization method for a receiver.
pub struct SaltedGuardianTree {
    enrollment: Enrollment,
    salts: Zeroizing<[[u8; 32]; WIDTH]>,
    guardians: [Commitment; WIDTH],
}

impl SaltedGuardianTree {
    pub fn root(&self) -> Digest {
        let mut level: [Digest; WIDTH] = std::array::from_fn(|i| {
            salted_guardian_leaf_digest(&self.salts[i], i as u32, &encode_guardian_commitment(&self.guardians[i]))
        });
        for n in [4, 2, 1] {
            for i in 0..n {
                level[i] = guardian_merkle_node_digest(&level[i * 2], &level[i * 2 + 1]);
            }
        }
        level[0]
    }

    fn policy_root(&self) -> Digest {
        compute_guardian_policy_root(&self.enrollment.salt, WIDTH as u64, self.enrollment.spec, &self.root())
    }
}

/// A guardian's enrollments under one master secret, by the wallet each is for.
/// It commits and releases by a wallet's home alone and derives the events itself,
/// so every release it gives is an event of the wallet it was asked about.
pub struct GuardianBook {
    master: Master,
    member: u32,
    wallets: BTreeMap<Digest, Digest>,
}

impl GuardianBook {
    pub fn new(master: Master, member: u32) -> Self {
        Self { master, member, wallets: BTreeMap::new() }
    }

    /// The enrollments to keep: each wallet's home and the inner digest it came with.
    pub fn enrolled(&self) -> impl Iterator<Item = Invitation> + '_ {
        self.wallets.iter().map(|(home, inner)| Invitation { home: *home, inner: *inner })
    }

    /// Commit to the sixteen events of the wallet `invitation.home`. The guardian has
    /// compared that home with the wallet it means to guard. A wallet is enrolled once:
    /// a second invitation for it has to be the first.
    pub fn enroll(&mut self, invitation: &Invitation) -> Result<Commitment, Refusal> {
        if self.wallets.get(&invitation.home).is_some_and(|inner| *inner != invitation.inner) {
            return Err(Refusal::Recovery("this wallet is enrolled under another invitation"));
        }
        let commitment = self.epoch(invitation)?.commitment();
        self.wallets.insert(invitation.home, invitation.inner);
        Ok(commitment)
    }

    fn epoch(&self, invitation: &Invitation) -> Result<pqtr_sched::Epoch, Refusal> {
        self.master
            .commit(self.member, &invitation.schedule().tags())
            .map_err(|_| Refusal::Recovery("the guardian's schedule"))
    }

    /// The release for request `lane` of the wallet `home`. The guardian has established
    /// that this wallet's owner asks. No argument names an event: it is the wallet's.
    pub fn release(&self, home: &Digest, lane: u64) -> Result<Release, Refusal> {
        let inner = self.wallets.get(home).ok_or(Refusal::Recovery("the guardian is not enrolled for this wallet"))?;
        let invitation = Invitation { home: *home, inner: *inner };
        self.master
            .release(&self.epoch(&invitation)?, invitation.schedule().event(lane))
            .map_err(|_| Refusal::Recovery("no event of this wallet has that lane"))
    }
}

impl State {
    /// A request and its opening, in one turn. The receiver reads the charter and the
    /// seat's next lane from its own state; the proof is for that lane and these keys.
    /// Only an accepted proof takes the lane and replaces a request that stands, so a
    /// poster without the guardians' quorum changes nothing. The timelock starts here.
    pub fn open_anonymous(&mut self, charter: &Charter, seat: u32, keys: &Keys, proof: &Pqtr16Proof) -> Result<(), Refusal> {
        let lane = self.next_lane(seat)?;
        let ready = self.clock.checked_add(charter.timelock()).ok_or(Refusal::Overflow)?;
        proof.verify(charter, seat, lane, keys)?;
        self.place(seat, keys)?;
        self.seats[seat as usize].claim.as_mut().expect("the request just placed").ready = Some(ready);
        Ok(())
    }
}
