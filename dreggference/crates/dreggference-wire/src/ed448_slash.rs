// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc layouts for on-chain `Ed448` operator identity (`OperatorNodeIdentity`) and chunked
//! `Ed448` fraud slashing (`OPEN` / `STEP` / `FINALIZE_ED448_FRAUD_SLASH`).
//!
//! A strict software `Ed448` verification costs several million compute units in SBPF bytecode,
//! over the `1.4M CU` per-transaction ceiling, so every verification runs as an
//! [`Ed448VerifyCursor`](dregg_id::ed448::Ed448VerifyCursor) resident in a temporary
//! [`Ed448Job`] PDA and is advanced by `STEP` transactions, each below [`MAX_TX_CU`].
//!
//! Lifecycle:
//! 1. `REGISTER_OPERATOR_NODE_ID` (bonded operator signs): creates `OperatorNodeIdentity`
//!    (`verified = 0`) and a proof-of-possession job over [`pop_message`].
//!    `ROTATE_OPERATOR_NODE_ID` (the identity's operator signs) opens a proof-of-possession job
//!    for a new key set over [`rotate_message`]; its `FINALIZE` makes the new keys current and
//!    keeps the replaced ones slashable until [`OperatorNodeIdentity::prev_valid_until_slot`].
//! 2. `STEP_ED448_FRAUD_SLASH` (anyone): advances any job's cursor.
//! 3. `FINALIZE_ED448_FRAUD_SLASH`: for a PoP job sets `verified = 1`; for a fraud job, if all
//!    required statement signatures verified, records the `opslash` replay marker and slashes the
//!    operator's `$DREGG` bond to challenger + treasury. The job PDA is closed in every outcome.
//!
//! Two classes of on-chain fraud conviction are supported, both with **zero honest-operator framing
//! risk** (no challenger choice of witness bytes can ever convict an honest operator's signed
//! `FraudStatement`):
//! - [`purpose::COMPUTATIONAL_FAULT`] (`2`): a single accused-signed `FraudStatement` accompanied
//!   by a compact (`<= 600 B`), self-verifying mathematical fault witness (`DRGCFLT1`) bound via
//!   collision-resistant `BLAKE3` / `SHAKE256` directly to `stmt.payload_digest`, proving that the
//!   operator's own signed commitment violates its algebraic invariant (`CorruptDropletStrip` over
//!   `F_{M31}` or `OffCodewordShare` / `ForgedKingRoot` `SCRAPE` dual-parity over `F_{M61}`).
//! - [`purpose::EQUIVOCATION`] (`3`): two `FraudStatement`s signed by the operator for the same
//!   `(kind, epoch, session_id, round_or_step, accused_operator)` slot with different
//!   `payload_digest`s.

use dregg_id::ed448::{ED448_VERIFY_CURSOR_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use dregg_id::slash::{FraudKind, FraudStatement};
use dregg_id::x448::X448_LEN;

/// `[SEED_NODE_ID, operator]`: the operator's on-chain `Ed448` / `X448` / PQ identity.
pub const SEED_NODE_ID: &[u8] = b"nodeid";
/// `[SEED_ED448_JOB, job_digest, owner]`: temporary per-owner resumable verification job
/// (`owner = operator` for PoP jobs, `owner = challenger` for fraud jobs). Scoping each job PDA by
/// `owner` prevents `OPEN` slot-squatting while `[SEED_OPSLASH, operator, digest]` still enforces
/// at-most-once slashing per `(operator, digest)`.
pub const SEED_ED448_JOB: &[u8] = b"ed448job";
/// `[SEED_SLASH_BURN_SINK]`: unspendable program-derived burn sink PDA. No instruction ever debits
/// this account, so challenger anti-grief bonds forfeited on `REJECTED` are permanently burned.
pub const SEED_SLASH_BURN_SINK: &[u8] = b"slash_burn";
/// Discriminator of [`OperatorNodeIdentity`].
pub const NODE_ID_DISC: [u8; 8] = *b"DRGNDID1";
/// Discriminator of [`Ed448Job`].
pub const ED448_JOB_DISC: [u8; 8] = *b"DRGEDJB1";
/// RFC 8032 `Ed448` context for the registration proof of possession.
pub const POP_CONTEXT: &[u8] = b"DRGNDID1";
/// Domain prefix of the proof-of-possession message.
pub const POP_DOMAIN: &[u8; 12] = b"DRGNDID1/POP";
/// Length of [`pop_message`].
pub const POP_MESSAGE_LEN: usize = 12 + 32 + 32 + X448_LEN + 32;
/// Domain prefix of the rotation proof-of-possession message (signed under [`POP_CONTEXT`]).
pub const ROTATE_DOMAIN: &[u8; 12] = b"DRGNDID1/ROT";
/// Length of [`rotate_message`].
pub const ROTATE_MESSAGE_LEN: usize = 12 + 32 + 32 + 8 + PUBLIC_KEY_LEN + PUBLIC_KEY_LEN + 32 + X448_LEN + 32;
/// Number of slots (`challenge_window_slots + MAX_RECEIPT_FUTURE_SKEW_SLOTS + 1`) a rotation at
/// slot `R` must retain the replaced key set in the half-open `[R, prev_valid_until_slot)`
/// interval so every pre-rotation receipt (dated up to `R + MAX_RECEIPT_FUTURE_SKEW_SLOTS`)
/// remains slashable through its inclusive last challenge slot `R + 10 + challenge_window_slots`.
pub const fn rotation_accountability_slots(challenge_window_slots: u64) -> Option<u64> {
    match challenge_window_slots.checked_add(crate::protocol::MAX_RECEIPT_FUTURE_SKEW_SLOTS) {
        Some(span) => span.checked_add(1),
        None => None,
    }
}

/// Minimum slots from one completed rotation to the next (about one day at 400 ms slots). A
/// rotation also waits for the previous key set's slashing window to close, so at most one
/// replaced key set is ever live beside the current one.
pub const MIN_NODE_ROTATION_INTERVAL_SLOTS: u64 = 216_000;

/// Mainnet per-transaction compute ceiling.
pub const MAX_TX_CU: u32 = 1_400_000;
/// Default `STEP` budget in cursor units (one unit ~ one Straus bit-iteration).
pub const DEFAULT_STEP_UNITS: u16 = 56;
/// Hard cap on a caller-chosen `STEP` budget.
pub const MAX_STEP_UNITS: u16 = 64;
/// Minimum anti-grief challenger bond (lamports, `0.05 SOL`) escrowed in `Ed448Job` on
/// `OPEN_ED448_FRAUD_SLASH`. Returned to the challenger on `ACCEPTED`; forfeited to the
/// unspendable `[SEED_SLASH_BURN_SINK]` burn PDA on `REJECTED` so false-accusation griefs are
/// strictly unprofitable and never enrich the accused operator.
pub const MIN_CHALLENGER_SLASH_BOND: u64 = 50_000_000;

/// Instruction opcodes (`21..=25`).
pub mod ix {
    pub const ROTATE_OPERATOR_NODE_ID: u8 = 21;
    pub const REGISTER_OPERATOR_NODE_ID: u8 = 22;
    pub const OPEN_ED448_FRAUD_SLASH: u8 = 23;
    pub const STEP_ED448_FRAUD_SLASH: u8 = 24;
    pub const FINALIZE_ED448_FRAUD_SLASH: u8 = 25;
}

/// What an [`Ed448Job`] proves when its cursor accepts.
pub mod purpose {
    /// Registration proof of possession of `ed448_pk`.
    pub const POP: u8 = 1;
    /// Single accused-signed `FraudStatement` + verified mathematical fault witness (`DRGCFLT1`).
    pub const COMPUTATIONAL_FAULT: u8 = 2;
    /// Two conflicting accused-signed `FraudStatement`s (equivocation).
    pub const EQUIVOCATION: u8 = 3;
    /// Rotation proof of possession of the new `ed448_pk` held in the job's [`super::rotation`]
    /// region.
    pub const ROTATE_POP: u8 = 4;
}

/// Job-level verdict (the cursor holds the per-signature state).
pub mod job_state {
    pub const RUNNING: u8 = 0;
    pub const ACCEPTED: u8 = 1;
    pub const REJECTED: u8 = 2;
}

/// Proof-of-possession message:
/// `"DRGNDID1/POP" || operator || pq_root || x448_pk || mldsa44_pk_hash`, signed by `ed448_pk`
/// under [`POP_CONTEXT`]. Binding the Solana operator key prevents a third party from registering
/// someone else's `Ed448` key; binding `pq_root`, `x448_pk` and `mldsa44_pk_hash` pins the full
/// identity that `OperatorId`, the transport handshake and receipt slashing commit to.
pub fn pop_message(
    operator: &[u8; 32],
    pq_root: &[u8; 32],
    x448_pk: &[u8; X448_LEN],
    mldsa44_pk_hash: &[u8; 32],
) -> [u8; POP_MESSAGE_LEN] {
    let mut m = [0u8; POP_MESSAGE_LEN];
    m[..12].copy_from_slice(POP_DOMAIN);
    m[12..44].copy_from_slice(operator);
    m[44..76].copy_from_slice(pq_root);
    m[76..76 + X448_LEN].copy_from_slice(x448_pk);
    m[76 + X448_LEN..].copy_from_slice(mldsa44_pk_hash);
    m
}

/// Rotation proof-of-possession message:
/// `"DRGNDID1/ROT" || program || operator || generation_le8 || prev_ed448_pk || new_ed448_pk ||`
/// `new_pq_root || new_x448_pk || new_mldsa44_pk_hash`, signed by `new_ed448_pk` under
/// [`POP_CONTEXT`]. The program id ties it to one deployment; `generation` (the identity's
/// rotation count before this one) and the key it replaces make it single-use, so a captured
/// rotation cannot be replayed to roll an identity back to an earlier key set.
#[allow(clippy::too_many_arguments)]
pub fn rotate_message(
    program: &[u8; 32],
    operator: &[u8; 32],
    generation: u64,
    prev_ed448_pk: &[u8; PUBLIC_KEY_LEN],
    new_ed448_pk: &[u8; PUBLIC_KEY_LEN],
    new_pq_root: &[u8; 32],
    new_x448_pk: &[u8; X448_LEN],
    new_mldsa44_pk_hash: &[u8; 32],
) -> [u8; ROTATE_MESSAGE_LEN] {
    let mut m = [0u8; ROTATE_MESSAGE_LEN];
    let mut o = 0;
    for part in [
        &ROTATE_DOMAIN[..],
        program,
        operator,
        &generation.to_le_bytes(),
        prev_ed448_pk,
        new_ed448_pk,
        new_pq_root,
        new_x448_pk,
        new_mldsa44_pk_hash,
    ] {
        m[o..o + part.len()].copy_from_slice(part);
        o += part.len();
    }
    m
}

/// Job digest of a rotation PoP job: `H("DRGNDID1/ROTJOB" || operator || generation_le8)`.
pub fn rotate_job_digest(
    sha256: impl Fn(&[&[u8]]) -> [u8; 32],
    operator: &[u8; 32],
    generation: u64,
) -> [u8; 32] {
    sha256(&[b"DRGNDID1/ROTJOB", operator, &generation.to_le_bytes()])
}

/// Host-side `SHA-256(parts[0] || parts[1] || ...)`, matching the program's `sol_sha256`.
#[cfg(feature = "alloc")]
pub fn host_sha256(parts: &[&[u8]]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// Job digest for a registration PoP job: `H("DRGNDID1/POPJOB" || operator)`.
pub fn pop_job_digest(sha256: impl Fn(&[&[u8]]) -> [u8; 32], operator: &[u8; 32]) -> [u8; 32] {
    sha256(&[b"DRGNDID1/POPJOB", operator])
}

/// Replay digest for equivocation: the equivocated slot
/// `(kind, epoch, session_id, round_or_step, accused_operator)`, so one slot is slashable once
/// no matter which conflicting pair (or order) is presented.
pub fn equivocation_fraud_digest(
    sha256: impl Fn(&[&[u8]]) -> [u8; 32],
    stmt: &FraudStatement,
) -> [u8; 32] {
    sha256(&[
        b"DRGED448SLASH/E",
        &[stmt.kind as u8],
        &stmt.epoch.to_le_bytes(),
        &stmt.session_id,
        &stmt.round_or_step.to_le_bytes(),
        &stmt.accused_operator.0,
    ])
}

/// Replay digest for a single-signature computational fault: binds the canonical `FraudStatement`
/// (`kind, epoch, session_id, round_or_step, accused_operator, payload_digest`) so one faulty
/// statement can be slashed at most once even if multiple coordinates/subsets are corrupt.
pub fn computational_fraud_digest(
    sha256: impl Fn(&[&[u8]]) -> [u8; 32],
    stmt: &FraudStatement,
) -> [u8; 32] {
    let raw = stmt.to_bytes();
    sha256(&[b"DRGED448SLASH/C", &raw])
}

/// On-chain operator identity (`[SEED_NODE_ID, operator]`, disc `DRGNDID1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperatorNodeIdentity {
    /// Solana operator key (the `OperatorBond` owner).
    pub operator: [u8; 32],
    /// `OperatorId::derive(ed448_pk, pq_root)`.
    pub operator_id: [u8; 32],
    pub ed448_pk: [u8; PUBLIC_KEY_LEN],
    pub x448_pk: [u8; X448_LEN],
    pub pq_root: [u8; 32],
    /// `1` once the proof of possession verified.
    pub verified: u8,
    pub bump: u8,
    /// `SHA-256` of the operator's `ML-DSA-44` receipt key: bond-direct receipt slashing
    /// requires an `ML-DSA-44` signature under it ([`crate::pq_receipt`]).
    pub mldsa44_pk_hash: [u8; 32],
    /// The key set the last rotation replaced (all zero before the first rotation).
    pub prev_operator_id: [u8; 32],
    pub prev_ed448_pk: [u8; PUBLIC_KEY_LEN],
    pub prev_pq_root: [u8; 32],
    pub prev_mldsa44_pk_hash: [u8; 32],
    /// Slot the last rotation took effect (`0` before the first).
    pub rotated_at_slot: u64,
    /// Evidence signed by the `prev_*` keys convicts while `slot < prev_valid_until_slot`.
    pub prev_valid_until_slot: u64,
    /// Completed rotations; the nonce [`rotate_message`] binds.
    pub generation: u64,
}

/// One key set of an operator: what a fraud statement, a stream receipt or an `ML-DSA-44` job
/// is checked against.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NodeKeys {
    pub operator_id: [u8; 32],
    pub ed448_pk: [u8; PUBLIC_KEY_LEN],
    pub pq_root: [u8; 32],
    pub mldsa44_pk_hash: [u8; 32],
}

impl OperatorNodeIdentity {
    pub const LEN: usize =
        8 + 32 + 32 + PUBLIC_KEY_LEN + X448_LEN + 32 + 1 + 1 + 32 + 32 + PUBLIC_KEY_LEN + 32 + 32 + 8 + 8 + 8;

    /// The key set evidence is judged against today.
    pub fn current_keys(&self) -> NodeKeys {
        NodeKeys {
            operator_id: self.operator_id,
            ed448_pk: self.ed448_pk,
            pq_root: self.pq_root,
            mldsa44_pk_hash: self.mldsa44_pk_hash,
        }
    }

    /// The replaced key set, while its slashing window is open at `slot`.
    pub fn previous_keys_at(&self, slot: u64) -> Option<NodeKeys> {
        (self.generation > 0 && slot < self.prev_valid_until_slot).then_some(NodeKeys {
            operator_id: self.prev_operator_id,
            ed448_pk: self.prev_ed448_pk,
            pq_root: self.prev_pq_root,
            mldsa44_pk_hash: self.prev_mldsa44_pk_hash,
        })
    }

    /// The key set at `slot` that `matches`: the current one, else the replaced one while its
    /// window is open.
    pub fn slashable_keys_at(&self, slot: u64, matches: impl Fn(&NodeKeys) -> bool) -> Option<NodeKeys> {
        let current = self.current_keys();
        if matches(&current) {
            return Some(current);
        }
        self.previous_keys_at(slot).filter(|k| matches(k))
    }

    /// Resolve the slashable key set at `slot` for `operator_id`, disambiguating pin-only
    /// rotations (where `current` and `prev` share `ed448_pk` + `pq_root` and hence the same
    /// `operator_id`) by preferring the live key set whose `mldsa44_pk_hash` matches `mldsa_pin`.
    /// When no live key set matches both `(operator_id, mldsa_pin)`, falls back to matching
    /// `operator_id` alone so callers reject pin mismatches with `MldsaKeyNotPinned`.
    pub fn slashable_keys_for_id_and_pin_at(
        &self,
        slot: u64,
        operator_id: &[u8; 32],
        mldsa_pin: Option<&[u8; 32]>,
    ) -> Option<NodeKeys> {
        if let Some(pin) = mldsa_pin {
            if let Some(exact) = self.slashable_keys_at(slot, |k| {
                &k.operator_id == operator_id && &k.mldsa44_pk_hash == pin
            }) {
                return Some(exact);
            }
        }
        self.slashable_keys_at(slot, |k| &k.operator_id == operator_id)
    }

    /// Whether an `ML-DSA-44` key hashing to `pk_hash` speaks for this operator at `slot`.
    pub fn accepts_mldsa_pin_at(&self, slot: u64, pk_hash: &[u8; 32]) -> bool {
        pk_hash != &[0u8; 32]
            && self
                .slashable_keys_at(slot, |k| &k.mldsa44_pk_hash == pk_hash)
                .is_some()
    }

    /// First slot a rotation may start or complete: [`MIN_NODE_ROTATION_INTERVAL_SLOTS`] after
    /// the last one, and not while the key set it replaced can still be convicted. A second
    /// rotation inside that window would drop a key set evidence still points at.
    pub fn next_rotation_slot(&self) -> Option<u64> {
        if self.generation == 0 {
            return Some(0);
        }
        let cooldown = self.rotated_at_slot.checked_add(MIN_NODE_ROTATION_INTERVAL_SLOTS)?;
        Some(cooldown.max(self.prev_valid_until_slot))
    }

    /// This identity with `new` (and `new_x448_pk`) current from `slot`, the current key set
    /// kept slashable for `window_slots` more slots. `None` if the window overflows or the
    /// generation count would.
    pub fn rotated(
        &self,
        new: &NodeKeys,
        new_x448_pk: &[u8; X448_LEN],
        slot: u64,
        window_slots: u64,
    ) -> Option<Self> {
        Some(Self {
            operator_id: new.operator_id,
            ed448_pk: new.ed448_pk,
            x448_pk: *new_x448_pk,
            pq_root: new.pq_root,
            mldsa44_pk_hash: new.mldsa44_pk_hash,
            prev_operator_id: self.operator_id,
            prev_ed448_pk: self.ed448_pk,
            prev_pq_root: self.pq_root,
            prev_mldsa44_pk_hash: self.mldsa44_pk_hash,
            rotated_at_slot: slot,
            prev_valid_until_slot: slot.checked_add(window_slots)?,
            generation: self.generation.checked_add(1)?,
            ..*self
        })
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        dst[..8].copy_from_slice(&NODE_ID_DISC);
        dst[8..40].copy_from_slice(&self.operator);
        dst[40..72].copy_from_slice(&self.operator_id);
        dst[72..129].copy_from_slice(&self.ed448_pk);
        dst[129..185].copy_from_slice(&self.x448_pk);
        dst[185..217].copy_from_slice(&self.pq_root);
        dst[217] = self.verified;
        dst[218] = self.bump;
        dst[219..251].copy_from_slice(&self.mldsa44_pk_hash);
        dst[251..283].copy_from_slice(&self.prev_operator_id);
        dst[283..340].copy_from_slice(&self.prev_ed448_pk);
        dst[340..372].copy_from_slice(&self.prev_pq_root);
        dst[372..404].copy_from_slice(&self.prev_mldsa44_pk_hash);
        dst[404..412].copy_from_slice(&self.rotated_at_slot.to_le_bytes());
        dst[412..420].copy_from_slice(&self.prev_valid_until_slot.to_le_bytes());
        dst[420..428].copy_from_slice(&self.generation.to_le_bytes());
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != NODE_ID_DISC {
            return None;
        }
        let mut s = Self {
            operator: [0; 32],
            operator_id: [0; 32],
            ed448_pk: [0; PUBLIC_KEY_LEN],
            x448_pk: [0; X448_LEN],
            pq_root: [0; 32],
            verified: src[217],
            bump: src[218],
            mldsa44_pk_hash: [0; 32],
            prev_operator_id: [0; 32],
            prev_ed448_pk: [0; PUBLIC_KEY_LEN],
            prev_pq_root: [0; 32],
            prev_mldsa44_pk_hash: [0; 32],
            rotated_at_slot: u64::from_le_bytes(src[404..412].try_into().ok()?),
            prev_valid_until_slot: u64::from_le_bytes(src[412..420].try_into().ok()?),
            generation: u64::from_le_bytes(src[420..428].try_into().ok()?),
        };
        s.operator.copy_from_slice(&src[8..40]);
        s.operator_id.copy_from_slice(&src[40..72]);
        s.ed448_pk.copy_from_slice(&src[72..129]);
        s.x448_pk.copy_from_slice(&src[129..185]);
        s.pq_root.copy_from_slice(&src[185..217]);
        s.mldsa44_pk_hash.copy_from_slice(&src[219..251]);
        s.prev_operator_id.copy_from_slice(&src[251..283]);
        s.prev_ed448_pk.copy_from_slice(&src[283..340]);
        s.prev_pq_root.copy_from_slice(&src[340..372]);
        s.prev_mldsa44_pk_hash.copy_from_slice(&src[372..404]);
        Some(s)
    }
}

/// Temporary per-owner resumable verification job (`[SEED_ED448_JOB, digest, owner]`, disc `DRGEDJB1`).
///
/// Byte layout: `disc(8) | purpose(1) | state(1) | sig_index(1) | bump(1) | owner(32) |`
/// `operator(32) | digest(32) | challenger_bond(8) | cluster_genesis(32) | stmt_b(121) | sig_b(114) | cursor(ED448_VERIFY_CURSOR_LEN)`.
/// The cursor is stepped in place inside the account data (no copy of the cursor state).
pub mod job {
    use super::*;

    pub const PURPOSE: usize = 8;
    pub const STATE: usize = 9;
    pub const SIG_INDEX: usize = 10;
    pub const BUMP: usize = 11;
    pub const OWNER: usize = 12;
    pub const OPERATOR: usize = 44;
    pub const DIGEST: usize = 76;
    pub const CHALLENGER_BOND: usize = 108;
    pub const CLUSTER_GENESIS: usize = 116;
    pub const STMT_B: usize = 148;
    pub const SIG_B: usize = STMT_B + FraudStatement::WIRE_LEN;
    pub const CURSOR: usize = SIG_B + SIGNATURE_LEN;
    pub const LEN: usize = CURSOR + ED448_VERIFY_CURSOR_LEN;
}

/// Where a [`purpose::ROTATE_POP`] job keeps the key set it would install (inside the
/// `stmt_b | sig_b` region, which only an equivocation job uses).
pub mod rotation {
    use super::*;

    pub const NEW_ED448_PK: usize = job::STMT_B;
    pub const NEW_X448_PK: usize = NEW_ED448_PK + PUBLIC_KEY_LEN;
    pub const NEW_PQ_ROOT: usize = NEW_X448_PK + X448_LEN;
    pub const NEW_MLDSA44_PK_HASH: usize = NEW_PQ_ROOT + 32;
    pub const END: usize = NEW_MLDSA44_PK_HASH + 32;
    const _: () = assert!(END <= job::CURSOR);
}

/// Account size of an [`Ed448Job`] PDA.
pub const ED448_JOB_LEN: usize = job::LEN;

/// Fixed header view of an `Ed448Job` account (`[SEED_ED448_JOB, digest, owner]`; the cursor is
/// accessed in place). On `REJECTED`, `challenger_bond` is permanently forfeited to the
/// unspendable `[SEED_SLASH_BURN_SINK]` PDA.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ed448Job {
    pub purpose: u8,
    pub state: u8,
    pub sig_index: u8,
    pub bump: u8,
    pub owner: [u8; 32],
    pub operator: [u8; 32],
    pub digest: [u8; 32],
    /// Anti-grief challenger bond (lamports) held in this PDA (`0` for PoP jobs).
    pub challenger_bond: u64,
    /// Nonzero for deployment-bound fraud jobs; zero for registration PoP jobs.
    pub cluster_genesis: [u8; 32],
}

impl Ed448Job {
    pub fn read_header(src: &[u8]) -> Option<Self> {
        if src.len() != job::LEN || src[..8] != ED448_JOB_DISC {
            return None;
        }
        let mut h = Self {
            purpose: src[job::PURPOSE],
            state: src[job::STATE],
            sig_index: src[job::SIG_INDEX],
            bump: src[job::BUMP],
            owner: [0; 32],
            operator: [0; 32],
            digest: [0; 32],
            challenger_bond: u64::from_le_bytes(
                src[job::CHALLENGER_BOND..job::CHALLENGER_BOND + 8]
                    .try_into()
                    .ok()?,
            ),
            cluster_genesis: src[job::CLUSTER_GENESIS..job::CLUSTER_GENESIS + 32]
                .try_into()
                .ok()?,
        };
        if !matches!(
            h.purpose,
            purpose::POP | purpose::COMPUTATIONAL_FAULT | purpose::EQUIVOCATION | purpose::ROTATE_POP
        ) {
            return None;
        }
        h.owner.copy_from_slice(&src[job::OWNER..job::OWNER + 32]);
        h.operator
            .copy_from_slice(&src[job::OPERATOR..job::OPERATOR + 32]);
        h.digest.copy_from_slice(&src[job::DIGEST..job::DIGEST + 32]);
        Some(h)
    }

    pub fn write_header(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != job::LEN {
            return None;
        }
        dst[..8].copy_from_slice(&ED448_JOB_DISC);
        dst[job::PURPOSE] = self.purpose;
        dst[job::STATE] = self.state;
        dst[job::SIG_INDEX] = self.sig_index;
        dst[job::BUMP] = self.bump;
        dst[job::OWNER..job::OWNER + 32].copy_from_slice(&self.owner);
        dst[job::OPERATOR..job::OPERATOR + 32].copy_from_slice(&self.operator);
        dst[job::DIGEST..job::DIGEST + 32].copy_from_slice(&self.digest);
        dst[job::CHALLENGER_BOND..job::CHALLENGER_BOND + 8]
            .copy_from_slice(&self.challenger_bond.to_le_bytes());
        dst[job::CLUSTER_GENESIS..job::CLUSTER_GENESIS + 32]
            .copy_from_slice(&self.cluster_genesis);
        Some(())
    }
}

/// `REGISTER_OPERATOR_NODE_ID` body (`291 B`):
/// `ed448_pk | x448_pk | pq_root | mldsa44_pk_hash | pop_sig`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisterNodeIdArgs {
    pub ed448_pk: [u8; PUBLIC_KEY_LEN],
    pub x448_pk: [u8; X448_LEN],
    pub pq_root: [u8; 32],
    pub mldsa44_pk_hash: [u8; 32],
    pub pop_sig: [u8; SIGNATURE_LEN],
}

impl RegisterNodeIdArgs {
    pub const BODY_LEN: usize = PUBLIC_KEY_LEN + X448_LEN + 32 + 32 + SIGNATURE_LEN;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        self.encode_with(ix::REGISTER_OPERATOR_NODE_ID)
    }

    /// The `ROTATE_OPERATOR_NODE_ID` instruction data: the same body, `pop_sig` being over
    /// [`rotate_message`].
    pub fn encode_rotate_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        self.encode_with(ix::ROTATE_OPERATOR_NODE_ID)
    }

    fn encode_with(&self, opcode: u8) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = opcode;
        out[1..58].copy_from_slice(&self.ed448_pk);
        out[58..114].copy_from_slice(&self.x448_pk);
        out[114..146].copy_from_slice(&self.pq_root);
        out[146..178].copy_from_slice(&self.mldsa44_pk_hash);
        out[178..].copy_from_slice(&self.pop_sig);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut a = Self {
            ed448_pk: [0; PUBLIC_KEY_LEN],
            x448_pk: [0; X448_LEN],
            pq_root: [0; 32],
            mldsa44_pk_hash: [0; 32],
            pop_sig: [0; SIGNATURE_LEN],
        };
        a.ed448_pk.copy_from_slice(&body[..57]);
        a.x448_pk.copy_from_slice(&body[57..113]);
        a.pq_root.copy_from_slice(&body[113..145]);
        a.mldsa44_pk_hash.copy_from_slice(&body[145..177]);
        a.pop_sig.copy_from_slice(&body[177..]);
        // An identity with no `ML-DSA-44` pin could never be convicted: every slash path
        // verifies the operator's attestation under that pin.
        if a.mldsa44_pk_hash == [0u8; 32] {
            return None;
        }
        // An all-zero `pq_root` is no key commitment: the `OperatorId` it derives matches no
        // receipt a worker signs under its real root, so every dispute against it would fail
        // `NodeIdentityInvalid` (GLM-PE-O-10). Registration and rotation both decode here.
        if a.pq_root == [0u8; 32] {
            return None;
        }
        Some(a)
    }
}

/// Signed statement as carried on the wire (`121 + 114 B`).
pub const SIGNED_STATEMENT_LEN: usize = FraudStatement::WIRE_LEN + SIGNATURE_LEN;

/// `OPEN_ED448_FRAUD_SLASH` body (`470 B`): `stmt_a | sig_a | stmt_b | sig_b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenEd448FraudArgs {
    pub stmt_a: [u8; FraudStatement::WIRE_LEN],
    pub sig_a: [u8; SIGNATURE_LEN],
    pub stmt_b: [u8; FraudStatement::WIRE_LEN],
    pub sig_b: [u8; SIGNATURE_LEN],
}

impl OpenEd448FraudArgs {
    pub const BODY_LEN: usize = 2 * SIGNED_STATEMENT_LEN;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let w = FraudStatement::WIRE_LEN;
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::OPEN_ED448_FRAUD_SLASH;
        out[1..1 + w].copy_from_slice(&self.stmt_a);
        out[1 + w..1 + SIGNED_STATEMENT_LEN].copy_from_slice(&self.sig_a);
        let o = 1 + SIGNED_STATEMENT_LEN;
        out[o..o + w].copy_from_slice(&self.stmt_b);
        out[o + w..].copy_from_slice(&self.sig_b);
        out
    }

    /// `opcode || cluster_genesis || stmt_a || sig_a || stmt_b || sig_b` for deployment-bound courts.
    #[cfg(feature = "alloc")]
    pub fn encode_in(&self, cluster_genesis: &[u8; 32]) -> Option<alloc::vec::Vec<u8>> {
        if cluster_genesis == &[0u8; 32] {
            return None;
        }
        let legacy = self.encode_bytes();
        let mut out = alloc::vec::Vec::with_capacity(1 + 32 + Self::BODY_LEN);
        out.push(ix::OPEN_ED448_FRAUD_SLASH);
        out.extend_from_slice(cluster_genesis);
        out.extend_from_slice(&legacy[1..]);
        Some(out)
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let w = FraudStatement::WIRE_LEN;
        let mut a = Self {
            stmt_a: [0; FraudStatement::WIRE_LEN],
            sig_a: [0; SIGNATURE_LEN],
            stmt_b: [0; FraudStatement::WIRE_LEN],
            sig_b: [0; SIGNATURE_LEN],
        };
        a.stmt_a.copy_from_slice(&body[..w]);
        a.sig_a.copy_from_slice(&body[w..SIGNED_STATEMENT_LEN]);
        a.stmt_b
            .copy_from_slice(&body[SIGNED_STATEMENT_LEN..SIGNED_STATEMENT_LEN + w]);
        a.sig_b.copy_from_slice(&body[SIGNED_STATEMENT_LEN + w..]);
        Some(a)
    }
}

/// Magic header of a compact on-chain computational fault witness (`b"DRGCFLT1"`).
pub const COMP_FAULT_MAGIC: [u8; 8] = *b"DRGCFLT1";
/// Maximum byte length of a `DRGCFLT1` computational fault witness (`600 B`), keeping
/// `1 + SIGNED_STATEMENT_LEN + witness.len() <= 836 B` well inside Solana's `1,232 B` packet MTU.
pub const MAX_COMP_FAULT_WITNESS_LEN: usize = 600;

/// On-chain computational fault witness variants (`DRGCFLT1`).
pub mod comp_fault {
    /// `CorruptDropletStrip`: `M31` Post-Commit Fiat-Shamir Freivalds strip fault (`variant = 1`).
    pub const DROPLET_FREIVALDS: u8 = 1;
    /// `CorruptDropletStrip`: direct `dragons-breath` `SignedResponse` / `SlashCert` fault (`variant = 2`).
    pub const DROPLET_SIGNED_RESPONSE: u8 = 2;
    /// `OffCodewordShare` | `ForgedKingRoot`: `M61` `SCRAPE` dual-parity fault (`variant = 3`).
    pub const FOUNTAIN_SCRAPE_PARITY: u8 = 3;

    /// Mersenne-31 prime `2^31 - 1`.
    pub const M31: u32 = (1u32 << 31) - 1;
    /// Mersenne-61 prime `2^61 - 1`.
    pub const M61: u64 = (1u64 << 61) - 1;
    /// Maximum inline `M31` strip length in `DROPLET_FREIVALDS` (`136` elements = `544 B`).
    pub const MAX_DROPLET_STRIP_LEN: usize = 136;
    /// Maximum `SCRAPE` evaluation points (`d + 2 <= 32`).
    pub const MAX_SCRAPE_POINTS: usize = 32;
    /// Maximum Merkle tree depth for subset-opened `SCRAPE` shares (`depth <= 4`).
    pub const MAX_SCRAPE_TREE_DEPTH: usize = 4;
}

/// Decoded `OPEN_ED448_FRAUD_SLASH` instruction body: either a 2-signature equivocation pair
/// (`stmt_b` begins with `DRGSLSH1`) or a 1-signature computational fault (`witness` begins with
/// `DRGCFLT1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenFraudPayload<'a> {
    Equivocation(OpenEd448FraudArgs),
    ComputationalFault {
        stmt: [u8; FraudStatement::WIRE_LEN],
        sig: [u8; SIGNATURE_LEN],
        witness: &'a [u8],
    },
}

impl<'a> OpenFraudPayload<'a> {
    pub fn decode(body: &'a [u8]) -> Option<Self> {
        if body.len() < SIGNED_STATEMENT_LEN + 8 {
            return None;
        }
        let tag = &body[SIGNED_STATEMENT_LEN..SIGNED_STATEMENT_LEN + 8];
        if tag == &FraudStatement::MAGIC {
            OpenEd448FraudArgs::decode(body).map(Self::Equivocation)
        } else if tag == &COMP_FAULT_MAGIC {
            let witness = &body[SIGNED_STATEMENT_LEN..];
            if witness.len() < 9 || witness.len() > MAX_COMP_FAULT_WITNESS_LEN {
                return None;
            }
            let w = FraudStatement::WIRE_LEN;
            let mut stmt = [0u8; FraudStatement::WIRE_LEN];
            let mut sig = [0u8; SIGNATURE_LEN];
            stmt.copy_from_slice(&body[..w]);
            sig.copy_from_slice(&body[w..SIGNED_STATEMENT_LEN]);
            Some(Self::ComputationalFault { stmt, sig, witness })
        } else {
            None
        }
    }
}

/// Owned host-side `OPEN_ED448_FRAUD_SLASH` arguments for `purpose::COMPUTATIONAL_FAULT`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenEd448CompFaultArgs {
    pub stmt: [u8; FraudStatement::WIRE_LEN],
    pub sig: [u8; SIGNATURE_LEN],
    pub witness: alloc::vec::Vec<u8>,
}

#[cfg(feature = "alloc")]
impl OpenEd448CompFaultArgs {
    pub fn encode_bytes(&self) -> Option<alloc::vec::Vec<u8>> {
        if self.witness.len() < 9
            || self.witness.len() > MAX_COMP_FAULT_WITNESS_LEN
            || self.witness[..8] != COMP_FAULT_MAGIC
        {
            return None;
        }
        let mut out = alloc::vec::Vec::with_capacity(1 + SIGNED_STATEMENT_LEN + self.witness.len());
        out.push(ix::OPEN_ED448_FRAUD_SLASH);
        out.extend_from_slice(&self.stmt);
        out.extend_from_slice(&self.sig);
        out.extend_from_slice(&self.witness);
        Some(out)
    }

    /// Bound form: `opcode || cluster_genesis || stmt || sig || witness`.
    pub fn encode_in(&self, cluster_genesis: &[u8; 32]) -> Option<alloc::vec::Vec<u8>> {
        if cluster_genesis == &[0u8; 32] {
            return None;
        }
        let legacy = self.encode_bytes()?;
        let mut out = alloc::vec::Vec::with_capacity(1 + 32 + legacy.len() - 1);
        out.push(ix::OPEN_ED448_FRAUD_SLASH);
        out.extend_from_slice(cluster_genesis);
        out.extend_from_slice(&legacy[1..]);
        Some(out)
    }
}

/// Producer-emitted computational-fault evidence: the exact statement, its conjunctive
/// Ed448 + `DRGMLJF1` signatures, and its canonical `DRGCFLT1` witness. The PQ attestation is
/// staged in a `DRGMLJF1` job; only `open_args` goes in the Open instruction itself.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttestedCompFaultProof {
    pub stmt: FraudStatement,
    pub sig: dregg_id::ed448::Ed448Signature,
    pub pq: crate::pq_receipt::PqAttestation,
    pub witness: alloc::vec::Vec<u8>,
}

#[cfg(feature = "alloc")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttestedCompFaultError {
    Statement(dregg_id::IdError),
    InvalidWitness,
}

#[cfg(feature = "alloc")]
impl AttestedCompFaultProof {
    pub fn verify(
        &self,
        accused_pk: &dregg_id::ed448::Ed448VerifyingKey,
        pq_root: &[u8; 32],
    ) -> Result<(), AttestedCompFaultError> {
        dregg_id::slash::verify_accused_signed_statement(
            accused_pk,
            pq_root,
            &self.stmt,
            &self.sig,
            &self.pq,
        )
        .map_err(AttestedCompFaultError::Statement)?;
        if verify_comp_fault_witness(&self.stmt, &self.witness) {
            Ok(())
        } else {
            Err(AttestedCompFaultError::InvalidWitness)
        }
    }

    pub fn open_args(&self) -> OpenEd448CompFaultArgs {
        OpenEd448CompFaultArgs {
            stmt: self.stmt.to_bytes(),
            sig: self.sig.0,
            witness: self.witness.clone(),
        }
    }
}

// -----------------------------------------------------------------------------------------------
// Zero-alloc, tiny-stack (`< 400 B` frame) cryptographic primitives & fault verifiers
// -----------------------------------------------------------------------------------------------

#[inline(always)]
fn m31_add(a: u32, b: u32) -> u32 {
    let s = a + b;
    let s = (s & comp_fault::M31) + (s >> 31);
    if s >= comp_fault::M31 {
        s - comp_fault::M31
    } else {
        s
    }
}

#[inline(always)]
fn m31_mul(a: u32, b: u32) -> u32 {
    let p = (a as u64) * (b as u64);
    let r = ((p & (comp_fault::M31 as u64)) + (p >> 31)) as u32;
    let r = (r & comp_fault::M31) + (r >> 31);
    if r >= comp_fault::M31 {
        r - comp_fault::M31
    } else {
        r
    }
}

#[inline(always)]
fn m61_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    let s = (s & comp_fault::M61) + (s >> 61);
    if s >= comp_fault::M61 {
        s - comp_fault::M61
    } else {
        s
    }
}

#[inline(always)]
fn m61_sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        comp_fault::M61 - (b - a)
    }
}

#[inline(always)]
fn m61_mul(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    let r = ((p & (comp_fault::M61 as u128)) + (p >> 61)) as u64;
    let r = (r & comp_fault::M61) + (r >> 61);
    if r >= comp_fault::M61 {
        r - comp_fault::M61
    } else {
        r
    }
}

#[cfg_attr(target_os = "solana", inline(never))]
fn m61_inv(mut base: u64) -> u64 {
    if base == 0 || base >= comp_fault::M61 {
        return 0;
    }
    let mut exp = comp_fault::M61 - 2;
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = m61_mul(acc, base);
        }
        exp >>= 1;
        if exp > 0 {
            base = m61_mul(base, base);
        }
    }
    acc
}

const B3_IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
const B3_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_START: u32 = 1 << 0;
const B3_CHUNK_END: u32 = 1 << 1;
const B3_ROOT: u32 = 1 << 3;

#[inline(always)]
fn b3_g(v: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(mx);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(12);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(my);
    v[d] = (v[d] ^ v[a]).rotate_right(8);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(7);
}

#[cfg_attr(target_os = "solana", inline(never))]
fn b3_compress(cv: &mut [u32; 8], block: &[u8; 64], block_len: u32, flags: u32) {
    let mut m = [0u32; 16];
    let mut i = 0;
    while i < 16 {
        let o = i * 4;
        m[i] = u32::from_le_bytes([block[o], block[o + 1], block[o + 2], block[o + 3]]);
        i += 1;
    }
    let mut v = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3],
        0, 0, block_len, flags,
    ];
    let mut r = 0;
    while r < 7 {
        b3_g(&mut v, 0, 4, 8, 12, m[0], m[1]);
        b3_g(&mut v, 1, 5, 9, 13, m[2], m[3]);
        b3_g(&mut v, 2, 6, 10, 14, m[4], m[5]);
        b3_g(&mut v, 3, 7, 11, 15, m[6], m[7]);
        b3_g(&mut v, 0, 5, 10, 15, m[8], m[9]);
        b3_g(&mut v, 1, 6, 11, 12, m[10], m[11]);
        b3_g(&mut v, 2, 7, 8, 13, m[12], m[13]);
        b3_g(&mut v, 3, 4, 9, 14, m[14], m[15]);
        if r < 6 {
            let prev = m;
            let mut k = 0;
            while k < 16 {
                m[k] = prev[B3_PERM[k]];
                k += 1;
            }
        }
        r += 1;
    }
    let mut j = 0;
    while j < 8 {
        cv[j] = v[j] ^ v[j + 8];
        j += 1;
    }
}

/// Exact zero-alloc single-chunk (`<= 1,024 B`) `BLAKE3` hash over `parts`, avoiding the `1,912 B`
/// `blake3::Hasher` Merkle stack on SBPFv3 (`< 200 B` stack frame). Returns `None` if total input
/// exceeds one `1,024 B` BLAKE3 chunk.
#[cfg_attr(target_os = "solana", inline(never))]
pub fn blake3_1chunk_parts(parts: &[&[u8]]) -> Option<[u8; 32]> {
    let mut total = 0usize;
    let mut pi = 0usize;
    while pi < parts.len() {
        total = total.checked_add(parts[pi].len())?;
        pi += 1;
    }
    if total > 1024 {
        return None;
    }
    let mut cv = B3_IV;
    let mut block = [0u8; 64];
    let mut block_len = 0usize;
    let mut blocks_compressed = 0u32;

    for part in parts {
        for &byte in *part {
            if block_len == 64 {
                let flags = if blocks_compressed == 0 { B3_CHUNK_START } else { 0 };
                b3_compress(&mut cv, &block, 64, flags);
                blocks_compressed += 1;
                block = [0u8; 64];
                block_len = 0;
            }
            block[block_len] = byte;
            block_len += 1;
        }
    }

    let final_flags = (if blocks_compressed == 0 { B3_CHUNK_START } else { 0 })
        | B3_CHUNK_END
        | B3_ROOT;
    b3_compress(&mut cv, &block, block_len as u32, final_flags);

    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 8 {
        out[i * 4..i * 4 + 4].copy_from_slice(&cv[i].to_le_bytes());
        i += 1;
    }
    Some(out)
}

/// Zero-alloc FIPS 202 `SHAKE256` (`32 B` output) matching `sha3::Shake256` in `dragons-breath`,
/// backed by `dsig_field::keccak::shake256_parts` (`Keccak-f[1600]`, rate 136, domain `0x1F`).
#[cfg_attr(target_os = "solana", inline(never))]
pub fn shake256_32_parts(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    dsig_field::keccak::shake256_parts(parts, &mut out);
    out
}

/// Deterministic nonzero `M31` Fiat-Shamir challenge scalar `gamma_i in 1..M31` derived from
/// `commitment_header`.
#[inline]
pub fn droplet_freivalds_gamma_at(commitment_header: &[u8; 32], idx: u32) -> u32 {
    let blk = (idx / 4).to_le_bytes();
    let digest = blake3_1chunk_parts(&[b"DRGCFLT1/M31/GAMMA/v1", commitment_header, &blk])
        .expect("fixed <= 64B");
    let lane = ((idx % 4) as usize) * 8;
    let word = u64::from_le_bytes(digest[lane..lane + 8].try_into().unwrap());
    1 + (word % u64::from(comp_fault::M31 - 1)) as u32
}

fn check_canonical_m31_slice(bytes: &[u8], count: usize) -> bool {
    if bytes.len() != count.saturating_mul(4) {
        return false;
    }
    let mut o = 0usize;
    while o < bytes.len() {
        let v = u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
        if v >= comp_fault::M31 {
            return false;
        }
        o += 4;
    }
    true
}

#[inline]
fn read_u32_at(bytes: &[u8], idx: usize) -> u32 {
    let o = idx * 4;
    u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]])
}

/// Variant `1` (`DROPLET_FREIVALDS`): 1-tx inline self-consistency court verifying
/// `stmt.kind == CorruptDropletStrip`, recomputing `strip_values_digest -> commitment_header ->
/// stmt.payload_digest` over `y_strip`, deriving post-commitment Fiat-Shamir `gamma` from
/// `commitment_header`, and convicting iff `<gamma, y_strip> != spark_hint_eval` in `F_{M31}`.
///
/// Scope note: Variant `1` convicts self-inconsistency between a worker's committed `y_strip` and
/// its signed `spark_hint_eval` (`<= 1` tx), while Variant `2` (`DROPLET_SIGNED_RESPONSE`) convicts
/// inline sub-strip `(query * strip)[bad_flat] != values[bad_flat]` mismatches fitting in one SBF
/// transaction. Ground-truth matrix-vector/matmul faults against external committed model weights
/// at arbitrary layer shapes are adjudicated interactively via the 2-round `Dispute58` column
/// bisection court (`dreggference-col-dispute`), not this 1-tx inline check. Because `y_strip` is
/// committed inside `commitment_header` and `spark_hint_eval` inside `stmt.payload_digest`, no
/// challenger witness choice can frame an honest strip.
#[cfg_attr(target_os = "solana", inline(never))]
fn verify_droplet_freivalds(stmt: &FraudStatement, body: &[u8]) -> bool {
    if stmt.kind != FraudKind::CorruptDropletStrip || body.len() < 40 {
        return false;
    }
    let session_context = &body[..32];
    let spark_hint_eval = u32::from_le_bytes([body[32], body[33], body[34], body[35]]);
    let strip_len = u32::from_le_bytes([body[36], body[37], body[38], body[39]]) as usize;
    let y_bytes = &body[40..];
    if spark_hint_eval >= comp_fault::M31
        || strip_len == 0
        || strip_len > comp_fault::MAX_DROPLET_STRIP_LEN
        || !check_canonical_m31_slice(y_bytes, strip_len)
    {
        return false;
    }
    let len_le = (strip_len as u32).to_le_bytes();
    let Some(strip_values_digest) =
        blake3_1chunk_parts(&[b"DRGCFLT1/M31/STRIP_VALUES/v1", &len_le, y_bytes])
    else {
        return false;
    };
    let round_le = stmt.round_or_step.to_le_bytes();
    let Some(commitment_header) = blake3_1chunk_parts(&[
        b"DRGCFLT1/M31/COMMIT_HDR/v1",
        &stmt.session_id,
        &round_le,
        session_context,
        &strip_values_digest,
    ]) else {
        return false;
    };
    let eval_le = spark_hint_eval.to_le_bytes();
    let Some(expected_payload) = blake3_1chunk_parts(&[
        b"DRGCFLT1/M31/PAYLOAD/v1",
        &commitment_header,
        &eval_le,
        &len_le,
    ]) else {
        return false;
    };
    if expected_payload != stmt.payload_digest {
        return false;
    }

    let mut acc = 0u32;
    let mut blk_digest = [0u8; 32];
    let mut i = 0usize;
    while i < strip_len {
        if (i & 3) == 0 {
            let blk = ((i / 4) as u32).to_le_bytes();
            let Some(d) = blake3_1chunk_parts(&[b"DRGCFLT1/M31/GAMMA/v1", &commitment_header, &blk])
            else {
                return false;
            };
            blk_digest = d;
        }
        let lane = (i & 3) * 8;
        let word = u64::from_le_bytes(blk_digest[lane..lane + 8].try_into().unwrap());
        let gamma_i = 1 + (word % u64::from(comp_fault::M31 - 1)) as u32;
        acc = m31_add(acc, m31_mul(gamma_i, read_u32_at(y_bytes, i)));
        i += 1;
    }
    acc != spark_hint_eval
}

/// Variant `2` (`DROPLET_SIGNED_RESPONSE`): verifies a `dragons-breath` `SignedResponse` /
/// `SlashCert` directly against `stmt.session_id` (`BLAKE3("dragons-breath/column-fountain/session/v1"
/// || context || strip_digest || worker_nonce)`) and `stmt.payload_digest` (`query_context` via
/// `SHAKE256` + `strip_digest` via `BLAKE3` + `response/v3` via `BLAKE3`), convicting iff
/// `values[bad_flat] != (query * strip)[bad_flat] mod M31`.
#[cfg_attr(target_os = "solana", inline(never))]
fn verify_droplet_signed_response(stmt: &FraudStatement, body: &[u8]) -> bool {
    if stmt.kind != FraudKind::CorruptDropletStrip
        || stmt.round_or_step >= u64::from(comp_fault::M31 - 1)
        || body.len() < 50
    {
        return false;
    }
    let query_id = u64::from_le_bytes(body[..8].try_into().unwrap());
    let worker_nonce: &[u8; 32] = body[8..40].try_into().unwrap();
    let rows = u16::from_le_bytes([body[40], body[41]]) as usize;
    let k = u16::from_le_bytes([body[42], body[43]]) as usize;
    let cols = u16::from_le_bytes([body[44], body[45]]) as usize;
    let bad_flat = u32::from_le_bytes([body[46], body[47], body[48], body[49]]) as usize;
    if rows == 0 || k == 0 || cols == 0 {
        return false;
    }
    let Some(q_len) = rows.checked_mul(k) else { return false };
    let Some(s_len) = k.checked_mul(cols) else { return false };
    let Some(v_len) = rows.checked_mul(cols) else { return false };
    if bad_flat >= v_len {
        return false;
    }
    let q_bytes_len = q_len.saturating_mul(4);
    let s_bytes_len = s_len.saturating_mul(4);
    let v_bytes_len = v_len.saturating_mul(4);
    let Some(total_mat_bytes) = q_bytes_len.checked_add(s_bytes_len).and_then(|x| x.checked_add(v_bytes_len)) else {
        return false;
    };
    let tail = &body[50..];
    if tail.len() != total_mat_bytes {
        return false;
    }
    let q_bytes = &tail[..q_bytes_len];
    let s_bytes = &tail[q_bytes_len..q_bytes_len + s_bytes_len];
    let v_bytes = &tail[q_bytes_len + s_bytes_len..];
    if !check_canonical_m31_slice(q_bytes, q_len)
        || !check_canonical_m31_slice(s_bytes, s_len)
        || !check_canonical_m31_slice(v_bytes, v_len)
    {
        return false;
    }

    let id_le = query_id.to_le_bytes();
    let rows_u64 = (rows as u64).to_le_bytes();
    let k_u64 = (k as u64).to_le_bytes();
    let cols_u64 = (cols as u64).to_le_bytes();
    let context = shake256_32_parts(&[
        b"dragons-breath/column-fountain/context/v1",
        &id_le,
        &rows_u64,
        &k_u64,
        q_bytes,
    ]);
    let Some(strip_dig) = blake3_1chunk_parts(&[
        b"dragons-breath/column-fountain/strip/v1",
        &k_u64,
        &cols_u64,
        s_bytes,
    ]) else {
        return false;
    };
    let Some(expected_session_id) = blake3_1chunk_parts(&[
        b"dragons-breath/column-fountain/session/v1",
        &context,
        &strip_dig,
        worker_nonce,
    ]) else {
        return false;
    };
    if expected_session_id != stmt.session_id {
        return false;
    }
    let task_le = (stmt.round_or_step as u32).to_le_bytes();
    let rows_u32 = (rows as u32).to_le_bytes();
    let cols_u32 = (cols as u32).to_le_bytes();
    let Some(expected_payload) = blake3_1chunk_parts(&[
        b"dragons-breath/column-fountain/response/v3",
        &task_le,
        &context,
        &strip_dig,
        &rows_u32,
        &cols_u32,
        v_bytes,
    ]) else {
        return false;
    };
    if expected_payload != stmt.payload_digest {
        return false;
    }

    let bad_row = bad_flat / cols;
    let bad_col = bad_flat % cols;
    let mut honest = 0u32;
    let mut t = 0usize;
    while t < k {
        let qv = read_u32_at(q_bytes, bad_row * k + t);
        let sv = read_u32_at(s_bytes, t * cols + bad_col);
        honest = m31_add(honest, m31_mul(qv, sv));
        t += 1;
    }
    read_u32_at(v_bytes, bad_flat) != honest
}

#[cfg_attr(target_os = "solana", inline(never))]
fn scrape_leaf_hash(idx: u16, x: u64, y: u64) -> [u8; 32] {
    let idx_le = (idx as u32).to_le_bytes();
    let x_le = x.to_le_bytes();
    let y_le = y.to_le_bytes();
    blake3_1chunk_parts(&[b"DRGCFLT1/M61/SHARE_LEAF/v1", &idx_le, &x_le, &y_le])
        .expect("fixed 46B")
}

#[cfg_attr(target_os = "solana", inline(never))]
fn scrape_node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    blake3_1chunk_parts(&[b"DRGCFLT1/M61/SHARE_NODE/v1", left, right]).expect("fixed 90B")
}

#[cfg_attr(target_os = "solana", inline(never))]
fn scrape_syndrome_nonzero(xs: &[u64], ys: &[u64]) -> Option<bool> {
    let m = xs.len();
    if m < 3 || m > comp_fault::MAX_SCRAPE_POINTS || ys.len() != m {
        return None;
    }
    let mut den = [0u64; comp_fault::MAX_SCRAPE_POINTS];
    let mut prefix = [0u64; comp_fault::MAX_SCRAPE_POINTS];
    let mut j = 0usize;
    while j < m {
        let mut p = 1u64;
        let mut k = 0usize;
        while k < m {
            if j != k {
                if xs[j] == xs[k] {
                    return None;
                }
                p = m61_mul(p, m61_sub(xs[j], xs[k]));
            }
            k += 1;
        }
        if p == 0 {
            return None;
        }
        den[j] = p;
        prefix[j] = if j == 0 { p } else { m61_mul(prefix[j - 1], p) };
        j += 1;
    }

    let mut inv_acc = m61_inv(prefix[m - 1]);
    if inv_acc == 0 {
        return None;
    }
    let mut syndrome = 0u64;
    let mut rev = m;
    while rev > 0 {
        rev -= 1;
        let inv_j = if rev == 0 {
            inv_acc
        } else {
            m61_mul(inv_acc, prefix[rev - 1])
        };
        if m61_mul(den[rev], inv_j) != 1 {
            return None;
        }
        inv_acc = m61_mul(inv_acc, den[rev]);
        syndrome = m61_add(syndrome, m61_mul(inv_j, ys[rev]));
    }
    Some(syndrome != 0)
}

/// Variant `3` (`FOUNTAIN_SCRAPE_PARITY`): verifies an `OffCodewordShare` or `ForgedKingRoot`
/// statement committing to `(degree_d, n_points, specs_digest, shares_root)` over `F_{M61}`,
/// authenticates `m = degree_d + 2` distinct opened shares `(idx_j, x_j, y_j)` (`depth == 0`
/// inline flat commitment or `1 <= depth <= 4` Merkle paths to `shares_root`), and checks that
/// the `SCRAPE` dual Reed-Solomon parity `sum_{j=0}^{d+1} v_j y_j != 0 (mod M61)`.
#[cfg_attr(target_os = "solana", inline(never))]
fn verify_fountain_scrape(stmt: &FraudStatement, body: &[u8]) -> bool {
    if !matches!(
        stmt.kind,
        FraudKind::OffCodewordShare | FraudKind::ForgedKingRoot
    ) || body.len() < 36
    {
        return false;
    }
    let degree_d = body[0] as usize;
    let depth = body[1] as usize;
    let n_points = u16::from_le_bytes([body[2], body[3]]) as usize;
    let specs_digest = &body[4..36];
    let m = degree_d.saturating_add(2);
    if degree_d == 0
        || m > comp_fault::MAX_SCRAPE_POINTS
        || n_points < m
        || depth as usize > comp_fault::MAX_SCRAPE_TREE_DEPTH
    {
        return false;
    }

    let entries = &body[36..];
    let mut xs = [0u64; comp_fault::MAX_SCRAPE_POINTS];
    let mut ys = [0u64; comp_fault::MAX_SCRAPE_POINTS];
    let shares_root = if depth == 0 {
        if n_points > comp_fault::MAX_SCRAPE_POINTS {
            return false;
        }
        let idx_bytes = m * 2;
        let pts_bytes = n_points * 16;
        if entries.len() != idx_bytes + pts_bytes {
            return false;
        }
        let raw_pts = &entries[idx_bytes..];
        let mut p = 0usize;
        while p < n_points {
            let o = p * 16;
            let x = u64::from_le_bytes(raw_pts[o..o + 8].try_into().unwrap());
            let y = u64::from_le_bytes(raw_pts[o + 8..o + 16].try_into().unwrap());
            if x >= comp_fault::M61 || y >= comp_fault::M61 {
                return false;
            }
            p += 1;
        }
        let mut j = 0usize;
        let mut prev_idx = 0u16;
        while j < m {
            let idx = u16::from_le_bytes([entries[j * 2], entries[j * 2 + 1]]);
            if (idx as usize) >= n_points || (j > 0 && idx <= prev_idx) {
                return false;
            }
            prev_idx = idx;
            let o = (idx as usize) * 16;
            xs[j] = u64::from_le_bytes(raw_pts[o..o + 8].try_into().unwrap());
            ys[j] = u64::from_le_bytes(raw_pts[o + 8..o + 16].try_into().unwrap());
            j += 1;
        }
        let n_le = (n_points as u32).to_le_bytes();
        let Some(r) = blake3_1chunk_parts(&[b"DRGCFLT1/M61/SHARE_FLAT/v1", &n_le, raw_pts]) else {
            return false;
        };
        r
    } else {
        if n_points > (1usize << depth) {
            return false;
        }
        let entry_len = 2 + 8 + 8 + 32 * depth;
        if entries.len() != m * entry_len {
            return false;
        }
        let mut expected_root = [0u8; 32];
        let mut j = 0usize;
        let mut prev_idx = 0u16;
        while j < m {
            let e = &entries[j * entry_len..(j + 1) * entry_len];
            let idx = u16::from_le_bytes([e[0], e[1]]);
            if (idx as usize) >= n_points || (j > 0 && idx <= prev_idx) {
                return false;
            }
            prev_idx = idx;
            let x = u64::from_le_bytes(e[2..10].try_into().unwrap());
            let y = u64::from_le_bytes(e[10..18].try_into().unwrap());
            if x >= comp_fault::M61 || y >= comp_fault::M61 {
                return false;
            }
            xs[j] = x;
            ys[j] = y;
            let mut cur = scrape_leaf_hash(idx, x, y);
            let mut lvl = 0usize;
            while lvl < depth {
                let so = 18 + lvl * 32;
                let sib: &[u8; 32] = e[so..so + 32].try_into().unwrap();
                cur = if ((idx as usize) >> lvl) & 1 == 0 {
                    scrape_node_hash(&cur, sib)
                } else {
                    scrape_node_hash(sib, &cur)
                };
                lvl += 1;
            }
            if j == 0 {
                expected_root = cur;
            } else if cur != expected_root {
                return false;
            }
            j += 1;
        }
        expected_root
    };

    let round_le = stmt.round_or_step.to_le_bytes();
    let deg_le = (degree_d as u32).to_le_bytes();
    let n_le = (n_points as u32).to_le_bytes();
    let depth_b = [depth as u8];
    let Some(expected_payload) = blake3_1chunk_parts(&[
        b"DRGCFLT1/M61/PAYLOAD/v1",
        &stmt.session_id,
        &round_le,
        &deg_le,
        &n_le,
        &depth_b,
        specs_digest,
        &shares_root,
    ]) else {
        return false;
    };
    if expected_payload != stmt.payload_digest {
        return false;
    }

    scrape_syndrome_nonzero(&xs[..m], &ys[..m]).unwrap_or(false)
}

/// Zero-alloc, SBPFv3-safe mathematical fault witness verifier (`DRGCFLT1`).
#[cfg_attr(target_os = "solana", inline(never))]
pub fn verify_comp_fault_witness(stmt: &FraudStatement, witness: &[u8]) -> bool {
    if witness.len() < 9
        || witness.len() > MAX_COMP_FAULT_WITNESS_LEN
        || witness[..8] != COMP_FAULT_MAGIC
    {
        return false;
    }
    let body = &witness[9..];
    match witness[8] {
        comp_fault::DROPLET_FREIVALDS => verify_droplet_freivalds(stmt, body),
        comp_fault::DROPLET_SIGNED_RESPONSE => verify_droplet_signed_response(stmt, body),
        comp_fault::FOUNTAIN_SCRAPE_PARITY => verify_fountain_scrape(stmt, body),
        _ => false,
    }
}

// -----------------------------------------------------------------------------------------------
// Host-side `alloc` builders for `DRGCFLT1` computational fault statements & witnesses
// -----------------------------------------------------------------------------------------------

#[cfg(feature = "alloc")]
fn droplet_freivalds_commitment_parts(
    session_id: &[u8; 32],
    task: u64,
    session_context: &[u8; 32],
    y_strip: &[u32],
) -> Option<([u8; 32], alloc::vec::Vec<u8>)> {
    if y_strip.is_empty()
        || y_strip.len() > comp_fault::MAX_DROPLET_STRIP_LEN
        || y_strip.iter().any(|&v| v >= comp_fault::M31)
    {
        return None;
    }
    let mut y_bytes = alloc::vec::Vec::with_capacity(y_strip.len() * 4);
    for &v in y_strip {
        y_bytes.extend_from_slice(&v.to_le_bytes());
    }
    let strip_values_digest = blake3_1chunk_parts(&[
        b"DRGCFLT1/M31/STRIP_VALUES/v1",
        &(y_strip.len() as u32).to_le_bytes(),
        &y_bytes,
    ])?;
    let commitment_header = blake3_1chunk_parts(&[
        b"DRGCFLT1/M31/COMMIT_HDR/v1",
        session_id,
        &task.to_le_bytes(),
        session_context,
        &strip_values_digest,
    ])?;
    Some((commitment_header, y_bytes))
}

/// Honest `<gamma, y_strip> mod M31` evaluation of the canonical post-commit challenge.
#[cfg(feature = "alloc")]
pub fn droplet_freivalds_honest_eval(
    session_id: &[u8; 32],
    task: u64,
    session_context: &[u8; 32],
    y_strip: &[u32],
) -> Option<u32> {
    let (commitment_header, _) =
        droplet_freivalds_commitment_parts(session_id, task, session_context, y_strip)?;
    let mut honest = 0u32;
    for (i, &v) in y_strip.iter().enumerate() {
        let gamma = droplet_freivalds_gamma_at(&commitment_header, i as u32);
        honest = m31_add(honest, m31_mul(gamma, v));
    }
    Some(honest)
}

#[cfg(feature = "alloc")]
#[allow(clippy::too_many_arguments)]
pub fn build_droplet_freivalds_statement_and_witness(
    epoch: u64,
    session_id: [u8; 32],
    task: u64,
    accused_operator: dregg_id::node::OperatorId,
    session_context: [u8; 32],
    y_strip: &[u32],
    claimed_spark_hint_eval: Option<u32>,
) -> Option<(FraudStatement, alloc::vec::Vec<u8>, u32)> {
    let (commitment_header, y_bytes) =
        droplet_freivalds_commitment_parts(&session_id, task, &session_context, y_strip)?;
    let len_le = (y_strip.len() as u32).to_le_bytes();
    let mut honest_eval = 0u32;
    for (i, &v) in y_strip.iter().enumerate() {
        let gamma = droplet_freivalds_gamma_at(&commitment_header, i as u32);
        honest_eval = m31_add(honest_eval, m31_mul(gamma, v));
    }
    let spark_hint_eval = claimed_spark_hint_eval.unwrap_or(honest_eval);
    if spark_hint_eval >= comp_fault::M31 {
        return None;
    }
    let payload_digest = blake3_1chunk_parts(&[
        b"DRGCFLT1/M31/PAYLOAD/v1",
        &commitment_header,
        &spark_hint_eval.to_le_bytes(),
        &len_le,
    ])?;
    let stmt = FraudStatement {
        kind: FraudKind::CorruptDropletStrip,
        epoch,
        session_id,
        round_or_step: task,
        accused_operator,
        payload_digest,
    };
    let mut witness = alloc::vec::Vec::with_capacity(9 + 40 + y_bytes.len());
    witness.extend_from_slice(&COMP_FAULT_MAGIC);
    witness.push(comp_fault::DROPLET_FREIVALDS);
    witness.extend_from_slice(&session_context);
    witness.extend_from_slice(&spark_hint_eval.to_le_bytes());
    witness.extend_from_slice(&len_le);
    witness.extend_from_slice(&y_bytes);
    Some((stmt, witness, honest_eval))
}

#[cfg(feature = "alloc")]
#[allow(clippy::too_many_arguments)]
pub fn encode_droplet_signed_response_witness(
    query_id: u64,
    worker_nonce: &[u8; 32],
    rows: u16,
    k: u16,
    cols: u16,
    bad_flat: u32,
    query: &[u32],
    strip: &[u32],
    values: &[u32],
) -> Option<alloc::vec::Vec<u8>> {
    let (r, kk, c) = (rows as usize, k as usize, cols as usize);
    if r == 0
        || kk == 0
        || c == 0
        || query.len() != r * kk
        || strip.len() != kk * c
        || values.len() != r * c
        || (bad_flat as usize) >= values.len()
    {
        return None;
    }
    let total_words = query.len() + strip.len() + values.len();
    let total_len = 9 + 50 + total_words * 4;
    if total_len > MAX_COMP_FAULT_WITNESS_LEN {
        return None;
    }
    let mut out = alloc::vec::Vec::with_capacity(total_len);
    out.extend_from_slice(&COMP_FAULT_MAGIC);
    out.push(comp_fault::DROPLET_SIGNED_RESPONSE);
    out.extend_from_slice(&query_id.to_le_bytes());
    out.extend_from_slice(worker_nonce);
    out.extend_from_slice(&rows.to_le_bytes());
    out.extend_from_slice(&k.to_le_bytes());
    out.extend_from_slice(&cols.to_le_bytes());
    out.extend_from_slice(&bad_flat.to_le_bytes());
    for s in [query, strip, values] {
        for &v in s {
            if v >= comp_fault::M31 {
                return None;
            }
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    Some(out)
}

#[cfg(feature = "alloc")]
fn scrape_tree_levels(
    depth: u8,
    shares: &[(u64, u64)],
) -> Option<alloc::vec::Vec<alloc::vec::Vec<[u8; 32]>>> {
    let d = depth as usize;
    if depth == 0
        || d > comp_fault::MAX_SCRAPE_TREE_DEPTH
        || shares.is_empty()
        || shares.len() > (1usize << d)
    {
        return None;
    }
    let mut levels = alloc::vec::Vec::with_capacity(d + 1);
    let mut leaves = alloc::vec![[0u8; 32]; 1usize << d];
    for (i, &(x, y)) in shares.iter().enumerate() {
        leaves[i] = scrape_leaf_hash(i as u16, x, y);
    }
    levels.push(leaves);
    for lvl in 0..d {
        let prev = &levels[lvl];
        let mut next = alloc::vec::Vec::with_capacity(prev.len() / 2);
        for pair in prev.chunks_exact(2) {
            next.push(scrape_node_hash(&pair[0], &pair[1]));
        }
        levels.push(next);
    }
    Some(levels)
}

/// Canonical flat or Merkle root committed by a `DRGCFLT1/M61` SCRAPE statement.
#[cfg(feature = "alloc")]
pub fn fountain_scrape_shares_root(depth: u8, shares: &[(u64, u64)]) -> Option<[u8; 32]> {
    if shares.is_empty()
        || usize::from(depth) > comp_fault::MAX_SCRAPE_TREE_DEPTH
        || shares.iter().any(|&(x, y)| x >= comp_fault::M61 || y >= comp_fault::M61)
    {
        return None;
    }
    if depth != 0 {
        return Some(scrape_tree_levels(depth, shares)?[depth as usize][0]);
    }
    if shares.len() > comp_fault::MAX_SCRAPE_POINTS {
        return None;
    }
    let mut raw = alloc::vec::Vec::with_capacity(shares.len() * 16);
    for &(x, y) in shares {
        raw.extend_from_slice(&x.to_le_bytes());
        raw.extend_from_slice(&y.to_le_bytes());
    }
    blake3_1chunk_parts(&[
        b"DRGCFLT1/M61/SHARE_FLAT/v1",
        &(shares.len() as u32).to_le_bytes(),
        &raw,
    ])
}

/// Canonical `DRGCFLT1/M61/PAYLOAD/v1` digest bound into the signed statement.
#[cfg(feature = "alloc")]
#[allow(clippy::too_many_arguments)]
pub fn fountain_scrape_payload_digest(
    session_id: &[u8; 32],
    round: u64,
    degree_d: u8,
    depth: u8,
    specs_digest: &[u8; 32],
    shares_len: usize,
    shares_root: &[u8; 32],
) -> Option<[u8; 32]> {
    blake3_1chunk_parts(&[
        b"DRGCFLT1/M61/PAYLOAD/v1",
        session_id,
        &round.to_le_bytes(),
        &(degree_d as u32).to_le_bytes(),
        &(shares_len as u32).to_le_bytes(),
        &[depth],
        specs_digest,
        shares_root,
    ])
}

/// Encode the canonical SCRAPE witness and return its committed root.
#[cfg(feature = "alloc")]
pub fn encode_fountain_scrape_witness(
    degree_d: u8,
    depth: u8,
    specs_digest: &[u8; 32],
    shares: &[(u64, u64)],
    selected_indices: &[u16],
) -> Option<(alloc::vec::Vec<u8>, [u8; 32])> {
    let m = (degree_d as usize) + 2;
    if degree_d == 0
        || m > comp_fault::MAX_SCRAPE_POINTS
        || selected_indices.len() != m
        || shares.len() < m
        || selected_indices.windows(2).any(|w| w[0] >= w[1])
        || selected_indices.last().is_some_and(|&i| i as usize >= shares.len())
        || shares.iter().any(|&(x, y)| x >= comp_fault::M61 || y >= comp_fault::M61)
    {
        return None;
    }
    let mut witness = alloc::vec::Vec::new();
    witness.extend_from_slice(&COMP_FAULT_MAGIC);
    witness.push(comp_fault::FOUNTAIN_SCRAPE_PARITY);
    witness.push(degree_d);
    witness.push(depth);
    witness.extend_from_slice(&(shares.len() as u16).to_le_bytes());
    witness.extend_from_slice(specs_digest);

    let shares_root = if depth == 0 {
        if shares.len() > comp_fault::MAX_SCRAPE_POINTS {
            return None;
        }
        for &idx in selected_indices {
            witness.extend_from_slice(&idx.to_le_bytes());
        }
        for &(x, y) in shares {
            witness.extend_from_slice(&x.to_le_bytes());
            witness.extend_from_slice(&y.to_le_bytes());
        }
        fountain_scrape_shares_root(0, shares)?
    } else {
        let levels = scrape_tree_levels(depth, shares)?;
        let root = levels[depth as usize][0];
        for &idx in selected_indices {
            let i = idx as usize;
            let (x, y) = shares[i];
            witness.extend_from_slice(&idx.to_le_bytes());
            witness.extend_from_slice(&x.to_le_bytes());
            witness.extend_from_slice(&y.to_le_bytes());
            for lvl in 0..depth as usize {
                witness.extend_from_slice(&levels[lvl][(i >> lvl) ^ 1]);
            }
        }
        root
    };
    if witness.len() > MAX_COMP_FAULT_WITNESS_LEN {
        return None;
    }
    Some((witness, shares_root))
}

#[cfg(feature = "alloc")]
#[allow(clippy::too_many_arguments)]
pub fn build_fountain_scrape_statement_and_witness(
    kind: FraudKind,
    epoch: u64,
    session_id: [u8; 32],
    round: u64,
    accused_operator: dregg_id::node::OperatorId,
    degree_d: u8,
    depth: u8,
    specs_digest: [u8; 32],
    shares: &[(u64, u64)],
    selected_indices: &[u16],
) -> Option<(FraudStatement, alloc::vec::Vec<u8>)> {
    if !matches!(kind, FraudKind::OffCodewordShare | FraudKind::ForgedKingRoot) {
        return None;
    }
    let (witness, shares_root) =
        encode_fountain_scrape_witness(degree_d, depth, &specs_digest, shares, selected_indices)?;
    let payload_digest = fountain_scrape_payload_digest(
        &session_id,
        round,
        degree_d,
        depth,
        &specs_digest,
        shares.len(),
        &shares_root,
    )?;
    let stmt = FraudStatement {
        kind,
        epoch,
        session_id,
        round_or_step: round,
        accused_operator,
        payload_digest,
    };
    Some((stmt, witness))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_id::node::OperatorId;

    #[test]
    fn register_args_with_an_all_zero_mldsa44_pin_do_not_decode() {
        let mut args = RegisterNodeIdArgs {
            ed448_pk: [1; PUBLIC_KEY_LEN],
            x448_pk: [2; X448_LEN],
            pq_root: [3; 32],
            mldsa44_pk_hash: [4; 32],
            pop_sig: [5; SIGNATURE_LEN],
        };
        assert!(RegisterNodeIdArgs::decode(&args.encode_bytes()[1..]).is_some());
        args.mldsa44_pk_hash = [0; 32];
        assert!(RegisterNodeIdArgs::decode(&args.encode_bytes()[1..]).is_none());
    }

    #[test]
    fn register_and_rotate_args_with_an_all_zero_pq_root_do_not_decode() {
        let mut args = RegisterNodeIdArgs {
            ed448_pk: [1; PUBLIC_KEY_LEN],
            x448_pk: [2; X448_LEN],
            pq_root: [3; 32],
            mldsa44_pk_hash: [4; 32],
            pop_sig: [5; SIGNATURE_LEN],
        };
        assert!(RegisterNodeIdArgs::decode(&args.encode_rotate_bytes()[1..]).is_some());
        args.pq_root = [0; 32];
        assert!(RegisterNodeIdArgs::decode(&args.encode_bytes()[1..]).is_none());
        assert!(RegisterNodeIdArgs::decode(&args.encode_rotate_bytes()[1..]).is_none());
        // One non-zero byte anywhere is a commitment the decoder accepts.
        args.pq_root[31] = 1;
        assert!(RegisterNodeIdArgs::decode(&args.encode_bytes()[1..]).is_some());
    }

    #[test]
    fn blake3_1chunk_and_shake256_match_reference_vectors() {
        for len in 0..=1024usize {
            let data: alloc::vec::Vec<u8> = (0..len).map(|i| (i.wrapping_mul(37) ^ 0xA5) as u8).collect();
            let split = len / 3;
            let got = blake3_1chunk_parts(&[&data[..split], &data[split..]]).unwrap();
            let want = *blake3::hash(&data).as_bytes();
            assert_eq!(got, want, "BLAKE3 mismatch at len={len}");
        }
        assert!(blake3_1chunk_parts(&[&[0u8; 1025]]).is_none());

        let empty_shake = shake256_32_parts(&[]);
        assert_eq!(
            empty_shake,
            [
                0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
                0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
                0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
                0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f,
            ]
        );
    }

    #[test]
    fn comp_fault_verifiers_convict_liars_and_never_frame_honest_statements() {
        let op = OperatorId([0x42; 32]);
        let sid = [0x99; 32];

        let y_honest = [17u32, 991_123, 2_147_483_000, 42, 7, 123_456];
        let (honest_stmt, mut honest_wit, honest_eval) = build_droplet_freivalds_statement_and_witness(
            3, sid, 5, op, [0x77; 32], &y_honest, None,
        )
        .unwrap();
        assert!(!verify_comp_fault_witness(&honest_stmt, &honest_wit));
        for pos in 9..honest_wit.len() {
            honest_wit[pos] ^= 1;
            assert!(!verify_comp_fault_witness(&honest_stmt, &honest_wit));
            honest_wit[pos] ^= 1;
        }
        let bad_eval = (honest_eval + 1) % comp_fault::M31;
        let (bad_stmt, bad_wit, _) = build_droplet_freivalds_statement_and_witness(
            3, sid, 5, op, [0x77; 32], &y_honest, Some(bad_eval),
        )
        .unwrap();
        assert!(verify_comp_fault_witness(&bad_stmt, &bad_wit));

        let eval_deg2 = |x: u64| {
            let x2 = m61_mul(x, x);
            m61_add(5, m61_add(m61_mul(11, x), m61_mul(23, x2)))
        };
        let mut honest_shares: alloc::vec::Vec<(u64, u64)> =
            (1..=6u64).map(|x| (x, eval_deg2(x))).collect();
        for depth in [0u8, 3u8] {
            let (h_stmt, mut h_wit) = build_fountain_scrape_statement_and_witness(
                FraudKind::ForgedKingRoot,
                4,
                sid,
                9,
                op,
                2,
                depth,
                [0xAB; 32],
                &honest_shares,
                &[0, 1, 3, 5],
            )
            .unwrap();
            assert!(!verify_comp_fault_witness(&h_stmt, &h_wit));
            h_wit[9] = 1;
            assert!(!verify_comp_fault_witness(&h_stmt, &h_wit));
            h_wit[9] = 2;
            for pos in 9..h_wit.len() {
                h_wit[pos] ^= 1;
                assert!(!verify_comp_fault_witness(&h_stmt, &h_wit));
                h_wit[pos] ^= 1;
            }
        }
        honest_shares[3].1 = m61_add(honest_shares[3].1, 1);
        for depth in [0u8, 3u8] {
            let (lie_stmt, lie_wit) = build_fountain_scrape_statement_and_witness(
                FraudKind::OffCodewordShare,
                4,
                sid,
                9,
                op,
                2,
                depth,
                [0xAB; 32],
                &honest_shares,
                &[0, 1, 3, 5],
            )
            .unwrap();
            assert!(verify_comp_fault_witness(&lie_stmt, &lie_wit));
        }
    }

    /// A rotation keeps the replaced key set slashable exactly until `prev_valid_until_slot`, and
    /// no second rotation can start while it is, so evidence never points at a dropped key set.
    #[test]
    fn rotation_keeps_the_replaced_keys_slashable_for_the_window_only() {
        let registered = OperatorNodeIdentity {
            operator: [1; 32],
            operator_id: [2; 32],
            ed448_pk: [3; 57],
            x448_pk: [4; 56],
            pq_root: [5; 32],
            verified: 1,
            bump: 254,
            mldsa44_pk_hash: [6; 32],
            prev_operator_id: [0; 32],
            prev_ed448_pk: [0; 57],
            prev_pq_root: [0; 32],
            prev_mldsa44_pk_hash: [0; 32],
            rotated_at_slot: 0,
            prev_valid_until_slot: 0,
            generation: 0,
        };
        assert_eq!(registered.next_rotation_slot(), Some(0));
        assert_eq!(registered.previous_keys_at(0), None, "nothing was replaced yet");
        assert!(!registered.accepts_mldsa_pin_at(0, &[0; 32]));

        let new = NodeKeys { operator_id: [7; 32], ed448_pk: [8; 57], pq_root: [9; 32], mldsa44_pk_hash: [10; 32] };
        let (at, window) = (1_000, 500);
        let rotated = registered.rotated(&new, &[11; 56], at, window).unwrap();
        assert_eq!(rotated.current_keys(), new);
        assert_eq!((rotated.x448_pk, rotated.generation, rotated.verified), ([11; 56], 1, 1));
        let old = registered.current_keys();
        assert_eq!(rotated.previous_keys_at(at + window - 1), Some(old));
        assert_eq!(rotated.previous_keys_at(at + window), None, "the window is half-open");
        assert!(rotated.accepts_mldsa_pin_at(at + window - 1, &old.mldsa44_pk_hash));
        assert!(!rotated.accepts_mldsa_pin_at(at + window, &old.mldsa44_pk_hash));
        assert!(rotated.accepts_mldsa_pin_at(u64::MAX, &new.mldsa44_pk_hash));
        let by_id = |id: [u8; 32]| move |k: &NodeKeys| k.operator_id == id;
        assert_eq!(rotated.slashable_keys_at(at, by_id(old.operator_id)), Some(old));
        assert_eq!(rotated.slashable_keys_at(at + window, by_id(old.operator_id)), None);
        assert_eq!(rotated.slashable_keys_at(at + window, by_id(new.operator_id)), Some(new));

        assert_eq!(rotated.next_rotation_slot(), Some(at + MIN_NODE_ROTATION_INTERVAL_SLOTS));
        let long = registered.rotated(&new, &[11; 56], at, MIN_NODE_ROTATION_INTERVAL_SLOTS * 2).unwrap();
        assert_eq!(long.next_rotation_slot(), Some(at + MIN_NODE_ROTATION_INTERVAL_SLOTS * 2));
        assert_eq!(registered.rotated(&new, &[11; 56], u64::MAX, 1), None);

        // Inclusive last receipt slot (`R + 10 + challenge_window_slots`) stays accountable, and
        // pin-only rotation (unchanged `ed448_pk` + `pq_root` => identical `operator_id`) resolves
        // pre-rotation evidence to `old` rather than shadowing behind `current`.
        let challenge_window = 16;
        let span = rotation_accountability_slots(challenge_window).unwrap();
        assert_eq!(span, challenge_window + crate::protocol::MAX_RECEIPT_FUTURE_SKEW_SLOTS + 1);
        let pin_only_new = NodeKeys {
            operator_id: old.operator_id,
            ed448_pk: old.ed448_pk,
            pq_root: old.pq_root,
            mldsa44_pk_hash: [0xEE; 32],
        };
        let pin_rot = registered.rotated(&pin_only_new, &[12; 56], at, span).unwrap();
        let last_inclusive = at + crate::protocol::MAX_RECEIPT_FUTURE_SKEW_SLOTS + challenge_window;
        assert_eq!(pin_rot.previous_keys_at(last_inclusive), Some(old));
        assert_eq!(pin_rot.previous_keys_at(last_inclusive + 1), None);
        assert_eq!(
            pin_rot.slashable_keys_for_id_and_pin_at(
                last_inclusive,
                &old.operator_id,
                Some(&old.mldsa44_pk_hash),
            ),
            Some(old)
        );
        assert_eq!(
            pin_rot.slashable_keys_for_id_and_pin_at(
                last_inclusive,
                &old.operator_id,
                Some(&pin_only_new.mldsa44_pk_hash),
            ),
            Some(pin_only_new)
        );
        // Once past `last_inclusive`, `old` is expired so lookup falls back to `pin_only_new`
        // (whose pin mismatch will then fail `MldsaKeyNotPinned`).
        assert_eq!(
            pin_rot.slashable_keys_for_id_and_pin_at(
                last_inclusive + 1,
                &old.operator_id,
                Some(&old.mldsa44_pk_hash),
            ),
            Some(pin_only_new)
        );

        let mut buf = [0u8; OperatorNodeIdentity::LEN];
        rotated.pack(&mut buf).unwrap();
        assert_eq!(OperatorNodeIdentity::unpack(&buf), Some(rotated));

        let m0 = rotate_message(&[1; 32], &[2; 32], 0, &[3; 57], &[4; 57], &[5; 32], &[6; 56], &[7; 32]);
        let m1 = rotate_message(&[1; 32], &[2; 32], 1, &[3; 57], &[4; 57], &[5; 32], &[6; 56], &[7; 32]);
        assert_ne!(m0, m1, "the generation makes each rotation message single-use");
        assert_eq!(&m0[..12], ROTATE_DOMAIN);
        assert_eq!(&m0[ROTATE_MESSAGE_LEN - 32..], &[7; 32]);

        let reg = RegisterNodeIdArgs {
            ed448_pk: [1; 57],
            x448_pk: [2; 56],
            pq_root: [3; 32],
            mldsa44_pk_hash: [11; 32],
            pop_sig: [4; 114],
        };
        let enc = reg.encode_rotate_bytes();
        assert_eq!(enc[0], ix::ROTATE_OPERATOR_NODE_ID);
        assert_eq!(RegisterNodeIdArgs::decode(&enc[1..]), Some(reg));
    }

    #[test]
    fn layouts_round_trip() {
        let id = OperatorNodeIdentity {
            operator: [1; 32],
            operator_id: [2; 32],
            ed448_pk: [3; 57],
            x448_pk: [4; 56],
            pq_root: [5; 32],
            verified: 1,
            bump: 254,
            mldsa44_pk_hash: [6; 32],
            prev_operator_id: [12; 32],
            prev_ed448_pk: [13; 57],
            prev_pq_root: [14; 32],
            prev_mldsa44_pk_hash: [15; 32],
            rotated_at_slot: 0x1111,
            prev_valid_until_slot: 0x2222,
            generation: 3,
        };
        let mut buf = [0u8; OperatorNodeIdentity::LEN];
        id.pack(&mut buf).unwrap();
        assert_eq!(OperatorNodeIdentity::unpack(&buf), Some(id));
        buf[0] ^= 1;
        assert_eq!(OperatorNodeIdentity::unpack(&buf), None);

        let h = Ed448Job {
            purpose: purpose::EQUIVOCATION,
            state: job_state::RUNNING,
            sig_index: 1,
            bump: 7,
            owner: [8; 32],
            operator: [9; 32],
            digest: [10; 32],
            challenger_bond: MIN_CHALLENGER_SLASH_BOND,
            cluster_genesis: [11; 32],
        };
        let mut jb = [0u8; ED448_JOB_LEN];
        h.write_header(&mut jb).unwrap();
        assert_eq!(Ed448Job::read_header(&jb), Some(h));
        jb[job::PURPOSE] = 9;
        assert_eq!(Ed448Job::read_header(&jb), None);

        let reg = RegisterNodeIdArgs {
            ed448_pk: [1; 57],
            x448_pk: [2; 56],
            pq_root: [3; 32],
            mldsa44_pk_hash: [11; 32],
            pop_sig: [4; 114],
        };
        let enc = reg.encode_bytes();
        assert_eq!(enc[0], ix::REGISTER_OPERATOR_NODE_ID);
        assert_eq!(RegisterNodeIdArgs::decode(&enc[1..]), Some(reg));
        assert_eq!(RegisterNodeIdArgs::decode(&enc[2..]), None);

        let a = OpenEd448FraudArgs {
            stmt_a: [5; 121],
            sig_a: [6; 114],
            stmt_b: [7; 121],
            sig_b: [8; 114],
        };
        let enc = a.encode_bytes();
        assert_eq!(enc[0], ix::OPEN_ED448_FRAUD_SLASH);
        assert_eq!(OpenEd448FraudArgs::decode(&enc[1..]), Some(a));
        assert_eq!(OpenEd448FraudArgs::decode(&enc[2..]), None);
        assert_eq!(pop_message(&[1; 32], &[2; 32], &[3; 56], &[4; 32]).len(), POP_MESSAGE_LEN);
    }

    #[test]
    fn droplet_signed_response_binds_worker_nonce_and_session_id() {
        let op = OperatorId([0x42; 32]);
        let query_id = 77u64;
        let worker_nonce = [0x3c; 32];
        let (rows, k, cols) = (2usize, 4usize, 2usize);
        let q = [1u32, 2, 3, 4, 5, 6, 7, 8];
        let s = [9u32, 10, 11, 12, 13, 14, 15, 16];
        let mut honest = [0u32; 4];
        for r in 0..rows {
            for c in 0..cols {
                let mut acc = 0u32;
                for t in 0..k {
                    acc = m31_add(acc, m31_mul(q[r * k + t], s[t * cols + c]));
                }
                honest[r * cols + c] = acc;
            }
        }
        let mk_stmt = |vals: &[u32], nonce: &[u8; 32]| -> FraudStatement {
            let mut q_le = alloc::vec::Vec::new();
            q.iter().for_each(|v| q_le.extend_from_slice(&v.to_le_bytes()));
            let mut s_le = alloc::vec::Vec::new();
            s.iter().for_each(|v| s_le.extend_from_slice(&v.to_le_bytes()));
            let mut v_le = alloc::vec::Vec::new();
            vals.iter().for_each(|v| v_le.extend_from_slice(&v.to_le_bytes()));
            let ctx = shake256_32_parts(&[
                b"dragons-breath/column-fountain/context/v1",
                &query_id.to_le_bytes(),
                &(rows as u64).to_le_bytes(),
                &(k as u64).to_le_bytes(),
                &q_le,
            ]);
            let s_dig = blake3_1chunk_parts(&[
                b"dragons-breath/column-fountain/strip/v1",
                &(k as u64).to_le_bytes(),
                &(cols as u64).to_le_bytes(),
                &s_le,
            ])
            .unwrap();
            let sid = blake3_1chunk_parts(&[
                b"dragons-breath/column-fountain/session/v1",
                &ctx,
                &s_dig,
                nonce,
            ])
            .unwrap();
            let p_dig = blake3_1chunk_parts(&[
                b"dragons-breath/column-fountain/response/v3",
                &5u32.to_le_bytes(),
                &ctx,
                &s_dig,
                &(rows as u32).to_le_bytes(),
                &(cols as u32).to_le_bytes(),
                &v_le,
            ])
            .unwrap();
            FraudStatement {
                kind: FraudKind::CorruptDropletStrip,
                epoch: 2,
                session_id: sid,
                round_or_step: 5,
                accused_operator: op,
                payload_digest: p_dig,
            }
        };

        let honest_stmt = mk_stmt(&honest, &worker_nonce);
        let honest_wit = encode_droplet_signed_response_witness(
            query_id, &worker_nonce, rows as u16, k as u16, cols as u16, 1, &q, &s, &honest,
        )
        .unwrap();
        assert!(!verify_comp_fault_witness(&honest_stmt, &honest_wit));

        let mut bad = honest;
        bad[1] = m31_add(bad[1], 1);
        let bad_stmt = mk_stmt(&bad, &worker_nonce);
        let bad_wit = encode_droplet_signed_response_witness(
            query_id, &worker_nonce, rows as u16, k as u16, cols as u16, 1, &q, &s, &bad,
        )
        .unwrap();
        assert!(verify_comp_fault_witness(&bad_stmt, &bad_wit));

        // Mutating worker_nonce breaks session_id binding and is rejected.
        let mut wrong_nonce = worker_nonce;
        wrong_nonce[0] ^= 1;
        let bad_wit_wrong_nonce = encode_droplet_signed_response_witness(
            query_id, &wrong_nonce, rows as u16, k as u16, cols as u16, 1, &q, &s, &bad,
        )
        .unwrap();
        assert!(!verify_comp_fault_witness(&bad_stmt, &bad_wit_wrong_nonce));
    }
}
