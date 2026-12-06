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
//! 2. `STEP_ED448_FRAUD_SLASH` (anyone): advances any job's cursor.
//! 3. `FINALIZE_ED448_FRAUD_SLASH`: for a PoP job sets `verified = 1`; for a fraud job, if the
//!    statement signature(s) verified, records the `opslash` replay marker and slashes the
//!    operator's `$DREGG` bond to challenger + treasury. The job PDA is closed in every outcome.

use dregg_id::ed448::{ED448_VERIFY_CURSOR_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use dregg_id::slash::FraudStatement;
use dregg_id::x448::X448_LEN;

/// `[SEED_NODE_ID, operator]`: the operator's on-chain `Ed448` / `X448` / PQ identity.
pub const SEED_NODE_ID: &[u8] = b"nodeid";
/// `[SEED_ED448_JOB, owner, job_digest]`: temporary resumable verification job.
pub const SEED_ED448_JOB: &[u8] = b"ed448job";
/// Discriminator of [`OperatorNodeIdentity`].
pub const NODE_ID_DISC: [u8; 8] = *b"DRGNDID1";
/// Discriminator of [`Ed448Job`].
pub const ED448_JOB_DISC: [u8; 8] = *b"DRGEDJB1";
/// RFC 8032 `Ed448` context for the registration proof of possession.
pub const POP_CONTEXT: &[u8] = b"DRGNDID1";
/// Domain prefix of the proof-of-possession message.
pub const POP_DOMAIN: &[u8; 12] = b"DRGNDID1/POP";
/// Length of [`pop_message`].
pub const POP_MESSAGE_LEN: usize = 12 + 32 + 32 + X448_LEN;

/// Mainnet per-transaction compute ceiling.
pub const MAX_TX_CU: u32 = 1_400_000;
/// Default `STEP` budget in cursor units (one unit ~ one Straus bit-iteration).
pub const DEFAULT_STEP_UNITS: u16 = 56;
/// Hard cap on a caller-chosen `STEP` budget.
pub const MAX_STEP_UNITS: u16 = 64;

/// Instruction opcodes (`22..=25`).
pub mod ix {
    pub const REGISTER_OPERATOR_NODE_ID: u8 = 22;
    pub const OPEN_ED448_FRAUD_SLASH: u8 = 23;
    pub const STEP_ED448_FRAUD_SLASH: u8 = 24;
    pub const FINALIZE_ED448_FRAUD_SLASH: u8 = 25;
}

/// What an [`Ed448Job`] proves when its cursor accepts.
pub mod purpose {
    /// Registration proof of possession of `ed448_pk`.
    pub const POP: u8 = 1;
    /// One accused-signed `FraudStatement`.
    pub const SINGLE: u8 = 2;
    /// Two conflicting accused-signed `FraudStatement`s (equivocation).
    pub const EQUIVOCATION: u8 = 3;
}

/// Job-level verdict (the cursor holds the per-signature state).
pub mod job_state {
    pub const RUNNING: u8 = 0;
    pub const ACCEPTED: u8 = 1;
    pub const REJECTED: u8 = 2;
}

/// Proof-of-possession message: `"DRGNDID1/POP" || operator || pq_root || x448_pk`, signed by
/// `ed448_pk` under [`POP_CONTEXT`]. Binding the Solana operator key prevents a third party
/// from registering someone else's `Ed448` key; binding `pq_root` and `x448_pk` pins the full
/// identity that `OperatorId` and the transport handshake commit to.
pub fn pop_message(
    operator: &[u8; 32],
    pq_root: &[u8; 32],
    x448_pk: &[u8; X448_LEN],
) -> [u8; POP_MESSAGE_LEN] {
    let mut m = [0u8; POP_MESSAGE_LEN];
    m[..12].copy_from_slice(POP_DOMAIN);
    m[12..44].copy_from_slice(operator);
    m[44..76].copy_from_slice(pq_root);
    m[76..].copy_from_slice(x448_pk);
    m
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

/// Replay digest for a single accused-signed statement: the whole canonical statement.
pub fn single_fraud_digest(
    sha256: impl Fn(&[&[u8]]) -> [u8; 32],
    stmt: &FraudStatement,
) -> [u8; 32] {
    sha256(&[b"DRGED448SLASH/1", &stmt.to_bytes()])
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
}

impl OperatorNodeIdentity {
    pub const LEN: usize = 8 + 32 + 32 + PUBLIC_KEY_LEN + X448_LEN + 32 + 1 + 1;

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
        };
        s.operator.copy_from_slice(&src[8..40]);
        s.operator_id.copy_from_slice(&src[40..72]);
        s.ed448_pk.copy_from_slice(&src[72..129]);
        s.x448_pk.copy_from_slice(&src[129..185]);
        s.pq_root.copy_from_slice(&src[185..217]);
        Some(s)
    }
}

/// Temporary resumable verification job (`[SEED_ED448_JOB, owner, digest]`, disc `DRGEDJB1`).
///
/// Byte layout: `disc(8) | purpose(1) | state(1) | sig_index(1) | bump(1) | owner(32) |`
/// `operator(32) | digest(32) | stmt_b(121) | sig_b(114) | cursor(ED448_VERIFY_CURSOR_LEN)`.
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
    pub const STMT_B: usize = 108;
    pub const SIG_B: usize = STMT_B + FraudStatement::WIRE_LEN;
    pub const CURSOR: usize = SIG_B + SIGNATURE_LEN;
    pub const LEN: usize = CURSOR + ED448_VERIFY_CURSOR_LEN;
}

/// Account size of an [`Ed448Job`] PDA.
pub const ED448_JOB_LEN: usize = job::LEN;

/// Fixed header view of an `Ed448Job` account (the cursor is accessed in place).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ed448Job {
    pub purpose: u8,
    pub state: u8,
    pub sig_index: u8,
    pub bump: u8,
    pub owner: [u8; 32],
    pub operator: [u8; 32],
    pub digest: [u8; 32],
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
        };
        if !matches!(
            h.purpose,
            purpose::POP | purpose::SINGLE | purpose::EQUIVOCATION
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
        Some(())
    }
}

/// `REGISTER_OPERATOR_NODE_ID` body (`259 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisterNodeIdArgs {
    pub ed448_pk: [u8; PUBLIC_KEY_LEN],
    pub x448_pk: [u8; X448_LEN],
    pub pq_root: [u8; 32],
    pub pop_sig: [u8; SIGNATURE_LEN],
}

impl RegisterNodeIdArgs {
    pub const BODY_LEN: usize = PUBLIC_KEY_LEN + X448_LEN + 32 + SIGNATURE_LEN;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::REGISTER_OPERATOR_NODE_ID;
        out[1..58].copy_from_slice(&self.ed448_pk);
        out[58..114].copy_from_slice(&self.x448_pk);
        out[114..146].copy_from_slice(&self.pq_root);
        out[146..].copy_from_slice(&self.pop_sig);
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
            pop_sig: [0; SIGNATURE_LEN],
        };
        a.ed448_pk.copy_from_slice(&body[..57]);
        a.x448_pk.copy_from_slice(&body[57..113]);
        a.pq_root.copy_from_slice(&body[113..145]);
        a.pop_sig.copy_from_slice(&body[145..]);
        Some(a)
    }
}

/// Signed statement as carried on the wire (`121 + 114 B`).
pub const SIGNED_STATEMENT_LEN: usize = FraudStatement::WIRE_LEN + SIGNATURE_LEN;

/// `OPEN_ED448_FRAUD_SLASH` body: `mode(1) | stmt_a | sig_a [| stmt_b | sig_b]`, where `mode`
/// is [`purpose::SINGLE`] or [`purpose::EQUIVOCATION`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenEd448FraudArgs {
    pub stmt_a: [u8; FraudStatement::WIRE_LEN],
    pub sig_a: [u8; SIGNATURE_LEN],
    pub second: Option<([u8; FraudStatement::WIRE_LEN], [u8; SIGNATURE_LEN])>,
}

impl OpenEd448FraudArgs {
    pub const SINGLE_BODY_LEN: usize = 1 + SIGNED_STATEMENT_LEN;
    pub const EQUIVOCATION_BODY_LEN: usize = 1 + 2 * SIGNED_STATEMENT_LEN;

    pub fn mode(&self) -> u8 {
        if self.second.is_some() {
            purpose::EQUIVOCATION
        } else {
            purpose::SINGLE
        }
    }

    /// Encode as `opcode || body` into `out`, returning the used length.
    pub fn encode_into(&self, out: &mut [u8; 1 + Self::EQUIVOCATION_BODY_LEN]) -> usize {
        out[0] = ix::OPEN_ED448_FRAUD_SLASH;
        out[1] = self.mode();
        let w = FraudStatement::WIRE_LEN;
        out[2..2 + w].copy_from_slice(&self.stmt_a);
        out[2 + w..2 + w + SIGNATURE_LEN].copy_from_slice(&self.sig_a);
        match &self.second {
            Some((stmt_b, sig_b)) => {
                let o = 2 + SIGNED_STATEMENT_LEN;
                out[o..o + w].copy_from_slice(stmt_b);
                out[o + w..o + w + SIGNATURE_LEN].copy_from_slice(sig_b);
                1 + Self::EQUIVOCATION_BODY_LEN
            }
            None => 1 + Self::SINGLE_BODY_LEN,
        }
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        let (&mode, rest) = body.split_first()?;
        let w = FraudStatement::WIRE_LEN;
        let read = |b: &[u8]| {
            let mut s = [0u8; FraudStatement::WIRE_LEN];
            let mut g = [0u8; SIGNATURE_LEN];
            s.copy_from_slice(&b[..w]);
            g.copy_from_slice(&b[w..w + SIGNATURE_LEN]);
            (s, g)
        };
        match (mode, rest.len()) {
            (purpose::SINGLE, n) if n == SIGNED_STATEMENT_LEN => {
                let (stmt_a, sig_a) = read(rest);
                Some(Self {
                    stmt_a,
                    sig_a,
                    second: None,
                })
            }
            (purpose::EQUIVOCATION, n) if n == 2 * SIGNED_STATEMENT_LEN => {
                let (stmt_a, sig_a) = read(rest);
                let second = read(&rest[SIGNED_STATEMENT_LEN..]);
                Some(Self {
                    stmt_a,
                    sig_a,
                    second: Some(second),
                })
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
            pop_sig: [4; 114],
        };
        let enc = reg.encode_bytes();
        assert_eq!(enc[0], ix::REGISTER_OPERATOR_NODE_ID);
        assert_eq!(RegisterNodeIdArgs::decode(&enc[1..]), Some(reg));
        assert_eq!(RegisterNodeIdArgs::decode(&enc[2..]), None);

        let mut out = [0u8; 1 + OpenEd448FraudArgs::EQUIVOCATION_BODY_LEN];
        for second in [None, Some(([6u8; 121], [7u8; 114]))] {
            let a = OpenEd448FraudArgs {
                stmt_a: [5; 121],
                sig_a: [6; 114],
                second,
            };
            let n = a.encode_into(&mut out);
            assert_eq!(OpenEd448FraudArgs::decode(&out[1..n]), Some(a));
            assert_eq!(OpenEd448FraudArgs::decode(&out[1..n - 1]), None);
        }
        assert_eq!(pop_message(&[1; 32], &[2; 32], &[3; 56]).len(), POP_MESSAGE_LEN);
    }
}
