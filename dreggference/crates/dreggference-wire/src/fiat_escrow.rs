// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fiat escrows of a `DRGPOOL5` pool, decided on chain (opcode [`OP`]).
//!
//! A maker sells `terms.total_sell` of `terms.sell_mint` for a fiat payment that a `pqtlsn` notary
//! committee attests. The escrow is a CoReceipt note, `terms.initial_note`, whose nullifier is
//! under `coreceipt_fill_key`; the program holds its spend from funding to release or reclaim. The
//! committee decides: each seat endorses one notarized statement with a Jorts Everyday80
//! signature, and the release, the reclaim and every endorsement are the decisions of
//! `Dreggference.FiatRelease` (`dreggference-fiat`). Nobody else holds a key that moves the escrow.
//!
//! Sub-operations, the byte after [`OP`]:
//! * [`sub::OPEN`]: anyone records a [`FiatEscrowSpec`] at `[SEED_FIAT_ESCROW, pool_id,
//!   spec_digest]` ([`FiatEscrow`], status `Unfunded`). The program computes the escrow note's
//!   commitment from the terms, the fill key and the salt, and refuses a committee shape
//!   `FiatRelease.shape64` refuses.
//! * [`sub::BIND`]: in the funding transaction, directly after the maker's single
//!   `EXECUTE_POOL5_JOINSPLIT` (`103`) on the same pool whose `cm_out0` is the escrow note and
//!   whose `memo_hash` is the spec digest (so the maker's proof chose this record and no other).
//!   The program takes the note's leaf index from the pool, computes its nullifier, creates the
//!   pool's nullifier marker for it, and opens the escrow. From then on no CoReceipt arm (`99`,
//!   `100`, `101`) can spend the note: its marker exists.
//! * [`sub::POST`]: anyone records a notarized statement as a [`FiatClaim`] at
//!   `[SEED_FIAT_CLAIM, escrow, statement_digest]`, with the opening of the proceeds note it pays
//!   (`proceeds_owner_root`, `proceeds_salt`). The program computes every statement fact
//!   ([`statement_facts`]) and records only a statement with all of them: its `context` binds the
//!   escrow and the proceeds note, so whoever sees the statement cannot redirect the proceeds.
//! * [`sub::ENDORSE`]: one seat's Jorts signature over [`endorsement_digest`], checked under the
//!   seat's key in the spec; `FiatRelease.endorse64` adds the seat to the claim's mask, and the
//!   escrow's `endorsed` mask keeps every seat that endorsed any claim.
//! * [`sub::RELEASE`]: anyone, when `FiatRelease.release64` admits the claim: the proceeds note is
//!   appended through the pool's `D12Room` admission and the escrow is released.
//! * [`sub::RECLAIM`]: anyone, when `FiatRelease.cancel64` admits (after `terms.expiry_slot`, no
//!   seat having endorsed): the refund note [`refund_note`] to `terms.owner_root` is appended and
//!   the escrow is reclaimed. The maker's own cancel does not exist (`cancel64_owner`).

use crate::anon_pool::keccak256_hash;
use crate::coreceipt_flash::{coreceipt_note_owner_root, ShieldedCoReceiptTerms};
use crate::pool5::{pool5_nullifier, DrgPool5Note};

/// Opcode of every fiat escrow instruction; the sub-operation is the next byte.
pub const OP: u8 = 124;

pub mod sub {
    pub const OPEN: u8 = 0;
    pub const BIND: u8 = 1;
    pub const POST: u8 = 2;
    pub const ENDORSE: u8 = 3;
    pub const RELEASE: u8 = 4;
    pub const RECLAIM: u8 = 5;
}

/// `[SEED_FIAT_ESCROW, pool_id, spec_digest]`.
pub const SEED_FIAT_ESCROW: &[u8] = b"drgfiat_escrow";
/// `[SEED_FIAT_CLAIM, escrow, statement_digest]`.
pub const SEED_FIAT_CLAIM: &[u8] = b"drgfiat_claim";
pub const FIAT_ESCROW_DISC: [u8; 8] = *b"DRGFIAT1";
pub const FIAT_CLAIM_DISC: [u8; 8] = *b"DRGFCLM1";
/// `sol_log_data` tag: `tag || escrow || sub || statement_digest || cm || leaf_index_le4`.
pub const FIAT_EVENT_TAG: &[u8] = b"DRGFIAT1/EVENT";

const SPEC_DOMAIN: &[u8] = b"DREGGFI/FIAT-ESCROW/v1";
const CONTEXT_DOMAIN: &[u8] = b"DREGGFI/FIAT-CTX/v2";
const ENDORSE_DOMAIN: &[u8] = b"DREGGFI/FIAT-ENDORSE/v1";
const REFUND_SALT_DOMAIN: &[u8] = b"DREGGFI/FIAT-REFUND/v1";
const _: () = assert!(
    SPEC_DOMAIN.len() == 22 && CONTEXT_DOMAIN.len() == 19 && ENDORSE_DOMAIN.len() == 23 && REFUND_SALT_DOMAIN.len() == 22
);

/// Seats of a committee at most (`FiatRelease.shapeOk`).
pub const MAX_SEATS: usize = 4;
/// A seat's Jorts Everyday80 key: `pk_seed (20) || pk_root (20)`, tree height
/// [`JORTS_HEIGHT`].
pub const JORTS_PK_LEN: usize = 40;
pub const JORTS_HEIGHT: usize = 10;
/// A Jorts Everyday80 signature at height 10.
pub const JORTS_SIG_LEN: usize = 4 + 4 + 20 + 32 * 20 + JORTS_HEIGHT * 20;
/// A shared-handshake `pqtlsn/statement` v1 (`pqtlsn_wire::statement::SHARED_LEN`).
pub const STATEMENT_LEN: usize = 355;
const STATEMENT_TAG: &[u8; 16] = b"pqtlsn/statement";
/// TLS 1.3 groups with a post-quantum key exchange: `MLKEM768`, `MLKEM1024`, `X25519MLKEM768`.
pub const PQ_GROUPS: [u16; 3] = [0x0201, 0x0202, 0x11EC];

/// One bit per statement fact, in `FiatRelease.allFacts` order (the same as
/// `dreggference_fiat::fact`).
pub mod fact {
    pub const SERVER: u8 = 1 << 0;
    pub const TEMPLATE: u8 = 1 << 1;
    pub const CONTEXT: u8 = 1 << 2;
    pub const NOT_BEFORE: u8 = 1 << 3;
    pub const NOT_AFTER: u8 = 1 << 4;
    pub const COMMITTEE: u8 = 1 << 5;
    pub const PQ_GROUP: u8 = 1 << 6;
    pub const ALL: u8 = 0x7F;
}

/// Status bytes (`FiatRelease`: `0` open, `1` released, `2` reclaimed; `3` recorded, not funded).
pub mod status {
    pub const OPEN: u8 = 0;
    pub const RELEASED: u8 = 1;
    pub const RECLAIMED: u8 = 2;
    pub const UNFUNDED: u8 = 3;
}

pub mod accounts {
    /// `[payer (s, w), pool5, escrow (w), system]`.
    pub const OPEN_LEN: usize = 4;
    pub const OPEN_PAYER: usize = 0;
    pub const OPEN_POOL5: usize = 1;
    pub const OPEN_ESCROW: usize = 2;
    pub const OPEN_SYSTEM: usize = 3;

    /// `[payer (s, w), pool5, escrow (w), nullifier (w), instructions, system]`.
    pub const BIND_LEN: usize = 6;
    pub const BIND_PAYER: usize = 0;
    pub const BIND_POOL5: usize = 1;
    pub const BIND_ESCROW: usize = 2;
    pub const BIND_NULLIFIER: usize = 3;
    pub const BIND_INSTRUCTIONS: usize = 4;
    pub const BIND_SYSTEM: usize = 5;

    /// `[payer (s, w), escrow, claim (w), system]`.
    pub const POST_LEN: usize = 4;
    pub const POST_PAYER: usize = 0;
    pub const POST_ESCROW: usize = 1;
    pub const POST_CLAIM: usize = 2;
    pub const POST_SYSTEM: usize = 3;

    /// `[escrow (w), claim (w)]`.
    pub const ENDORSE_LEN: usize = 2;
    pub const ENDORSE_ESCROW: usize = 0;
    pub const ENDORSE_CLAIM: usize = 1;

    /// `[escrow (w), claim, pool5 (w), ledger]`: the pool's ledger account last, as every
    /// appending instruction carries it.
    pub const RELEASE_LEN: usize = 4;
    pub const RELEASE_ESCROW: usize = 0;
    pub const RELEASE_CLAIM: usize = 1;
    pub const RELEASE_POOL5: usize = 2;

    /// `[escrow (w), pool5 (w), ledger]`.
    pub const RECLAIM_LEN: usize = 3;
    pub const RECLAIM_ESCROW: usize = 0;
    pub const RECLAIM_POOL5: usize = 1;
}

fn rd32(b: &[u8], at: usize) -> [u8; 32] {
    let mut o = [0u8; 32];
    o.copy_from_slice(&b[at..at + 32]);
    o
}

fn rd_u64(b: &[u8], at: usize) -> u64 {
    let mut o = [0u8; 8];
    o.copy_from_slice(&b[at..at + 8]);
    u64::from_le_bytes(o)
}

/// What a maker fixes when it opens a fiat escrow: the CoReceipt order, the opening of its escrow
/// note, what a statement must say, and the committee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiatEscrowSpec {
    pub terms: ShieldedCoReceiptTerms,
    /// `coreceipt_fill_key(terms.app_tag(), fill_secret)`: the escrow note's spending key.
    pub fill_key: [u8; 32],
    pub salt: [u8; 24],
    /// The statement's `server_id`.
    pub server_id: [u8; 32],
    /// The statement's `template`.
    pub template: [u8; 32],
    /// The statement's `time_unix` lies in `[not_before, not_after]`.
    pub not_before: u64,
    pub not_after: u64,
    pub seats: u8,
    pub threshold: u8,
    /// The statement's `seat_keys`: pqtlsn's digest of the seats' ML-DSA-87 key pins.
    pub seat_keys: [u8; 32],
    /// Seat `i`'s Jorts Everyday80 key, for `i < seats`; zero after.
    pub jorts: [[u8; JORTS_PK_LEN]; MAX_SEATS],
}

impl FiatEscrowSpec {
    pub const LEN: usize = ShieldedCoReceiptTerms::LEN + 32 + 24 + 32 + 32 + 8 + 8 + 1 + 1 + 32 + MAX_SEATS * JORTS_PK_LEN;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        let t = ShieldedCoReceiptTerms::LEN;
        o[..t].copy_from_slice(&self.terms.encode());
        o[t..t + 32].copy_from_slice(&self.fill_key);
        o[t + 32..t + 56].copy_from_slice(&self.salt);
        o[t + 56..t + 88].copy_from_slice(&self.server_id);
        o[t + 88..t + 120].copy_from_slice(&self.template);
        o[t + 120..t + 128].copy_from_slice(&self.not_before.to_le_bytes());
        o[t + 128..t + 136].copy_from_slice(&self.not_after.to_le_bytes());
        o[t + 136] = self.seats;
        o[t + 137] = self.threshold;
        o[t + 138..t + 170].copy_from_slice(&self.seat_keys);
        for (i, pk) in self.jorts.iter().enumerate() {
            o[t + 170 + JORTS_PK_LEN * i..t + 170 + JORTS_PK_LEN * (i + 1)].copy_from_slice(pk);
        }
        o
    }

    pub fn decode(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        let t = ShieldedCoReceiptTerms::LEN;
        let mut salt = [0u8; 24];
        salt.copy_from_slice(&b[t + 32..t + 56]);
        let mut jorts = [[0u8; JORTS_PK_LEN]; MAX_SEATS];
        for (i, pk) in jorts.iter_mut().enumerate() {
            pk.copy_from_slice(&b[t + 170 + JORTS_PK_LEN * i..t + 170 + JORTS_PK_LEN * (i + 1)]);
        }
        Some(Self {
            terms: ShieldedCoReceiptTerms::decode(&b[..t])?,
            fill_key: rd32(b, t),
            salt,
            server_id: rd32(b, t + 56),
            template: rd32(b, t + 88),
            not_before: rd_u64(b, t + 120),
            not_after: rd_u64(b, t + 128),
            seats: b[t + 136],
            threshold: b[t + 137],
            seat_keys: rd32(b, t + 138),
            jorts,
        })
    }

    /// The layout checks the program makes before it records a spec: valid terms, a nonzero fill
    /// key, `not_before <= not_after`, a nonzero key for each seat and none after. The committee
    /// shape is `FiatRelease.shape64`'s.
    pub fn well_formed(&self) -> bool {
        let seats = usize::from(self.seats);
        self.terms.validate().is_ok()
            && self.fill_key != [0u8; 32]
            && self.not_before <= self.not_after
            && seats <= MAX_SEATS
            && self.jorts.iter().enumerate().all(|(i, pk)| (i < seats) == (*pk != [0u8; JORTS_PK_LEN]))
    }

    /// The escrow note: `terms.initial_note(fill_secret, salt)` from the fill key alone.
    pub fn escrow_note(&self) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: self.terms.sell_mint,
            amount: self.terms.total_sell,
            owner_root: coreceipt_note_owner_root(&self.fill_key, &self.terms.owner_root),
            app_tag: self.terms.app_tag(),
            salt: self.salt,
        }
    }

    /// What the funding JoinSplit's `memo_hash` must be, and the escrow's address seed:
    /// `keccak256(SPEC_DOMAIN || program_id || pool_id || encode())`.
    pub fn digest(&self, program_id: &[u8; 32], pool_id: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 22 + 64 + Self::LEN];
        buf[..22].copy_from_slice(SPEC_DOMAIN);
        buf[22..54].copy_from_slice(program_id);
        buf[54..86].copy_from_slice(pool_id);
        buf[86..].copy_from_slice(&self.encode());
        keccak256_hash(&buf)
    }
}

/// The on-chain record of one fiat escrow (`DRGFIAT1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiatEscrow {
    pub spec: FiatEscrowSpec,
    pub pool_id: [u8; 32],
    pub spec_digest: [u8; 32],
    pub escrow_cm: [u8; 32],
    /// The escrow note's nullifier, once bound (zero before).
    pub nullifier: [u8; 32],
    /// The escrow note's leaf index, once bound.
    pub leaf_index: u32,
    pub status: u8,
    /// Every seat that endorsed any claim of this escrow.
    pub endorsed: u8,
    /// The statement digest of the released claim (zero otherwise).
    pub released: [u8; 32],
    pub bump: u8,
}

impl FiatEscrow {
    pub const LEN: usize = 8 + FiatEscrowSpec::LEN + 32 * 4 + 4 + 1 + 1 + 32 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        let s = 8 + FiatEscrowSpec::LEN;
        d[..8].copy_from_slice(&FIAT_ESCROW_DISC);
        d[8..s].copy_from_slice(&self.spec.encode());
        d[s..s + 32].copy_from_slice(&self.pool_id);
        d[s + 32..s + 64].copy_from_slice(&self.spec_digest);
        d[s + 64..s + 96].copy_from_slice(&self.escrow_cm);
        d[s + 96..s + 128].copy_from_slice(&self.nullifier);
        d[s + 128..s + 132].copy_from_slice(&self.leaf_index.to_le_bytes());
        d[s + 132] = self.status;
        d[s + 133] = self.endorsed;
        d[s + 134..s + 166].copy_from_slice(&self.released);
        d[s + 166] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != FIAT_ESCROW_DISC {
            return None;
        }
        let s = 8 + FiatEscrowSpec::LEN;
        Some(Self {
            spec: FiatEscrowSpec::decode(&src[8..s])?,
            pool_id: rd32(src, s),
            spec_digest: rd32(src, s + 32),
            escrow_cm: rd32(src, s + 64),
            nullifier: rd32(src, s + 96),
            leaf_index: u32::from_le_bytes(src[s + 128..s + 132].try_into().ok()?),
            status: src[s + 132],
            endorsed: src[s + 133],
            released: rd32(src, s + 134),
            bump: src[s + 166],
        })
    }

    /// The escrow note's nullifier at `leaf_index`, under the pool's scope.
    pub fn nullifier_at(&self, leaf_index: u32, pool_scope: &[u8; 32]) -> [u8; 32] {
        pool5_nullifier(&self.spec.fill_key, &self.escrow_cm, u64::from(leaf_index), pool_scope)
    }
}

/// One notarized statement recorded against an escrow (`DRGFCLM1`), with the seats that endorsed
/// it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiatClaim {
    /// The escrow account's address.
    pub escrow: [u8; 32],
    pub statement_digest: [u8; 32],
    pub proceeds_owner_root: [u8; 32],
    pub proceeds_salt: [u8; 24],
    /// The statement facts the program computed ([`statement_facts`]).
    pub facts: u8,
    /// Seats whose endorsement of this statement checked.
    pub endorsed: u8,
    pub bump: u8,
}

impl FiatClaim {
    pub const LEN: usize = 8 + 32 * 3 + 24 + 3;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&FIAT_CLAIM_DISC);
        d[8..40].copy_from_slice(&self.escrow);
        d[40..72].copy_from_slice(&self.statement_digest);
        d[72..104].copy_from_slice(&self.proceeds_owner_root);
        d[104..128].copy_from_slice(&self.proceeds_salt);
        d[128] = self.facts;
        d[129] = self.endorsed;
        d[130] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != FIAT_CLAIM_DISC {
            return None;
        }
        let mut proceeds_salt = [0u8; 24];
        proceeds_salt.copy_from_slice(&src[104..128]);
        Some(Self {
            escrow: rd32(src, 8),
            statement_digest: rd32(src, 40),
            proceeds_owner_root: rd32(src, 72),
            proceeds_salt,
            facts: src[128],
            endorsed: src[129],
            bump: src[130],
        })
    }
}

/// The proceeds note a release appends: the escrowed amount and asset, to the owner root and
/// salt the claim names.
pub fn proceeds_note(spec: &FiatEscrowSpec, owner_root: &[u8; 32], salt: [u8; 24]) -> DrgPool5Note {
    DrgPool5Note::standard(spec.terms.sell_mint, spec.terms.total_sell, *owner_root, salt)
}

/// The refund note a reclaim appends: the escrowed amount and asset to the maker's
/// `terms.owner_root`, under a salt the maker recomputes from the escrow's nullifier.
pub fn refund_note(spec: &FiatEscrowSpec, nullifier: &[u8; 32]) -> DrgPool5Note {
    let mut buf = [0u8; 22 + 32];
    buf[..22].copy_from_slice(REFUND_SALT_DOMAIN);
    buf[22..].copy_from_slice(nullifier);
    let h = keccak256_hash(&buf);
    let mut salt = [0u8; 24];
    salt.copy_from_slice(&h[..24]);
    spec.terms.refund_note(spec.terms.total_sell, salt)
}

/// The `context` a statement that releases an escrow carries: `keccak256(CONTEXT_DOMAIN ||
/// escrow_cm || sell_mint || total_sell_le8 || template || proceeds_cm)`. A taker computes it
/// before its notarized session, so the seats sign the escrow and the proceeds note together.
pub fn fiat_context(
    escrow_cm: &[u8; 32],
    sell_mint: &[u8; 32],
    total_sell: u64,
    template: &[u8; 32],
    proceeds_cm: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 19 + 32 + 32 + 8 + 32 + 32];
    buf[..19].copy_from_slice(CONTEXT_DOMAIN);
    buf[19..51].copy_from_slice(escrow_cm);
    buf[51..83].copy_from_slice(sell_mint);
    buf[83..91].copy_from_slice(&total_sell.to_le_bytes());
    buf[91..123].copy_from_slice(template);
    buf[123..155].copy_from_slice(proceeds_cm);
    keccak256_hash(&buf)
}

/// `keccak256` of a statement's bytes, as pqtlsn names a statement.
pub fn statement_digest(statement: &[u8]) -> [u8; 32] {
    keccak256_hash(statement)
}

/// What a seat signs to endorse a statement for an escrow: `keccak256(ENDORSE_DOMAIN ||
/// program_id || escrow || seat || statement_digest)`.
pub fn endorsement_digest(program_id: &[u8; 32], escrow: &[u8; 32], seat: u8, statement_digest: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 23 + 32 + 32 + 1 + 32];
    buf[..23].copy_from_slice(ENDORSE_DOMAIN);
    buf[23..55].copy_from_slice(program_id);
    buf[55..87].copy_from_slice(escrow);
    buf[87] = seat;
    buf[88..120].copy_from_slice(statement_digest);
    keccak256_hash(&buf)
}

/// The fields of a shared-handshake `pqtlsn/statement` v1 (kinds 1, 2, 4) the escrow checks, at
/// `pqtlsn_wire::statement`'s offsets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatementView {
    pub context: [u8; 32],
    pub time_unix: u64,
    pub group: u16,
    pub server_id: [u8; 32],
    pub template: [u8; 32],
    pub seat_keys: [u8; 32],
    pub seats: u8,
    pub threshold: u8,
}

/// Read a statement: exactly [`STATEMENT_LEN`] bytes, pqtlsn's tag, version `1`, a shared kind.
pub fn read_statement(b: &[u8]) -> Option<StatementView> {
    if b.len() != STATEMENT_LEN || &b[..16] != STATEMENT_TAG || b[16] != 1 || !matches!(b[17], 1 | 2 | 4) {
        return None;
    }
    Some(StatementView {
        context: rd32(b, 50),
        time_unix: rd_u64(b, 82),
        group: u16::from_le_bytes([b[90], b[91]]),
        server_id: rd32(b, 94),
        template: rd32(b, 126),
        seat_keys: rd32(b, 222),
        seats: b[289],
        threshold: b[290],
    })
}

/// The statement facts of `stmt` for `escrow`, one [`fact`] bit each, when it pays `proceeds_cm`.
pub fn statement_facts(escrow: &FiatEscrow, stmt: &StatementView, proceeds_cm: &[u8; 32]) -> u8 {
    let s = &escrow.spec;
    let context = fiat_context(&escrow.escrow_cm, &s.terms.sell_mint, s.terms.total_sell, &s.template, proceeds_cm);
    let bit = |ok: bool, f: u8| if ok { f } else { 0 };
    bit(stmt.server_id == s.server_id, fact::SERVER)
        | bit(stmt.template == s.template, fact::TEMPLATE)
        | bit(stmt.context == context, fact::CONTEXT)
        | bit(stmt.time_unix >= s.not_before, fact::NOT_BEFORE)
        | bit(stmt.time_unix <= s.not_after, fact::NOT_AFTER)
        | bit(stmt.seats == s.seats && stmt.threshold == s.threshold && stmt.seat_keys == s.seat_keys, fact::COMMITTEE)
        | bit(PQ_GROUPS.contains(&stmt.group), fact::PQ_GROUP)
}

/// `OPEN` instruction data: `OP || sub::OPEN || spec`.
pub fn encode_open(spec: &FiatEscrowSpec) -> [u8; 2 + FiatEscrowSpec::LEN] {
    let mut o = [0u8; 2 + FiatEscrowSpec::LEN];
    o[0] = OP;
    o[1] = sub::OPEN;
    o[2..].copy_from_slice(&spec.encode());
    o
}

/// `POST` body after the sub-operation: `statement (355) || proceeds_owner_root || proceeds_salt`.
pub const POST_BODY_LEN: usize = STATEMENT_LEN + 32 + 24;

pub fn encode_post(statement: &[u8; STATEMENT_LEN], proceeds_owner_root: &[u8; 32], proceeds_salt: &[u8; 24]) -> [u8; 2 + POST_BODY_LEN] {
    let mut o = [0u8; 2 + POST_BODY_LEN];
    o[0] = OP;
    o[1] = sub::POST;
    o[2..2 + STATEMENT_LEN].copy_from_slice(statement);
    o[2 + STATEMENT_LEN..2 + STATEMENT_LEN + 32].copy_from_slice(proceeds_owner_root);
    o[2 + STATEMENT_LEN + 32..].copy_from_slice(proceeds_salt);
    o
}

/// `(statement, proceeds_owner_root, proceeds_salt)`.
pub fn decode_post(body: &[u8]) -> Option<(&[u8], [u8; 32], [u8; 24])> {
    if body.len() != POST_BODY_LEN {
        return None;
    }
    let mut salt = [0u8; 24];
    salt.copy_from_slice(&body[STATEMENT_LEN + 32..]);
    Some((&body[..STATEMENT_LEN], rd32(body, STATEMENT_LEN), salt))
}

/// `ENDORSE` body after the sub-operation: `seat || jorts_signature`.
pub const ENDORSE_BODY_LEN: usize = 1 + JORTS_SIG_LEN;

pub fn encode_endorse(seat: u8, signature: &[u8; JORTS_SIG_LEN]) -> [u8; 2 + ENDORSE_BODY_LEN] {
    let mut o = [0u8; 2 + ENDORSE_BODY_LEN];
    o[0] = OP;
    o[1] = sub::ENDORSE;
    o[2] = seat;
    o[3..].copy_from_slice(signature);
    o
}

/// `(seat, signature)`.
pub fn decode_endorse(body: &[u8]) -> Option<(u8, &[u8; JORTS_SIG_LEN])> {
    if body.len() != ENDORSE_BODY_LEN {
        return None;
    }
    Some((body[0], body[1..].try_into().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec() -> FiatEscrowSpec {
        FiatEscrowSpec {
            terms: ShieldedCoReceiptTerms {
                sell_mint: [1; 32],
                buy_mint: [2; 32],
                total_sell: 1_500_000_000,
                start_min_buy: 150_000,
                end_min_buy: 150_000,
                auction_start_slot: 10,
                auction_end_slot: 10,
                expiry_slot: 5_000,
                min_lot: 1_500_000_000,
                receive_precommit: [3; 32],
                owner_root: [4; 32],
                predicate_vk_digest: [0; 32],
                linked_context_digest: [0; 32],
                nonce: [5; 32],
            },
            fill_key: [6; 32],
            salt: [7; 24],
            server_id: [8; 32],
            template: [9; 32],
            not_before: 100,
            not_after: 200,
            seats: 3,
            threshold: 2,
            seat_keys: [10; 32],
            jorts: [[11; 40], [12; 40], [13; 40], [0; 40]],
        }
    }

    fn statement(spec: &FiatEscrowSpec, escrow_cm: &[u8; 32], proceeds_cm: &[u8; 32]) -> [u8; STATEMENT_LEN] {
        let mut b = [0u8; STATEMENT_LEN];
        b[..16].copy_from_slice(STATEMENT_TAG);
        b[16] = 1;
        b[17] = 1;
        let ctx = fiat_context(escrow_cm, &spec.terms.sell_mint, spec.terms.total_sell, &spec.template, proceeds_cm);
        b[50..82].copy_from_slice(&ctx);
        b[82..90].copy_from_slice(&150u64.to_le_bytes());
        b[90..92].copy_from_slice(&0x11ECu16.to_le_bytes());
        b[94..126].copy_from_slice(&spec.server_id);
        b[126..158].copy_from_slice(&spec.template);
        b[222..254].copy_from_slice(&spec.seat_keys);
        b[289] = spec.seats;
        b[290] = spec.threshold;
        b
    }

    #[test]
    fn records_round_trip_and_the_spec_is_well_formed() {
        let s = spec();
        assert!(s.well_formed());
        assert_eq!(FiatEscrowSpec::decode(&s.encode()), Some(s));
        let mut short = s;
        short.jorts[2] = [0; 40];
        assert!(!short.well_formed());
        let mut extra = s;
        extra.jorts[3] = [1; 40];
        assert!(!extra.well_formed());
        let e = FiatEscrow {
            spec: s,
            pool_id: [20; 32],
            spec_digest: s.digest(&[21; 32], &[20; 32]),
            escrow_cm: s.escrow_note().commitment(),
            nullifier: [22; 32],
            leaf_index: 7,
            status: status::OPEN,
            endorsed: 0b101,
            released: [0; 32],
            bump: 250,
        };
        let mut buf = [0u8; FiatEscrow::LEN];
        e.pack(&mut buf).unwrap();
        assert_eq!(FiatEscrow::unpack(&buf), Some(e));
        let c = FiatClaim { escrow: [1; 32], statement_digest: [2; 32], proceeds_owner_root: [3; 32], proceeds_salt: [4; 24], facts: fact::ALL, endorsed: 3, bump: 9 };
        let mut cb = [0u8; FiatClaim::LEN];
        c.pack(&mut cb).unwrap();
        assert_eq!(FiatClaim::unpack(&cb), Some(c));
    }

    /// The escrow note is the maker's `terms.initial_note(fill_secret, salt)`.
    #[test]
    fn escrow_note_is_the_coreceipt_initial_note() {
        let s = spec();
        let fill_secret = [42u8; 32];
        let mut with_key = s;
        with_key.fill_key = crate::coreceipt_flash::coreceipt_fill_key(&s.terms.app_tag(), &fill_secret);
        assert_eq!(with_key.escrow_note(), s.terms.initial_note(&fill_secret, s.salt));
    }

    #[test]
    fn every_fact_holds_only_for_its_own_field() {
        let s = spec();
        let e = FiatEscrow {
            spec: s,
            pool_id: [20; 32],
            spec_digest: [0; 32],
            escrow_cm: s.escrow_note().commitment(),
            nullifier: [0; 32],
            leaf_index: 0,
            status: status::OPEN,
            endorsed: 0,
            released: [0; 32],
            bump: 0,
        };
        let proceeds = [30u8; 32];
        let good = statement(&s, &e.escrow_cm, &proceeds);
        let view = read_statement(&good).unwrap();
        assert_eq!(statement_facts(&e, &view, &proceeds), fact::ALL);
        assert_eq!(statement_facts(&e, &view, &[31; 32]), fact::ALL & !fact::CONTEXT);
        let changed = |at: usize, v: u8| {
            let mut b = good;
            b[at] ^= v;
            statement_facts(&e, &read_statement(&b).unwrap(), &proceeds)
        };
        assert_eq!(changed(95, 1), fact::ALL & !fact::SERVER);
        assert_eq!(changed(127, 1), fact::ALL & !fact::TEMPLATE);
        assert_eq!(changed(83, 1), fact::ALL & !fact::NOT_AFTER);
        assert_eq!(changed(223, 1), fact::ALL & !fact::COMMITTEE);
        assert_eq!(changed(290, 3), fact::ALL & !fact::COMMITTEE);
        assert_eq!(changed(90, 0xEC ^ 0x1D), fact::ALL & !fact::PQ_GROUP);
        let mut early = good;
        early[82..90].copy_from_slice(&99u64.to_le_bytes());
        assert_eq!(statement_facts(&e, &read_statement(&early).unwrap(), &proceeds), fact::ALL & !fact::NOT_BEFORE);
        let mut bad = good;
        bad[16] = 2;
        assert!(read_statement(&bad).is_none());
        assert!(read_statement(&good[..354]).is_none());
    }

    #[test]
    fn bodies_round_trip() {
        let stmt = [7u8; STATEMENT_LEN];
        let post = encode_post(&stmt, &[1; 32], &[2; 24]);
        let (st, root, salt) = decode_post(&post[2..]).unwrap();
        assert_eq!((st, root, salt), (&stmt[..], [1; 32], [2; 24]));
        let sig = [3u8; JORTS_SIG_LEN];
        let e = encode_endorse(2, &sig);
        assert_eq!(decode_endorse(&e[2..]), Some((2, &sig)));
        assert_eq!(JORTS_SIG_LEN, 868);
        assert_eq!(encode_open(&spec())[2..], spec().encode());
    }
}
