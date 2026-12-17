// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fiat escrows of a `DRGPOOL5` pool, decided on chain (opcode [`OP`]).
//!
//! A maker sells `terms.total_sell` of `terms.sell_mint` for a fiat payment that a `pqtlsn` notary
//! committee attests. The escrow is a CoReceipt note, `terms.initial_note`, whose nullifier is
//! under `coreceipt_fill_key`; the program holds its spend from funding to release or reclaim. The
//! committee decides: each seat endorses one notarized statement on chain, and the release, the
//! reclaim and every endorsement are the decisions of `Dreggference.FiatRelease`
//! (`dreggference-fiat`). Nobody else holds a key that moves the escrow.
//!
//! pqtlsn's formats are read through pqtlsn's own crates: the statement is
//! `pqtlsn_wire::statement::Statement` (a shared kind, [`STATEMENT_LEN`] bytes), its digest
//! `Statement::digest`, and a seat's on-chain endorsement is sol-pqtlsn's
//! `pqtlsn_sol_wire::release::Endorsement`, a Jorts Everyday80 signature checked with
//! `pqtlsn_sol_wire::jorts::verify` at the seat key's height. The escrow counts an endorsement
//! whose `statement_digest` is the claim's and whose `seat` is the seat the escrow pins: the seat's
//! own signature that it notarized that statement.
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
//! * [`sub::ENDORSE`]: one seat's endorsement ([`endorsement_checks`]); `FiatRelease.endorse64`
//!   adds the seat to the claim's mask, and the escrow's `endorsed` mask keeps every seat that
//!   endorsed any claim.
//! * [`sub::RELEASE`]: anyone, when `FiatRelease.release64` admits the claim: the proceeds note is
//!   appended through the pool's `D12Room` admission and the escrow is released.
//! * [`sub::RECLAIM`]: anyone, when `FiatRelease.cancel64` admits (after `terms.expiry_slot`, no
//!   seat having endorsed): the refund note [`refund_note`] to `terms.owner_root` is appended and
//!   the escrow is reclaimed. The maker's own cancel does not exist (`cancel64_owner`).

use crate::anon_pool::keccak256_parts;
use crate::coreceipt_flash::{coreceipt_note_owner_root, ShieldedCoReceiptTerms};
use crate::pool5::{pool5_nullifier, DrgPool5Note};
pub use pqtlsn_sol_wire::release::{Endorsement, ENDORSEMENT_BYTES};
pub use pqtlsn_wire::statement::{Core, Release, Shared, Statement, ENGINE_AUTHENTICATED};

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
const REFUND_SALT_DOMAIN: &[u8] = b"DREGGFI/FIAT-REFUND/v1";

/// Seats of a committee at most (`FiatRelease.shapeOk`, `pqtlsn_wire::statement::MAX_SEATS`).
pub const MAX_SEATS: usize = 4;
const _: () = assert!(MAX_SEATS == pqtlsn_wire::statement::MAX_SEATS as usize);
/// A seat's Jorts Everyday80 key: `pk_seed (20) || pk_root (20)`.
pub const JORTS_PK_LEN: usize = pqtlsn_sol_wire::jorts::PK_LEN;
/// A shared-handshake `pqtlsn/statement`.
pub const STATEMENT_LEN: usize = pqtlsn_wire::statement::SHARED_LEN;
/// TLS 1.3 groups with a post-quantum key exchange: `MLKEM768`, `MLKEM1024`, `X25519MLKEM768`.
pub const PQ_GROUPS: [u16; 3] = [0x0201, 0x0202, 0x11EC];

/// The workshop's Keccak-256 (`sol_keccak256` on Solana) as the hash pqtlsn's encoders take.
#[derive(Clone, Copy, Debug, Default)]
pub struct WireKeccak;

impl pqtlsn_wire::Keccak for WireKeccak {
    fn hashv(&self, parts: &[&[u8]]) -> [u8; 32] {
        keccak256_parts(parts)
    }
}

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

/// One committee seat as an escrow pins it: the seat (its sol-pqtlsn seat account, the `seat` its
/// endorsements name), its Jorts Everyday80 key and that key's tree height.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeatPin {
    pub seat: [u8; 32],
    pub jorts: [u8; JORTS_PK_LEN],
    pub height: u8,
}

impl SeatPin {
    pub const LEN: usize = 32 + JORTS_PK_LEN + 1;
    pub const NONE: Self = Self { seat: [0; 32], jorts: [0; JORTS_PK_LEN], height: 0 };

    fn is_set(&self) -> bool {
        self.seat != [0; 32] && self.jorts != [0; JORTS_PK_LEN] && pqtlsn_sol_wire::jorts::valid_height(usize::from(self.height))
    }
}

/// What a maker fixes when it opens a fiat escrow: the CoReceipt order, the opening of its escrow
/// note, what a statement must say, and the committee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FiatEscrowSpec {
    pub terms: ShieldedCoReceiptTerms,
    /// `coreceipt_fill_key(terms.app_tag(), fill_secret)`: the escrow note's spending key.
    pub fill_key: [u8; 32],
    pub salt: [u8; 24],
    /// The statement's `server_id`: Keccak-256 of the bank's DNS name and the SHA-256 of its
    /// leaf certificate's key. The program validates no certificate chain, so on chain the escrow
    /// pins the bank's current key; the seats' operator validates the chain for the payment's
    /// `server_name` under its own roots before it endorses. A statement made after the bank
    /// rotates its key does not have this fact ([`fact::SERVER`]), and the escrow reclaims after
    /// `terms.expiry_slot`.
    pub server_id: [u8; 32],
    /// The statement's `template`.
    pub template: [u8; 32],
    /// Digest of the payment the seats' operators read in the response before they endorse
    /// (`PqtlsnFiatPaymentSpec::terms_digest`). The program pins it and does not read it.
    pub payment_terms: [u8; 32],
    /// The statement's `time_unix` lies in `[not_before, not_after]`.
    pub not_before: u64,
    pub not_after: u64,
    pub seats: u8,
    pub threshold: u8,
    /// The statement's `seat_keys`: pqtlsn's digest of the seats' ML-DSA-87 key pins.
    pub seat_keys: [u8; 32],
    /// Seat `i` for `i < seats`; [`SeatPin::NONE`] after.
    pub pins: [SeatPin; MAX_SEATS],
}

const T: usize = ShieldedCoReceiptTerms::LEN;
const _: () = assert!(FiatEscrowSpec::LEN == T + 202 + MAX_SEATS * SeatPin::LEN);

impl FiatEscrowSpec {
    pub const LEN: usize = T + 32 + 24 + 32 + 32 + 32 + 8 + 8 + 1 + 1 + 32 + MAX_SEATS * SeatPin::LEN;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut o = [0u8; Self::LEN];
        o[..T].copy_from_slice(&self.terms.encode());
        o[T..T + 32].copy_from_slice(&self.fill_key);
        o[T + 32..T + 56].copy_from_slice(&self.salt);
        o[T + 56..T + 88].copy_from_slice(&self.server_id);
        o[T + 88..T + 120].copy_from_slice(&self.template);
        o[T + 120..T + 152].copy_from_slice(&self.payment_terms);
        o[T + 152..T + 160].copy_from_slice(&self.not_before.to_le_bytes());
        o[T + 160..T + 168].copy_from_slice(&self.not_after.to_le_bytes());
        o[T + 168] = self.seats;
        o[T + 169] = self.threshold;
        o[T + 170..T + 202].copy_from_slice(&self.seat_keys);
        for (i, p) in self.pins.iter().enumerate() {
            let at = T + 202 + SeatPin::LEN * i;
            o[at..at + 32].copy_from_slice(&p.seat);
            o[at + 32..at + 32 + JORTS_PK_LEN].copy_from_slice(&p.jorts);
            o[at + 32 + JORTS_PK_LEN] = p.height;
        }
        o
    }

    pub fn decode(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN {
            return None;
        }
        let mut salt = [0u8; 24];
        salt.copy_from_slice(&b[T + 32..T + 56]);
        let mut pins = [SeatPin::NONE; MAX_SEATS];
        for (i, p) in pins.iter_mut().enumerate() {
            let at = T + 202 + SeatPin::LEN * i;
            p.seat = rd32(b, at);
            p.jorts.copy_from_slice(&b[at + 32..at + 32 + JORTS_PK_LEN]);
            p.height = b[at + 32 + JORTS_PK_LEN];
        }
        Some(Self {
            terms: ShieldedCoReceiptTerms::decode(&b[..T])?,
            fill_key: rd32(b, T),
            salt,
            server_id: rd32(b, T + 56),
            template: rd32(b, T + 88),
            payment_terms: rd32(b, T + 120),
            not_before: rd_u64(b, T + 152),
            not_after: rd_u64(b, T + 160),
            seats: b[T + 168],
            threshold: b[T + 169],
            seat_keys: rd32(b, T + 170),
            pins,
        })
    }

    /// The layout checks the program makes before it records a spec: valid terms, a nonzero fill
    /// key, `not_before <= not_after`, a pinned seat (account, key and a height `1..=16`) for
    /// each seat and none after. The committee shape is `FiatRelease.shape64`'s.
    pub fn well_formed(&self) -> bool {
        let seats = usize::from(self.seats);
        self.terms.validate().is_ok()
            && self.fill_key != [0u8; 32]
            && self.not_before <= self.not_after
            && seats <= MAX_SEATS
            && self.pins.iter().enumerate().all(|(i, p)| if i < seats { p.is_set() } else { *p == SeatPin::NONE })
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
        keccak256_parts(&[SPEC_DOMAIN, program_id, pool_id, &self.encode()])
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
    let h = keccak256_parts(&[REFUND_SALT_DOMAIN, nullifier]);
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
    keccak256_parts(&[CONTEXT_DOMAIN, escrow_cm, sell_mint, &total_sell.to_le_bytes(), template, proceeds_cm])
}

/// A shared-handshake statement read with pqtlsn's decoder, and its digest
/// (`Statement::digest`).
pub fn read_statement(bytes: &[u8]) -> Option<(Shared, [u8; 32])> {
    let st = Statement::from_bytes(bytes).ok()?;
    match &st {
        Statement::Shared(s) => Some((*s, st.digest(&WireKeccak))),
        Statement::Resumed(_) => None,
    }
}

/// The statement facts of `stmt` for `escrow`, one [`fact`] bit each, when it pays `proceeds_cm`.
pub fn statement_facts(escrow: &FiatEscrow, stmt: &Shared, proceeds_cm: &[u8; 32]) -> u8 {
    let s = &escrow.spec;
    let c = &stmt.core;
    let context = fiat_context(&escrow.escrow_cm, &s.terms.sell_mint, s.terms.total_sell, &s.template, proceeds_cm);
    let bit = |ok: bool, f: u8| if ok { f } else { 0 };
    bit(c.server_id == s.server_id, fact::SERVER)
        | bit(c.template == s.template, fact::TEMPLATE)
        | bit(c.context == context, fact::CONTEXT)
        | bit(c.time_unix >= s.not_before, fact::NOT_BEFORE)
        | bit(c.time_unix <= s.not_after, fact::NOT_AFTER)
        | bit(stmt.seats == s.seats && stmt.threshold == s.threshold && c.seat_keys == s.seat_keys, fact::COMMITTEE)
        | bit(PQ_GROUPS.contains(&c.group), fact::PQ_GROUP)
}

/// Whether `signature` is seat `seat`'s endorsement of the claim's statement: the endorsement
/// names `statement_digest` and the pinned seat, and its Jorts signature checks under the pinned
/// key at the pinned height.
pub fn endorsement_checks(
    spec: &FiatEscrowSpec,
    seat: u8,
    statement_digest: &[u8; 32],
    endorsement: &Endorsement,
    signature: &[u8],
) -> bool {
    let Some(pin) = spec.pins.get(usize::from(seat)) else { return false };
    pin.is_set()
        && endorsement.statement_digest == *statement_digest
        && endorsement.seat == pin.seat
        && pqtlsn_sol_wire::jorts::verify(&WireKeccak, &pin.jorts, usize::from(pin.height), &endorsement.digest(&WireKeccak), signature)
            .is_some()
}

/// `OPEN` instruction data: `OP || sub::OPEN || spec`.
pub fn encode_open(spec: &FiatEscrowSpec) -> [u8; 2 + FiatEscrowSpec::LEN] {
    let mut o = [0u8; 2 + FiatEscrowSpec::LEN];
    o[0] = OP;
    o[1] = sub::OPEN;
    o[2..].copy_from_slice(&spec.encode());
    o
}

/// `POST` body after the sub-operation: `statement || proceeds_owner_root || proceeds_salt`.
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

/// `ENDORSE` body after the sub-operation: `seat || endorsement (212) || signature`, the
/// signature `pqtlsn_sol_wire::jorts::sig_len` of the seat key's height. Returns `(seat,
/// endorsement, signature)`.
pub fn decode_endorse(body: &[u8]) -> Option<(u8, Endorsement, &[u8])> {
    let (&seat, rest) = body.split_first()?;
    let e = Endorsement::from_bytes(rest.get(..ENDORSEMENT_BYTES)?)?;
    Some((seat, e, &rest[ENDORSEMENT_BYTES..]))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec() -> FiatEscrowSpec {
        let pin = |k: u8| SeatPin { seat: [k; 32], jorts: [k + 1; JORTS_PK_LEN], height: 10 };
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
            payment_terms: [12; 32],
            not_before: 100,
            not_after: 200,
            seats: 3,
            threshold: 2,
            seat_keys: [10; 32],
            pins: [pin(11), pin(13), pin(15), SeatPin::NONE],
        }
    }

    fn escrow(s: FiatEscrowSpec) -> FiatEscrow {
        FiatEscrow {
            escrow_cm: s.escrow_note().commitment(),
            spec: s,
            pool_id: [20; 32],
            spec_digest: s.digest(&[21; 32], &[20; 32]),
            nullifier: [22; 32],
            leaf_index: 7,
            status: status::OPEN,
            endorsed: 0b101,
            released: [0; 32],
            bump: 250,
        }
    }

    fn statement(e: &FiatEscrow, proceeds_cm: &[u8; 32]) -> Shared {
        let s = &e.spec;
        Shared {
            core: Core {
                sid: [1; 32],
                context: fiat_context(&e.escrow_cm, &s.terms.sell_mint, s.terms.total_sell, &s.template, proceeds_cm),
                time_unix: 150,
                group: 0x11EC,
                suite: 0x1303,
                server_id: s.server_id,
                template: s.template,
                req_commit: [2; 32],
                sats_commit: [3; 32],
                cats_commit: [4; 32],
                seat_keys: s.seat_keys,
                share_root: [5; 32],
            },
            engine: pqtlsn_wire::statement::ENGINE_AUTHENTICATED,
            binding: 0,
            split: 0,
            seats: s.seats,
            threshold: s.threshold,
            transcript_id: [6; 32],
            release: Release::Relayed { resp_commit: [7; 32] },
        }
    }

    #[test]
    fn records_round_trip_and_the_spec_is_well_formed() {
        let s = spec();
        assert!(s.well_formed());
        assert_eq!(FiatEscrowSpec::decode(&s.encode()), Some(s));
        let mut short = s;
        short.pins[2] = SeatPin::NONE;
        assert!(!short.well_formed());
        let mut extra = s;
        extra.pins[3] = s.pins[0];
        assert!(!extra.well_formed());
        let mut tall = s;
        tall.pins[1].height = 17;
        assert!(!tall.well_formed());
        let e = escrow(s);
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
        let e = escrow(spec());
        let proceeds = [30u8; 32];
        let good = statement(&e, &proceeds);
        let bytes = Statement::Shared(good).to_bytes();
        let (read, digest) = read_statement(bytes.as_bytes()).unwrap();
        assert_eq!(read, good);
        assert_eq!(digest, keccak256_parts(&[bytes.as_bytes()]));
        assert_eq!(statement_facts(&e, &good, &proceeds), fact::ALL);
        assert_eq!(statement_facts(&e, &good, &[31; 32]), fact::ALL & !fact::CONTEXT);
        let with = |f: &dyn Fn(&mut Shared)| {
            let mut s = good;
            f(&mut s);
            statement_facts(&e, &s, &proceeds)
        };
        assert_eq!(with(&|s| s.core.server_id[0] ^= 1), fact::ALL & !fact::SERVER);
        assert_eq!(with(&|s| s.core.template[0] ^= 1), fact::ALL & !fact::TEMPLATE);
        assert_eq!(with(&|s| s.core.time_unix = 99), fact::ALL & !fact::NOT_BEFORE);
        assert_eq!(with(&|s| s.core.time_unix = 201), fact::ALL & !fact::NOT_AFTER);
        assert_eq!(with(&|s| s.core.seat_keys[0] ^= 1), fact::ALL & !fact::COMMITTEE);
        assert_eq!(with(&|s| s.threshold = 3), fact::ALL & !fact::COMMITTEE);
        assert_eq!(with(&|s| s.core.group = 0x001D), fact::ALL & !fact::PQ_GROUP);
        assert!(read_statement(&bytes.as_bytes()[..STATEMENT_LEN - 1]).is_none());
    }

    #[test]
    fn bodies_round_trip() {
        let stmt = [7u8; STATEMENT_LEN];
        let post = encode_post(&stmt, &[1; 32], &[2; 24]);
        let (st, root, salt) = decode_post(&post[2..]).unwrap();
        assert_eq!((st, root, salt), (&stmt[..], [1; 32], [2; 24]));
        let en = Endorsement {
            program_id: [1; 32],
            request: [2; 32],
            instance: 3,
            attempt: 4,
            seat: [5; 32],
            statement_digest: [6; 32],
            resp_commit: [7; 32],
            lock: [8; 32],
            commit_by: 9,
        };
        let sig_len = pqtlsn_sol_wire::jorts::sig_len(10);
        let sig = [3u8; 868];
        assert_eq!(sig_len, 868);
        let body = [&[2u8][..], &en.to_bytes()[..], &sig[..]].concat();
        let (seat, back, s) = decode_endorse(&body).unwrap();
        assert_eq!((seat, back, s), (2, en, &sig[..]));
        assert_eq!(encode_open(&spec())[2..], spec().encode());
    }
}
