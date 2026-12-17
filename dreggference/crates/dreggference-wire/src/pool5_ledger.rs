// SPDX-License-Identifier: Apache-2.0 OR MIT
//! On-chain ledger state of a `DRGPOOL5` pool beyond its notes and nullifiers: retained exit
//! tickets and the count of tickets outstanding. The local D12 ledger of
//! `dreggfi_router::local_market` keeps the same objects in a host directory; here the program
//! orders them.
//!
//! * A worker keeps PayWord earnings shielded with `SETTLE_OR_REFUND_POOL5_PAYWORD` (`102`).
//! * [`ix::RETAIN_POOL5_PAYWORD`] is that collection with a retained exit ticket. The proof's
//!   binding names the ticket account as its recipient, so the collection and the ticket are one
//!   statement. The ticket names the operator whose `ML-DSA-44` key, pinned in its
//!   `OperatorNodeIdentity`, signed [`retain_digest`] through an accepted job of kind
//!   [`crate::pq_receipt::MldsaJobKind::Ledger`].
//! * [`ix::SPEND_POOL5_TICKET`] spends a note and releases one ticket: a private onward purchase
//!   (`pub_out = 0`) or a reserved withdrawal (`pub_out > 0`). Its binding
//!   [`ticket_spend_binding`] is in its own domain, so `SPEND_POOL5_PRIVATE` (`98`) cannot run the
//!   statement without the release. The ticket's operator signs [`ticket_spend_digest`].
//! * Ordinary private payments are `98` with `pub_out = 0`.
//!
//! A ticket keeps one three-output spend possible: every arm of this module admits an append only
//! if the tree keeps three positions for each ticket outstanding after it (`D12Room.reserved64`,
//! linked through `dreggference-d12`). The
//! admission itself is `Dreggference.D12Room.step64` (the admission of one
//! `Dreggference.D12Ledger.step` append), compiled from Lean (`dreggference-d12`), called with
//! that reduced capacity.

use crate::receipt::Hashv;

pub mod ix {
    /// Open an `ML-DSA-44` job of kind `Ledger`; `WRITE`, `STEP` and `CLOSE` are the receipt job's.
    pub const OPEN_MLDSA_LEDGER_JOB: u8 = 117;
    pub const RETAIN_POOL5_PAYWORD: u8 = 118;
    pub const SPEND_POOL5_TICKET: u8 = 119;
}

/// `[SEED_POOL5_LEDGER, pool_id]`.
pub const SEED_POOL5_LEDGER: &[u8] = b"drgpool5_ledger";
/// `[SEED_POOL5_TICKET, pool_id, channel_nullifier]`.
pub const SEED_POOL5_TICKET: &[u8] = b"drgpool5_ticket";
pub const POOL5_LEDGER_DISC: [u8; 8] = *b"DRGP5LG1";
pub const POOL5_TICKET_DISC: [u8; 8] = *b"DRGP5TK1";

/// Accounts of [`ix::RETAIN_POOL5_PAYWORD`]: the first seven are those of
/// `SETTLE_OR_REFUND_POOL5_PAYWORD` with the ticket in the recipient position.
pub mod retain_accounts {
    pub const FEE_PAYER: usize = 0;
    pub const ZK_STAGE: usize = 1;
    pub const POOL5: usize = 2;
    pub const NULLIFIER: usize = 3;
    pub const TICKET: usize = 4;
    pub const ZK_VERIFIER: usize = 5;
    pub const SYSTEM: usize = 6;
    pub const LEDGER: usize = 7;
    pub const NODE_ID: usize = 8;
    pub const JOB: usize = 9;
    pub const LEN: usize = 10;
}

/// Accounts of [`ix::SPEND_POOL5_TICKET`]: those of `SPEND_POOL5_PRIVATE` (`9` for SOL, `13` for
/// SPL), then these four.
pub mod ticket_spend_accounts {
    pub const LEDGER: usize = 0;
    pub const TICKET: usize = 1;
    pub const NODE_ID: usize = 2;
    pub const JOB: usize = 3;
    pub const EXTRA: usize = 4;
}

/// Per-pool counter `DRGP5LG1`: `disc (8) | pool_id (32) | tickets (u32) | bump (1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5Ledger {
    pub pool_id: [u8; 32],
    pub tickets: u32,
    pub bump: u8,
}

impl Pool5Ledger {
    pub const LEN: usize = 8 + 32 + 4 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[..8].copy_from_slice(&POOL5_LEDGER_DISC);
        dst[8..40].copy_from_slice(&self.pool_id);
        dst[40..44].copy_from_slice(&self.tickets.to_le_bytes());
        dst[44] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != POOL5_LEDGER_DISC {
            return None;
        }
        Some(Self {
            pool_id: src[8..40].try_into().ok()?,
            tickets: u32::from_le_bytes(src[40..44].try_into().ok()?),
            bump: src[44],
        })
    }
}

/// Retained exit ticket `DRGP5TK1`:
/// `disc (8) | pool_id (32) | channel (32) | operator (32) | effect (32) | first_output (u32) | bump`.
///
/// `channel` is the collected PayWord channel's nullifier, `operator` the Solana operator key of
/// the `OperatorNodeIdentity` whose `ML-DSA-44` key signed the retention, `effect` the opaque
/// digest of the private terms that key signed (the program cannot open it), and
/// `first_output` the leaf index of the retained proceeds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5Ticket {
    pub pool_id: [u8; 32],
    pub channel: [u8; 32],
    pub operator: [u8; 32],
    pub effect: [u8; 32],
    pub first_output: u32,
    pub bump: u8,
}

impl Pool5Ticket {
    pub const LEN: usize = 8 + 4 * 32 + 4 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[..8].copy_from_slice(&POOL5_TICKET_DISC);
        dst[8..40].copy_from_slice(&self.pool_id);
        dst[40..72].copy_from_slice(&self.channel);
        dst[72..104].copy_from_slice(&self.operator);
        dst[104..136].copy_from_slice(&self.effect);
        dst[136..140].copy_from_slice(&self.first_output.to_le_bytes());
        dst[140] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != POOL5_TICKET_DISC {
            return None;
        }
        Some(Self {
            pool_id: src[8..40].try_into().ok()?,
            channel: src[40..72].try_into().ok()?,
            operator: src[72..104].try_into().ok()?,
            effect: src[104..136].try_into().ok()?,
            first_output: u32::from_le_bytes(src[136..140].try_into().ok()?),
            bump: src[140],
        })
    }
}

/// Body of [`ix::RETAIN_POOL5_PAYWORD`]: the `102` body (with its optional root-refresh suffix
/// after it) and then the 32-byte `effect`. The effect is last so the `102` body and suffix split
/// as they do for `102`.
pub fn split_retain_body(body: &[u8]) -> Option<(&[u8], [u8; 32])> {
    let at = body.len().checked_sub(32)?;
    let (rest, effect) = body.split_at(at);
    Some((rest, effect.try_into().ok()?))
}

/// What the operator signs to retain a collection: the ticket account (which fixes program, pool
/// and channel), the opaque effect it stores, and the collection's statements root.
pub fn retain_digest(h: Hashv, ticket: &[u8; 32], effect: &[u8; 32], stmts_root: &[u8; 32]) -> [u8; 32] {
    h(&[b"DREGGFI/POOL5/RETAIN/v1", ticket, effect, stmts_root])
}

/// What the ticket's operator signs to release it with one exact spend.
pub fn ticket_spend_digest(
    h: Hashv,
    ticket: &[u8; 32],
    effect: &[u8; 32],
    stmts_root: &[u8; 32],
) -> [u8; 32] {
    h(&[b"DREGGFI/POOL5/TICKET-SPEND/v1", ticket, effect, stmts_root])
}

/// The spend proof's binding for a spend that releases `ticket`: the ordinary
/// [`crate::pool5::pool5_spend_binding`] of its recipient, token account, decimals and memo, in a
/// domain of its own and with the ticket account.
#[allow(clippy::too_many_arguments)]
pub fn ticket_spend_binding(
    h: Hashv,
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    recipient: &[u8; 32],
    recipient_tok: &[u8; 32],
    decimals: u8,
    memo_hash: &[u8; 32],
    ticket: &[u8; 32],
) -> [u8; 32] {
    let inner = crate::pool5::pool5_spend_binding(
        program_id,
        pool_id,
        recipient,
        recipient_tok,
        decimals,
        memo_hash,
    );
    h(&[b"DREGGFI/POOL5/TICKET-BINDING/v1", &inner, ticket])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ledger_accounts_round_trip() {
        let l = Pool5Ledger { pool_id: [3; 32], tickets: 7, bump: 254 };
        let mut b = [0u8; Pool5Ledger::LEN];
        l.pack(&mut b).unwrap();
        assert_eq!(Pool5Ledger::unpack(&b), Some(l));
        let t = Pool5Ticket {
            pool_id: [3; 32],
            channel: [4; 32],
            operator: [5; 32],
            effect: [6; 32],
            first_output: 9,
            bump: 253,
        };
        let mut b = [0u8; Pool5Ticket::LEN];
        t.pack(&mut b).unwrap();
        assert_eq!(Pool5Ticket::unpack(&b), Some(t));
        b[0] ^= 1;
        assert_eq!(Pool5Ticket::unpack(&b), None);
    }
}
