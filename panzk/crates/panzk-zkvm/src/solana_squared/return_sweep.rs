// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the one or two contiguous deposits of a call exit. The caller
//! authenticates the exit and the vault's two boundary heads on L1. These
//! checks establish record contents and order. They do not show who
//! submitted the instruction or that the step ledger has already consumed it.

use dsig_solana_wire::{
    bridge_vault::{self as vault, Call, INBOX_KIND_DEPOSIT, INBOX_V3_HEADER_LEN, InboxRecordV3},
    keccak::HostKeccak256 as H,
};

type Key = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Returned {
    /// Registered mint and decimals with room in the key account: a token
    /// credit. Otherwise the step ledger issues an exit to refund_to.
    pub proceeds: InboxRecordV3,
    /// Native value credited to the ledger key which can pay into notes.
    pub change: Option<InboxRecordV3>,
}

impl Returned {
    /// `records` contains the account bytes in sequence order, with no payloads.
    pub fn read(from: &Key, call_hash: &Key, paid: u64, call: &[u8], first: u64, before: Key, after: Key, records: &[u8]) -> Option<Self> {
        let terms = Call::read_trampoline(call)?.sweep?;
        if paid == 0 || paid >= 1 << 62 || vault::call_digest(from, call) != dsig_solana_wire::claim_run::dg(call_hash) {
            return None;
        }
        let mut chain = before;
        let mut next = first;
        let mut read = |bytes: &[u8], mint, recipient| {
            let (r, payload) = InboxRecordV3::from_account_bytes(bytes)?;
            if !payload.is_empty() || r.seq != next || r.kind != INBOX_KIND_DEPOSIT || r.mint != mint
                || r.amount == 0 || r.amount >= 1 << 62 || r.refund_to != terms.recovery
                || r.l2_recipient != recipient || r.payload_hash != vault::inbox_payload_hash_v3(&H, &[])
            {
                return None;
            }
            chain = vault::inbox_chain_link_v3(&H, &chain, next, r.posted_slot, &mint, r.amount, &r.refund_to,
                &recipient, r.kind, r.decimals, &r.payload_hash);
            next = next.checked_add(1)?;
            (r.chain == chain).then_some(r)
        };
        let (out, rest) = records.split_at_checked(INBOX_V3_HEADER_LEN)?;
        let proceeds = read(out, terms.out_mint, terms.stealth_out_recipient)?;
        if proceeds.amount < terms.min_out { return None; }
        let change = if rest.is_empty() {
            None
        } else {
            let r = read(rest, [0; 32], terms.stealth_refund_recipient)?;
            if r.decimals != 0 || r.amount > paid || r.posted_slot != proceeds.posted_slot { return None; }
            Some(r)
        };
        (after == chain).then_some(Self { proceeds, change })
    }
}
