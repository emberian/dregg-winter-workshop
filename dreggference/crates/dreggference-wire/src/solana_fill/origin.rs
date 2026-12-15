//! Native SOL open Powercall. A terminal PDA remains as the single-use
//! intent marker and the authoritative outcome for a restarted Lair.
use super::*;
use crate::interchain::{after_grace, evm_merkle_node_hash, EscrowLifecycle};
use crate::protocol::NATIVE_SOL_MINT;

pub const RESERVE: u8 = 109;
pub const CLAIM: u8 = 110;
pub const REQUEST: u8 = 111;
pub const REFUND: u8 = 112;
pub const SEED: &[u8] = b"DRGXCS01";
pub const ROOT_TAG: &[u8] = b"DRGXCR01";

/// The target event authenticates actual proceeds upstream. The origin
/// rebuilds the zero-transfer Spine leaf from its own reservation.
pub fn open_fill(
    terms: &CrossChainCoReceiptTerms,
    spine_scope: Word,
    payout_account: Word,
    fill_timestamp: u64,
) -> SolanaOpenFill {
    let key = terms.fill_key();
    SolanaOpenFill {
        payout_account,
        claim: EvmOutboxPayoutClaim {
            outbox_root: [0; 32],
            spine_scope,
            target_chain_scope: terms.target_chain_scope,
            intent_id: terms.intent_id(),
            fill_key: key,
            asset: terms.sell_asset,
            recipient: [0; 20],
            amount: 0,
            payout_nonce: key,
            fill_timestamp,
            drglink_bus_commit48: terms.drglink_bus_commit48,
        },
    }
}

#[derive(Clone, Copy)]
pub struct Reservation {
    pub terms: CrossChainCoReceiptTerms,
    pub maker: Word,
    pub adapter: Word,
    pub spine: Word,
    pub grace: u64,
    pub status: EscrowLifecycle,
}

impl Reservation {
    pub const LEN: usize = 8 + CrossChainCoReceiptTerms::LEN + 96 + 8 + 1 + 32;
    /// Reserve body = terms, salt, genesis, origin pool, EVM chain BE,
    /// vault, target pool, Spine scope, adapter owner, grace BE.
    pub fn reserve(program: Word, maker: Word, b: &[u8], now: u64) -> Option<Self> {
        if b.len() != 604 {
            return None;
        }
        let terms = CrossChainCoReceiptTerms::decode(&b[..376])?;
        terms.validate().ok()?;
        let word = |i: usize| -> Word { b[i..i + 32].try_into().unwrap() };
        let scope = SolanaToEvmScope::new(
            &program,
            &word(408),
            &word(440),
            u64::from_be_bytes(b[472..480].try_into().ok()?),
            b[480..500].try_into().ok()?,
            &word(500),
        );
        let order = SolanaOpenOrder { salt: word(376) };
        scope
            .check_terms(&terms, order.intent_nonce(scope).ok()?)
            .ok()?;
        let grace = u64::from_be_bytes(b[596..604].try_into().ok()?);
        let spine = word(532);
        let adapter = word(564);
        if terms.sell_asset != NATIVE_SOL_MINT
            || terms.buy_asset[..12] != [0; 12]
            || terms.drglink_bus_commit48 == [0; 48]
            || terms.expiry_timestamp <= now
            || grace == 0
            || spine == [0; 32]
            || adapter == [0; 32]
            || after_grace(after_grace(terms.expiry_timestamp, grace).ok()?, grace).ok()?
                > i64::MAX as u64
        {
            return None;
        }
        Some(Self {
            terms,
            maker,
            adapter,
            spine,
            grace,
            status: EscrowLifecycle::Open,
        })
    }

    pub fn pack(&self, b: &mut [u8]) -> Option<()> {
        if b.len() != Self::LEN {
            return None;
        }
        b[..8].copy_from_slice(SEED);
        b[8..384].copy_from_slice(&self.terms.encode());
        b[384..416].copy_from_slice(&self.maker);
        b[416..448].copy_from_slice(&self.adapter);
        b[448..480].copy_from_slice(&self.spine);
        b[480..488].copy_from_slice(&self.grace.to_be_bytes());
        b[489..].fill(0);
        b[488] = match self.status {
            EscrowLifecycle::Open => 0,
            EscrowLifecycle::RefundRequested { requested_at, .. } => {
                b[489..497].copy_from_slice(&requested_at.to_be_bytes());
                1
            }
            EscrowLifecycle::SettledOpenSolana { payout_account } => {
                b[489..].copy_from_slice(&payout_account);
                2
            }
            EscrowLifecycle::RefundedToMaker => 3,
            _ => return None,
        };
        Some(())
    }

    pub fn unpack(b: &[u8]) -> Option<Self> {
        if b.len() != Self::LEN || &b[..8] != SEED {
            return None;
        }
        let grace = u64::from_be_bytes(b[480..488].try_into().ok()?);
        let status = match b[488] {
            0 => EscrowLifecycle::Open,
            1 => {
                let requested_at = u64::from_be_bytes(b[489..497].try_into().ok()?);
                EscrowLifecycle::RefundRequested {
                    requested_at,
                    challenge_deadline: after_grace(requested_at, grace).ok()? - 1,
                }
            }
            2 => EscrowLifecycle::SettledOpenSolana {
                payout_account: b[489..].try_into().ok()?,
            },
            3 => EscrowLifecycle::RefundedToMaker,
            _ => return None,
        };
        Some(Self {
            terms: CrossChainCoReceiptTerms::decode(&b[8..384])?,
            maker: b[384..416].try_into().ok()?,
            adapter: b[416..448].try_into().ok()?,
            spine: b[448..480].try_into().ok()?,
            grace,
            status,
        })
    }

    pub fn request(&mut self, now: u64) -> Option<()> {
        if self.status != EscrowLifecycle::Open
            || now < after_grace(self.terms.expiry_timestamp, self.grace).ok()?
        {
            return None;
        }
        let first = after_grace(now, self.grace).ok()?;
        if first > i64::MAX as u64 {
            return None;
        }
        self.status = EscrowLifecycle::RefundRequested {
            requested_at: now,
            challenge_deadline: first - 1,
        };
        Some(())
    }

    pub fn refund(&mut self, now: u64, to: Word) -> Option<()> {
        let EscrowLifecycle::RefundRequested {
            challenge_deadline, ..
        } = self.status
        else {
            return None;
        };
        if now <= challenge_deadline || to != self.maker {
            return None;
        }
        self.status = EscrowLifecycle::RefundedToMaker;
        Some(())
    }

    /// Caller must verify the observation account belongs to self.adapter.
    /// The adapter must publish this exact record only for finalized outboxes.
    pub fn claim(&mut self, to: Word, proof: &[u8], record: &[u8]) -> Option<()> {
        if !matches!(
            self.status,
            EscrowLifecycle::Open | EscrowLifecycle::RefundRequested { .. }
        ) || to == [0; 32]
            || record.len() != 104
            || &record[..8] != ROOT_TAG
            || record[8..40] != self.spine
            || record[40..72] != self.terms.target_chain_scope
            || proof.len() < 16
            || proof.len() > 16 + 64 * 32
            || proof.len() % 32 != 16
        {
            return None;
        }
        let ts = u64::from_be_bytes(proof[..8].try_into().ok()?);
        if ts > self.terms.expiry_timestamp {
            return None;
        }
        let mut idx = u64::from_be_bytes(proof[8..16].try_into().ok()?);
        let mut h = open_fill(&self.terms, self.spine, to, ts).leaf_hash();
        for sibling in proof[16..].chunks_exact(32) {
            let s = sibling.try_into().ok()?;
            h = if idx & 1 == 0 {
                evm_merkle_node_hash(&h, s)
            } else {
                evm_merkle_node_hash(s, &h)
            };
            idx >>= 1;
        }
        if idx != 0 || record[72..] != h {
            return None;
        }
        self.status = EscrowLifecycle::SettledOpenSolana { payout_account: to };
        Some(())
    }
}
