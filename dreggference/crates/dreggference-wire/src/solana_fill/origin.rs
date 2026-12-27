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

/// First leaf of a previously empty native ETH vault. Only this shape
/// lets a returning recipient reconstruct the entire path from the amount.
pub const FIRST_TAG: &[u8; 8] = b"DRGXC101";
/// A nonzero target index, with its bottom-up left frontier attached.
pub const INDEXED_TAG: &[u8; 8] = b"DRGXC102";
pub const STAGING_TAG: &[u8; 8] = b"DRGXUP01";
/// At immediate publication the right siblings are all empty. A base-4
/// digit is the number of nonempty left siblings at that level.
pub fn frontier_bytes(mut index: u32) -> usize {
    let mut n = 0;
    while index != 0 {
        n += (index & 3) as usize;
        index >>= 2;
    }
    n * 32
}

pub const ABSENCE_TAG: &[u8; 8] = b"DRGXCA01";

/// Chosen at funding. A zero timer word denotes proof-based recovery.
/// Its liveness depends on an authenticated post-expiry checkpoint.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefundRule {
    ProvenEmpty,
    Challenge(core::num::NonZeroU64),
}

/// Upper bounds in seconds, pinned by each participant independently. Relay
/// time includes finality and inclusion of the successful claim on Solana.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelayBounds {
    pub max_clock_skew: u64,
    pub max_relay_delay: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AdmissionError {
    UnsafeRefundWindow,
    InvalidReservation,
    Fill(InterchainError),
}

impl RelayBounds {
    /// Dreggference.InterchainRefund.refund_meets_no_fill. Both deadlines
    /// are strict. The sums must be computed as naturals even at u64::MAX.
    pub fn check(self, grace: u64, challenge: u64) -> Result<(), AdmissionError> {
        if u128::from(self.max_clock_skew) + u128::from(self.max_relay_delay)
            > u128::from(grace) + u128::from(challenge) + 1
        {
            return Err(AdmissionError::UnsafeRefundWindow);
        }
        Ok(())
    }

    pub fn check_rule(self, rule: RefundRule) -> Result<(), AdmissionError> {
        match rule {
            RefundRule::ProvenEmpty => Ok(()),
            // The deployed reservation uses the same word for both periods.
            RefundRule::Challenge(g) => self.check(g.get(), g.get()),
        }
    }

    /// Assemble an unsigned RESERVE instruction from the packed order and
    /// deployment parameters. Validate the bytes the origin will actually read.
    pub fn reserve_instruction(
        self, program: Word, maker: Word, terms_and_route: &[u8], rule: RefundRule, now: u64,
    ) -> Result<[u8; 605], AdmissionError> {
        self.check_rule(rule)?;
        let mut ix = [0; 605];
        ix[0] = RESERVE;
        if terms_and_route.len() != 596 {
            return Err(AdmissionError::InvalidReservation);
        }
        ix[1..597].copy_from_slice(terms_and_route);
        ix[597..].copy_from_slice(&rule.word().to_be_bytes());
        let r = Reservation::reserve(program, maker, &ix[1..], now)
            .ok_or(AdmissionError::InvalidReservation)?;
        u64::try_from(r.terms.sell_amount).map_err(|_| AdmissionError::InvalidReservation)?;
        Ok(ix)
    }
}

impl RefundRule {
    pub fn decode(word: u64) -> Self {
        match core::num::NonZeroU64::new(word) {
            Some(grace) => Self::Challenge(grace),
            None => Self::ProvenEmpty,
        }
    }
    pub fn word(self) -> u64 {
        match self {
            Self::Challenge(grace) => grace.get(),
            Self::ProvenEmpty => 0,
        }
    }
}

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
    pub rule: RefundRule,
    pub status: EscrowLifecycle,
    /// Verified proceeds of a strict reservation, otherwise zero.
    pub delivered: u128,
    pub destination_index: u32,
}

impl Reservation {
    pub const LEN: usize = 8 + CrossChainCoReceiptTerms::LEN + 96 + 8 + 1 + 32;
    pub const FIRST_LEN: usize = Self::LEN + 16;

    pub fn space(&self) -> usize {
        if self.rule == RefundRule::ProvenEmpty {
            Self::FIRST_LEN + Self::growth(self.destination_index)
        } else {
            Self::LEN
        }
    }

    pub fn growth(index: u32) -> usize {
        if index == 0 {
            0
        } else {
            4 + frontier_bytes(index)
        }
    }

    /// Reserve body = terms, salt, genesis, origin pool, EVM chain BE,
    /// vault, target pool, Spine scope, adapter owner, refund rule BE.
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
        let earliest = after_grace(terms.expiry_timestamp, grace).ok()?;
        let last = if grace == 0 {
            earliest
        } else {
            after_grace(earliest, grace).ok()?
        };
        let spine = word(532);
        let adapter = word(564);
        if terms.sell_asset != NATIVE_SOL_MINT
            || terms.buy_asset[..12] != [0; 12]
            || terms.drglink_bus_commit48 == [0; 48]
            || terms.expiry_timestamp <= now
            || (grace == 0 && terms.buy_asset != [0; 32])
            || spine == [0; 32]
            || adapter == [0; 32]
            || last > i64::MAX as u64
        {
            return None;
        }
        Some(Self {
            terms,
            maker,
            adapter,
            spine,
            rule: RefundRule::decode(grace),
            status: EscrowLifecycle::Open,
            delivered: 0,
            destination_index: 0,
        })
    }

    pub fn pack(&self, b: &mut [u8]) -> Option<()> {
        self.pack_with_frontier(b, &[])
    }

    pub fn pack_with_frontier(&self, b: &mut [u8], frontier: &[u8]) -> Option<()> {
        if b.len() != self.space()
            || frontier.len() != frontier_bytes(self.destination_index)
            || (self.destination_index != 0
                && (self.rule != RefundRule::ProvenEmpty
                    || !matches!(self.status, EscrowLifecycle::SettledOpenSolana { .. })))
        {
            return None;
        }
        b[..8].copy_from_slice(SEED);
        b[8..384].copy_from_slice(&self.terms.encode());
        b[384..416].copy_from_slice(&self.maker);
        b[416..448].copy_from_slice(&self.adapter);
        b[448..480].copy_from_slice(&self.spine);
        b[480..488].copy_from_slice(&self.rule.word().to_be_bytes());
        b[489..].fill(0);
        b[488] = match self.status {
            EscrowLifecycle::Open => 0,
            EscrowLifecycle::RefundRequested { requested_at, .. } => {
                b[489..497].copy_from_slice(&requested_at.to_be_bytes());
                1
            }
            EscrowLifecycle::SettledOpenSolana { payout_account } => {
                b[489..Self::LEN].copy_from_slice(&payout_account);
                if self.rule == RefundRule::ProvenEmpty {
                    b[Self::LEN..Self::FIRST_LEN].copy_from_slice(&self.delivered.to_be_bytes());
                    if self.destination_index != 0 {
                        let tail = &mut b[Self::FIRST_LEN..];
                        tail[..4].copy_from_slice(&self.destination_index.to_be_bytes());
                        tail[4..].copy_from_slice(frontier);
                    }
                }
                2
            }
            EscrowLifecycle::RefundedToMaker => 3,
            _ => return None,
        };
        Some(())
    }

    pub fn unpack(b: &[u8]) -> Option<Self> {
        if b.len() < Self::LEN || &b[..8] != SEED {
            return None;
        }
        let grace = u64::from_be_bytes(b[480..488].try_into().ok()?);
        let (delivered, destination_index) = if grace == 0 {
            let amount = u128::from_be_bytes(b.get(Self::LEN..Self::FIRST_LEN)?.try_into().ok()?);
            let rest = &b[Self::FIRST_LEN..];
            let index = if rest.is_empty() {
                0
            } else {
                let i = u32::from_be_bytes(rest.get(..4)?.try_into().ok()?);
                if b[488] != 2 || i == 0 || rest.len() != Self::growth(i) {
                    return None;
                }
                i
            };
            (amount, index)
        } else if b.len() == Self::LEN {
            (0, 0)
        } else {
            return None;
        };
        let terms = CrossChainCoReceiptTerms::decode(&b[8..384])?;
        if grace == 0
            && (terms.buy_asset != [0; 32]
                || if b[488] == 2 {
                    delivered == 0 || delivered < terms.min_buy_amount
                } else {
                    delivered != 0
                })
        {
            return None;
        }
        let status = match b[488] {
            0 => EscrowLifecycle::Open,
            1 if grace != 0 => {
                let requested_at = u64::from_be_bytes(b[489..497].try_into().ok()?);
                EscrowLifecycle::RefundRequested {
                    requested_at,
                    challenge_deadline: after_grace(requested_at, grace).ok()? - 1,
                }
            }
            2 => EscrowLifecycle::SettledOpenSolana {
                payout_account: b[489..Self::LEN].try_into().ok()?,
            },
            3 => EscrowLifecycle::RefundedToMaker,
            _ => return None,
        };
        Some(Self {
            terms,
            delivered,
            destination_index,
            maker: b[384..416].try_into().ok()?,
            adapter: b[416..448].try_into().ok()?,
            spine: b[448..480].try_into().ok()?,
            rule: RefundRule::decode(grace),
            status,
        })
    }

    pub fn request(&mut self, now: u64) -> Option<()> {
        let RefundRule::Challenge(grace) = self.rule else {
            return None;
        };
        if self.status != EscrowLifecycle::Open
            || now < after_grace(self.terms.expiry_timestamp, grace.get()).ok()?
        {
            return None;
        }
        let first = after_grace(now, grace.get()).ok()?;
        if first > i64::MAX as u64 {
            return None;
        }
        self.status = EscrowLifecycle::RefundRequested {
            requested_at: now,
            challenge_deadline: first - 1,
        };
        Some(())
    }

    /// The host must authenticate the observation's owner before passing
    /// its data here. Only the configured adapter attests absence.
    pub fn refund(&mut self, now: u64, to: Word, observed: Option<&[u8]>) -> Option<()> {
        if to != self.maker {
            return None;
        }
        match (self.rule, self.status, observed) {
            (RefundRule::ProvenEmpty, EscrowLifecycle::Open, Some(b))
                if now > self.terms.expiry_timestamp
                    && b.len() == 104
                    && &b[..8] == ABSENCE_TAG
                    && b[8..40] == self.spine
                    && b[40..72] == self.terms.intent_id()
                    && b[72..] != [0; 32] => {}
            (
                RefundRule::Challenge(_),
                EscrowLifecycle::RefundRequested {
                    challenge_deadline, ..
                },
                None,
            ) if now > challenge_deadline => {}
            _ => return None,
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
            || record.len() < 104
            || record[8..40] != self.spine
            || proof.len() < 16
            || proof.len() > 16 + 64 * 32
            || proof.len() % 32 != 16
        {
            return None;
        }
        // Target scope is already committed by the leaf hash below.
        // Never interpret a generic outbox root as a first-insertion receipt.
        let index = if &record[..8] == INDEXED_TAG {
            let i = u32::from_be_bytes(record[56..60].try_into().ok()?);
            if i == 0 || record.len() != 104 + frontier_bytes(i) {
                return None;
            }
            i
        } else if record.len() == 104 {
            0
        } else {
            return None;
        };
        let amount = if &record[..8] == FIRST_TAG || index != 0 {
            let amount = u128::from_be_bytes(record[40..56].try_into().ok()?);
            if self.terms.buy_asset != [0; 32]
                || amount < self.terms.min_buy_amount
                || amount == 0
                || record[60..72] != [0; 12]
                || (index == 0 && record[56..60] != [0; 4])
                || proof.len() != 16
            {
                return None;
            }
            amount
        } else {
            if self.rule == RefundRule::ProvenEmpty
                || &record[..8] != ROOT_TAG
                || record[40..72] != self.terms.target_chain_scope
            {
                return None;
            }
            0
        };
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
        if idx != 0 || record[72..104] != h {
            return None;
        }
        if self.rule == RefundRule::ProvenEmpty {
            self.delivered = amount;
            self.destination_index = index;
        }
        self.status = EscrowLifecycle::SettledOpenSolana { payout_account: to };
        Some(())
    }
}
