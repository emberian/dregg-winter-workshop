// SPDX-License-Identifier: AGPL-3.0-or-later
//! The order's escrow on the EVM chain, as its bytes are emitted by Lean
//! `Dreggference.Evm.OrderEscrow`: what a call carries, and what its storage
//! says. It keeps one word an order, at the order's id. It pays by the record
//! the Solana program left of the order, and by nothing else: there is no
//! refund by the clock of its own chain.
use super::*;

const FUND: [u8; 4] = [0xb6, 0x0d, 0x42, 0x88];
const SETTLE: [u8; 4] = [0x11, 0xda, 0x60, 0xb4];
const TERMS_TAG: &[u8; 14] = b"DRGXC/TERMS/v1";
const RECORD_TAG: &[u8; 19] = b"JSP2REV1/ACCOUNT/v1";
pub const FUND_CALL: usize = 4 + TERMS_TAG.len() + Terms::LEN;
pub const SETTLE_CALL: usize = FUND_CALL + RECORD_TAG.len() + 32 * 3 + Outcome::LEN;

/// The word of an order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EscrowWord {
    Unknown,
    Funded,
    Settled,
}

impl EscrowWord {
    pub fn read(word: &Word) -> Option<Self> {
        match word.split_last()? {
            (0, high) if *high == [0; 31] => Some(Self::Unknown),
            (1, high) if *high == [0; 31] => Some(Self::Funded),
            (2, high) if *high == [0; 31] => Some(Self::Settled),
            _ => None,
        }
    }
}

/// The escrow's word at the slot `intent`, at an authenticated and final
/// block. The caller authenticates the chain, the contract's code (which has
/// the vault's program, the cluster and the gate in it) and the block.
#[derive(Clone, Copy, Debug)]
pub struct EscrowRead {
    pub origin: ChainDomain,
    pub intent: Word,
    pub word: Word,
}

/// One read of a rooted Solana bank: its clock, and the order's record by
/// [`OrderVault::read_outcome`], if there is one.
#[derive(Clone, Copy, Debug)]
pub struct BankRead {
    pub timestamp: u64,
    pub record: Option<Outcome>,
}

/// The escrow is the contract that the terms' origin names.
pub(super) fn escrow_address(origin: &ChainDomain) -> Option<[u8; 20]> {
    match origin {
        ChainDomain::Evm { vault_address, .. } if *vault_address != [0; 20] => Some(*vault_address),
        _ => None,
    }
}

impl EscrowRead {
    /// The word of this order's escrow, or an error for any other's.
    pub(super) fn of(&self, t: &Terms) -> Result<EscrowWord, Error> {
        if escrow_address(&self.origin).is_none()
            || self.origin.pool_scope() != t.origin_chain_scope
            || self.intent != t.intent_id()
        {
            return Err(Error::WrongOrigin);
        }
        EscrowWord::read(&self.word).ok_or(Error::WrongEscrow)
    }
}

/// The maker's call, which carries `terms.sell_amount` wei.
pub fn fund_call(terms: &Terms) -> [u8; FUND_CALL] {
    join(&[&FUND, TERMS_TAG, &terms.encode()])
}

/// Anybody's call, with no value, to pay by the order's record.
pub fn settle_call(vault: &OrderVault, terms: &Terms, record: &Outcome) -> [u8; SETTLE_CALL] {
    join(&[
        &SETTLE,
        TERMS_TAG,
        &terms.encode(),
        RECORD_TAG,
        vault.program.as_ref(),
        &vault.genesis,
        vault.outcome(terms).as_ref(),
        &record.encode(),
    ])
}

fn join<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    parts.concat().try_into().expect("fixed widths")
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_solana_wire::keccak::Keccak256Oracle;

    #[test]
    fn selectors_and_words() {
        for (name, selector) in [("fund()", FUND), ("settle()", SETTLE)] {
            assert_eq!(HostKeccak256.keccak256(name.as_bytes())[..4], selector);
        }
        assert_eq!((FUND_CALL, SETTLE_CALL), (394, 610));
        let word = |n: u8| {
            let mut w = [0; 32];
            w[31] = n;
            w
        };
        use EscrowWord::*;
        let read = [0, 1, 2, 3].map(|n| EscrowWord::read(&word(n)));
        assert_eq!(read, [Some(Unknown), Some(Funded), Some(Settled), None]);
        let mut high = word(1);
        high[0] = 1;
        assert_eq!(EscrowWord::read(&high), None);
    }
}
