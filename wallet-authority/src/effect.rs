// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a transaction does, as the decoders say it, and the transactions themselves.

use crate::decode_evm::{Permit2Single, TokenPermit};
use crate::policy::{Charter, Limits};
use crate::wire::Wire;
use crate::{Digest, Refusal, decode_evm, decode_solana};

/// An address on some chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Party {
    Solana([u8; 32]),
    Evm { chain_id: u64, address: [u8; 20] },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Asset {
    Sol,
    /// A mint of SPL Token or Token-2022.
    Spl([u8; 32]),
    /// A chain's own coin.
    EvmNative(u64),
    Erc20 { chain_id: u64, token: [u8; 20] },
}

impl Party {
    pub(crate) fn write(&self, w: &mut Wire) {
        match self {
            Party::Solana(a) => w.u8(0).raw(a),
            Party::Evm { chain_id, address } => w.u8(1).u64(*chain_id).raw(address),
        };
    }
}

impl Asset {
    pub(crate) fn write(&self, w: &mut Wire) {
        match self {
            Asset::Sol => w.u8(0),
            Asset::Spl(m) => w.u8(1).raw(m),
            Asset::EvmNative(c) => w.u8(2).u64(*c),
            Asset::Erc20 { chain_id, token } => w.u8(3).u64(*chain_id).raw(token),
        };
    }
}

/// One thing a transaction does to the wallet. A decoder that cannot say all of them refuses the transaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemanticEffect {
    Transfer { asset: Asset, to: Party, amount: u128 },
    /// The most the wallet pays for having the transaction run.
    Fee { asset: Asset, amount: u128 },
    /// At most `amount_in` for at least `min_out`, which comes back to the wallet.
    Swap { venue: Party, sell: Asset, amount_in: u128, buy: Asset, min_out: u128, through_allowance: bool },
    /// `source` is where the allowance is written: a token account on Solana, a token or Permit2 on an EVM chain. A
    /// permit that was only signed can be redeemed until `redeemable_until`; for an allowance on chain that is 0.
    Approve { asset: Asset, source: Party, spender: Party, amount: u128, redeemable_until: u64 },
    /// Without a spender: whoever has the allowance of `source`.
    Revoke { asset: Asset, source: Party, spender: Option<Party> },
    /// `kind` is SPL Token's authority type.
    AuthorityChange { account: Party, kind: u8, to: Option<Party> },
    /// A call the limits list as moving nothing.
    Call { contract: Party, selector: [u8; 4] },
}

impl SemanticEffect {
    fn write(&self, w: &mut Wire) {
        match self {
            Self::Transfer { asset, to, amount } => {
                asset.write(w.u8(0));
                to.write(w);
                w.u128(*amount);
            }
            Self::Fee { asset, amount } => {
                asset.write(w.u8(1));
                w.u128(*amount);
            }
            Self::Swap { venue, sell, amount_in, buy, min_out, through_allowance } => {
                venue.write(w.u8(2));
                sell.write(w);
                buy.write(w);
                w.u128(*amount_in).u128(*min_out).u8(*through_allowance as u8);
            }
            Self::Approve { asset, source, spender, amount, redeemable_until } => {
                asset.write(w.u8(3));
                source.write(w);
                spender.write(w);
                w.u128(*amount).u64(*redeemable_until);
            }
            Self::Revoke { asset, source, spender } => {
                asset.write(w.u8(4));
                source.write(w);
                w.option(spender.as_ref(), |w, p| p.write(w));
            }
            Self::AuthorityChange { account, kind, to } => {
                account.write(w.u8(5));
                w.u8(*kind).option(to.as_ref(), |w, p| p.write(w));
            }
            Self::Call { contract, selector } => {
                contract.write(w.u8(6));
                w.raw(selector);
            }
        }
    }
}

/// The digest a voucher names a transaction's effects by.
pub fn effects_digest(effects: &[SemanticEffect]) -> Digest {
    Wire::default().list(effects, |w, e| e.write(w)).digest(b"wallet-authority.effects/v1")
}

/// What the target chain is given: the exact bytes, never a description of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Payload {
    /// A message, legacy or versioned.
    Solana(Vec<u8>),
    /// An unsigned EIP-2930 or EIP-1559 transaction, its type byte first.
    Evm(Vec<u8>),
    /// An EIP-2612 permit, which is a signature and no transaction.
    TokenPermit(TokenPermit),
    /// A `PermitSingle` of Permit2.
    Permit2(Permit2Single),
}

impl Payload {
    pub(crate) fn write(&self, w: &mut Wire) {
        match self {
            Self::Solana(message) => {
                w.u8(0).bytes(message);
            }
            Self::Evm(tx) => {
                w.u8(1).bytes(tx);
            }
            Self::TokenPermit(p) => p.write(w.u8(2)),
            Self::Permit2(p) => p.write(w.u8(3)),
        }
    }

    pub fn digest(&self) -> Digest {
        let mut w = Wire::default();
        self.write(&mut w);
        w.digest(b"wallet-authority.payload/v1")
    }

    /// Everything it does to the wallet, or a refusal.
    pub fn decode(&self, charter: &Charter, limits: &Limits, now: u64) -> Result<Vec<SemanticEffect>, Refusal> {
        match self {
            Self::Solana(message) => decode_solana::decode(message, charter, limits),
            Self::Evm(tx) => decode_evm::decode(tx, charter, limits),
            Self::TokenPermit(p) => p.decode(charter, limits, now),
            Self::Permit2(p) => p.decode(charter, limits, now),
        }
    }

    /// What the target chain's signature is on: a Solana message as it is, a Keccak digest on an EVM chain.
    pub fn signing_bytes(&self, limits: &Limits) -> Result<Vec<u8>, Refusal> {
        Ok(match self {
            Self::Solana(message) => message.clone(),
            Self::Evm(tx) => pqtr_core::keccak(&[tx]).to_vec(),
            Self::TokenPermit(p) => p.signing_digest(limits)?.to_vec(),
            Self::Permit2(p) => p.signing_digest().to_vec(),
        })
    }
}
