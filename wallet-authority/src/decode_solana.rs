// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana messages as effects. Every instruction must be one listed here, on the wallet's own accounts; anything
//! else refuses the whole message.

use std::collections::BTreeSet;

use panzk_zkvm::solana_slot::partial_zk::{
    COMPUTE_BUDGET_PROGRAM_ID, ParsedCompiledIx, ParsedSolanaMessage, SPL_TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, TOKEN_2022_PROGRAM_ID,
    parse_solana_message, transaction_fee,
};

use crate::effect::{Asset, Party, SemanticEffect};
use crate::policy::{Charter, Limits};
use crate::wire::Wire;
use crate::Refusal;

type Address = [u8; 32];

/// A token account of the wallet. An SPL instruction names accounts, not their mints or owners, so the limits say what
/// each is: were it the signers of a spend, one device could pass a dear token off as a cheap one, or its own account as
/// where a swap pays.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenAccount {
    pub address: Address,
    pub mint: Address,
}

/// The swap instruction of one pool. Every byte of its data and every account has a part here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolanaAmm {
    pub program: Address,
    /// The data: these bytes, two `u64`s, then `tail`.
    pub discriminator: Vec<u8>,
    /// Whether the least output comes before the input amount.
    pub min_out_first: bool,
    pub tail: Vec<u8>,
    pub sell: Address,
    pub buy: Address,
    pub accounts: Vec<AmmAccount>,
}

/// Which account an instruction of a [`SolanaAmm`] has at a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AmmAccount {
    /// The wallet itself, whose authority the swap uses.
    Wallet,
    /// The wallet's token account of the mint sold.
    Source,
    /// The wallet's token account of the mint bought.
    Destination,
    /// This account and no other: the pool, its vaults, the token program.
    Pinned(Address),
    /// Any account that is not the wallet's.
    Any,
}

impl SolanaAmm {
    pub(crate) fn validate(&self) -> Result<(), Refusal> {
        let once = |a| self.accounts.iter().filter(|b| **b == a).count() == 1;
        let pool = self.accounts.iter().any(|a| matches!(a, AmmAccount::Pinned(_)));
        if !pool || ![AmmAccount::Wallet, AmmAccount::Source, AmmAccount::Destination].into_iter().all(once) {
            return Err(Refusal::Limits("a pool without a pinned account, or without the wallet's three"));
        }
        if self.sell == self.buy || self.discriminator.is_empty() {
            return Err(Refusal::Limits("a pool of one mint, or an instruction without a name"));
        }
        Ok(())
    }

    pub(crate) fn write(&self, w: &mut Wire) {
        w.raw(&self.program).bytes(&self.discriminator).u8(self.min_out_first as u8).bytes(&self.tail);
        w.raw(&self.sell).raw(&self.buy).list(&self.accounts, |w, a| {
            match a {
                AmmAccount::Wallet => w.u8(0),
                AmmAccount::Source => w.u8(1),
                AmmAccount::Destination => w.u8(2),
                AmmAccount::Pinned(k) => w.u8(3).raw(k),
                AmmAccount::Any => w.u8(4),
            };
        });
    }

    fn is(&self, program: &Address, data: &[u8]) -> bool {
        self.program == *program && data.starts_with(&self.discriminator)
    }

    fn decode(&self, accounts: &[Address], data: &[u8], c: &Context<'_>) -> Result<SemanticEffect, Refusal> {
        let amounts = data[self.discriminator.len()..]
            .strip_suffix(self.tail.as_slice())
            .and_then(|b| <&[u8; 16]>::try_from(b).ok())
            .ok_or(Refusal::Unknown("a swap's data in another form"))?;
        if accounts.len() != self.accounts.len() {
            return Err(Refusal::Unknown("a swap with other accounts"));
        }
        for (k, part) in accounts.iter().zip(&self.accounts) {
            let good = match part {
                AmmAccount::Wallet => *k == c.wallet,
                AmmAccount::Source => c.own(k)?.mint == self.sell,
                AmmAccount::Destination => c.own(k)?.mint == self.buy,
                AmmAccount::Pinned(p) => k == p,
                AmmAccount::Any => *k != c.wallet && c.own(k).is_err(),
            };
            if !good {
                return Err(Refusal::Unknown("a swap with another account than the pool's"));
            }
        }
        let (a, b) = (le(&amounts[..8]), le(&amounts[8..]));
        let (min_out, amount_in) = if self.min_out_first { (a, b) } else { (b, a) };
        Ok(SemanticEffect::Swap {
            venue: Party::Solana(self.program),
            sell: Asset::Spl(self.sell),
            amount_in,
            buy: Asset::Spl(self.buy),
            min_out,
            through_allowance: false,
        })
    }
}

fn le(b: &[u8]) -> u128 {
    u64::from_le_bytes(b.try_into().expect("eight bytes")) as u128
}

struct Context<'a> {
    wallet: Address,
    limits: &'a Limits,
}

impl Context<'_> {
    /// A token account the limits say is the wallet's.
    fn own(&self, k: &Address) -> Result<&TokenAccount, Refusal> {
        self.limits.token_accounts.iter().find(|a| a.address == *k).ok_or(Refusal::Foreign)
    }

    /// The asset of the wallet's token account `source`, whose authority `by` must be the wallet; and as a checked
    /// instruction states them, the mint and its decimals.
    fn source(&self, source: &Address, by: &Address, checked: Option<(&Address, u8)>) -> Result<Asset, Refusal> {
        let mint = self.own(source)?.mint;
        if *by != self.wallet {
            return Err(Refusal::Foreign);
        }
        let asset = Asset::Spl(mint);
        if let Some((stated, decimals)) = checked
            && (*stated != mint || self.limits.asset(&asset).is_ok_and(|l| l.decimals != decimals))
        {
            return Err(Refusal::Malformed("a checked instruction for another mint or its decimals".into()));
        }
        Ok(asset)
    }

    fn system(&self, at: &[Address], data: &[u8]) -> Result<SemanticEffect, Refusal> {
        let tag = data.first_chunk::<4>().map(|t| u32::from_le_bytes(*t));
        match (tag, at) {
            (Some(2), [from, to]) if data.len() == 12 => {
                if *from != self.wallet {
                    return Err(Refusal::Foreign);
                }
                Ok(SemanticEffect::Transfer { asset: Asset::Sol, to: Party::Solana(*to), amount: le(&data[4..]) })
            }
            // Assign, Allocate, and both with a seed: a system account given to a program is out of its key's hands.
            (Some(1 | 8 | 9 | 10), _) => Err(Refusal::OwnerReassignment),
            _ => Err(Refusal::Unknown("an instruction of the system program")),
        }
    }

    fn token(&self, at: &[Address], data: &[u8]) -> Result<SemanticEffect, Refusal> {
        let amount = |b: &[u8]| le(&b[..8]);
        Ok(match (data, at) {
            ([3, rest @ ..], [source, to, by]) if rest.len() == 8 => {
                SemanticEffect::Transfer { asset: self.source(source, by, None)?, to: Party::Solana(*to), amount: amount(rest) }
            }
            ([12, rest @ ..], [source, mint, to, by]) if rest.len() == 9 => SemanticEffect::Transfer {
                asset: self.source(source, by, Some((mint, rest[8])))?,
                to: Party::Solana(*to),
                amount: amount(rest),
            },
            ([4, rest @ ..], [source, spender, by]) if rest.len() == 8 => {
                self.approve(self.source(source, by, None)?, source, spender, amount(rest))?
            }
            ([13, rest @ ..], [source, mint, spender, by]) if rest.len() == 9 => {
                self.approve(self.source(source, by, Some((mint, rest[8])))?, source, spender, amount(rest))?
            }
            ([5], [source, by]) => {
                SemanticEffect::Revoke { asset: self.source(source, by, None)?, source: Party::Solana(*source), spender: None }
            }
            ([6, kind, new @ ..], [account, by]) => {
                if *by != self.wallet {
                    return Err(Refusal::Foreign);
                }
                let to = match new {
                    [0] => None,
                    [1, k @ ..] => Some(Party::Solana(k.try_into().map_err(|_| Refusal::Malformed("a new authority".into()))?)),
                    _ => return Err(Refusal::Malformed("a new authority".into())),
                };
                SemanticEffect::AuthorityChange { account: Party::Solana(*account), kind: *kind, to }
            }
            _ => return Err(Refusal::Unknown("an instruction of a token program")),
        })
    }

    fn approve(&self, asset: Asset, source: &Address, spender: &Address, amount: u128) -> Result<SemanticEffect, Refusal> {
        if amount == u64::MAX as u128 {
            return Err(Refusal::UnboundedAllowance);
        }
        Ok(SemanticEffect::Approve { asset, source: Party::Solana(*source), spender: Party::Solana(*spender), amount, redeemable_until: 0 })
    }
}

fn addresses(m: &ParsedSolanaMessage<'_>, ix: &ParsedCompiledIx<'_>) -> Result<(Address, Vec<Address>), Refusal> {
    let at = |i: &u8| m.static_keys.get(*i as usize).copied().ok_or(Refusal::Malformed("an account past the message's".into()));
    Ok((at(&ix.program_idx)?, ix.accounts.iter().map(at).collect::<Result<_, _>>()?))
}

pub(crate) fn decode(message: &[u8], charter: &Charter, limits: &Limits) -> Result<Vec<SemanticEffect>, Refusal> {
    let wallet = charter.solana.ok_or(Refusal::Foreign)?;
    let m = parse_solana_message(message).map_err(Refusal::Malformed)?;
    if !m.loaded.is_empty() {
        return Err(Refusal::Unknown("accounts from a lookup table"));
    }
    if m.static_keys.iter().collect::<BTreeSet<_>>().len() != m.static_keys.len() {
        return Err(Refusal::Malformed("an account twice".into()));
    }
    let c = Context { wallet, limits };
    let mut out = Vec::new();
    if m.static_keys[0] == wallet {
        let fee = transaction_fee(&m).map_err(Refusal::Malformed)?;
        out.push(SemanticEffect::Fee { asset: Asset::Sol, amount: fee as u128 });
    }
    for ix in &m.instructions {
        let (program, at) = addresses(&m, ix)?;
        let effect = match program {
            // Counted in the fee.
            COMPUTE_BUDGET_PROGRAM_ID if matches!((ix.data.first(), ix.data.len()), (Some(2), 5) | (Some(3), 9)) => continue,
            SYSTEM_PROGRAM_ID => c.system(&at, ix.data)?,
            SPL_TOKEN_PROGRAM_ID | TOKEN_2022_PROGRAM_ID => c.token(&at, ix.data)?,
            _ => {
                let mut pools = limits.amms.iter().filter(|a| a.is(&program, ix.data));
                let first = pools.next().ok_or(Refusal::Unknown("a program the limits do not list"))?;
                // Pools of one program differ in their accounts only.
                let tried = std::iter::once(first).chain(pools).map(|a| a.decode(&at, ix.data, &c)).collect::<Vec<_>>();
                let found = tried.iter().position(Result::is_ok).unwrap_or(0);
                tried.into_iter().nth(found).expect("one was tried")?
            }
        };
        out.push(effect);
    }
    Ok(out)
}
