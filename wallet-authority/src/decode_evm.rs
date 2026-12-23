// SPDX-License-Identifier: AGPL-3.0-or-later
//! EVM transactions and permits as effects. A call is one of an ERC-20's or Permit2's that is known here, or one
//! whose every word the limits describe; anything else is refused.

use pqtr_core::keccak;
use rlp::{Rlp, RlpStream};

use crate::effect::{Asset, Party, SemanticEffect};
use crate::policy::{Charter, Limits};
use crate::wire::Wire;
use crate::Refusal;

type Address = [u8; 20];
type Word = [u8; 32];

const TRANSFER: [u8; 4] = [0xa9, 0x05, 0x9c, 0xbb];
const APPROVE: [u8; 4] = [0x09, 0x5e, 0xa7, 0xb3];
/// Permit2's `approve(address,address,uint160,uint48)`.
const PERMIT2_APPROVE: [u8; 4] = [0x87, 0x51, 0x7c, 0x45];

/// A call the limits allow by chain, contract and selector, with the meaning of each word of its arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvmCall {
    pub chain_id: u64,
    pub contract: Address,
    pub selector: [u8; 4],
    pub words: Vec<Argument>,
    /// The tokens sold and bought, if it is a swap. Without them the owner says that the call moves nothing.
    pub swap: Option<(Address, Address)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Argument {
    /// This word and no other: a token, a fee tier, the length of a path.
    Fixed(Word),
    /// The wallet's address: who receives what a swap buys.
    Wallet,
    AmountIn,
    MinOut,
    /// Any number of 64 bits.
    Deadline,
    /// Anything. Not in a swap.
    Any,
}

impl EvmCall {
    pub(crate) fn validate(&self) -> Result<(), Refusal> {
        let count = |a| self.words.iter().filter(|b| **b == a).count();
        let roles = [Argument::AmountIn, Argument::MinOut, Argument::Wallet].map(count);
        let good = match self.swap {
            Some((sell, buy)) => sell != buy && roles == [1, 1, 1] && count(Argument::Any) == 0,
            None => roles[..2] == [0, 0],
        };
        // A listed call would otherwise be another reading of an allowance or a transfer.
        if !good || [TRANSFER, APPROVE, PERMIT2_APPROVE].contains(&self.selector) {
            return Err(Refusal::Limits("a call whose words do not say what it does"));
        }
        Ok(())
    }

    pub(crate) fn write(&self, w: &mut Wire) {
        w.u64(self.chain_id).raw(&self.contract).raw(&self.selector).list(&self.words, |w, a| {
            match a {
                Argument::Fixed(x) => w.u8(0).raw(x),
                Argument::Wallet => w.u8(1),
                Argument::AmountIn => w.u8(2),
                Argument::MinOut => w.u8(3),
                Argument::Deadline => w.u8(4),
                Argument::Any => w.u8(5),
            };
        });
        w.option(self.swap.as_ref(), |w, (a, b)| {
            w.raw(a).raw(b);
        });
    }

    fn decode(&self, words: &[Word], wallet: &Address) -> Result<SemanticEffect, Refusal> {
        if words.len() != self.words.len() {
            return Err(Refusal::Unknown("a listed call with other arguments"));
        }
        let contract = Party::Evm { chain_id: self.chain_id, address: self.contract };
        let (mut amount_in, mut min_out) = (0, 0);
        for (x, a) in words.iter().zip(&self.words) {
            match a {
                Argument::Fixed(y) if x == y => {}
                Argument::Wallet if address(x)? == *wallet => {}
                Argument::Fixed(_) | Argument::Wallet => return Err(Refusal::Unknown("a listed call with another argument")),
                Argument::AmountIn => amount_in = number(x)?,
                Argument::MinOut => min_out = number(x)?,
                Argument::Deadline => {
                    u64::try_from(number(x)?).map_err(|_| Refusal::Malformed("a deadline".into()))?;
                }
                Argument::Any => {}
            }
        }
        let token = |token| Asset::Erc20 { chain_id: self.chain_id, token };
        Ok(match self.swap {
            Some((sell, buy)) => {
                SemanticEffect::Swap { venue: contract, sell: token(sell), amount_in, buy: token(buy), min_out, through_allowance: true }
            }
            None => SemanticEffect::Call { contract, selector: self.selector },
        })
    }
}

fn address(w: &Word) -> Result<Address, Refusal> {
    match w.split_first_chunk::<12>() {
        Some(([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], a)) => Ok(a.try_into().expect("twenty bytes")),
        _ => Err(Refusal::Malformed("an address with a high byte set".into())),
    }
}

/// Amounts past 128 bits are no amounts of any asset with a limit.
fn number(w: &Word) -> Result<u128, Refusal> {
    let (high, low) = w.split_at(16);
    if high != [0; 16] {
        return Err(Refusal::Overflow);
    }
    Ok(u128::from_be_bytes(low.try_into().expect("sixteen bytes")))
}

fn word(b: &[u8]) -> Word {
    let mut w = [0; 32];
    w[32 - b.len()..].copy_from_slice(b);
    w
}

/// An integer of a transaction: no leading zero.
fn integer(r: &Rlp<'_>, at: usize) -> Result<u128, Refusal> {
    let b = r.at(at).and_then(|x| x.data()).map_err(bad)?;
    if b.first() == Some(&0) || b.len() > 32 {
        return Err(Refusal::Malformed("an integer".into()));
    }
    number(&word(b))
}

fn small(r: &Rlp<'_>, at: usize) -> Result<u64, Refusal> {
    u64::try_from(integer(r, at)?).map_err(|_| Refusal::Overflow)
}

fn bad(e: rlp::DecoderError) -> Refusal {
    Refusal::Malformed(e.to_string())
}

/// The one encoding of what `r` holds.
fn encode(r: &Rlp<'_>, out: &mut RlpStream, depth: u8) -> Result<(), Refusal> {
    if r.is_list() && depth < 4 {
        out.begin_list(r.item_count().map_err(bad)?);
        return r.iter().try_for_each(|x| encode(&x, out, depth + 1));
    }
    out.append(&r.data().map_err(bad)?);
    Ok(())
}

pub(crate) fn decode(tx: &[u8], charter: &Charter, limits: &Limits) -> Result<Vec<SemanticEffect>, Refusal> {
    let wallet = charter.evm.ok_or(Refusal::Foreign)?;
    let (kind, body) = tx.split_first().ok_or(Refusal::Malformed("no transaction".into()))?;
    let r = Rlp::new(body);
    // Fields before the gas limit: chain, nonce, then one price or two.
    let (fields, gas_at) = match kind {
        1 => (8, 3),
        2 => (9, 4),
        _ => return Err(Refusal::Unknown("a transaction of another type")),
    };
    if !r.is_list() || r.item_count().map_err(bad)? != fields {
        return Err(Refusal::Malformed("a transaction with other fields".into()));
    }
    let mut again = RlpStream::new();
    encode(&r, &mut again, 0)?;
    if again.out() != body {
        return Err(Refusal::Malformed("not the one encoding".into()));
    }
    let chain_id = small(&r, 0)?;
    small(&r, 1)?;
    if *kind == 2 {
        integer(&r, 2)?;
    }
    // The price before the gas limit is the most that is paid for a unit.
    let (price, gas) = (integer(&r, gas_at - 1)?, small(&r, gas_at)?);
    let to: Address = r.at(gas_at + 1).and_then(|x| x.data()).map_err(bad)?.try_into().map_err(|_| Refusal::Unknown("a contract's creation"))?;
    let value = integer(&r, gas_at + 2)?;
    let data = r.at(gas_at + 3).and_then(|x| x.data()).map_err(bad)?;
    if !r.at(gas_at + 4).map_err(bad)?.is_list() {
        return Err(Refusal::Malformed("an access list".into()));
    }

    let native = Asset::EvmNative(chain_id);
    let contract = Party::Evm { chain_id, address: to };
    let fee = price.checked_mul(gas as u128).ok_or(Refusal::Overflow)?;
    let mut out = vec![SemanticEffect::Fee { asset: native, amount: fee }];
    if data.is_empty() {
        out.push(SemanticEffect::Transfer { asset: native, to: contract, amount: value });
        return Ok(out);
    }
    let (selector, args) = data.split_first_chunk::<4>().ok_or(Refusal::Unknown("a call without a selector"))?;
    if args.len() % 32 != 0 {
        return Err(Refusal::Malformed("arguments that are not words".into()));
    }
    let words: Vec<Word> = args.as_chunks::<32>().0.to_vec();
    let token = Asset::Erc20 { chain_id, token: to };
    let known = if limits.asset(&token).is_ok() {
        token_call(token, contract, selector, &words)?
    } else if limits.permit2.contains(&contract) {
        permit2_call(chain_id, contract, selector, &words)?
    } else {
        None
    };
    let effect = match known {
        Some(e) => e,
        None => limits
            .calls
            .iter()
            .find(|c| (c.chain_id, c.contract, c.selector) == (chain_id, to, *selector))
            .ok_or(Refusal::Unknown("a call the limits do not list"))?
            .decode(&words, &wallet)?,
    };
    if value != 0 {
        // Coins sent along are paid to the contract. No call read here has another use for them.
        if !matches!(effect, SemanticEffect::Call { .. }) {
            return Err(Refusal::Unknown("coins sent with a token's call"));
        }
        out.push(SemanticEffect::Transfer { asset: native, to: contract, amount: value });
    }
    out.push(effect);
    Ok(out)
}

fn token_call(asset: Asset, token: Party, selector: &[u8; 4], words: &[Word]) -> Result<Option<SemanticEffect>, Refusal> {
    let Asset::Erc20 { chain_id, .. } = asset else { return Ok(None) };
    let party = |w| address(w).map(|address| Party::Evm { chain_id, address });
    Ok(Some(match (*selector, words) {
        (TRANSFER, [to, amount]) => SemanticEffect::Transfer { asset, to: party(to)?, amount: number(amount)? },
        (APPROVE, [spender, amount]) => allowance(asset, token, party(spender)?, amount, 0)?,
        (TRANSFER | APPROVE, _) => return Err(Refusal::Malformed("a token's call with other arguments".into())),
        _ => return Ok(None),
    }))
}

/// On chain the allowance dies at the expiration, but the wallet counts it until it is revoked.
fn permit2_call(chain_id: u64, contract: Party, selector: &[u8; 4], words: &[Word]) -> Result<Option<SemanticEffect>, Refusal> {
    match (*selector, words) {
        (PERMIT2_APPROVE, [token, spender, amount, expiration]) => {
            number(expiration)?;
            let asset = Asset::Erc20 { chain_id, token: address(token)? };
            let spender = Party::Evm { chain_id, address: address(spender)? };
            // The most a `uint160` holds is Permit2's word for "without end".
            allowance(asset, contract, spender, amount, 0).map(Some)
        }
        (PERMIT2_APPROVE, _) => Err(Refusal::Malformed("a call of Permit2 with other arguments".into())),
        _ => Ok(None),
    }
}

/// An allowance of nothing revokes. One past 128 bits, `uint256::MAX` first of all, has no bound that a cap knows.
fn allowance(asset: Asset, source: Party, spender: Party, amount: &Word, redeemable_until: u64) -> Result<SemanticEffect, Refusal> {
    let amount = number(amount).map_err(|_| Refusal::UnboundedAllowance)?;
    if amount == 0 && redeemable_until == 0 {
        return Ok(SemanticEffect::Revoke { asset, source, spender: Some(spender) });
    }
    Ok(SemanticEffect::Approve { asset, source, spender, amount, redeemable_until })
}

/// How a token names itself in EIP-712.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermitDomain {
    pub chain_id: u64,
    pub token: Address,
    pub name: String,
    pub version: String,
}

impl PermitDomain {
    pub(crate) fn write(&self, w: &mut Wire) {
        w.u64(self.chain_id).raw(&self.token).bytes(self.name.as_bytes()).bytes(self.version.as_bytes());
    }

    pub fn separator(&self) -> Word {
        keccak(&[
            &keccak(&[b"EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"]),
            &keccak(&[self.name.as_bytes()]),
            &keccak(&[self.version.as_bytes()]),
            &word(&self.chain_id.to_be_bytes()),
            &word(&self.token),
        ])
    }
}

fn typed(separator: &Word, message: &Word) -> Word {
    keccak(&[&[0x19, 0x01], separator, message])
}

fn within(deadline: u64, now: u64, limits: &Limits) -> Result<(), Refusal> {
    if deadline < now || deadline - now > limits.max_permit { Err(Refusal::PermitDeadline) } else { Ok(()) }
}

/// EIP-2612: whoever holds the signature sets the allowance until `deadline`. Afterwards the allowance stays.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TokenPermit {
    pub chain_id: u64,
    pub token: Address,
    pub owner: Address,
    pub spender: Address,
    pub value: Word,
    pub nonce: u64,
    pub deadline: u64,
}

impl TokenPermit {
    pub(crate) fn write(&self, w: &mut Wire) {
        w.u64(self.chain_id).raw(&self.token).raw(&self.owner).raw(&self.spender).raw(&self.value).u64(self.nonce).u64(self.deadline);
    }

    fn domain<'a>(&self, limits: &'a Limits) -> Result<&'a PermitDomain, Refusal> {
        let named = |d: &&PermitDomain| (d.chain_id, d.token) == (self.chain_id, self.token);
        limits.permits.iter().find(named).ok_or(Refusal::Unknown("a permit of a token whose name is not listed"))
    }

    pub(crate) fn decode(&self, charter: &Charter, limits: &Limits, now: u64) -> Result<Vec<SemanticEffect>, Refusal> {
        self.domain(limits)?;
        if charter.evm != Some(self.owner) {
            return Err(Refusal::Foreign);
        }
        within(self.deadline, now, limits)?;
        let party = |address| Party::Evm { chain_id: self.chain_id, address };
        let asset = Asset::Erc20 { chain_id: self.chain_id, token: self.token };
        Ok(vec![allowance(asset, party(self.token), party(self.spender), &self.value, self.deadline)?])
    }

    pub fn signing_digest(&self, limits: &Limits) -> Result<Word, Refusal> {
        let message = keccak(&[
            &keccak(&[b"Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)"]),
            &word(&self.owner),
            &word(&self.spender),
            &self.value,
            &word(&self.nonce.to_be_bytes()),
            &word(&self.deadline.to_be_bytes()),
        ]);
        Ok(typed(&self.domain(limits)?.separator(), &message))
    }
}

/// Permit2's `PermitSingle`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Permit2Single {
    pub chain_id: u64,
    pub permit2: Address,
    pub token: Address,
    pub spender: Address,
    /// A `uint160`.
    pub amount: Word,
    pub expiration: u64,
    pub nonce: u64,
    pub deadline: u64,
}

/// The separator of Permit2 at `permit2`.
pub fn permit2_separator(chain_id: u64, permit2: &Address) -> Word {
    keccak(&[
        &keccak(&[b"EIP712Domain(string name,uint256 chainId,address verifyingContract)"]),
        &keccak(&[b"Permit2"]),
        &word(&chain_id.to_be_bytes()),
        &word(permit2),
    ])
}

impl Permit2Single {
    pub(crate) fn write(&self, w: &mut Wire) {
        w.u64(self.chain_id).raw(&self.permit2).raw(&self.token).raw(&self.spender).raw(&self.amount);
        w.u64(self.expiration).u64(self.nonce).u64(self.deadline);
    }

    pub(crate) fn decode(&self, charter: &Charter, limits: &Limits, now: u64) -> Result<Vec<SemanticEffect>, Refusal> {
        charter.evm.ok_or(Refusal::Foreign)?;
        let party = |address| Party::Evm { chain_id: self.chain_id, address };
        if !limits.permit2.contains(&party(self.permit2)) {
            return Err(Refusal::Unknown("a Permit2 the limits do not list"));
        }
        // Both are `uint48`s of the message.
        if self.expiration >> 48 != 0 || self.nonce >> 48 != 0 {
            return Err(Refusal::Overflow);
        }
        within(self.deadline, now, limits)?;
        within(self.expiration, now, limits)?;
        let asset = Asset::Erc20 { chain_id: self.chain_id, token: self.token };
        Ok(vec![allowance(asset, party(self.permit2), party(self.spender), &self.amount, self.deadline)?])
    }

    pub fn signing_digest(&self) -> Word {
        const DETAILS: &[u8] = b"PermitDetails(address token,uint160 amount,uint48 expiration,uint48 nonce)";
        let details = keccak(&[
            &keccak(&[DETAILS]),
            &word(&self.token),
            &self.amount,
            &word(&self.expiration.to_be_bytes()),
            &word(&self.nonce.to_be_bytes()),
        ]);
        let message = keccak(&[
            &keccak(&[b"PermitSingle(PermitDetails details,address spender,uint256 sigDeadline)", DETAILS]),
            &details,
            &word(&self.spender),
            &word(&self.deadline.to_be_bytes()),
        ]);
        typed(&permit2_separator(self.chain_id, &self.permit2), &message)
    }
}
