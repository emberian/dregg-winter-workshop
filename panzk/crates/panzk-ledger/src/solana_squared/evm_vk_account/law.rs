// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the code of a token does (Lean `Dreggference.Evm.TokenRule`, `TokenRules`, `Weth9Batch`).
//!
//! A token's `transfer` is a theorem of the bytes its chain has: where the words that the code reads beside the two balances are as its [`Law`] says, a
//! transfer whose sender has the amount returns 1 and moves the two balances and nothing else (Lean `Weth9.transfer_ran`, `usdc_law`, `equity_law`). USDC on
//! Base and the stock tokens on Robinhood Chain are proxies, so the words are of several accounts: which implementation runs, whether it is paused, and who is
//! blocked.
//!
//! Whoever checks a leg asks the same of it either way. A circuit has the words open in the state it starts from, as constants of its shape. A direct step
//! brings their nodes. What only the posted transfers say ([`Law::takes`]) the receiver asks itself, for a proof does not.

use super::{Address, BASE, BASE_USDC, Check, Held, Node, ROBINHOOD, Refused, Terms, Transfer, Word, keccak, nibbles, word};
use std::collections::BTreeMap;

const fn nibble(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        _ => panic!("a digit"),
    }
}

/// `N` bytes in hexadecimal.
const fn hex<const N: usize>(s: &str) -> [u8; N] {
    let (s, mut out, mut i) = (s.as_bytes(), [0; N], 0);
    assert!(s.len() == 2 * N);
    while i < N {
        out[i] = nibble(s[2 * i]) << 4 | nibble(s[2 * i + 1]);
        i += 1;
    }
    out
}

/// Keccak-256 of the 1,852 bytes at USDC's address on Base (Lean `TokenCode.usdcProxyCode`).
pub const USDC_PROXY_CODE: Word = hex("a6705a10bb756b5dea144591118be77d7af0c3eee3bf2dfe2583dcb0364fefab");
/// Circle's `FiatTokenV2_2` on Base, and Keccak-256 of its 23,464 bytes.
pub const USDC_IMPL: Address = hex("2ce6311ddae708829bc0784c967b7d77d19fd779");
pub const USDC_IMPL_CODE: Word = hex("11b75a237997ab8328f65b2d5a55c10f0346d0a175741ed42ddf4f2c66b9e873");
const USDC_IMPL_AT: Word = hex("7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3");
const USDC_ADMIN_AT: Word = hex("10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b");

/// Keccak-256 of the 283 bytes that every stock token on Robinhood Chain has (Lean `TokenCode.equityProxyCode`).
pub const EQUITY_CODE: Word = hex("6c1fdd40002dcb440c7fff6a84171404d279ccb057803b65826f7546acd65630");
/// The beacon that they ask who may trade and which implementation runs, and the implementation it names.
pub const EQUITY_BEACON: Address = hex("e10b6f6b275de231345c20d14ab812db62151b00");
pub const EQUITY_BEACON_CODE: Word = hex("8b465c0b53a2ba499566e9b4ca67d8c90ed6131743df806a570d156956a7e90e");
pub const EQUITY_IMPL: Address = hex("b35490d6f9163de4f80d88dc75c3516eb64c5ae2");
pub const EQUITY_IMPL_CODE: Word = hex("dc07e86ee482f99641bdafb9a0d772846b167401e094d90a666b94dbdcd1eec7");
/// The mapping of a stock token's balances: ERC-7201's slot of `openzeppelin.storage.ERC20`.
pub const EQUITY_BALANCES: Word = hex("52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00");
const EQUITY_PAUSED_AT: Word = hex("8d25ea8ee309999a79f0af498fbab0e424669497170669bd9e93b81a62babc01");
/// The token's multiplier, the next one, and when it comes.
const EQUITY_MULTIPLIER_AT: [Word; 3] = [
    hex("395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d00"),
    hex("395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d01"),
    hex("395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d02"),
];
/// The most that, times 10^18, is below 2^256 - 1: the token's code multiplies the amount so.
const EQUITY_MOST: Word = hex("0000000000000012725dd1d243aba0e75fe645cc4873f9e65afe688c928e1f21");

/// The laws there are, by the token's terms ([`Terms::law`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Law {
    /// WETH9 as deployed on Ethereum.
    Weth9,
    /// USDC on Base, whose proxy has this administrator.
    Usdc { admin: Address },
    /// A stock token on Robinhood Chain whose multiplier was never set.
    Equity,
}

/// What a word of storage has to be.
#[derive(Clone, Copy, Debug)]
pub(super) enum Need {
    Is(Word),
    /// An address and nothing above it: the pause bit of `FiatTokenV2_2` is over its pauser's address.
    Address,
}

impl Need {
    fn met(self, w: &Word) -> bool {
        match self {
            Need::Is(x) => *w == x,
            Need::Address => w[..12] == [0; 12],
        }
    }

    /// The word a new state has there.
    pub(super) fn first(self) -> Word {
        if let Need::Is(x) = self { x } else { [0; 32] }
    }
}

/// An account that the token's code calls or runs.
pub(super) struct Other {
    pub address: Address,
    pub code: Word,
    pub fixed: Vec<(Word, Need)>,
    /// The slot of a mapping in which each party's word is zero.
    pub clear: Option<u64>,
}

fn word_of(a: Address) -> Word {
    let mut w = [0; 32];
    w[12..].copy_from_slice(&a);
    w
}

/// The slot of `a` in the mapping at `base`.
pub(super) fn mapped(base: &Word, a: &Address) -> Word {
    keccak(&[&[0; 12], a, base])
}

impl Law {
    pub(super) fn of(t: &Terms) -> Option<Law> {
        if t.is_verified_weth9() {
            return Some(Law::Weth9);
        }
        match t.admin {
            Some(admin) if (t.chain, t.token, t.code, t.balances, t.holds) == (BASE, BASE_USDC, USDC_PROXY_CODE, word(9), true) => Some(Law::Usdc { admin }),
            None if (t.chain, t.code, t.balances, t.holds) == (ROBINHOOD, EQUITY_CODE, EQUITY_BALANCES, false) => Some(Law::Equity),
            _ => None,
        }
    }

    pub fn name(&self) -> &'static str {
        match self {
            Law::Weth9 => "weth9",
            Law::Usdc { .. } => "usdc",
            Law::Equity => "equity",
        }
    }

    /// Whether the token's code takes the transfer, of what the transfer itself says (Lean `Rule.takes`).
    pub fn takes(&self, t: &Transfer) -> bool {
        let someone = t.from != [0; 20] && t.to != [0; 20];
        match self {
            Law::Weth9 => true,
            Law::Usdc { admin } => someone && t.from != *admin,
            Law::Equity => someone && t.amount <= EQUITY_MOST,
        }
    }

    /// The words of the token's own storage beside its balances (Lean `Rule.fixed`).
    pub(super) fn fixed(&self) -> Vec<(Word, Need)> {
        match self {
            Law::Weth9 => vec![],
            Law::Usdc { admin } => vec![
                (USDC_ADMIN_AT, Need::Is(word_of(*admin))),
                (USDC_IMPL_AT, Need::Is(word_of(USDC_IMPL))),
                (word(1), Need::Address),
            ],
            Law::Equity => [EQUITY_PAUSED_AT].iter().chain(&EQUITY_MULTIPLIER_AT).map(|k| (*k, Need::Is([0; 32]))).collect(),
        }
    }

    /// The other accounts (Lean `Rule.others`).
    pub(super) fn others(&self) -> Vec<Other> {
        let plain = |address, code| Other { address, code, fixed: vec![], clear: None };
        match self {
            Law::Weth9 => vec![],
            Law::Usdc { .. } => vec![plain(USDC_IMPL, USDC_IMPL_CODE)],
            Law::Equity => vec![
                Other { fixed: vec![(word(1), Need::Is(word_of(EQUITY_IMPL)))], clear: Some(2), ..plain(EQUITY_BEACON, EQUITY_BEACON_CODE) },
                plain(EQUITY_IMPL, EQUITY_IMPL_CODE),
            ],
        }
    }

    /// Whether the opened state has what the code needs for transfers between `parties` (Lean `Rule.Ready`). `storage` is the token's.
    pub(super) fn ready(&self, state: &Node, storage: &Node, nodes: &BTreeMap<Word, &[u8]>, parties: &[Address]) -> Check<()> {
        let met = |s: &Node, all: &[(Word, Need)]| -> Check<()> {
            all.iter().try_for_each(|(k, need)| if need.met(&s.word(k)?) { Ok(()) } else { Err(Refused::Law) })
        };
        met(storage, &self.fixed())?;
        for o in self.others() {
            let held = Held::read(state.get(&nibbles(&keccak(&[&o.address])))?.ok_or(Refused::Law)?)?;
            if held.code != o.code {
                return Err(Refused::Law);
            }
            if o.fixed.is_empty() && o.clear.is_none() {
                continue;
            }
            let s = Node::open(&held.storage, nodes)?;
            met(&s, &o.fixed)?;
            if let Some(base) = o.clear {
                let clear: Vec<_> = parties.iter().map(|p| (mapped(&word(base.into()), p), Need::Is([0; 32]))).collect();
                met(&s, &clear)?;
            }
        }
        Ok(())
    }
}
