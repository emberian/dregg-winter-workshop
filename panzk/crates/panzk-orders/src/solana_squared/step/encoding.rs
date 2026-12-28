// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fixed account record shared by the browser, native state and claim digests.
use super::{Account, Balances, Digest, LIMIT, NATIVE, Root, VkAccount, ZERO, chain, wide};

/// Back, for a digest whose last 18 bytes are zero.
pub fn narrow(d: &Digest) -> Option<Root> {
    let x = std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")));
    (wide(&x) == *d).then_some(x)
}

/// The first 32 bytes of a digest: how a step ledger, whose digests have no more, names what the engine does.
pub fn short(d: &Digest) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The digest a mint is registered by (Lean `mintOf`).
pub fn mint_entry(mint: &Root) -> Root {
    chain(&[*mint, [2, 0, 0, 0]])
}

/// The id of a mint's asset: the first word of its entry.
pub fn asset_of(mint: &Root) -> u64 {
    mint_entry(mint)[0]
}

/// The first sixteen bits of the id of an asset of the layer above, which no mint of a ledger has (Lean `l1Class`).
pub const L1_CLASS: u64 = 0x351D;

/// Whether the id is of an asset of the layer above (Lean `fromL1`). The ledger counts no reserve of one: what its accounts hold is the count.
pub fn is_l1_asset(a: u64) -> bool {
    a >> 48 == L1_CLASS
}

/// The digest of a mint of the layer above and its decimals (Lean `bridgeOf`). Anyone may register it ([`Batch::register_bridge`]), or a ledger begins with it ([`Ledger::genesis_of`]), and then
/// its tokens have a balance here.
pub fn bridge_entry(mint: &Root, decimals: u8) -> Root {
    chain(&[*mint, [19, dsig_solana_wire::ledger_run::token_kind(decimals), 0, 0]])
}

/// The id of its asset (Lean `mintAsset`), by which the registry keeps it ([`l1_key`]): while a mint is registered no other can be whose tokens have its id.
pub fn l1_asset(mint: &Root, decimals: u8) -> u64 {
    bridge_entry(mint, decimals)[0] & 0xffff_ffff_ffff | L1_CLASS << 48
}

/// The decimals that the kind of what crosses names, where it is of tokens and names nothing else.
pub fn decimals_of(kind: u64) -> Option<u8> {
    u8::try_from(kind >> 8).ok().filter(|d| dsig_solana_wire::ledger_run::token_kind(*d) == kind)
}

/// Whether a port has room for `n` more of `a` (Lean `roomW`): one that has lamports, or had, and no other asset.
pub fn room_for(p: &Balances, a: u64, n: u64) -> bool {
    let fits = |has: u64| n < LIMIT && has.checked_add(n).is_some_and(|s| s < LIMIT);
    port_words(p).is_some_and(|w| (w[0] == 1 || (w[0] == 2 && w[2] == a)) && fits(w[3]))
}

/// An element of the registry as the engine names it (Lean `mintReg`): a mint's digest with a bit beside its four words, which no key has.
pub fn mint_digest(mint: &Root) -> Digest {
    let mut d = wide(&mint_entry(mint));
    d[32] = 1;
    d
}

/// What an element of a set is kept with: zero, or a mint's digest (Lean `elemL`, `mintL`).
fn port_words(p: &Balances) -> Option<Root> {
    let amount = |n: i128| u64::try_from(n).ok().filter(|n| *n < LIMIT);
    match p[..] {
        [] => Some(ZERO),
        [(NATIVE, n)] => Some([1, amount(n)?, 0, 0]),
        [(NATIVE, n), (a, m)] if a != NATIVE => Some([2, amount(n)?, a, amount(m)?]),
        _ => None,
    }
}

/// Lean `enc`: the six blocks of an account, or `None` for one the program does not keep.
pub fn record(k: &Root, a: &Account) -> Option<[Root; 6]> {
    let sol = |tag, l: u64, a: u64, n: u64, data: &Digest| {
        (l < LIMIT && n < LIMIT && (tag == 1) == (a == NATIVE)).then_some([*k, narrow(data)?, [tag, l, a, n], ZERO, ZERO, ZERO])
    };
    match a {
        Account::Svm { lamports, token: None, data } => sol(1, *lamports, 0, 0, data),
        Account::Svm { lamports, token: Some((a, n)), data } => sol(2, *lamports, *a, *n, data),
        Account::Mint { asset, .. } if is_l1_asset(*asset) => None,
        Account::Mint { lamports, asset, supply, data } => sol(3, *lamports, *asset, *supply, data),
        Account::Vk(v) => {
            let floor = v.floor.as_ref().map_or(Some(ZERO), narrow)?;
            let tag = if v.floor.is_some() { 6 } else { 5 };
            Some([*k, narrow(&v.vk)?, [tag, v.nonce, 0, 0], floor, narrow(&v.commitment)?, port_words(&v.port)?])
        }
    }
}

/// The port that `w` is of ([`port_words`]).
fn port_of(w: &Root) -> Option<Balances> {
    let p = match *w {
        ZERO => vec![],
        [1, n, 0, 0] => vec![(NATIVE, i128::from(n))],
        [2, n, a, m] => vec![(NATIVE, i128::from(n)), (a, i128::from(m))],
        _ => return None,
    };
    port_words(&p).is_some_and(|b| b == *w).then_some(p)
}

/// The key and the account of a record: [`record`] back. `None` for blocks that are no account's.
pub fn account_in(r: &[Root; 6]) -> Option<(Root, Account)> {
    let [k, x, [tag, l, a, n], floor, commitment, port] = *r;
    let data = wide(&x);
    let account = match tag {
        1 => Account::Svm { lamports: l, token: None, data },
        2 => Account::Svm { lamports: l, token: Some((a, n)), data },
        3 => Account::Mint { lamports: l, asset: a, supply: n, data },
        5 | 6 => Account::Vk(VkAccount { vk: wide(&x), floor: (tag == 6).then(|| wide(&floor)), commitment: wide(&commitment), port: port_of(&port)?, nonce: l }),
        _ => return None,
    };
    (record(&k, &account)? == *r).then_some((k, account))
}
