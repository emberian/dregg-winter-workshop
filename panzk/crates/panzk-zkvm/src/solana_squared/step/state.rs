// SPDX-License-Identifier: AGPL-3.0-or-later
// Ledger storage, snapshots and escape pages shared by both replay clients.

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use super::tree::{Map, Record, Way};
use super::{Account, Balances, Digest, LIMIT, NATIVE, Root, StepError, ZERO, chain, wide};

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
pub(crate) fn decimals_of(kind: u64) -> Option<u8> {
    u8::try_from(kind >> 8).ok().filter(|d| dsig_solana_wire::ledger_run::token_kind(*d) == kind)
}

/// Whether a port has room for `n` more of `a` (Lean `roomW`): one that has lamports, or had, and no other asset.
pub(crate) fn room_for(p: &Balances, a: u64, n: u64) -> bool {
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
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Kept(pub(super) Root);

impl Record for Kept {
    fn blocks(&self, key: &Root) -> Vec<Root> {
        vec![*key, self.0]
    }
}

impl Record for Account {
    fn blocks(&self, key: &Root) -> Vec<Root> {
        record(key, self).expect("an account the program keeps").to_vec()
    }
}

/// The same of a mint of the layer above (Lean `bridgeReg`): another bit.
pub fn bridge_digest(mint: &Root, decimals: u8) -> Digest {
    let mut d = wide(&bridge_entry(mint, decimals));
    d[32] = 2;
    d
}

/// By what the mint whose digest is `m` is kept in the registry: the id of its asset (Lean `idKey`), so that one id is one mint's.
pub(super) fn id_key(m: &Root) -> Root {
    [0, m[0], 0, 0]
}

/// By what a mint of the layer above is kept there: the id of its asset, where no mint of the ledger is (Lean `l1Key`).
pub(super) fn l1_key(asset: u64) -> Root {
    [0, asset, 1, 0]
}

// --- Records ---

/// Lean `portW` for the ordinary port. Signed bearer balances are VK
/// commitments in the same accounts tree (see [`StepRightsBook`]).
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
pub(super) fn record(k: &Root, a: &Account) -> Option<[Root; 6]> {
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

/// The ledger, as its operator holds it.
#[derive(Clone, Debug, Default)]
pub struct Ledger {
    /// The accounts by their addresses, the transactions done, and the registry: keys by themselves, mints by the ids of their assets.
    pub(super) acc: Map<Account>,
    pub(super) done: Map<Kept>,
    pub(super) registry: Map<Kept>,
    /// Derived, never committed. None at an asset means more than one VK names it.
    /// Snapshots start cold and ledger clones share the index until a registration.
    pub(super) issuers: OnceLock<Arc<BTreeMap<u64, Option<Root>>>>,
    /// Lamports the parent holds for this ledger.
    pub vault: u64,
    pub fees: u64,
    pub inbox: u64,
    pub slot: u64,
    pub bond_pool: u64,
}

impl Ledger {
    /// All entries advance the inbox once, including ones given back (Lean `takeM`).
    pub(super) fn next_inbox(&self) -> Result<u64, StepError> {
        self.inbox.checked_add(1).ok_or(StepError::Shape("a full inbox"))
    }

    pub fn get(&self, k: &Root) -> Option<&Account> {
        self.acc.get(k)
    }

    /// The accounts in the order of their keys.
    pub fn accounts(&self) -> impl Iterator<Item = (&Root, &Account)> {
        let mut l = self.acc.entries();
        l.sort_unstable_by_key(|e| e.0);
        l.into_iter()
    }

    /// Whether the transaction is done.
    pub fn is_done(&self, tx: &Root) -> bool {
        self.done.get(tx).is_some()
    }

    /// Whether the verifier key is registered.
    pub fn is_registered(&self, vk: &Root) -> bool {
        vk[0] != NATIVE && self.registry.get(vk).is_some()
    }

    /// Set the account at `k`; what showed what was there.
    pub(super) fn put(&mut self, k: Root, a: Account) -> Result<Way, StepError> {
        record(&k, &a).ok_or(StepError::Shape("an account"))?;
        Ok(self.acc.put(k, a))
    }

    pub(super) fn mark(set: &mut Map<Kept>, key: Root, kept: Root) -> Result<Way, StepError> {
        if set.get(&key).is_some() || key == ZERO {
            return Err(StepError::Place);
        }
        Ok(set.put(key, Kept(kept)))
    }

    pub(super) fn mark_vk(&mut self, vk: Root) -> Result<Way, StepError> {
        let way = Self::mark(&mut self.registry, vk, ZERO)?;
        // A private warm index can absorb the registration in logarithmic time.
        // When a draft shares it with another ledger, leave that copy intact.
        if let Some(index) = self.issuers.get_mut().and_then(Arc::get_mut) {
            index.entry(vk[0]).and_modify(|v| *v = None).or_insert(Some(vk));
        } else {
            self.issuers.take();
        }
        Ok(way)
    }

    /// Register the mint at `mint`, whose asset nobody else's may be.
    pub(super) fn mark_mint(&mut self, mint: &Root) -> Result<Way, StepError> {
        let m = mint_entry(mint);
        if m[0] == NATIVE {
            return Err(StepError::Shape("an entry of lamports"));
        }
        Self::mark(&mut self.registry, id_key(&m), m)
    }

    pub(super) fn is_minted(&self, mint: &Root) -> bool {
        let m = mint_entry(mint);
        self.registry.get(&id_key(&m)) == Some(&Kept(m))
    }

    /// Whether tokens of the mint at `mint` have a balance here: it is registered, with these decimals.
    pub fn is_bridged(&self, mint: &Root, decimals: u8) -> bool {
        self.registry.get(&l1_key(l1_asset(mint, decimals))) == Some(&Kept(bridge_entry(mint, decimals)))
    }

    /// Register the mint of the layer above, unless another has the id of its asset.
    pub(super) fn mark_bridge(&mut self, mint: &Root, decimals: u8) -> Result<Way, StepError> {
        Self::mark(&mut self.registry, l1_key(l1_asset(mint, decimals)), bridge_entry(mint, decimals))
    }

    /// A ledger's first accounts and registered keys. Batches change it after that.
    pub fn genesis(accounts: Vec<(Root, Account)>, keys: &[Root]) -> Result<Self, StepError> {
        Self::genesis_with(accounts, keys, &[])
    }

    /// The same with the addresses of its first mints.
    pub fn genesis_with(accounts: Vec<(Root, Account)>, keys: &[Root], mints: &[Root]) -> Result<Self, StepError> {
        Self::genesis_of(accounts, keys, mints, &[])
    }

    /// And with the mints of the layer above whose tokens have a balance here from the start, each with its decimals.
    pub fn genesis_of(accounts: Vec<(Root, Account)>, keys: &[Root], mints: &[Root], bridged: &[(Root, u8)]) -> Result<Self, StepError> {
        let mut l = Ledger::default();
        mints.iter().try_for_each(|m| l.mark_mint(m).map(drop))?;
        bridged.iter().try_for_each(|(m, d)| l.mark_bridge(m, *d).map(drop))?;
        for (k, a) in accounts {
            if super::super::net(&a.holds(), NATIVE) != 0 || a.holds().iter().any(|(b, n)| is_l1_asset(*b) && *n != 0) {
                return Err(StepError::Shape("an account that holds what no deposit brought"));
            }
            if l.get(&k).is_some() {
                return Err(StepError::Place);
            }
            if let Account::Mint { asset, .. } = &a {
                if *asset != asset_of(&k) || !l.is_minted(&k) {
                    return Err(StepError::Shape("a mint that is not registered"));
                }
            }
            l.put(k, a)?;
        }
        for k in keys {
            if k[0] == NATIVE {
                return Err(StepError::Shape("a key whose first word is zero"));
            }
            l.mark_vk(*k)?;
        }
        Ok(l)
    }

    /// Lean `rootOf`.
    pub fn root(&self) -> Root {
        let a = chain(&[self.acc.root(), self.done.root(), [self.fees, self.inbox, 0, 0]]);
        chain(&[a, self.registry.root(), [self.vault, self.slot, self.bond_pool, 0]])
    }

    /// What a run of the next batch on L1 begins with ([`dsig_solana_wire::bridge_vault::RUN_OPEN`]).
    pub fn l1_opening(&self) -> Vec<u8> {
        let words = [self.acc.root(), self.done.root(), self.registry.root(), [self.vault, self.fees, self.slot, self.bond_pool]];
        words.as_flattened().iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    /// What opens the record of the account at `k` under the ledger's state ([`dsig_solana_wire::wind_out::account`]).
    pub(in super::super) fn opening(&self, k: &Root) -> Option<Vec<u8>> {
        let rec = record(k, self.get(k)?)?;
        let state = [self.done.root(), self.registry.root(), [self.vault, self.fees, self.slot, self.bond_pool]];
        let words = [[&state[..], &rec].concat().as_flattened(), &self.acc.way(k).words()].concat();
        Some(words.iter().flat_map(|w| w.to_le_bytes()).collect())
    }

    /// The data with which the account at `k` leaves a frozen vault ([`dsig_solana_wire::wind_out::Escape::read`]), its recipient
    /// known by `by`.
    pub fn escape(&self, k: &Root, by: u8) -> Option<Vec<u8>> {
        Some([&[by][..], &self.opening(k)?].concat())
    }

    /// What this ledger gives, as one below a frozen vault's, for the account at `k` to leave that `way` leads to: each ledger on the way, by its account in the one before, where it stands. The account is this ledger's own
    /// where there is none. How many entries the ledger has taken in, then what opens the next, or [`Self::escape`]'s ([`dsig_solana_wire::wind_out::Way`]).
    pub fn escape_from_below(&self, way: &[(Root, &Ledger)], k: &Root, by: u8) -> Option<Vec<u8>> {
        let there = match way {
            [] => self.escape(k, by)?,
            [(at, inside), rest @ ..] => [self.opening(at)?, inside.escape_from_below(rest, k, by)?].concat(),
        };
        Some([&self.inbox.to_le_bytes()[..], &there].concat())
    }

    /// The data with which the account at `k` leaves a frozen vault whose ledger this is, where it is in the ledger that `way` leads to (`ESCAPE_BELOW`): the first of them where it stands, in the state its account here
    /// commits to or where its proofs moved it since the freeze, and each other in the state that the one before has of it. What a holder there signs names that ledger ([`dsig_solana_wire::crossing::name_along`]).
    pub fn escape_below(&self, way: &[(Root, &Ledger)], k: &Root, by: u8) -> Option<Vec<u8>> {
        let ((at, first), rest) = way.split_first()?;
        Some([&[way.len() as u8][..], &self.opening(at)?, &first.escape_from_below(rest, k, by)?].concat())
    }

    /// The root as the engine's commitment.
    pub fn commitment(&self) -> Digest {
        wide(&self.root())
    }

    /// Deterministic binary snapshot of the full step [`Ledger`], verified against [`Self::root`] on decode.
    pub fn to_snapshot_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"SSQLED02");
        let put_root = |out: &mut Vec<u8>, r: &Root| out.extend(r.iter().flat_map(|w| w.to_le_bytes()));
        put_root(&mut out, &self.root());
        for v in [self.vault, self.fees, self.inbox, self.slot, self.bond_pool] {
            out.extend(v.to_le_bytes());
        }
        let accounts: Vec<_> = self.accounts().collect();
        out.extend((accounts.len() as u32).to_le_bytes());
        for (k, a) in accounts {
            put_root(&mut out, k);
            let ab = a.to_bytes();
            out.extend((ab.len() as u32).to_le_bytes());
            out.extend(ab);
        }
        for tree in [&self.done, &self.registry] {
            let mut all = tree.entries();
            all.sort_unstable_by_key(|e| e.0);
            out.extend((all.len() as u32).to_le_bytes());
            for (key, Kept(second)) in all {
                put_root(&mut out, key);
                put_root(&mut out, second);
            }
        }
        out
    }

    /// Restore a step [`Ledger`] from [`Self::to_snapshot_bytes`], checking the reconstructed root matches.
    pub fn from_snapshot_bytes(mut b: &[u8]) -> Option<Self> {
        b = b.strip_prefix(b"SSQLED02")?;
        fn take_u32(b: &mut &[u8]) -> Option<u32> {
            let (c, rest) = b.split_first_chunk::<4>()?;
            *b = rest;
            Some(u32::from_le_bytes(*c))
        }
        fn take_u64(b: &mut &[u8]) -> Option<u64> {
            let (c, rest) = b.split_first_chunk::<8>()?;
            *b = rest;
            Some(u64::from_le_bytes(*c))
        }
        fn take_root(b: &mut &[u8]) -> Option<Root> {
            Some([take_u64(b)?, take_u64(b)?, take_u64(b)?, take_u64(b)?])
        }
        let expected_root = take_root(&mut b)?;
        let (vault, fees, inbox, slot, bond_pool) =
            (take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?, take_u64(&mut b)?);
        let mut l = Ledger { vault, fees, inbox, slot, bond_pool, ..Ledger::default() };
        let n_acc = take_u32(&mut b)? as usize;
        for _ in 0..n_acc {
            let k = take_root(&mut b)?;
            let alen = take_u32(&mut b)? as usize;
            let (mut ab, rest) = b.split_at_checked(alen)?;
            b = rest;
            let acc = Account::read(&mut ab)?;
            if !ab.is_empty() {
                return None;
            }
            l.put(k, acc).ok()?;
        }
        for tree in [&mut l.done, &mut l.registry] {
            let n_leaves = take_u32(&mut b)? as usize;
            for _ in 0..n_leaves {
                let (key, second) = (take_root(&mut b)?, take_root(&mut b)?);
                Self::mark(tree, key, second).ok()?;
            }
        }
        (b.is_empty() && l.root() == expected_root).then_some(l)
    }
}
