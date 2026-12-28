// SPDX-License-Identifier: AGPL-3.0-or-later
// Ledger storage, snapshots and escape pages shared by both replay clients.

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use super::tree::{Map, Record, Way};
use super::{Account, Digest, NATIVE, Root, StepError, ZERO, chain, wide};

pub use super::encoding::*;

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

    /// What opens a registered bridged mint `(mint, decimals)` in this ledger's registry
    /// (`SolanaLift.Shown.EscapeItem.resolveBridgedMint`): `mint(32) || decimals(1) || registry_way_words`.
    pub fn bridge_opening(&self, mint: &Root, decimals: u8) -> Option<Vec<u8>> {
        if !self.is_bridged(mint, decimals) || *mint == ZERO {
            return None;
        }
        let key = l1_key(l1_asset(mint, decimals));
        let words = self.registry.way(&key).words();
        let mut out = Vec::with_capacity(33 + 8 * words.len());
        for w in mint {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.push(decimals);
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        Some(out)
    }

    /// Public opening of the account record at `k` under this ledger's root (`dsig_solana_wire::wind_out::account`).
    pub fn account_opening(&self, k: &Root) -> Option<Vec<u8>> {
        self.opening(k)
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

    /// Have the ledger begin with one account more, which holds nothing. Before the first batch alone: its root is what the vault is opened with.
    pub fn begin_with(&mut self, k: Root, a: Account) -> Result<(), StepError> {
        if self.slot != 0 || self.inbox != 0 || self.get(&k).is_some() || a.holds().iter().any(|(_, n)| *n != 0) {
            return Err(StepError::Shape("not an empty account of a ledger that has not begun"));
        }
        self.put(k, a).map(drop)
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
        Some(Self::opening_bytes(&state, &rec, &self.acc.way(k)))
    }

    pub(super) fn opening_bytes(state: &[Root; 3], rec: &[Root; 6], way: &Way) -> Vec<u8> {
        state.iter().chain(rec).flatten().copied().chain(way.words()).flat_map(u64::to_le_bytes).collect()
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

    /// The numbers, and then of the accounts and of what was done and registered all that is not in `was`.
    fn lay_out(&self, was: &Ledger, out: &mut Vec<u8>) {
        let put_root = |out: &mut Vec<u8>, r: &Root| out.extend(r.iter().flat_map(|w| w.to_le_bytes()));
        for v in [self.vault, self.fees, self.inbox, self.slot, self.bond_pool] {
            out.extend(v.to_le_bytes());
        }
        let accounts: Vec<_> = self.accounts().filter(|(k, a)| was.get(k) != Some(a)).collect();
        out.extend((accounts.len() as u32).to_le_bytes());
        for (k, a) in accounts {
            put_root(out, k);
            let ab = a.to_bytes();
            out.extend((ab.len() as u32).to_le_bytes());
            out.extend(ab);
        }
        for (tree, had) in [(&self.done, &was.done), (&self.registry, &was.registry)] {
            let mut all: Vec<_> = tree.entries().into_iter().filter(|e| had.get(e.0).is_none()).collect();
            all.sort_unstable_by_key(|e| e.0);
            out.extend((all.len() as u32).to_le_bytes());
            for (key, Kept(second)) in all {
                put_root(out, key);
                put_root(out, second);
            }
        }
    }

    /// Put what [`Self::lay_out`] wrote on this ledger. All of `b` is read, and its lengths are held to the bytes that there are.
    fn lay_down(&mut self, mut b: &[u8]) -> Option<()> {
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
        for n in [&mut self.vault, &mut self.fees, &mut self.inbox, &mut self.slot, &mut self.bond_pool] {
            *n = take_u64(&mut b)?;
        }
        for _ in 0..take_u32(&mut b)? {
            let k = take_root(&mut b)?;
            let alen = take_u32(&mut b)? as usize;
            let (mut ab, rest) = b.split_at_checked(alen)?;
            b = rest;
            let acc = Account::read(&mut ab)?;
            if !ab.is_empty() {
                return None;
            }
            self.put(k, acc).ok()?;
        }
        // The keys are put in beside the index of their first words.
        self.issuers.take();
        for tree in [&mut self.done, &mut self.registry] {
            for _ in 0..take_u32(&mut b)? {
                let (key, second) = (take_root(&mut b)?, take_root(&mut b)?);
                Self::mark(tree, key, second).ok()?;
            }
        }
        b.is_empty().then_some(())
    }

    /// Deterministic binary snapshot of the full step [`Ledger`], verified against [`Self::root`] on decode.
    pub fn to_snapshot_bytes(&self) -> Vec<u8> {
        let mut out = b"SSQLED02".to_vec();
        out.extend(self.root().iter().flat_map(|w| w.to_le_bytes()));
        self.lay_out(&Ledger::default(), &mut out);
        out
    }

    /// Restore a step [`Ledger`] from [`Self::to_snapshot_bytes`], checking the reconstructed root matches.
    pub fn from_snapshot_bytes(b: &[u8]) -> Option<Self> {
        let (root, rest) = b.strip_prefix(b"SSQLED02")?.split_first_chunk::<32>()?;
        let mut l = Ledger::default();
        l.lay_down(rest)?;
        (wide(&l.root())[..32] == *root).then_some(l)
    }

    /// What this ledger has that `was`, an earlier state of it, had not or had otherwise. Nothing ever leaves a ledger, so whoever has that state has this one with it ([`Self::with_changes`]). It is as long
    /// as what was done in between, however large the ledger is.
    pub fn changes_since(&self, was: &Ledger) -> Vec<u8> {
        let mut out = b"SSQLEDC1".to_vec();
        out.extend([was.root(), self.root()].as_flattened().iter().flat_map(|w| w.to_le_bytes()));
        self.lay_out(was, &mut out);
        out
    }

    /// The ledger that [`Self::changes_since`] is of, from this one: `None` where that was said of another state than this, or makes another than it says.
    pub fn with_changes(&self, b: &[u8]) -> Option<Self> {
        let (was, rest) = b.strip_prefix(b"SSQLEDC1")?.split_first_chunk::<32>()?;
        let (root, rest) = rest.split_first_chunk::<32>()?;
        if wide(&self.root())[..32] != *was {
            return None;
        }
        let mut l = self.clone();
        l.lay_down(rest)?;
        (wide(&l.root())[..32] == *root).then_some(l)
    }
}
