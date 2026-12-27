// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed DRGRIGHT balances beside the fixed-size ordinary port.
//!
//! One plain VK account per (asset, owner). The full VK identifies the
//! registration. Its first word names the asset. The other words bind the issuer and
//! kind, so a collision of two 63-bit asset names cannot give a second
//! issuer authority. Creation starts the signed word at zero. No extra
//! tree, snapshot format or replay data is needed.
//!
//! A cell leg moves no ordinary funds. Its claim binds the old and new
//! words. The receiver groups these differences by transaction, checks
//! conservation and gives each owner verifier its FULL vector. A cell
//! cannot move without that owner's leg, even on holder-to-holder transfers.
//! See Lean `SolanaSquared.Book.StepRightsBook`.

#[path = "frozen.rs"]
pub mod frozen;

use std::collections::{BTreeMap, BTreeSet};

use super::super::evidence::{Chain, Proof};
use super::super::scoring_dealer::derive_drg_right_sub_asset;
use super::super::{Asset, Delta};
use super::{Account, Auth, Batch, Claim, Digest, LIMIT, Ledger, Moves, NATIVE, Root, StepError, StepLeg, Transaction,
    chain, digest50, home_of, id_key, narrow, wide};

/// Opening of a single signed cell. A shielded pool is the holder for
/// all its notes of this asset, counted once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OwingPort {
    pub home: Root,
    pub kind: u64,
    pub owner: Root,
}

impl Ledger {
    // The asset namespace is narrower than the registry. Index it once per
    // registry version without reserving the prefix of a ledger address.
    fn check_issuer(&self, vk: &Root) -> Result<(), StepError> {
        let issuers = self.issuers.get_or_init(|| {
            let mut index = BTreeMap::new();
            for (key, _) in self.registry.entries() {
                if key[0] != NATIVE {
                    index.entry(key[0]).and_modify(|v| *v = None).or_insert(Some(*key));
                }
            }
            index.into()
        });
        if self.registry.get(&id_key(vk)).is_some() || issuers.get(&vk[0]).is_some_and(|v| v.as_ref() != Some(vk)) {
            return Err(StepError::Place);
        }
        Ok(())
    }
}

impl OwingPort {
    pub fn asset(&self) -> Asset {
        derive_drg_right_sub_asset(&wide(&self.home), self.kind)
    }

    pub fn vk(&self) -> Root {
        dsig_solana_wire::wind_out::rights::cell_vk(&self.home, self.kind)
    }

    fn state(&self, n: i64) -> Root {
        [n as u64, self.owner[1], self.owner[2], self.owner[3]]
    }

    pub fn key(&self) -> Root {
        home_of(&self.vk(), None, &self.state(0), self.owner[0])
    }

    fn read(&self, state: Root) -> Result<i64, StepError> {
        let n = state[0] as i64;
        if state != self.state(n) || n.unsigned_abs() >= LIMIT || (n < 0 && self.owner != self.home) || (n > 0 && self.owner == self.home) {
            return Err(StepError::Shape("invalid bearer balance"));
        }
        Ok(n)
    }

    pub fn balance(&self, ledger: &Ledger) -> Result<i64, StepError> {
        ledger.check_issuer(&self.vk())?;
        self.balance_at(ledger)
    }

    fn balance_at(&self, ledger: &Ledger) -> Result<i64, StepError> {
        let vk = self.vk();
        match ledger.get(&self.key()) {
            None | Some(Account::Svm { token: None, .. }) => Ok(0),
            Some(Account::Vk(v)) if ledger.is_registered(&vk) && v.vk == wide(&vk) && v.floor.is_none() =>
                self.read(narrow(&v.commitment).ok_or(StepError::Refused)?),
            _ => Err(StepError::Place),
        }
    }

    fn check(&self, claim: &Claim) -> Result<(Root, u64, i64), StepError> {
        let Claim::Leg { tx, key, vk, moves, before, commitment, slot, .. } = claim else { return Err(StepError::Refused) };
        if *vk != self.vk() || *key != self.key() || *moves != Moves::default() {
            return Err(StepError::Refused);
        }
        let delta = self.read(*commitment)? - self.read(*before)?;
        if delta == 0 {
            return Err(StepError::Refused);
        }
        Ok((*tx, *slot, delta))
    }
}

/// Ordered changes of a transaction. The cell keys follow the ordinary
/// legs in the transaction digest. A signer also binds the amounts.
#[derive(Default, Clone, Debug)]
pub struct StepRightsBook(pub Vec<(OwingPort, i64)>);

impl StepRightsBook {
    /// Positive units go from the home to the holder, negative units return.
    pub fn issue(&mut self, home: Root, kind: u64, holder: Root, units: i64) -> Result<(), StepError> {
        if home == holder || units.unsigned_abs() >= LIMIT {
            return Err(StepError::Refused);
        }
        if units != 0 {
            self.0.push((OwingPort { home, kind, owner: holder }, units));
            self.0.push((OwingPort { home, kind, owner: home }, -units));
        }
        Ok(())
    }

    /// Move an existing right between holders without touching the issuer.
    pub fn transfer(home: Root, kind: u64, from: Root, to: Root, amount: u64) -> Result<Self, StepError> {
        if amount == 0 || amount >= LIMIT || from == to || from == home || to == home {
            return Err(StepError::Refused);
        }
        Ok(Self(vec![
            (OwingPort { home, kind, owner: from }, -(amount as i64)),
            (OwingPort { home, kind, owner: to }, amount as i64),
        ]))
    }

    pub fn keys(&self) -> impl Iterator<Item = Root> + '_ {
        self.0.iter().map(|(cell, _)| cell.key())
    }

    /// What a signer authorizes. Bind the physical leg and every signed
    /// difference in its order on the tape, including the full opening.
    pub fn message(&self, inst: &Root, claim: &Claim) -> Option<Digest> {
        let Claim::Leg { key, .. } = claim else { return None };
        let mut blocks = vec![claim.digest(inst)?];
        for (c, delta) in &self.0 {
            if c.owner == *key {
                blocks.extend([c.home, [c.kind, c.asset(), *delta as u64, 0]]);
            }
        }
        Some(if blocks.len() == 1 { wide(&blocks[0]) } else {
            digest50(b"solana-squared.owing-signature/v1", &[&wide(&chain(&blocks))])
        })
    }

    pub(super) fn conserved(&self) -> Result<(), StepError> {
        let mut seen = BTreeSet::new();
        let mut sums = BTreeMap::new();
        for (c, delta) in &self.0 {
            let a = c.asset();
            if *delta == 0 || a == NATIVE || !seen.insert((a, c.owner)) {
                return Err(StepError::Refused);
            }
            let (home, kind, sum) = sums.entry(a).or_insert((c.home, c.kind, 0i128));
            if (*home, *kind) != (c.home, c.kind) {
                return Err(StepError::Refused);
            }
            *sum += i128::from(*delta);
        }
        if sums.values().any(|(_, _, n)| *n != 0) {
            return Err(StepError::Shape("unbalanced bearer supply"));
        }
        Ok(())
    }
}

impl Batch {
    /// Append a transaction and its cell claims atomically. Append the
    /// returned proofs after the proofs of the ordinary legs.
    pub fn transaction_with_rights(&mut self, t: &Transaction, rights: &StepRightsBook) -> Result<Vec<Proof>, StepError> {
        let mut proofs = Vec::new();
        self.try_append(|b| {
            let (tx, cells) = b.prepare_rights(t, rights)?;
            proofs = cells;
            b.transaction(&tx)
        })?;
        Ok(proofs)
    }

    /// Prepare in a draft that has its own rollback and execution path.
    /// Registration and creation precede the returned transaction.
    pub fn prepare_rights(&mut self, t: &Transaction, rights: &StepRightsBook) -> Result<(Transaction, Vec<Proof>), StepError> {
        rights.conserved()?;
        if !t.writes.is_empty() || t.legs.iter().any(|g| g.auth.signature().is_some()) {
            return Err(StepError::Refused);
        }
        // conserved() ensures one issuer per asset within this transaction.
        // Check all issuers against the same registry before making any edits.
        for (cell, _) in &rights.0 {
            self.ledger.check_issuer(&cell.vk())?;
        }
        let mut proofs = Vec::new();
        let mut tx = t.clone();
        for &(cell, delta) in &rights.0 {
            let mut owners = t.legs.iter().filter(|g| g.key == cell.owner);
            if owners.next().is_none_or(|g| g.moves.asset == cell.asset()) || owners.next().is_some() {
                return Err(StepError::Refused);
            }
            let vk = cell.vk();
            if !self.ledger.is_registered(&vk) {
                self.register(vk)?;
            }
            let key = cell.key();
            if self.ledger.get(&key).and_then(Account::as_vk).is_none() {
                self.create(vk, None, cell.state(0), cell.owner[0])?;
            }
            let n = cell.balance_at(&self.ledger)?.checked_add(delta).ok_or(StepError::Refused)?;
            let commitment = cell.state(n);
            cell.read(commitment)?;
            tx.legs.push(StepLeg { key, commitment, moves: Moves::default(), auth: Auth::Claimed });
            proofs.push(Proof::OwingPort(Box::new(cell)));
        }
        Ok((tx, proofs))
    }
}

/// Only the batch verifier can authorize a cell. Match each one to one
/// ordinary claim of its owner in the very same transaction and slot.
pub(super) fn checked(
    solana: Option<&Chain>, claims: &[Claim], proofs: &[Proof],
) -> Result<BTreeMap<usize, StepRightsBook>, String> {
    let mut books = BTreeMap::<(Root, u64), StepRightsBook>::new();
    for (c, p) in claims.iter().zip(proofs) {
        if let Proof::OwingPort(cell) = p {
            let (tx, slot, delta) = cell.check(c).map_err(|_| "invalid signed bearer cell")?;
            let a = cell.asset();
            if solana.is_some_and(|s| s.is_bridged(a) || s.assets.values().any(|&mint| mint == a)) {
                return Err("a bearer right cannot be a bridged asset or mint".into());
            }
            books.entry((tx, slot)).or_default().0.push((**cell, delta));
        }
    }
    let mut out = BTreeMap::<usize, StepRightsBook>::new();
    if books.is_empty() {
        return Ok(out);
    }
    let mut owners = BTreeMap::new();
    for (i, (c, p)) in claims.iter().zip(proofs).enumerate() {
        if let Claim::Leg { tx, slot, key, .. } = c && !matches!(p, Proof::OwingPort(_)) && books.contains_key(&(*tx, *slot)) {
            if owners.insert((*tx, *slot, *key), i).is_some() {
                return Err("repeated account in bearer transaction".into());
            }
        }
    }
    for ((tx, slot), book) in books {
        book.conserved().map_err(|_| "unbalanced or repeated bearer cell")?;
        for (cell, delta) in book.0 {
            let &i = owners.get(&(tx, slot, cell.owner)).ok_or("missing bearer owner's claim")?;
            out.entry(i).or_default().0.push((cell, delta));
        }
    }
    Ok(out)
}

impl StepRightsBook {
    pub(super) fn extend(&self, deltas: &mut Vec<Delta>) -> Result<(), String> {
        for (c, delta) in &self.0 {
            let asset = c.asset();
            if deltas.iter().any(|d| d.asset == asset) {
                return Err("a bearer asset also moved through the ordinary port".into());
            }
            deltas.push(Delta { asset, delta: *delta });
        }
        Ok(())
    }
}
