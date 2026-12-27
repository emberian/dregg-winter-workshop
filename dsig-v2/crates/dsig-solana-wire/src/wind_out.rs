// SPDX-License-Identifier: AGPL-3.0-or-later
//! What leaves a frozen vault: the accounts of the last settled state, each with a path to it.
//!
//! The vault has the root of the state (Lean `rootOf`). Whoever has the ledger opens it down to one record
//! ([`Escape::read`]), and the record says how many lamports there are and whose. Nobody's word is taken for
//! either, and an address is paid once (Lean `PanZk.Zkvm.SolanaSquared.Book.WindOut`).
//!
//! **To whom.** The lamports of a Solana account go to its address, which is an address here too. Where it holds lamports alone that address
//! signs the transaction ([`Escape::bare`]): they may wait for a key ([`Unmade`]), whose address nobody signs for. An account of a
//! key has only a key: its holder signs where they go ([`consent`]), with the last of its one-time keys or with
//! the Ed25519 key it is under. The owner of a program's account signs as well, unless the account has a floor:
//! an owner may give an account without one any key, so could take the lamports before, and with one could not.
//!
//! **An account with a floor** goes on as it did, by what L1 asked of its legs (Lean `Takes`, `who_could_move_it_can_leave`). Under a
//! program's key the program runs on the account's state, and the account leaves whole ([`RUNS`]). Under a treasury's key one update of its
//! circuit after another pays what the count gains ([`TREASURY`]), so that no update releases more than the floor lets it, the last
//! ones as the first (Lean `frozen_treasury_keeps_its_floor`).
//!
//! **An account under a book's key** ([`crate::claim_run::book_vk`]) goes on by proofs, one leg after another ([`PROVED`], Lean `Moves.leave`,
//! `every_vk_account_can_escape_frozen_vault`): each pays what it releases, and leaves the account where its proof says. Such a leg names this vault for its instance, so it is
//! none of the live ledger. The ledger's clock goes on with Solana's.
//!
//! An account under a key that is of none of these kinds has no way out, and L1 established no leg of it before (Lean `unread_key_never_moves`): do
//! not deposit to one in a vault that L1 checks.
//!
//! **An account of a ledger below** ([`Way`], Lean `Moves.below`, `LedgersOut`): the vault's ledger may have an account whose commitment is the root of another ledger of this shape, for which it holds lamports, and
//! that one such accounts too, [`MAX_WAY`] deep. An account of a key there leaves by what its kind asks above, where what its holder signs names the ledger it is in ([`crate::crossing::name_below`]) and not the
//! vault. What it is paid is charged to it and to every ledger that it lies in, and each has one count of all that left it, by its own key or through what lies in it: so nobody there is paid out of what is somebody
//! else's (Lean `nobody_below_has_more_than_theirs`). A Solana account there that came down goes home ([`crate::crossing::ESCAPE`]); one that was made there and has lamports alone is paid at its address. An account
//! there under a book's key has no way out of its own, and neither has a Solana account with data that was made there: their lamports stay in the frozen vault.
//!
//! **What waits for a key** ([`Unmade`], Lean `Takes.unmade`): an account of a key has its address before it is made, and lamports may be there already. While the vault
//! lives whoever has the key makes the account, and it has them. In a frozen vault nobody makes one: they are paid as that account's would be, to whoever shows what
//! the address is made of and what the key's kind asks above. A book's key is not served, as its legs go on from an account that is there.

#[path = "frozen_rights.rs"]
pub mod rights;

use crate::claim_run::{Key, Reader, Refused, bytes, canon, canon_digest, cell, dg, program_vk, proves, signer_vk, vault_vk};
use crate::crossing::name_below;
use crate::ledger_run::{Dg, EMPTY_DATA, LIMIT, ZERO, chain_from, compress, home_of, wide};
use crate::places::{LEVELS, TREES, element, found, place};
use crate::vault_floor::{Circuit, satisfied};

/// The record opened, 1 + 96 + 192 + 8 + 1,024 bytes of [`Escape::read`]'s data, where the key shares no digit of its place; 1,024 more for each it does.
pub const DATA: usize = 1 + 96 + 6 * 32 + 8 + 32 * LEVELS;

/// An account of the state, and how its lamports are asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Escape {
    /// How the recipient is known: [`SELF`], [`ONE_TIME`], [`SIGNER`], [`OWNER`], [`RUNS`], [`TREASURY`] or [`PROVED`].
    pub by: u8,
    pub key: Dg,
    /// The verifier key of an account of a key.
    pub vk: Dg,
    /// The commitment to its state.
    pub commitment: Dg,
    pub lamports: u64,
    pub nonce: u64,
    /// The settled ledger's slot.
    pub slot: u64,
    /// A Solana account that is lamports alone. Its record does not say whether a Solana key has its address or an account of a key that nobody made, so it is paid only when that address signs (Lean
    /// `lamports_alone_are_signed_for`). One with data goes home whoever asks: an associated token account cannot sign.
    pub bare: bool,
}

/// A Solana account's own address.
pub const SELF: u8 = 0;
/// The last one-time key of the account's key.
pub const ONE_TIME: u8 = 1;
/// The Ed25519 key the account is under.
pub const SIGNER: u8 = 2;
/// The owner of the program the account is under, which has no floor.
pub const OWNER: u8 = 3;
/// The owner of the program the account is under, with a floor: the program runs on the account's state.
pub const RUNS: u8 = 4;
/// The owner of a treasury, for one update of it.
pub const TREASURY: u8 = 5;
/// A proof under the book's key the account is under, for one leg of it.
pub const PROVED: u8 = 6;

/// Slots from the one a proof is for until it is shown, at most (Lean `proofAge`): 36 minutes at 0.24 s a slot, an hour at 0.4 s.
pub const PROOF_AGE: u64 = 9_000;

/// What left an account of a key since the freeze, by whatever way, how many legs proofs have moved it, its commitment after the last of those, and how much was shown of it that it
/// holds for others (Lean `out`, `legs`, `stand`, `Vault.shown`). Once something was, no proof goes on from there: who made it did not know who was paid, and somebody else would be short.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Went {
    pub paid: u64,
    pub legs: u64,
    pub commitment: Dg,
    pub shown: u64,
}
/// Bytes of one.
pub const WENT: usize = 56;

impl Went {
    /// The commitment that the account of the settled one `settled` stands at.
    pub fn stands(&self, settled: &Dg) -> Dg {
        if self.legs == 0 { *settled } else { self.commitment }
    }

    /// After `lamports` more left, of the `most` that there were.
    pub fn less(self, lamports: u64, most: u64) -> Result<Self, Refused> {
        Ok(Went { paid: self.paid.checked_add(lamports).filter(|n| *n <= most).ok_or(Refused::Amount)?, ..self })
    }

    pub fn read(b: &[u8; WENT]) -> Self {
        let [paid, legs, a, b, c, d, shown] = core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")));
        Went { paid, legs, commitment: [a, b, c, d], shown }
    }

    pub fn bytes(&self) -> [u8; WENT] {
        let [a, b, c, d] = self.commitment;
        let mut out = [0; WENT];
        out.chunks_exact_mut(8).zip([self.paid, self.legs, a, b, c, d, self.shown]).for_each(|(o, w)| o.copy_from_slice(&w.to_le_bytes()));
        out
    }
}

/// Whose signature sends lamports out of an account, of what, and how many.
#[derive(Debug, PartialEq, Eq)]
pub struct Asked<'a> {
    holder: Holder<'a>,
    /// The bytes to sign.
    pub message: [u8; 50],
    pub lamports: u64,
}

#[derive(Debug, PartialEq, Eq)]
enum Holder<'a> {
    Signer,
    Program { prog: [u8; 50], circuit: &'a [u8] },
    Treasury { floor: &'a [u8], circuit: [u8; 50] },
}

impl Asked<'_> {
    /// Whether `pk` signs for an account of the key `vk`.
    pub fn of(&self, vk: &Dg, pk: &Key) -> bool {
        *vk == match &self.holder {
            Holder::Signer => signer_vk(pk),
            Holder::Program { prog, circuit } => program_vk(prog, circuit, pk),
            Holder::Treasury { floor, circuit } => vault_vk(floor, circuit, pk),
        }
    }
}

/// The root of the map that has the record `v` at `key` (Lean `FoundIn`). Data: in how many trees the key is (eight bytes), then the siblings in each from the leaf up, the last tree's first.
pub(crate) fn under(key: &Dg, v: Dg, r: &mut Reader<'_>) -> Result<Dg, Refused> {
    let trees = r.u64()?;
    if !(1..=TREES as u64).contains(&trees) {
        return Err(Refused::Account);
    }
    found(&place(key), v, trees as usize, || r.dg())
}

/// The six blocks of an account of the state `state` of a vault that took in `inbox` entries (Lean `Opens`, `read_true`). Data: the roots of the
/// done transactions and of the registry, the ledger's vault, fees, slot and bond pool, the record, and what [`under`] reads.
pub fn account(state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Result<[Dg; 6], Refused> {
    account_at(state, inbox, r).map(|(rec, _)| rec)
}

/// The same, and the ledger's slot.
fn account_at(state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Result<([Dg; 6], u64), Refused> {
    let (done, reg) = (r.dg()?, r.dg()?);
    let (vault, fees, slot, bond) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?);
    let blocks = r.take(6 * 32)?;
    let rec: [Dg; 6] = core::array::from_fn(|i| dg(&blocks[32 * i..]));
    let v = under(&rec[0], chain_from(ZERO, &rec), r)?;
    let a = chain_from(ZERO, &[v, done, [fees, inbox, 0, 0]]);
    if wide(&chain_from(ZERO, &[a, reg, [vault, slot, bond, 0]]))[..] != *state {
        return Err(Refused::Account);
    }
    Ok((rec, slot))
}

/// The salt of the message of a transaction the ledger has done (Lean `DoneUnder`, `ran_true`). Data: the roots of the accounts and of the registry, the
/// ledger's vault, fees, slot and bond pool; the salt, the digest of what the transaction owed, how many accounts it touched (one byte), each; and what [`under`] reads
/// among those done.
pub fn ran(state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Result<Dg, Refused> {
    let (acc, reg) = (r.dg()?, r.dg()?);
    let (vault, fees, slot, bond) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?);
    let (salt, pay) = (r.dg()?, r.dg()?);
    let mut tx = compress(&ZERO, &compress(&salt, &pay));
    for _ in 0..r.u8()? {
        tx = compress(&tx, &r.dg()?);
    }
    let done = under(&tx, element(&tx), r)?;
    let a = chain_from(ZERO, &[acc, done, [fees, inbox, 0, 0]]);
    if wide(&chain_from(ZERO, &[a, reg, [vault, slot, bond, 0]]))[..] != *state {
        return Err(Refused::Account);
    }
    Ok(salt)
}

/// The lamports that the port `pt` of an account of a key says the ledger holds for it.
fn held(pt: &Dg) -> u64 {
    if pt[0] == 0 { 0 } else { pt[1] }
}

/// An instance below: an account of a key whose commitment is the root of another ledger (Lean `Nested`, `Lies.further`'s `inst`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Instance {
    /// Its address in the ledger it is settled on.
    pub key: Dg,
    /// Its state when that ledger settled last.
    pub commitment: Dg,
    /// What that ledger holds for it: no more comes out of it, by every way together.
    pub port: u64,
}

impl Instance {
    /// Its record under `state`. Data: [`account`]'s.
    pub fn read(state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Result<Self, Refused> {
        let [key, _, m, _, commitment, pt] = account(state, inbox, r)?;
        if !matches!(m[0], 5 | 6) {
            return Err(Refused::Account);
        }
        Ok(Instance { key, commitment, port: held(&pt) })
    }

    /// Its name, settled on the ledger of the name `of` ([`name_below`]): what the holder of an account of it signs.
    pub fn name(&self, of: &Dg) -> Key {
        name_below(of, bytes(&self.key))
    }
}

/// Ledgers that an account of a frozen vault may lie in, one inside the other, below the vault's own. Each is an opening of some 285,000 units, and so is the account's: a fourth would take a transaction past the
/// 1,400,000 that it may have.
pub const MAX_WAY: usize = 3;

/// A ledger on the way down from a vault's to where an account lies (Lean `Nested`): the state it is in, how many entries it had taken in, and its name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Way {
    state: [u8; 50],
    inbox: u64,
    pub name: Key,
}

impl Way {
    /// The vault's own ledger.
    pub fn of(vault: &Key, state: &[u8], inbox: u64) -> Result<Self, Refused> {
        Ok(Way { state: state.try_into().map_err(|_| Refused::Shape)?, inbox, name: *vault })
    }

    /// An account of this ledger that is a ledger. Data: [`account`]'s.
    pub fn instance(&self, r: &mut Reader<'_>) -> Result<Instance, Refused> {
        Instance::read(&self.state, self.inbox, r)
    }

    /// Into that ledger, in the state where `went` says it stands: the one that this one has of it, or where its proofs moved it since the freeze, which only an account of the vault's ledger has. Data: how many
    /// entries it had taken in.
    pub fn down(&self, inst: &Instance, went: &Went, r: &mut Reader<'_>) -> Result<Self, Refused> {
        Ok(Way { state: wide(&went.stands(&inst.commitment)), inbox: r.u64()?, name: inst.name(&dg(&self.name)) })
    }

    /// An account of this ledger, where that is one below. Data: [`Escape::read`]'s. A leg by a proof names the vault it is of, and is of no account here. A Solana account is paid at its address when it is lamports
    /// alone that were sent there: one that came down has another digest, of the number that it left with, and is landed with its data.
    pub fn account(&self, r: &mut Reader<'_>) -> Result<Escape, Refused> {
        let by = r.u8()?;
        let (rec, slot) = account_at(&self.state, self.inbox, r)?;
        if by == PROVED || (by == SELF && (rec[1] != EMPTY_DATA || rec[2][0] != 1)) {
            return Err(Refused::Rule);
        }
        Escape::of(by, rec, slot)
    }
}

/// What the address of an account of a key is made of (Lean `homeOf`): enough to say what [`crate::ledger_run`]'s `CREATE` would have made there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unmade {
    pub vk: Dg,
    pub floor: Option<Dg>,
    /// The commitment that the account would begin with.
    pub commitment: Dg,
    pub number: u64,
}
/// Bytes of one: whether it has a floor (one byte, 0 or 1), the key, the floor or zeros, the commitment, the number.
pub const UNMADE: usize = 1 + 3 * 32 + 8;

impl Unmade {
    pub fn address(&self) -> Dg {
        home_of(&self.vk, self.floor.as_ref(), &self.commitment, self.number)
    }

    pub fn bytes(&self) -> [u8; UNMADE] {
        let mut out = [0; UNMADE];
        out[0] = self.floor.is_some() as u8;
        out[1..33].copy_from_slice(bytes(&self.vk));
        out[33..65].copy_from_slice(bytes(&self.floor.unwrap_or(ZERO)));
        out[65..97].copy_from_slice(bytes(&self.commitment));
        out[97..].copy_from_slice(&self.number.to_le_bytes());
        out
    }

    /// The inverse of [`Self::bytes`].
    pub fn read(r: &mut Reader<'_>) -> Result<Self, Refused> {
        let (floored, vk, floor, commitment, number) = (r.u8()?, r.dg()?, r.dg()?, r.dg()?, r.u64()?);
        let floor = match floored {
            0 if floor == ZERO => None,
            1 => Some(floor),
            _ => return Err(Refused::Shape),
        };
        Ok(Unmade { vk, floor, commitment, number })
    }
}

impl Escape {
    /// Open the state `state` of a vault that took in `inbox` deposits. Data: the kind, then [`account`]'s.
    pub fn read(state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Result<Self, Refused> {
        let by = r.u8()?;
        let (rec, slot) = account_at(state, inbox, r)?;
        Self::of(by, rec, slot)
    }

    /// The account of a key that would have been made of the lamports that wait at its address (Lean `Takes.unmade`). Data: [`Self::read`]'s, of the record that is there, which
    /// is of lamports alone; then [`Unmade::bytes`]. Any other key, floor, commitment or number has another address.
    pub fn unmade(state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Result<Self, Refused> {
        let by = r.u8()?;
        let ([key, x, m, a, b, c], slot) = account_at(state, inbox, r)?;
        let of = Unmade::read(r)?;
        if x != EMPTY_DATA || m != [1, m[1], 0, 0] || [a, b, c] != [ZERO; 3] || by == PROVED {
            return Err(Refused::Rule);
        }
        if of.address() != key {
            return Err(Refused::Account);
        }
        let tag = if of.floor.is_some() { 6 } else { 5 };
        Self::of(by, [key, of.vk, [tag, 0, 0, 0], of.floor.unwrap_or(ZERO), of.commitment, [1, m[1], 0, 0]], slot)
    }

    /// The account of the record, for a recipient known by `by`.
    fn of(by: u8, [key, x, m, _, commitment, pt]: [Dg; 6], slot: u64) -> Result<Self, Refused> {
        let (lamports, vk) = match (m[0], by) {
            (1..=3, SELF) => (m[1], ZERO),
            (5 | 6, ONE_TIME | SIGNER | TREASURY | PROVED) | (5, OWNER) | (6, RUNS) => (held(&pt), x),
            _ => return Err(Refused::Rule),
        };
        if lamports == 0 || lamports >= LIMIT {
            return Err(Refused::Amount);
        }
        Ok(Escape { by, key, vk, commitment, lamports, nonce: m[1], slot, bare: by == SELF && x == EMPTY_DATA })
    }

    /// What an Ed25519 key signs to have `to` paid out of the account, of which `paid` left before (Lean `Takes`). Data: nothing for a
    /// signer; for the owner of a program without a floor the digests of the program and the circuit; with one the circuit's digest, the
    /// state and the program; for a treasury its floor's digest, the count of the settled state, the lamports to release, the length of the
    /// circuit's code (`u16`), the code, and the wires ([`satisfied`]).
    pub fn asks<'a>(&self, vault: &Key, to: &Key, paid: u64, data: &'a [u8]) -> Result<Asked<'a>, Refused> {
        let mut r = Reader(data);
        let holder = match self.by {
            SIGNER => Holder::Signer,
            OWNER => Holder::Program { prog: r.take(50)?.try_into().expect("50 bytes"), circuit: r.take(50)? },
            RUNS => {
                let (circuit, state) = (r.take(50)?, r.u64()?);
                let prog = core::mem::take(&mut r.0);
                if cell(state) != self.commitment {
                    return Err(Refused::Program);
                }
                canon(prog, state)?;
                Holder::Program { prog: canon_digest(prog), circuit }
            }
            TREASURY => {
                let (floor, count, lamports) = (r.take(50)?, r.u64()?, r.u64()?);
                let n = u16::from_le_bytes(r.take(2)?.try_into().expect("2 bytes")) as usize;
                let circuit = Circuit::read(r.take(n)?)?;
                let from = count.checked_add(paid).ok_or(Refused::Amount)?;
                let after = from.checked_add(lamports).ok_or(Refused::Amount)?;
                satisfied(&circuit, from, after, &mut r)?;
                if cell(count) != self.commitment || !r.0.is_empty() {
                    return Err(Refused::Program);
                }
                if lamports == 0 || paid.checked_add(lamports).is_none_or(|n| n > self.lamports) {
                    return Err(Refused::Amount);
                }
                let message = wide(&release(vault, &self.key, to, from, after));
                return Ok(Asked { holder: Holder::Treasury { floor, circuit: circuit.digest() }, message, lamports });
            }
            _ => return Err(Refused::Rule),
        };
        if !r.0.is_empty() {
            return Err(Refused::Shape);
        }
        Ok(Asked { holder, message: wide(&consent(vault, &self.key, to)), lamports: self.rest(paid)? })
    }

    /// All that is left of the account's lamports, of which `paid` left before.
    pub fn rest(&self, paid: u64) -> Result<u64, Refused> {
        self.lamports.checked_sub(paid).filter(|n| *n != 0).ok_or(Refused::Amount)
    }

    /// One leg of the account by a proof, in slot `now` of a vault that settled last in slot `settled`: the lamports `to` is paid, and where the account is then (Lean
    /// `Moves.leave`). `went` is what left it since the freeze. Data: its commitment after, the lamports it releases, the slot the proof is for. `check` are the
    /// words of a finished check. A leg may release nothing and only change the state.
    pub fn leaves(&self, vault: &Key, to: &Key, went: Went, settled: u64, now: u64, data: &[u8], check: &[u64]) -> Result<(u64, Went), Refused> {
        let mut r = Reader(data);
        let (after, lamports, at) = (r.dg()?, r.u64()?, r.u64()?);
        if self.by != PROVED || !r.0.is_empty() {
            return Err(Refused::Shape);
        }
        if at < settled || at > now || now - at > PROOF_AGE {
            return Err(Refused::State);
        }
        if went.shown != 0 {
            return Err(Refused::State);
        }
        let paid = went.less(lamports, self.lamports)?.paid;
        let slot = self.slot.checked_add(at - settled).ok_or(Refused::Amount)?;
        let nonce = self.nonce.wrapping_add(went.legs);
        if !proves(check, &self.vk, &exit_leg(vault, &self.key, &self.vk, to, &went.stands(&self.commitment), &after, lamports, nonce, slot)) {
            return Err(Refused::Signature);
        }
        Ok((lamports, Went { paid, legs: went.legs + 1, commitment: after, shown: 0 }))
    }
}

/// What a proof is of that takes the account at `key`, under `vk`, from the commitment `before` to `after`, out of the frozen `vault`, and has `to` paid `lamports` (Lean
/// `exitLeg`). It is a leg's statement ([`crate::claim_run::leg`]) whose transaction says who is paid, and whose instance is the vault.
#[allow(clippy::too_many_arguments)]
pub fn exit_leg(vault: &Key, key: &Dg, vk: &Dg, to: &Key, before: &Dg, after: &Dg, lamports: u64, nonce: u64, slot: u64) -> Dg {
    leg_named(&crate::escape_item::exit_tx(vault, key, to, false), vault, key, vk, before, after, lamports, nonce, slot)
}

/// The same of the leg that names the transaction `tx`: out of a vault that pays by receipts, a step says whether it is the last ([`crate::escape_item::exit_tx`]).
#[allow(clippy::too_many_arguments)]
pub fn leg_named(tx: &Dg, vault: &Key, key: &Dg, vk: &Dg, before: &Dg, after: &Dg, lamports: u64, nonce: u64, slot: u64) -> Dg {
    chain_from(ZERO, &[*tx, *key, *after, [lamports.wrapping_neg(), 0, 0, 0], *before, *vk, dg(vault), [1, nonce, slot, 0]])
}

/// What the holder of the account at `key` signs to have its lamports at `to` when `vault` is frozen: its four words with a one-time
/// key, and the 50 bytes of [`wide`] with an Ed25519 key. It is of fewer blocks than a leg, so is no leg's digest. For an account of a ledger
/// below, `vault` is that ledger's name ([`Instance::name`]), here and in [`release`]: the same key at the same address in another ledger has not signed.
pub fn consent(vault: &[u8; 32], key: &Dg, to: &[u8; 32]) -> Dg {
    chain_from(ZERO, &[dg(vault), *key, dg(to), [10, 0, 0, 0]])
}

/// What the owner of the treasury at `key` signs, by the 50 bytes of [`wide`], to have `to` paid what its count gains from `from` to `after`
/// when `vault` is frozen. The count only grows, so each is of one payment.
pub fn release(vault: &[u8; 32], key: &Dg, to: &[u8; 32], from: u64, after: u64) -> Dg {
    crate::escape_item::release(vault, key, to, from, after, false)
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use alloc::vec;
    use alloc::vec::Vec;

    /// The data that opens a state of one record at its place, with siblings of zero, and the state.
    fn state(by: u8, rec: [Dg; 6]) -> (Vec<u8>, [u8; 50]) {
        let mut v = chain_from(ZERO, &rec);
        v = crate::places::climb::<()>(crate::places::digit(&place(&rec[0]), 0), v, |_| Ok(ZERO)).unwrap();
        let a = chain_from(ZERO, &[v, [7; 4], [2, 3, 0, 0]]);
        let root = chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]]);
        let words = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], [ZERO; LEVELS].as_flattened()].concat();
        ([by].into_iter().chain(words.iter().flat_map(|w| w.to_le_bytes())).collect(), wide(&root))
    }

    /// Each kind of account by each kind of consent. The owner of a program with a floor cannot take what the program keeps.
    #[test]
    fn who_may_ask_for_what() {
        let sol = |tag| [[9, 1, 1, 1], [2; 4], [tag, 50, 0, 0], ZERO, ZERO, ZERO];
        let key = |tag, port| [[9, 1, 1, 1], [2; 4], [tag, 0, 0, 0], [3; 4], [4; 4], port];
        let read = |by, rec| {
            let (d, s) = state(by, rec);
            assert_eq!(d.len(), DATA);
            Escape::read(&s, 3, &mut Reader(&d)).map(|e| (e.lamports, e.key[0]))
        };
        for tag in 1..=3 {
            assert_eq!(read(SELF, sol(tag)), Ok((50, 9)));
            assert!([ONE_TIME, SIGNER, OWNER, RUNS, TREASURY, PROVED].iter().all(|by| read(*by, sol(tag)) == Err(Refused::Rule)));
        }
        for by in [ONE_TIME, SIGNER, OWNER, RUNS, TREASURY, PROVED] {
            assert_eq!(read(by, key(5, ZERO)), Err(if by == RUNS { Refused::Rule } else { Refused::Amount }));
            assert_eq!(read(by, key(5, [2, 60, 7, 8])), if by == RUNS { Err(Refused::Rule) } else { Ok((60, 9)) });
            assert_eq!(read(by, key(6, [1, 60, 0, 0])), if by == OWNER { Err(Refused::Rule) } else { Ok((60, 9)) });
        }
        assert_eq!(read(SELF, key(5, [1, 60, 0, 0])), Err(Refused::Rule));
        assert_eq!(read(SELF, sol(4)), Err(Refused::Rule));
        // Another number of deposits taken in is another state.
        let (d, s) = state(SELF, sol(1));
        assert_eq!(Escape::read(&s, 2, &mut Reader(&d)), Err(Refused::Account));
    }

    /// Lean `Takes.unmade`, `tooth_what_waits_is_no_other_keys`: what waits at a key's address is read as the account that would have been made of it, and only when all that the
    /// address is made of is shown.
    #[test]
    fn what_waits_is_read_as_the_account_it_would_be() {
        let plain = Unmade { vk: [2; 4], floor: None, commitment: [4; 4], number: 3 };
        let floored = Unmade { floor: Some([3; 4]), ..plain };
        let waits = |of: &Unmade| [of.address(), EMPTY_DATA, [1, 50, 0, 0], ZERO, ZERO, ZERO];
        let read = |by, rec: [Dg; 6], of: &[u8]| {
            let (d, s) = state(by, rec);
            Escape::unmade(&s, 3, &mut Reader(&[&d[..], of].concat()))
        };
        for (of, whole) in [(plain, OWNER), (floored, RUNS)] {
            for by in [ONE_TIME, SIGNER, TREASURY, whole] {
                let e = read(by, waits(&of), &of.bytes()).unwrap();
                assert_eq!(e, Escape { by, key: of.address(), vk: of.vk, commitment: of.commitment, lamports: 50, nonce: 0, slot: 4, bare: false });
            }
            // An owner has not the whole of what a floor keeps; a book's legs are of an account that is there; and it is not paid at its address by this.
            for by in [SELF, PROVED, OWNER + RUNS - whole] {
                assert_eq!(read(by, waits(&of), &of.bytes()), Err(Refused::Rule));
            }
        }
        let others = [Unmade { vk: [5; 4], ..plain }, floored, Unmade { commitment: [5; 4], ..plain }, Unmade { number: 4, ..plain }];
        for other in others {
            assert_eq!(read(SIGNER, waits(&plain), &other.bytes()), Err(Refused::Account));
        }
        // A floor of zeros is not no floor, and what is said beside no floor is not passed over.
        let (mut zeros, mut beside) = (plain.bytes(), floored.bytes());
        (zeros[0], beside[0]) = (1, 0);
        assert_eq!(read(SIGNER, waits(&plain), &zeros), Err(Refused::Account));
        assert_eq!(read(SIGNER, waits(&floored), &beside), Err(Refused::Shape));
        // The account was made; or something else than lamports is there.
        let [k, ..] = waits(&plain);
        let made = [k, plain.vk, [5, 0, 0, 0], ZERO, plain.commitment, [1, 50, 0, 0]];
        for rec in [made, [k, [8; 4], [1, 50, 0, 0], ZERO, ZERO, ZERO], [k, EMPTY_DATA, [2, 50, 7, 1], ZERO, ZERO, ZERO]] {
            assert_eq!(read(SIGNER, rec, &plain.bytes()), Err(Refused::Rule));
        }
        assert_eq!(read(SIGNER, [k, EMPTY_DATA, [1, 0, 0, 0], ZERO, ZERO, ZERO], &plain.bytes()), Err(Refused::Amount));
    }

    const PK: Key = [7; 32];
    const VAULT: Key = [8; 32];
    const TO: Key = [9; 32];

    /// Lean `Moves.below`: an account of an instance opens under the state the instance stands in, and what its holder signs names the instance.
    #[test]
    fn an_account_below_is_under_where_its_instance_stands() {
        let held = |n: u64| [[9, 1, 1, 1], signer_vk(&PK), [5, 0, 0, 0], ZERO, [4; 4], [1, n, 0, 0]];
        let ((below, settled), (later, moved)) = (state(SIGNER, held(60)), state(SIGNER, held(45)));
        let root = |s: &[u8; 50]| dg(&s[..32]);
        let record = |tag, port| [[5, 1, 1, 1], [2; 4], [tag, 0, 0, 0], ZERO, root(&settled), port];
        let (d, top) = state(0, record(6, [1, 100, 0, 0]));
        let inst = Instance::read(&top, 3, &mut Reader(&d[1..])).unwrap();
        assert_eq!(inst, Instance { key: [5, 1, 1, 1], commitment: root(&settled), port: 100 });
        // A Solana account is no instance, and a port that is closed holds nothing.
        let (d, s) = state(0, record(1, [1, 100, 0, 0]));
        assert_eq!(Instance::read(&s, 3, &mut Reader(&d[1..])), Err(Refused::Account));
        let (d, s) = state(0, record(5, [0, 100, 0, 0]));
        assert_eq!(Instance::read(&s, 3, &mut Reader(&d[1..])).map(|i| i.port), Ok(0));

        let (above, _) = state(0, record(6, [1, 100, 0, 0]));
        let open = |went: &Went, inbox: u64, opening: &[u8]| {
            let data = [&above[1..], &inbox.to_le_bytes()[..], opening].concat();
            let mut r = Reader(&data);
            let vaults = Way::of(&VAULT, &top, 3)?;
            assert_eq!(vaults.instance(&mut r), Ok(inst));
            let there = vaults.down(&inst, went, &mut r)?;
            assert_eq!(there.name, inst.name(&dg(&VAULT)));
            there.account(&mut r)
        };
        let e = open(&Went::default(), 3, &below).unwrap();
        assert_eq!((e.by, e.key, e.lamports), (SIGNER, [9, 1, 1, 1], 60));
        // Another count of entries is another state, and a proof of the account itself would be of the ledger below.
        assert_eq!(open(&Went::default(), 2, &below), Err(Refused::Account));
        assert_eq!(open(&Went::default(), 3, &[&[PROVED][..], &below[1..]].concat()), Err(Refused::Rule));
        // A Solana account opens there when it is lamports that were sent to its address, and not when it has the digest of one that came down or of a token account.
        let sol = |x, tag| {
            let (d, s) = state(SELF, [[9, 1, 1, 1], x, [tag, 50, 0, 0], ZERO, ZERO, ZERO]);
            assert_eq!(Escape::read(&s, 3, &mut Reader(&d)).map(|e| e.lamports), Ok(50));
            Way { state: s, inbox: 3, name: VAULT }.account(&mut Reader(&d)).map(|e| (e.by, e.lamports))
        };
        assert_eq!([sol(EMPTY_DATA, 1), sol([2; 4], 1), sol(EMPTY_DATA, 2)], [Ok((SELF, 50)), Err(Refused::Rule), Err(Refused::Rule)]);
        // Proofs moved the instance on since the freeze: it is where they left it, and not in the settled state any more.
        let went = Went { legs: 1, commitment: root(&moved), ..Went::default() };
        assert_eq!(open(&went, 3, &later).map(|e| e.lamports), Ok(45));
        assert_eq!((open(&went, 3, &below), open(&Went::default(), 3, &later)), (Err(Refused::Account), Err(Refused::Account)));

        // The holder signs for this instance of this vault, and by that for no other, nor for the vault's own ledger.
        let name = inst.name(&dg(&VAULT));
        let other = Instance { key: [6, 1, 1, 1], ..inst };
        assert!([VAULT, other.name(&dg(&VAULT)), inst.name(&dg(&TO))].iter().all(|n| *n != name));
        let asked = e.asks(&name, &TO, 0, &[]).unwrap();
        assert_eq!((asked.lamports, asked.message), (60, wide(&consent(&name, &e.key, &TO))));
        assert_ne!(asked.message, e.asks(&VAULT, &TO, 0, &[]).unwrap().message);
        assert!(asked.of(&e.vk, &PK));
    }

    fn account(by: u8, vk: Dg, state: u64) -> Escape {
        Escape { by, key: [9, 1, 1, 1], vk, commitment: cell(state), lamports: 60, nonce: 7, slot: 100, bare: false }
    }

    /// Lean `treasury`: an update of three lamports, `3 * 1 = w0`, `inp + w0 = out`, from the count that was settled and what was paid since.
    #[test]
    fn a_treasury_is_paid_by_its_updates() {
        let wire = |tag: u8, n: u64| [&[tag][..], &n.to_le_bytes()].concat();
        let mul = [vec![1], wire(3, 3), wire(3, 1), wire(2, 0)].concat();
        let add = [vec![0], wire(0, 0), wire(2, 0), wire(1, 0)].concat();
        let code = [&1u64.to_le_bytes()[..], &mul, &add].concat();
        let floor = [5; 50];
        let data = |count: u64, n: u64, wit: u64, out: u64| {
            let words = |l: &[u64]| l.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
            [&floor[..], &words(&[count, n]), &(code.len() as u16).to_le_bytes(), &code, &[1], &words(&[wit, out])].concat()
        };
        let e = account(TREASURY, vault_vk(&floor, &Circuit::read(&code).unwrap().digest(), &PK), 10);
        let no = |paid, d: &[u8]| e.asks(&VAULT, &TO, paid, d).err();
        let first = data(10, 3, 3, 13);
        let a = e.asks(&VAULT, &TO, 0, &first).unwrap();
        assert_eq!((a.lamports, a.message), (3, wide(&release(&VAULT, &e.key, &TO, 10, 13))));
        assert!(a.of(&e.vk, &PK) && !a.of(&e.vk, &TO));
        // The next one goes on from there, and the first is not taken again.
        let next = data(10, 3, 3, 16);
        assert_eq!(e.asks(&VAULT, &TO, 3, &next).unwrap().message, wide(&release(&VAULT, &e.key, &TO, 13, 16)));
        assert_eq!(no(3, &first), Some(Refused::Program));
        // More than the circuit releases, all at once, another count than the settled one, and what is not there any more.
        assert_eq!(no(0, &data(10, 4, 3, 14)), Some(Refused::Program));
        assert_eq!(no(0, &data(10, 60, 60, 70)), Some(Refused::Program));
        assert_eq!(no(0, &data(11, 3, 3, 14)), Some(Refused::Program));
        assert!(e.asks(&VAULT, &TO, 57, &data(10, 3, 3, 70)).is_ok());
        assert_eq!(no(58, &data(10, 3, 3, 71)), Some(Refused::Amount));
        assert_eq!(no(0, &[&first[..], &[0]].concat()), Some(Refused::Program));
        // Another circuit's or floor's treasury is another key's.
        let mut other = first.clone();
        other[0] ^= 1;
        assert!(!e.asks(&VAULT, &TO, 0, &other).unwrap().of(&e.vk, &PK));
        // The consent that empties an account without a floor is not one here.
        assert_eq!(account(OWNER, e.vk, 10).asks(&VAULT, &TO, 0, &[0; 100]).map(|a| a.of(&e.vk, &PK)), Ok(false));
    }

    /// Lean `runs`: the program is run on the settled state, and the account leaves whole or not at all.
    #[test]
    fn a_floored_program_runs_once_more() {
        // Asserts `5 <= r0`, and returns `r0 - 5`.
        let code = [&[4, 1][..], &5u64.to_le_bytes(), &[0, 0, 4, 0, 0, 1], &5u64.to_le_bytes()].concat();
        assert_eq!((canon(&code, 9), canon(&code, 4)), (Ok(4), Err(Refused::Program)));
        let circuit = [6; 50];
        let data = |state: u64| [&circuit[..], &state.to_le_bytes(), &code].concat();
        let vk = program_vk(&canon_digest(&code), &circuit, &PK);
        let (e, stuck) = (account(RUNS, vk, 9), account(RUNS, vk, 4));
        let d = data(9);
        let a = e.asks(&VAULT, &TO, 0, &d).unwrap();
        assert_eq!((a.lamports, a.message), (60, wide(&consent(&VAULT, &e.key, &TO))));
        assert!(a.of(&vk, &PK) && !a.of(&vk, &TO));
        assert_eq!(e.asks(&VAULT, &TO, 0, &data(8)).err(), Some(Refused::Program));
        assert_eq!(stuck.asks(&VAULT, &TO, 0, &data(4)).err(), Some(Refused::Program));
        // What is left when something left before, and nothing is not left.
        assert_eq!(e.asks(&VAULT, &TO, 20, &d).map(|a| a.lamports), Ok(40));
        assert_eq!(e.asks(&VAULT, &TO, 60, &d).err(), Some(Refused::Amount));
    }

    /// The words of a check that is `phase`, under the key `key`, of a book whose state before the run is `statement`.
    fn check(key: &Key, phase: u64, statement: &Dg) -> Vec<u64> {
        use crate::semvm::machine::{CHECK_MAGIC, STATEMENT_WORDS, c};
        let mut w = vec![0; c::LEN + STATEMENT_WORDS];
        w[c::MAGIC] = CHECK_MAGIC;
        w[c::KEY..c::PHASE].copy_from_slice(&dg(key));
        w[c::PHASE] = phase;
        w[c::LEN + 4..c::LEN + 8].copy_from_slice(statement);
        w
    }

    /// Lean `Moves.leave`: a leg that only changes the state, one that pays, and what is left. Each part of the statement is in the way of another's proof.
    #[test]
    fn a_book_goes_on_by_its_proofs() {
        use crate::claim_run::book_vk;
        use crate::semvm::machine::{DONE, PROGRAM};
        let book = [6; 32];
        let e = account(PROVED, book_vk(&book), 10);
        let (settled, now) = (1_000, 5_000);
        let data = |after: &Dg, n: u64, at: u64| [&crate::ledger_run::bytes(after)[..], &n.to_le_bytes(), &at.to_le_bytes()].concat();
        let leg = |before: &Dg, after: &Dg, n: u64, nonce: u64, slot: u64| exit_leg(&VAULT, &e.key, &e.vk, &TO, before, after, n, nonce, slot);
        // Accounts below it were paid 5: it stands where it stood, and its proofs do not go on from there.
        let paid_below = Went { shown: 1, ..Went::default().less(5, 60).unwrap() };
        assert_eq!((paid_below.stands(&e.commitment), paid_below.less(56, 60)), (e.commitment, Err(Refused::Amount)));
        let (a, b, d) = ([1, 2, 3, 4], [5, 6, 7, 8], [9; 4]);

        // The proof is for slot 4,000 of Solana, 3,000 past the last settlement: the ledger's is then 3,100.
        let first = check(&book, DONE, &leg(&e.commitment, &a, 0, 7, 3_100));
        let one = e.leaves(&VAULT, &TO, Went::default(), settled, now, &data(&a, 0, 4_000), &first).unwrap();
        assert_eq!(e.leaves(&VAULT, &TO, paid_below, settled, now, &data(&a, 0, 4_000), &first), Err(Refused::State));
        assert_eq!(one, (0, Went { paid: 0, legs: 1, commitment: a, shown: 0 }));
        let second = check(&book, DONE, &leg(&a, &b, 45, 8, 3_100));
        let two = e.leaves(&VAULT, &TO, one.1, settled, now, &data(&b, 45, 4_000), &second).unwrap();
        assert_eq!(two, (45, Went { paid: 45, legs: 2, commitment: b, shown: 0 }));
        assert_eq!(Went::read(&two.1.bytes()), two.1);
        let third = |n| check(&book, DONE, &leg(&b, &d, n, 9, 3_100));
        assert_eq!(e.leaves(&VAULT, &TO, two.1, settled, now, &data(&d, 15, 4_000), &third(15)).unwrap().1.paid, 60);
        assert_eq!(e.leaves(&VAULT, &TO, two.1, settled, now, &data(&d, 16, 4_000), &third(16)), Err(Refused::Amount));

        let no = |vault: &Key, to: &Key, went, data: &[u8], check: &[u64]| e.leaves(vault, to, went, settled, now, data, check).unwrap_err();
        let paid = data(&b, 45, 4_000);
        // Shown again, to another, out of another vault, for another amount, state or slot.
        assert_eq!(no(&VAULT, &TO, one.1, &data(&a, 0, 4_000), &first), Refused::Signature);
        assert_eq!(no(&VAULT, &TO, two.1, &paid, &second), Refused::Amount);
        assert_eq!(no(&VAULT, &PK, one.1, &paid, &second), Refused::Signature);
        assert_eq!(no(&TO, &TO, one.1, &paid, &second), Refused::Signature);
        assert_eq!(no(&VAULT, &TO, one.1, &data(&b, 46, 4_000), &second), Refused::Signature);
        assert_eq!(no(&VAULT, &TO, one.1, &data(&d, 45, 4_000), &second), Refused::Signature);
        assert_eq!(no(&VAULT, &TO, one.1, &data(&b, 45, 4_001), &second), Refused::Signature);
        // A check that is not finished, and one of another book.
        assert_eq!(no(&VAULT, &TO, one.1, &paid, &check(&book, PROGRAM, &leg(&a, &b, 45, 8, 3_100))), Refused::Signature);
        assert_eq!(no(&VAULT, &TO, one.1, &paid, &check(&[5; 32], DONE, &leg(&a, &b, 45, 8, 3_100))), Refused::Signature);
        assert_eq!(no(&VAULT, &TO, one.1, &paid, &second[..20]), Refused::Signature);
        // A slot before the last settlement, one to come, and one long past.
        for at in [settled - 1, now + 1] {
            assert_eq!(no(&VAULT, &TO, one.1, &data(&b, 45, at), &second), Refused::State);
        }
        assert_eq!(e.leaves(&VAULT, &TO, one.1, settled, 4_001 + PROOF_AGE, &paid, &second), Err(Refused::State));
        assert!(e.leaves(&VAULT, &TO, one.1, settled, 4_000 + PROOF_AGE, &paid, &second).is_ok());
    }
}
