// SPDX-License-Identifier: AGPL-3.0-or-later
//! A transaction that moves bearer rights ([`super::rights`]), and a proof of its claims.
//!
//! The program is Lean's `PanZk.Zkvm.SolanaSquared.Book.rightsBook`. A cell's leg moves nothing and nobody signs for it; what makes it good is the rest of its transaction. So the transaction says what its rights
//! do: its salt is the digest of a *record*, of each owner and the changes of its cells. Whoever signs its leg, or proves it as a program that states the transaction ([`super::closing::Place`]), speaks for the record.
//! And the transaction ends with one account that is the same for all ([`home`]), whose leg only this program shows, and only when every change of the record is made: each owner is there once, each cell is that of its
//! home, kind and owner and within its bounds, and the changes of each right sum to zero. A program that pays for rights that come back looks for that account at the end of its transaction, and for its own
//! changes in the record.
//!
//! The proof hides nothing: whoever makes the batch has what is in it.

use std::sync::OnceLock;

use super::claims::Claim;
use super::closing::ProvenKey;
use super::last_wire::{LastOpening, LastWireProof};
use super::{Account, Auth, Batch, FUEL, Keys, Moves, OwingPort, Root, Signature, StepError, StepLeg, StepRightsBook, Transaction, ZERO, chain, h, home_of, tx_of};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};

/// The most owners and cells of a proof: every proof is padded to as many.
pub const OWNERS: usize = 4;
pub const CELLS: usize = 32;

/// The last of the shapes of a program that knows of rights (Lean `rightsMark`). It is no descriptor's name. No other program is an owner in a proof here.
pub const MARK: Root = [27, 0, 0, 0];
/// The key of the account that a transaction of rights ends with (Lean `rightsKeyOf`). It is nobody's.
pub const HOME_VK: Root = [28, 0, 0, 0];

/// The address of that account (Lean `rightsHome`).
pub fn home() -> Root {
    home_of(&HOME_VK, None, &ZERO, 0)
}

/// Words of the head, of an owner's and of a cell's record (Lean `rTxAt` and on, `ownAt`, `rowAt`).
const HEAD: usize = 24;
const OWNER: usize = 32;
const CELL: usize = 12;

/// The digest of the changes that the account `owner` has in `rights`, in their order (Lean `rightsOf`).
pub fn digest_of(rights: &StepRightsBook, owner: &Root) -> Root {
    let of = rights.0.iter().filter(|(c, _)| c.owner == *owner);
    chain(&of.flat_map(|(c, n)| [c.home, [c.kind, *n as u64, 0, 0]]).collect::<Vec<_>>())
}

/// A transaction of rights. Its owners' legs are the first `programs`, of accounts whose keys are programs, and then of those who sign.
#[derive(Clone, Debug)]
pub struct RightsTx {
    /// Of the maker's choice, so that no two transactions are one.
    number: u64,
    programs: usize,
    owners: Vec<StepLeg>,
    rights: StepRightsBook,
    fee: u64,
}

impl RightsTx {
    /// Put the owners and the changes in the order that the program takes. An owner may have no change. No two owners of a kind have addresses that begin with one word.
    pub fn new(number: u64, mut programs: Vec<StepLeg>, mut signers: Vec<StepLeg>, mut rights: StepRightsBook, fee: u64) -> Result<Self, StepError> {
        rights.conserved()?;
        rights.0.sort_by_key(|(c, _)| (c.home, c.kind));
        let shape = StepError::Shape("owners or changes that a transaction of rights cannot have");
        for l in [&mut programs, &mut signers] {
            l.sort_by_key(|g| g.key[0]);
            if l.first().is_some_and(|g| g.key[0] == 0) || l.windows(2).any(|w| w[0].key[0] == w[1].key[0]) {
                return Err(shape);
            }
        }
        let first = programs.len();
        let owners: Vec<_> = programs.into_iter().chain(signers).map(|g| StepLeg { auth: Auth::Claimed, ..g }).collect();
        let once = |c: &OwingPort| owners.iter().filter(|g| g.key == c.owner).count() == 1;
        if owners.is_empty() || owners.len() > OWNERS || rights.0.is_empty() || rights.0.len() > CELLS || !rights.0.iter().all(|(c, _)| once(c)) {
            return Err(shape);
        }
        Ok(Self { number, programs: first, owners, rights, fee })
    }

    /// The record's digest, which is the transaction's salt (Lean `saltBlocks`).
    pub fn salt(&self) -> Root {
        let pairs = self.owners.iter().flat_map(|g| [g.key, digest_of(&self.rights, &g.key)]);
        chain(&[[26, self.number, 0, 0]].into_iter().chain(pairs).collect::<Vec<_>>())
    }

    /// The accounts, in the order of their legs: the owners, the cells, and [`home`].
    pub fn names(&self) -> Vec<Root> {
        self.owners.iter().map(|g| g.key).chain(self.rights.keys()).chain([home()]).collect()
    }

    /// The transaction's digest, which an owner's leg names.
    pub fn digest(&self) -> Root {
        tx_of(&self.salt(), &[], self.names().into_iter())
    }

    pub fn number(&self) -> u64 { self.number }

    pub fn rights(&self) -> &StepRightsBook {
        &self.rights
    }

    /// Append it to a batch, with what it needs before it: the keys of its cells and of [`home`], and those accounts. It leaves as many claims as it has [`Self::names`], in their order, after those there were.
    pub fn append(&self, batch: &mut Batch) -> Result<(), StepError> {
        batch.try_append(|b| {
            if !b.ledger.is_registered(&HOME_VK) {
                b.register(HOME_VK)?;
            }
            if b.ledger.get(&home()).and_then(Account::as_vk).is_none() {
                b.create(HOME_VK, None, ZERO, 0)?;
            }
            let base = Transaction { salt: self.salt(), legs: self.owners.clone(), fee: self.fee, ..Transaction::default() };
            let (mut t, _) = b.prepare_rights(&base, &self.rights)?;
            t.legs.push(StepLeg { key: home(), commitment: ZERO, moves: Moves::default(), auth: Auth::Claimed });
            b.transaction(&t)
        })
    }
}

/// A program's key as the proof reads it: the digest of its shapes before [`MARK`], and its terms. Without the mark no digest will do.
fn marked(key: &ProvenKey) -> Option<(Root, Root)> {
    let (last, shapes) = key.shapes.split_last()?;
    Some((if *last == MARK { chain(shapes) } else { ZERO }, key.terms))
}

/// A signer's signature of its leg, which names the slot `until`, the batch's or a later one.
#[derive(Clone, Debug)]
pub struct Signed {
    pub by: Signature,
    pub until: u64,
}

/// What an owner that signs, signs: the digest of its claim, which names the slot `until` in place of the batch's.
pub fn said(inst: &Root, leg: &Claim, until: u64) -> Option<Root> {
    let mut leg = leg.clone();
    let Claim::Leg { slot, .. } = &mut leg else { return None };
    *slot = until;
    leg.digest(inst)
}

/// A single position uses the original compact encoding. Full sets
/// and hall transfers name the exact signed cells in ledger order.
#[derive(Clone, Debug)]
pub enum Changes {
    Single { kind: u64, units: i64 },
    Cells(StepRightsBook),
}

/// A marked account and one holder plus the signed rights book.
/// The proof of the issuer travels with the batch. The prover reconstructs
/// the rights proof at its actual position among the remaining claims.
#[derive(Clone, Debug)]
pub struct Issue {
    pub program: super::closing::ProgramCall,
    pub number: u64,
    pub changes: Changes,
    pub signed: Signed,
}

impl Issue {
    pub fn count(&self) -> usize {
        3 + match &self.changes { Changes::Single { .. } => 2, Changes::Cells(c) => c.0.len() }
    }

    pub fn checked(&self, inst: &Root, claims: &[Claim]) -> Result<(RightsTx, ProvenKey), String> {
        if claims.len() != self.count() || !(5..=CELLS+3).contains(&claims.len()) {
            return Err("wrong claim count for signed rights".into());
        }
        let (issuer, holder) = (&claims[0], &claims[1]);
        let owner = |c: &Claim| match *c {
            Claim::Leg { key, commitment, moves, .. } => Ok(StepLeg { key, commitment, moves, auth: Auth::Claimed }),
            _ => Err("expected an owner leg"),
        };
        let (program, bound) = self.program.registration(inst, issuer)?;
        if !bound || program.shapes.last() != Some(&MARK) { return Err("unmarked issuer".into()); }
        let (left, right) = (owner(issuer)?, owner(holder)?);
        let cells = match &self.changes {
            Changes::Single { kind, units } => {
                let mut cells = StepRightsBook::default();
                cells.issue(left.key, *kind, right.key, *units).map_err(|e| format!("{e:?}"))?;
                cells
            }
            Changes::Cells(book) => book.clone(),
        };
        let fee = u64::try_from(-i128::from(left.moves.lamports) - i128::from(right.moves.lamports)).map_err(|_| "invalid fee")?;
        let t = RightsTx::new(self.number, vec![left], vec![right], cells, fee).map_err(|e| format!("{e:?}"))?;
        if let Changes::Cells(book) = &self.changes {
            if t.rights().0 != book.0 { return Err("noncanonical order of rights".into()); }
        }
        if !matches!(holder, Claim::Leg { nonce, tx, .. } if *nonce == self.signed.by.nonce && *tx == t.digest()) {
            return Err("wrong rights nonce or transaction".into());
        }
        let exec = run(inst, &ZERO, &t, claims, &[&program], std::slice::from_ref(&self.signed)).map_err(|e| format!("signed rights: {e:?}"))?;
        if !SemTileCounts::of(&exec).fits(room()) { return Err("issue exceeds the signed rights room".into()); }
        Ok((t, program))
    }
}

/// The program, as Lean emits it.
pub fn rights_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_rights.semstate")).expect("the emitted book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 5 }));
        b
    })
}

/// The run's heap: its head, the owners' records, the cells', and the signatures. `claims` are those that [`RightsTx::append`] left.
fn arena(prior: &Root, t: &RightsTx, claims: &[Claim], programs: &[&ProvenKey], signed: &[Signed]) -> Option<Vec<u64>> {
    let (n, m) = (t.owners.len(), t.rights.0.len());
    if claims.len() != n + m + 1 || programs.len() != t.programs || signed.len() != n - t.programs {
        return None;
    }
    let Claim::Leg { tx, slot, .. } = &claims[0] else { return None };
    let Claim::Leg { nonce: count, .. } = &claims[n + m] else { return None };
    let first_cell = HEAD + OWNER * n;
    let roots = first_cell + CELL * m;
    let at = |word: usize| word as u64 / 2;
    // Nothing leaves by such a transaction, so what is owed of its exits is zero.
    let mut a = [&tx[..], &[at(first_cell), m as u64, at(HEAD), n as u64, *slot, t.number, *count, 0], &ZERO, prior, &t.salt()].concat();
    let mut tail = Vec::new();
    for (i, c) in claims[..n].iter().enumerate() {
        let Claim::Leg { key, commitment, moves, before, vk, nonce, .. } = c else { return None };
        a.extend_from_slice([*key, *commitment, *before, *vk].as_flattened());
        a.extend_from_slice(&moves.words()[..3]);
        a.push(*nonce);
        if let Some(k) = programs.get(i) {
            let (shapes, terms) = marked(k)?;
            a.extend([0; 4]);
            a.extend_from_slice([shapes, terms].as_flattened());
        } else {
            let s = &signed[i - t.programs];
            let shown = at(roots + tail.len());
            tail.extend_from_slice(s.by.shown.as_flattened());
            let path = at(roots + tail.len());
            tail.extend_from_slice(s.by.path.as_flattened());
            a.extend([1, s.by.salt, shown, path, s.until, 0, 0, 0, 0, 0, 0, 0]);
        }
    }
    for ((c, _), claim) in t.rights.0.iter().zip(&claims[n..]) {
        let Claim::Leg { commitment, before, nonce, .. } = claim else { return None };
        let who = t.owners.iter().position(|g| g.key == c.owner)?;
        a.extend(c.home);
        a.extend([c.kind, before[0], commitment[0], *nonce, who as u64, 0, 0, 0]);
    }
    a.extend(tail);
    Some(a)
}

fn execute(inst: &Root, pre: &Root, arena: Vec<u64>) -> Result<SemExecution, StepError> {
    let exec = rights_book().execute_with_args(0, 0, 0, inst, FUEL, *pre, arena)?;
    if exec.statement.outcome == SemOutcome::Ok { Ok(exec) } else { Err(StepError::Refused) }
}

/// Run the program on the transaction `t` of a batch of the ledger `inst`, which left `claims`, after claims that chain to `prior`. `programs` are the keys of its programs, whose legs are shown by proofs of their own, and
/// `signed` the signatures of its signers, both in the order of the legs.
pub fn run(inst: &Root, prior: &Root, t: &RightsTx, claims: &[Claim], programs: &[&ProvenKey], signed: &[Signed]) -> Result<SemExecution, StepError> {
    let shape = StepError::Shape("claims that are not those of this transaction of rights");
    let heap = arena(prior, t, claims, programs, signed).ok_or(shape)?;
    let digests = claims.iter().map(|c| c.digest(inst)).collect::<Option<Vec<_>>>().ok_or(StepError::Shape("a claim without a digest"))?;
    let pre = digests[..t.programs].iter().fold(*prior, |a, y| h(a, *y));
    let exec = execute(inst, &pre, heap)?;
    if exec.statement.settled_root != digests[t.programs..].iter().fold(pre, |a, y| h(a, *y)) {
        return Err(StepError::Shape("other claims than the program makes"));
    }
    Ok(exec)
}

/// The counts that every proof is padded to: those of [`OWNERS`] owners who all sign, and [`CELLS`] cells.
pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| SemTileCounts::of(&full().expect("rights that their owners signed for")))
}

fn full() -> Result<SemExecution, StepError> {
    let (keys, inst) = (Keys::sizing(), [1; 4]);
    let owner = |i: usize| [i as u64 + 1, 7, 0, 0];
    let mut rights = StepRightsBook::default();
    for kind in 0..CELLS / 2 {
        rights.issue(owner(0), kind as u64, owner(1 + kind % (OWNERS - 1)), 1)?;
    }
    let signers = (0..OWNERS).map(|i| StepLeg { key: owner(i), commitment: ZERO, moves: Moves::default(), auth: Auth::Claimed }).collect();
    let t = RightsTx::new(0, vec![], signers, rights, 0)?;
    let tx = t.digest();
    let leg = |key, vk, before, commitment, nonce| Claim::Leg { tx, key, commitment, moves: Moves::default(), before, vk, nonce, slot: 0 };
    let word = |c: &OwingPort, n: i64| [n as u64, c.owner[1], c.owner[2], c.owner[3]];
    let legs = (0..OWNERS).map(|i| leg(owner(i), keys.vk(), ZERO, ZERO, i as u64));
    let cells = t.rights.0.iter().map(|(c, n)| leg(c.key(), c.vk(), word(c, 0), word(c, *n), 0));
    let claims: Vec<_> = legs.chain(cells).chain([leg(home(), HOME_VK, ZERO, ZERO, 0)]).collect();
    let sign = |(i, c): (usize, &Claim)| Some(Signed { by: keys.sign(i as u64, &said(&inst, c, 0)?)?, until: 0 });
    let signed = claims[..OWNERS].iter().enumerate().map(sign).collect::<Option<Vec<_>>>().ok_or(StepError::Shape("a key for each owner"))?;
    run(&inst, &ZERO, &t, &claims, &[], &signed)
}

/// [`run`], proved for the one verifier.
pub fn prove(inst: &Root, prior: &Root, t: &RightsTx, claims: &[Claim], programs: &[&ProvenKey], signed: &[Signed], entropy: [u8; 32]) -> Result<LastWireProof, StepError> {
    Ok(LastWireProof::of(rights_book(), run(inst, prior, t, claims, programs, signed)?, LastOpening::ROOM, room(), entropy)?)
}

/// What Lean reads of the shape of these proofs, `(name, text)`: the same of every one.
pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    Ok(LastWireProof::of(rights_book(), full()?, LastOpening::ROOM, room(), [0; 32])?.files()?)
}

#[cfg(test)]
#[path = "rights_proof_tests.rs"]
mod tests;
