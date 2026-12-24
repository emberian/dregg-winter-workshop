// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch and the proofs of what it claims, as one proof.
//!
//! The program is Lean's `PanZk.Zkvm.SolanaSquared.Closing.closingBook`. Its run verifies the transparent proof of a batch, or of a fold of
//! batches ([`super::fold`]), and beside it a proof of each claim that is shown so; its statement is the span's with the digest of the claims that are
//! left. With none, whoever checks a [`ClosingZk`] holds nothing else: no proof of a market's orders, no bundle.
//!
//! What is shown so is a leg of an account whose key is a [`ProvenKey`]: it names the shapes of proofs of one program (the names of their
//! [`Descriptor`]s), and a leg is good when one of those proofs says that the program's run on the key's terms goes from the account's commitment before
//! to the one after, and gains what the leg moves. Any program with the statement of a venue's book will do ([`crate::solana_squared::fission`]): four words
//! of terms, and the account's gain in lamports and in its asset as the second and third output. This program does not name it.
//!
//! And the legs of who traded with a market: they signed orders ([`super::orders`]), and a proof of their legs is taken with the market's when both name the same orders, paid
//! the same.
//!
//! And the leg of a ledger inside this one ([`super::child`]): what shows it is a proof under this proof's own keys of what that ledger did, a batch's, a fold's or another closing's, which leaves
//! nothing to be claimed. So one proof is of a ledger and of all that is inside it, at any depth, and L1 checks that one (Lean `SolanaSquaredClosingTree.runs_settle`).
//!
//! **Who sees what.** The proofs taken here hide nothing. Whoever makes this proof has them whole, with what their makers wrote in them; so a leg
//! that is to stay hidden from the maker of the batch is none of these, and is left. Whoever receives a [`ClosingZk`] sees its statement.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};

use super::claims::Claim;
use dsig_solana_wire::claim_run::child::lands;
use dsig_solana_wire::ledger_run::{Crossing, owe};

use super::child::Settles;
use super::fold::{CLOSING_KEY, Child, FOLD_OPENING, Flows, Keys, ORDERS_KEY, ROOMS, fold_room};
use super::l1::{L1Proof, Opening1, Programs, shape_files_of_run};
use super::last_wire::LastWireProof;
use super::{FUEL, LIMIT, Root, StepError, ZERO, batch_statement, chain, h};
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemTileCounts, SemVmError, SemVmProgram, SemVmZkProof, StateAbi};
use crate::verifier_machine::Descriptor;

/// The regions of the program that the heap names (Lean `entryId`, `leftId`, `provedId`, `doneId`, `tradedId`, `belowId`).
const ENTRY: u64 = 9;
const LEFT: u64 = 13;
const PROVED: u64 = 14;
const DONE: u64 = 15;
const TRADED: u64 = 16;
const BELOW: u64 = 17;

/// The room of L1 whose proofs are a closing's with its keys in the program ([`ClosingBook::prove_l1`]): a *root*, over one batch or over a fold or closing of any number.
pub const ROOT: &str = "closing";
/// The file of its key beside its verifier, for a network of `Everyday80` ([`ClosingBook::root_key`]).
pub const KEY_FILE: &str = "key.words";
pub(super) const ROOT_BOOK: &str = "solana_squared_closing_root.semstate";

/// The market whose proofs' shape Lean emits ([`crate::solana_squared::fission_child`]), and the proofs of orders: directories beside those of the rooms.
pub const MARKET: &str = "cpmm";
pub const ORDERS: &str = "orders";
/// The proofs of closings, as another proof takes them in: a directory beside those.
pub const SHAPE: &str = "closing";

/// The counts that a closing's proof is padded to: what checks the proofs is as much as a fold has ([`fold_room`]), which is of two folds or closings, or of four proofs of batches, orders and
/// markets. With it go a hundred claims, and 64 entries and as many exits of ledgers inside. The table has `2^32` bits.
pub fn room() -> SemTileCounts {
    let mut room = fold_room();
    let most = |x: &mut usize, n: usize| *x = n.max(*x);
    most(&mut room.activations[0], 4);
    most(&mut room.activations[4], 64);
    most(&mut room.activations[7], 4_096);
    most(&mut room.activations[8], 12);
    room.activations.truncate(9);
    room.activations.extend([1, 1_024, 64, 64, 96, 3, 1, 1, 3]);
    room
}

/// How many times the digest of a [`ProvenKey`] ends in its last block: the levels of a tree of one-time keys (Lean `keyDepth`).
const TAIL: usize = 10;

/// The key of an account whose legs are shown by proofs (Lean `provenKey`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenKey {
    /// The names of the shapes that a proof may be of ([`Descriptor::digest`]): the program's proofs in each of its rooms.
    pub shapes: Vec<Root>,
    /// The program's four public arguments.
    pub terms: Root,
    /// The asset that its third output is of.
    pub asset: u64,
}

impl ProvenKey {
    /// The key. Nobody signs under it, whatever its shapes are (Lean `provenKey_is_not_one`).
    pub fn vk(&self) -> Root {
        let blocks = [chain(&self.shapes), self.terms].into_iter().chain([[19, 0, 0, 0]; TAIL]);
        blocks.fold([18, self.asset, 0, 0], h)
    }
}

/// A proof that shows a leg of an account under a [`ProvenKey`].
#[derive(Clone, Debug)]
pub struct ProvenLeg {
    pub key: ProvenKey,
    /// The proof's shape, one of the key's.
    pub shape: Descriptor,
    pub proof: LastWireProof,
}

/// The proof that shows the legs of a transaction's orders on a market ([`super::orders::prove`]).
#[derive(Clone, Debug)]
pub struct OrdersLegs {
    pub shape: Descriptor,
    pub proof: LastWireProof,
}

/// What shows the leg of a ledger inside: what the transaction that settles it is made of, the program that its account's key names ([`super::child::Code::program`]), and the proof of what it did.
#[derive(Clone, Debug)]
pub struct BelowLeg {
    pub settles: Settles,
    pub program: Root,
    pub span: Child,
}

/// What becomes of the next claims of a batch, in their order.
#[derive(Clone, Copy, Debug)]
pub enum Shown<'a> {
    /// One stays a claim, for whoever checks the proof.
    Left,
    /// The proof shows a leg.
    Proven(&'a Claim, &'a ProvenLeg),
    /// The first proof shows as many claims as it has orders, and the second the market's leg, which is the claim after them.
    Traded(&'a OrdersLegs, &'a Claim, &'a ProvenLeg),
    /// The proof of what a ledger inside did shows its account's leg.
    Below(&'a Claim, &'a BelowLeg),
}

/// The program: with its keys' digest in its statement ([`closing_book`]), or a *root*, which has them in the program ([`ClosingBook::root`]) and states what a span's proof does, word for
/// word but for where its run starts. So L1 settles by it as it settles a span.
pub struct ClosingBook {
    program: SemVmProgram,
    fixed: Option<Root>,
}

/// A batch, or a span of them, proved with the proofs of its claims.
#[derive(Clone, Debug)]
pub struct ClosingZk {
    /// The ledger's root after it.
    pub post: Root,
    pub acts: u64,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

/// The program, as Lean emits it.
pub fn closing_book() -> &'static ClosingBook {
    static BOOK: OnceLock<ClosingBook> = OnceLock::new();
    BOOK.get_or_init(|| {
        let program = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../artifacts/sem_vm/solana_squared_closing.semstate")).expect("the emitted book loads");
        assert_eq!(program.state_abi(), Some(StateAbi { nargs: 8, nouts: 13 }));
        ClosingBook { program, fixed: None }
    })
}

/// The descriptor that Lean emitted for the shape `name`, in the directory of all (`artifacts/sem_vm/verifier`).
pub fn descriptor(dir: &std::path::Path, name: &str) -> Result<Descriptor, String> {
    let path = dir.join(name).join("verifier.desc");
    let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/verifier)", path.display()))?;
    Descriptor::from_bytes(&bytes).map_err(|e| format!("{}: {e:?}", path.display()))
}

/// Append `words` at an even cell of `heap`, where a digest or a proof's part may start, and return the cell.
fn put(heap: &mut Vec<u64>, words: impl IntoIterator<Item = u64>) -> u64 {
    heap.resize(heap.len().next_multiple_of(4), 0);
    let at = heap.len() as u64 / 2;
    heap.extend(words);
    at
}

/// A proof's part of the heap, and the record that a lane takes it in by (Lean `takenM`): where the part is, the number of its shape's name among `names`, and where those are.
fn taken(heap: &mut Vec<u64>, shape: &Descriptor, proof: &LastWireProof, names: &[Root]) -> Result<[u64; 4], StepError> {
    let part = shape.main_block(&proof.streams()?)?;
    let base = put(heap, part);
    let at = put(heap, names.iter().flatten().copied());
    let name = shape.digest();
    let place = names.iter().position(|n| *n == name).unwrap_or(names.len());
    Ok([base, place as u64, at, names.len() as u64])
}

/// The record of the leg of a ledger inside (Lean `belowProg`); `keys` is the cell of the names of the keys and how many they are.
fn below(heap: &mut Vec<u64>, keys: &Keys, names: [u64; 2], claim: &Claim, by: &BelowLeg) -> Result<Vec<u64>, StepError> {
    let Claim::Leg { nonce, slot, .. } = claim else {
        return Err(StepError::Shape("a claim that is no ledger's"));
    };
    let descriptor = keys.get(by.span.key).ok_or(StepError::Shape("a proof of no key"))?;
    let part = descriptor.main_block(&by.span.proof.streams()?)?;
    let base = put(heap, part);
    let s = &by.settles;
    let place = |k: &Root| s.touched.iter().position(|t| t == k).ok_or(StepError::Shape("an account that the transaction does not touch"));
    let home = s.exits.iter().find(|x| lands(x)).map_or(Ok(0), |x| place(&x.to))?;
    let touched = put(heap, s.touched.iter().flatten().copied());
    let blocks = |kind, x: &Crossing| x.blocks(kind).concat();
    let deposits = put(heap, s.deposits.iter().flat_map(|x| blocks(1, x)));
    // Each exit with what is owed after it, of those that go on up.
    let mut owed = ZERO;
    let mut exits: Vec<Vec<u64>> = s.exits.iter().rev().map(|x| {
        let r = [&blocks(2, x)[..], &owed].concat();
        if !lands(x) {
            owed = owe(x, &owed);
        }
        r
    }).collect();
    exits.reverse();
    let exits = put(heap, exits.concat());
    let len = |n: usize| n as u64;
    Ok([
        &[base, by.span.key as u64, names[0], names[1]][..],
        &by.program,
        &s.key,
        &[s.number, *nonce, *slot, len(place(&s.key)?)],
        &[touched, len(s.touched.len()), len(home), 0],
        &[deposits, len(s.deposits.len()), exits, len(s.exits.len())],
        &owed,
    ]
    .concat())
}

/// The record of a leg that a proof shows (Lean `legM`).
fn leg(heap: &mut Vec<u64>, claim: &Claim, by: &ProvenLeg) -> Result<Vec<u64>, StepError> {
    let Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. } = claim else {
        return Err(StepError::Shape("a claim that no program's proof shows"));
    };
    let [lamports, asset, amount, _] = moves.words();
    let said = [&tx[..], key, commitment, &[lamports, asset, amount, 0], before, &[*nonce, *slot, 0, 0], &chain(&by.key.shapes), &by.key.terms].concat();
    Ok([&said[..], &taken(heap, &by.shape, &by.proof, &by.key.shapes)?].concat())
}

/// A small batch that leaves no claim, and its instance: any does for a shape.
fn any_batch() -> Result<(Root, Child), StepError> {
    let batch = super::fold::room(ROOMS[0]).ok_or(StepError::Shape("no room of a fold"))?.full()?;
    let inst = *batch.instance();
    Ok((inst, batch.prove_child(ROOMS[0], [1; 32])?.0))
}

impl ClosingBook {
    /// The root that Lean emitted for `keys` (`artifacts/sem_vm/solana_squared_closing_root.semstate`). Under other keys a run of it is refused. Proofs refer to their program, so it is
    /// kept until the process ends.
    pub fn read_root(sem_vm: &std::path::Path, keys: &Keys) -> Result<&'static Self, String> {
        let path = sem_vm.join(ROOT_BOOK);
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/solana-squared-closing-root)", path.display()))?;
        let program = SemVmProgram::from_lean_state_book_bytes(&bytes).map_err(|e| format!("{e:?}"))?;
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts: 13 }) {
            return Err(format!("{}: not a closing with its keys", path.display()));
        }
        Ok(Box::leak(Box::new(ClosingBook { program, fixed: Some(keys.digest()) })))
    }

    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// The public arguments of a run for the instance `inst` under `keys`.
    fn args(&self, inst: &Root, keys: &Root) -> Vec<u64> {
        if self.fixed.is_some() { inst.to_vec() } else { [*inst, *keys].concat() }
    }

    /// The run's heap (Lean `closingProg`): the batch's proof and the number of its key; the claims' records; and in cell 4 the keys. A record is its lane's number and what that lane reads.
    fn arena(&self, keys: &Keys, batch: &Child, shown: &[Shown<'_>]) -> Result<Vec<u64>, StepError> {
        let mut heap = vec![0; 12];
        let all = keys.names();
        let first = put(&mut heap, all.iter().flatten().copied());
        let names = [first, all.len() as u64];
        heap[8..10].copy_from_slice(&names);
        let descriptor = keys.get(batch.key).ok_or(StepError::Shape("a batch of no key"))?;
        let part = descriptor.main_block(&batch.proof.streams()?)?;
        let base = put(&mut heap, part);
        heap[..2].copy_from_slice(&[base, batch.key as u64]);
        let (mut records, mut claims) = (Vec::new(), &batch.claims[..]);
        let mut next = |n: u64| -> Result<Root, StepError> {
            let (some, rest) = usize::try_from(n).ok().and_then(|n| claims.split_at_checked(n)).ok_or(StepError::Shape("more shown than there are claims"))?;
            claims = rest;
            Ok(some.last().copied().unwrap_or_default())
        };
        for s in shown {
            match s {
                Shown::Left => records.extend([&[LEFT, 0, 0, 0][..], &next(1)?].concat()),
                Shown::Proven(claim, by) => {
                    next(1)?;
                    records.extend([PROVED, 0, 0, 0]);
                    records.extend(leg(&mut heap, claim, by)?);
                }
                Shown::Traded(orders, claim, by) => {
                    next(orders.proof.statement.outs[0])?;
                    next(1)?;
                    records.extend([TRADED, 0, 0, 0]);
                    let part = orders.shape.main_block(&orders.proof.streams()?)?;
                    records.extend([put(&mut heap, part), ORDERS_KEY as u64, names[0], names[1]]);
                    records.extend(leg(&mut heap, claim, by)?);
                }
                Shown::Below(claim, by) => {
                    next(1)?;
                    records.extend([BELOW, 0, 0, 0]);
                    records.extend(below(&mut heap, keys, names, claim, by)?);
                }
            }
        }
        if !claims.is_empty() {
            return Err(StepError::Shape("not a word on every claim"));
        }
        records.extend([DONE, 0, 0, 0]);
        heap[2] = put(&mut heap, records);
        Ok(heap)
    }

    fn execute(&self, inst: &Root, keys: &Root, pre: Root, heap: Vec<u64>) -> Result<SemExecution, SemVmError> {
        self.program.execute_with_args(ENTRY, 0, 0, &self.args(inst, keys), FUEL, pre, heap)
    }

    /// The run on the proof of a batch of the instance `inst`, of all whose claims, in order, `shown` says what becomes.
    pub fn run(&self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>]) -> Result<SemExecution, StepError> {
        let exec = self.execute(inst, &keys.digest(), batch.statement().pre_root, self.arena(keys, batch, shown)?)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Prove [`Self::run`] and hide everything but its statement.
    pub fn prove(&self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>], profile: BinZkProfile, entropy: [u8; 32]) -> Result<ClosingZk, StepError> {
        let exec = self.run(inst, keys, batch, shown)?;
        let s = &exec.statement;
        let options = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy);
        Ok(ClosingZk { post: s.settled_root, acts: s.outs[0], ret0: s.ret0, fuel_out: s.fuel_out, proof: self.program.prove(&exec, &options)? })
    }

    /// The same run as a child of a fold or of another closing: a transparent proof in the room of closings. It names the claims that are left, and what the batch took in and paid.
    pub fn prove_child(&'static self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>], entropy: [u8; 32]) -> Result<Child, StepError> {
        let proof = LastWireProof::of(&self.program, self.run(inst, keys, batch, shown)?, FOLD_OPENING, &room(), entropy)?;
        let (mut claims, mut at) = (Vec::new(), 0);
        for s in shown {
            match s {
                Shown::Left => claims.push(batch.claims[at]),
                Shown::Traded(orders, ..) => at += orders.proof.statement.outs[0] as usize,
                Shown::Proven(..) | Shown::Below(..) => {}
            }
            at += 1;
        }
        Ok(Child { proof, key: CLOSING_KEY, claims, deposits: batch.deposits.clone(), exits: batch.exits.clone() })
    }

    /// What Lean reads of the shape of such a child ([`SHAPE`]). It is of the room's counts and of no keys in particular, so a batch that leaves no claim has it.
    pub fn shape_files(&'static self, rooms: [Descriptor; ROOMS.len()]) -> Result<Vec<(&'static str, String)>, StepError> {
        let (inst, child) = any_batch()?;
        Ok(self.prove_child(&inst, &Keys::of_rooms(rooms), &child, &[], [3; 32])?.proof.files()?)
    }

    /// Prove [`Self::run`] for L1, in the room [`ROOT`]. Of a root alone, whose statement is a span's.
    pub fn prove_l1(&'static self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>], opening: Opening1, entropy: [u8; 32]) -> Result<L1Proof, StepError> {
        if self.fixed != Some(keys.digest()) {
            return Err(StepError::Shape("no closing with these keys"));
        }
        Ok(L1Proof::of(&self.program, self.run(inst, keys, batch, shown)?, opening, &room(), entropy)?)
    }

    /// What `ssq-l1-emit` reads of the room [`ROOT`]. The shape is of the room's counts, so a batch that leaves no claim has it.
    pub fn root_shape_files(&'static self, keys: &Keys) -> Result<Vec<(&'static str, String)>, StepError> {
        let (inst, child) = any_batch()?;
        shape_files_of_run(&self.program, self.run(&inst, keys, &child, &[])?, &room())
    }

    /// The key under which L1 checks a root, given its room's programs: read off a proof of one, as every key is off a proof of its room.
    ///
    /// It is at [`Opening1::EVERYDAY`], the target of the proofs under it. [`Opening1::COMMON`] would be a fifth smaller and say less: it bounds each round by `2^-128`, counts the grinding whole and grants an
    /// adversary no queries, which is 58 queries at this rate; 80 bits against `2^40` quantum queries are `2^-168` a round with half of the grinding, and 85.
    pub fn root_key(&'static self, keys: &Keys, programs: &Programs) -> Result<Vec<u64>, StepError> {
        let (inst, child) = any_batch()?;
        Ok(self.prove_l1(&inst, keys, &child, &[], Opening1::EVERYDAY, [4; 32])?.key(programs)?)
    }

    /// Check that batches of `inst` take the ledger under `pre` to one under `z.post`, have the flows `by`, and leave the claims whose digests are `left`, in
    /// order; `keys` is [`Keys::digest`]. The claims left are still to be checked; with none, nothing is.
    #[allow(clippy::too_many_arguments)]
    pub fn verify(&self, inst: &Root, keys: &Root, pre: &Root, left: &[Root], by: &Flows, profile: BinZkProfile, z: &ClosingZk) -> Result<(), SemVmError> {
        if by.deposits.iter().chain(&by.exits).any(|x| x.n >= LIMIT) {
            return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
        }
        let mut statement = batch_statement(inst, pre, &z.post, z.acts, &chain(left), [&by.deposits, &by.exits], [FUEL, z.ret0, z.fuel_out]);
        statement.entry_region = ENTRY;
        statement.args = self.args(inst, keys);
        self.program.verify(&statement, &z.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }
}

#[cfg(test)]
#[path = "closing_tests.rs"]
mod tests;
