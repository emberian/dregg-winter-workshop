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
//! **Who sees what.** The proofs taken here hide nothing. Whoever makes this proof has them whole, with what their makers wrote in them; so a leg
//! that is to stay hidden from the maker of the batch is none of these, and is left. Whoever receives a [`ClosingZk`] sees its statement.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};

use super::claims::Claim;
use super::fold::{Child, Flows, Keys};
use super::last_wire::{LastOpening, LastWireProof};
use super::{FUEL, LIMIT, Root, StepError, batch_statement, chain, h};
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemTileCounts, SemVmError, SemVmProgram, SemVmZkProof, StateAbi};
use crate::verifier_machine::Descriptor;

/// The regions of the program that the heap names (Lean `entryId`, `leftId`, `provedId`, `doneId`, `tradedId`).
const ENTRY: u64 = 9;
const LEFT: u64 = 11;
const PROVED: u64 = 12;
const DONE: u64 = 13;
const TRADED: u64 = 14;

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

/// What becomes of the next claims of a batch, in their order.
#[derive(Clone, Copy, Debug)]
pub enum Shown<'a> {
    /// One stays a claim, for whoever checks the proof.
    Left,
    /// The proof shows a leg.
    Proven(&'a Claim, &'a ProvenLeg),
    /// The first proof shows as many claims as it has orders, and the second the market's leg, which is the claim after them.
    Traded(&'a OrdersLegs, &'a Claim, &'a ProvenLeg),
}

/// What whoever checks a [`ClosingZk`] knows: the shapes of the proofs of batches and of folds, and of the proofs of orders.
#[derive(Clone, Debug)]
pub struct ClosingKeys {
    pub batches: Keys,
    pub orders: Vec<Root>,
}

impl ClosingKeys {
    /// What the statement has of them.
    pub fn digest(&self) -> Root {
        chain(&[self.batches.digest(), chain(&self.orders)])
    }
}

/// The program.
pub struct ClosingBook {
    program: SemVmProgram,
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
        ClosingBook { program }
    })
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

/// The record of a leg that a proof shows (Lean `legM`).
fn leg(heap: &mut Vec<u64>, claim: &Claim, by: &ProvenLeg) -> Result<Vec<u64>, StepError> {
    let Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. } = claim else {
        return Err(StepError::Shape("a claim that no program's proof shows"));
    };
    let [lamports, asset, amount, _] = moves.words();
    let said = [&tx[..], key, commitment, &[lamports, asset, amount, 0], before, &[*nonce, *slot, 0, 0], &chain(&by.key.shapes), &by.key.terms].concat();
    Ok([&said[..], &taken(heap, &by.shape, &by.proof, &by.key.shapes)?].concat())
}

impl ClosingBook {
    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// The run's heap (Lean `closingProg`): the batch's proof and the number of its key; the claims' records; in cell 4 the batches' keys; and the hashes of the orders' and the
    /// batches'. A record is its lane's number and what that lane reads.
    fn arena(&self, keys: &ClosingKeys, batch: &Child, shown: &[Shown<'_>]) -> Result<Vec<u64>, StepError> {
        let mut heap = vec![0; 20];
        let descriptor = keys.batches.get(batch.key).ok_or(StepError::Shape("a batch of no key"))?;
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
                    records.extend(taken(&mut heap, &orders.shape, &orders.proof, &keys.orders)?);
                    records.extend(leg(&mut heap, claim, by)?);
                }
            }
        }
        if !claims.is_empty() {
            return Err(StepError::Shape("not a word on every claim"));
        }
        records.extend([DONE, 0, 0, 0]);
        heap[2] = put(&mut heap, records);
        let names = keys.batches.names();
        let first = put(&mut heap, names.iter().flatten().copied());
        heap[8..10].copy_from_slice(&[first, names.len() as u64]);
        heap[12..16].copy_from_slice(&chain(&keys.orders));
        heap[16..20].copy_from_slice(&keys.batches.digest());
        Ok(heap)
    }

    fn execute(&self, inst: &Root, keys: &Root, pre: Root, heap: Vec<u64>) -> Result<SemExecution, SemVmError> {
        self.program.execute_with_args(ENTRY, 0, 0, &[*inst, *keys].concat(), FUEL, pre, heap)
    }

    /// The run on the proof of a batch of the instance `inst`, of all whose claims, in order, `shown` says what becomes.
    pub fn run(&self, inst: &Root, keys: &ClosingKeys, batch: &Child, shown: &[Shown<'_>]) -> Result<SemExecution, StepError> {
        let exec = self.execute(inst, &keys.digest(), batch.statement().pre_root, self.arena(keys, batch, shown)?)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Prove [`Self::run`] and hide everything but its statement.
    pub fn prove(&self, inst: &Root, keys: &ClosingKeys, batch: &Child, shown: &[Shown<'_>], profile: BinZkProfile, entropy: [u8; 32]) -> Result<ClosingZk, StepError> {
        let exec = self.run(inst, keys, batch, shown)?;
        let s = &exec.statement;
        let options = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy);
        Ok(ClosingZk { post: s.settled_root, acts: s.outs[0], ret0: s.ret0, fuel_out: s.fuel_out, proof: self.program.prove(&exec, &options)? })
    }

    /// The same run as a transparent proof in the room `room`, which another verifier can take in.
    pub fn prove_wire(
        &'static self, inst: &Root, keys: &ClosingKeys, batch: &Child, shown: &[Shown<'_>], opening: LastOpening, room: &SemTileCounts, entropy: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        Ok(LastWireProof::of(&self.program, self.run(inst, keys, batch, shown)?, opening, room, entropy)?)
    }

    /// Check that batches of `inst` take the ledger under `pre` to one under `z.post`, have the flows `by`, and leave the claims whose digests are `left`, in
    /// order; `keys` is [`ClosingKeys::digest`]. The claims left are still to be checked; with none, nothing is.
    #[allow(clippy::too_many_arguments)]
    pub fn verify(&self, inst: &Root, keys: &Root, pre: &Root, left: &[Root], by: &Flows, profile: BinZkProfile, z: &ClosingZk) -> Result<(), SemVmError> {
        if by.deposits.iter().chain(&by.exits).any(|x| x.n >= LIMIT) {
            return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
        }
        let mut statement = batch_statement(inst, pre, &z.post, z.acts, &chain(left), [&by.deposits, &by.exits], [FUEL, z.ret0, z.fuel_out]);
        statement.entry_region = ENTRY;
        statement.args.extend(keys);
        self.program.verify(&statement, &z.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }
}
