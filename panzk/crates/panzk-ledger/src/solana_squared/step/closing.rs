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
//! An account whose program pays somebody has the other kind of key ([`ProvenKey::bound_vk`]): its proofs state the transaction, the count, the slot, the account and the ledger ([`Place`]) and are taken in a
//! lane that compares them with the leg's (Lean `boundProg`, `bound_leg`). Under a [`ProvenKey::vk`] nothing says which transaction a proof was made for, so whoever makes the batch would choose who is paid.
//!
//! And the legs of who traded with a market: they signed orders ([`super::orders`]), and a proof of their legs is taken with the market's when both name the same orders, paid
//! the same.
//!
//! And the leg of a ledger inside this one ([`super::child`]): what shows it is a proof under this proof's own keys of what that ledger did, a batch's, a fold's or another closing's, which leaves
//! nothing to be claimed. So one proof is of a ledger and of all that is inside it, at any depth, and L1 checks that one (Lean `SolanaSquaredClosingTree.runs_settle`).
//!
//! **Who sees what.** The proofs taken here hide nothing. Whoever makes this proof has them whole, with what their makers wrote in them; so a leg
//! that is to stay hidden from the maker of the batch is none of these, and is left. Whoever receives a [`ClosingZk`] sees its statement.

#[path = "studio.rs"]
pub mod studio;

use std::sync::OnceLock;

pub mod custom_collection;
pub mod directory;
pub mod credential_door;
pub mod cpi;
pub mod flow_collect;
pub mod launchpad;
pub mod masp;
pub mod payword;
pub mod pool5_shield;
pub mod reverse_order;
pub mod root;
pub mod shielded;

use dsig_binfield::{BinZkProfile, Destination};

use super::claims::Claim;
use dsig_solana_wire::claim_run::child::lands;
#[cfg(test)]
use dsig_solana_wire::ledger_run::Crossing;
use dsig_solana_wire::ledger_run::owe;

use super::child::Settles;
use super::fold::{CLOSING_KEY, Child, FOLD_OPENING, Flows, Keys, ORDERS_KEY, RIGHTS_KEY, ROOMS, any_batch, fold_room};
use super::last_wire::LastWireProof;
use super::{FUEL, LIMIT, Root, StepError, ZERO, batch_statement, chain, h};
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemTileCounts, SemVmError, SemVmProgram, SemVmZkProof, StateAbi};
use crate::verifier_machine::Descriptor;

#[path = "program_call.rs"]
mod program_call;
mod program_plan;
pub use program_plan::{
    Companion, Excess, FixedDemand, ProgramDemand, ProgramPlan, ProgramRefusal, Resource, Scope, UnvalidatedLimits, WireBytes,
};
pub use program_call::ProgramCall;
pub(crate) use program_call::VERIFIER_BOOK;

/// The regions of the program that the heap names (Lean `entryId`, `leftId`, `provedId`, `doneId`, `tradedId`, `belowId`, `boundId`, `rightsId`, `rSbpfEvidence`, `pairedId`).
const ENTRY: u64 = 9;
const LEFT: u64 = 13;
const PROVED: u64 = 14;
const DONE: u64 = 15;
const TRADED: u64 = 16;
const BELOW: u64 = 17;
const BOUND: u64 = 18;
const RIGHTS_LANE: u64 = 19;
const PAIRED: u64 = 21;

/// The market whose proofs' shape Lean emits ([`crate::solana_squared::fission_child`]), and the proofs of orders: directories beside those of the rooms.
pub const MARKET: &str = "cpmm";
pub const ORDERS: &str = "orders";
/// The proofs of a transaction's rights ([`super::rights_proof`]): a directory beside those.
pub const RIGHTS: &str = "rights";
/// The proofs of closings, as another proof takes them in: a directory beside those.
pub const SHAPE: &str = "closing";

/// The lanes for ledgers inside one closing. Their proofs share the verifier with the batch's proof.
pub const MAX_BELOW: usize = 3;

/// The counts that a closing's proof is padded to. Up to four proofs share the verifier's lanes, of which [`fold_room`] has those of
/// two. Ledgers inside share 64 entry and 64 exit lanes. The table has `2^32` bits. It pads each region's lanes and the heap to a power
/// of two, so the limits are those powers: beside the proof of a batch or of the closing before, that leaves room for a name and its clock.
pub fn room() -> SemTileCounts {
    let mut room = fold_room();
    room.activations.truncate(9);
    room.activations[0] = 4;
    room.activations[8] = 12;
    room.activations[4] = 64;
    room.activations[7] = 5_120;
    // A later stretch replays the previous closing and the sparse evidence together (2,378 + 2,923 at b29cd8fc9), and the parent
    // batch and two child ledgers each need 1,564 word checks in the open room: more than a fold ever has of the two.
    room.activations.iter_mut().for_each(|n| *n = n.next_power_of_two());
    room.arena_words = room.arena_words.next_power_of_two();
    room.activations.extend([1, 1_024, 64, 64, 96, 3, 1, 1, MAX_BELOW, 3, 1, 3, 1]);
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

impl FixedDemand {
    /// Fixed limits for one ordinary program with no list of names on
    /// the wire. This can rule out a profile before a user has chosen
    /// terms. It grants no registration, placement or proof acceptance.
    pub fn ordinary_single_shape(desc: &Descriptor) -> Result<(Self, WireBytes), ProgramRefusal> {
        let program = FixedDemand::of(desc).ok_or(ProgramRefusal::Descriptor)?;
        if let Some(e) = program.excess(&program_plan::program_room(false)) {
            return Err(ProgramRefusal::Limit(Scope::Program, e));
        }
        let wire = program_call::wire_bounds(desc, 0, false).ok_or(ProgramRefusal::Descriptor)?;
        if wire.min > ProgramCall::MAX_BYTES {
            return Err(ProgramRefusal::Limit(Scope::Program, Excess {
                resource: Resource::WireBytes, required: wire.min, limit: ProgramCall::MAX_BYTES,
            }));
        }
        Ok((program, wire))
    }
}

impl ProvenKey {
    /// The key. Nobody signs under it, whatever its shapes are (Lean `provenKey_is_not_one`).
    pub fn vk(&self) -> Root {
        self.of_kind(18)
    }

    /// The key of an account whose proofs say where their leg is ([`Place`]; Lean `boundKey`). It is no [`Self::vk`], and no lane takes a leg of the one for a leg of the other.
    pub fn bound_vk(&self) -> Root {
        self.of_kind(23)
    }

    /// Predict a marked bearer leg following the first closing. The wire
    /// carries no shape list: the account's bound key supplies the marker.
    /// This checks fixed capacity only. The actual call must still decode,
    /// verify, match its claim and fit the whole closing.
    pub fn rights_after_closing(&self, book: &SemVmProgram, desc: &Descriptor, keys: &Keys)
        -> Result<(FixedDemand, WireBytes), ProgramRefusal>
    {
        use crate::solana_squared::venue_circuit::general::RIGHTS_MARK;
        if self.shapes != [desc.digest(), RIGHTS_MARK] || book.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 }) {
            return Err(ProgramRefusal::Registry);
        }
        let (program, wire) = FixedDemand::ordinary_single_shape(desc)?;
        let child = keys.get(CLOSING_KEY).and_then(FixedDemand::of).ok_or(ProgramRefusal::Descriptor)?;
        let cap = room();
        if let Some(e) = program.pair(child, &cap).excess(&cap) {
            return Err(ProgramRefusal::Limit(Scope::Pair, e));
        }
        Ok((program, wire))
    }

    /// The key of an account whose proofs say where their leg is AND name the companion account and native lamports it must receive (Lean `pairedKey`).
    /// Neither lane 14 nor lane 18 can discharge it; only `pairedProg` (region 21) can, leaving the companion claim in `left` for L1.
    pub fn paired_vk(&self) -> Root {
        self.of_kind(24)
    }

    fn of_kind(&self, kind: u64) -> Root {
        let blocks = [chain(&self.shapes), self.terms].into_iter().chain([[19, 0, 0, 0]; TAIL]);
        blocks.fold([kind, self.asset, 0, 0], h)
    }
}

/// Where a leg is, as a program under a [`ProvenKey::bound_vk`] states it (Lean `Where`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    pub tx: Root,
    /// The account's count: no two legs of it have one.
    pub nonce: u64,
    pub slot: u64,
    pub key: Root,
    pub inst: Root,
}

impl Place {
    /// The place of the claim, in the ledger `inst`.
    pub fn of(inst: &Root, claim: &Claim) -> Option<Self> {
        let Claim::Leg { tx, key, nonce, slot, .. } = claim else { return None };
        Some(Place { tx: *tx, nonce: *nonce, slot: *slot, key: *key, inst: *inst })
    }

    /// The program's outputs after the first, which is its own, and the account's gains in lamports and in the asset.
    pub fn outs(&self) -> [u64; 14] {
        let mut o = [0; 14];
        o[..4].copy_from_slice(&self.tx);
        o[4..6].copy_from_slice(&[self.nonce, self.slot]);
        o[6..].copy_from_slice([self.key, self.inst].as_flattened());
        o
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

/// The proof that shows the claims of a transaction that moves bearer rights ([`super::rights_proof::prove`]), and how many they are.
#[derive(Clone, Debug)]
pub struct RightsLegs {
    pub claims: usize,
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
    /// A caller supplied the verifier block instead of a local program.
    Transmitted(&'a Claim, &'a ProgramCall),
    /// The proof shows a leg.
    Proven(&'a Claim, &'a ProvenLeg),
    /// The proof shows a leg of an account under a [`ProvenKey::bound_vk`], and says where it is.
    Bound(&'a Claim, &'a ProvenLeg),
    /// The proof shows a leg under a [`ProvenKey::paired_vk`], checks the immediately following companion leg, and leaves the companion claim in `left` for L1.
    Paired(&'a Claim, &'a ProvenLeg, &'a Claim),
    /// The first proof shows as many claims as it has orders, and the second the market's leg, which is the claim after them.
    Traded(&'a OrdersLegs, &'a Claim, &'a ProvenLeg),
    /// The proof shows the claims of a transaction of rights but for its programs' legs, which are the claims before.
    Rights(&'a RightsLegs),
    /// One joined proof covers consecutive evidence claims.
    Executed(&'a super::sbpf_closing::Executed),
    /// The proof of what a ledger inside did shows its account's leg.
    Below(&'a Claim, &'a BelowLeg),
}

impl Shown<'_> {
    fn claim_count(&self) -> usize {
        match self {
            Self::Executed(by) => by.count(),
            Self::Traded(orders, ..) => orders.proof.statement.outs[0] as usize + 1,
            Self::Rights(r) => r.claims,
            Self::Paired(..) => 2,
            _ => 1,
        }
    }
}

/// The program, whose keys' digest is in its statement ([`closing_book`]) or, for L1 to check it, in the program ([`ClosingBook::read_root`]). L1 settles by the second, or by a root
/// over the first ([`super::fold::FoldBook::read_root`]).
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
        let program = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_closing.semstate")).expect("the emitted book loads");
        assert_eq!(program.state_abi(), Some(StateAbi { nargs: 8, nouts: 13 }));
        assert_eq!(
            program.regions().len(),
            room().activations.len(),
            "stale closing program, refresh the closing book and verifier descriptors"
        );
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
    let base = shape.append_main_block(heap, &proof.streams()?)?;
    let at = put(heap, names.iter().flatten().copied());
    let name = shape.digest();
    let place = names.iter().position(|n| *n == name).unwrap_or(names.len());
    Ok([base, place as u64, at, names.len() as u64])
}

/// The record of the leg of a ledger inside (Lean `belowProg`); `keys` is the cell of the names of the keys and how many they are.
fn below(heap: &mut Vec<u64>, keys: &Keys, names: [u64; 2], claim: &Claim, by: &BelowLeg) -> Result<[Root; 7], StepError> {
    let Claim::Leg { nonce, slot, .. } = claim else {
        return Err(StepError::Shape("a claim that is no ledger's"));
    };
    let descriptor = keys.get(by.span.key).ok_or(StepError::Shape("a proof of no key"))?;
    let base = descriptor.append_main_block(heap, &by.span.proof.streams()?)?;
    let s = &by.settles;
    let place = |k: &Root| s.touched.iter().position(|t| t == k).ok_or(StepError::Shape("an account that the transaction does not touch"));
    let home = s.exits.iter().find(|x| lands(x)).map_or(Ok(0), |x| place(&x.to))?;
    let touched = put(heap, s.touched.iter().flatten().copied());
    let deposits = put(heap, s.deposits.iter().flat_map(|x| x.blocks(1)).flatten());
    // Write in reverse so each exit carries the suffix owed after it, in original exit order.
    let mut owed = ZERO;
    let exits = put(heap, std::iter::repeat_n(0, 16 * s.exits.len()));
    let start = 2 * exits as usize;
    for (x, row) in s.exits.iter().zip(heap[start..].chunks_exact_mut(16)).rev() {
        row[..12].copy_from_slice(x.blocks(2).as_flattened());
        row[12..].copy_from_slice(&owed);
        if !lands(x) {
            owed = owe(x, &owed);
        }
    }
    let len = |n: usize| n as u64;
    Ok([
        [base, by.span.key as u64, names[0], names[1]],
        by.program,
        s.key,
        [s.number, *nonce, *slot, len(place(&s.key)?)],
        [touched, len(s.touched.len()), len(home), 0],
        [deposits, len(s.deposits.len()), exits, len(s.exits.len())],
        owed,
    ])
}

/// The record of a leg that a proof shows (Lean `legM`), under a key of either kind.
fn leg(heap: &mut Vec<u64>, claim: &Claim, by: &ProvenLeg) -> Result<[Root; 9], StepError> {
    let Claim::Leg { tx, key, commitment, moves, before, nonce, slot, .. } = claim else {
        return Err(StepError::Shape("a claim that no program's proof shows"));
    };
    Ok([
        *tx, *key, *commitment, moves.words(), *before, [*nonce, *slot, 0, 0], chain(&by.key.shapes), by.key.terms,
        taken(heap, &by.shape, &by.proof, &by.key.shapes)?,
    ])
}

/// Every proof puts its whole main block in the arena. Skip prefixes that cannot even hold
/// those blocks, before building their transcripts. The actual run checks records and all other limits.
fn below_limit(room: &SemTileCounts, keys: &Keys, batch: &Child, legs: &[(usize, &Claim, &BelowLeg)]) -> Result<usize, StepError> {
    let words = |c: &Child| keys.get(c.key).map(Descriptor::block_words).ok_or(StepError::Shape("a proof of no key"));
    let mut remaining = room.arena_words.saturating_sub(words(batch)?);
    let mut count = 0;
    for (_, _, by) in legs.iter().take(MAX_BELOW) {
        let Some(rest) = remaining.checked_sub(words(&by.span)?) else { break };
        remaining = rest;
        count += 1;
    }
    Ok(count)
}

impl ClosingBook {
    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// The run's heap (Lean `closingProgOf`): the batch's proof and the number of its key; the claims' records; and in cell 4 the keys. A record is its lane's number and what that lane reads.
    fn arena(&self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>]) -> Result<Vec<u64>, StepError> {
        let mut heap = vec![0; 12];
        let all = keys.names();
        let first = put(&mut heap, all.iter().flatten().copied());
        let names = [first, all.len() as u64];
        heap[8..10].copy_from_slice(&names);
        let descriptor = keys.get(batch.key).ok_or(StepError::Shape("a batch of no key"))?;
        let base = descriptor.append_main_block(&mut heap, &batch.proof.streams()?)?;
        heap[..2].copy_from_slice(&[base, batch.key as u64]);
        let (mut records, mut claims) = (Vec::new(), &batch.claims[..]);
        let mut next = |n: u64| -> Result<Root, StepError> {
            let (some, rest) = usize::try_from(n).ok().and_then(|n| claims.split_at_checked(n)).ok_or(StepError::Shape("more shown than there are claims"))?;
            claims = rest;
            Ok(some.last().copied().unwrap_or_default())
        };
        let mut consumed = 0usize;
        for s in shown {
            match s {
                Shown::Executed(by) => {
                    let record = by.append(keys, batch, consumed, &mut heap, names)?;
                    next(by.count() as u64)?;
                    records.extend([super::sbpf_closing::REGION, 0, 0, 0]);
                    records.extend(record);
                }
                Shown::Left => records.extend_from_slice([[LEFT, 0, 0, 0], next(1)?].as_flattened()),
                Shown::Transmitted(claim, by) => {
                    next(1)?;
                    let (tag, rec) = by.append(inst, &mut heap, claim)?;
                    records.extend([tag, 0, 0, 0]);
                    records.extend_from_slice(rec.as_flattened());
                }
                Shown::Proven(claim, by) | Shown::Bound(claim, by) => {
                    next(1)?;
                    records.extend([if matches!(s, Shown::Bound(..)) { BOUND } else { PROVED }, 0, 0, 0]);
                    records.extend_from_slice(leg(&mut heap, claim, by)?.as_flattened());
                }
                Shown::Paired(claim, by, peer) => {
                    next(2)?;
                    records.extend([PAIRED, 0, 0, 0]);
                    records.extend_from_slice(leg(&mut heap, claim, by)?.as_flattened());
                    let Claim::Leg { commitment, before, vk, nonce, .. } = peer else {
                        return Err(StepError::Shape("a companion claim that is no leg"));
                    };
                    records.extend_from_slice([*commitment, *before, *vk, [*nonce, 0, 0, 0]].as_flattened());
                }
                Shown::Traded(orders, claim, by) => {
                    next(orders.proof.statement.outs[0])?;
                    next(1)?;
                    records.extend([TRADED, 0, 0, 0]);
                    let base = orders.shape.append_main_block(&mut heap, &orders.proof.streams()?)?;
                    records.extend([base, ORDERS_KEY as u64, names[0], names[1]]);
                    records.extend_from_slice(leg(&mut heap, claim, by)?.as_flattened());
                }
                Shown::Rights(r) => {
                    next(r.claims as u64)?;
                    let base = r.shape.append_main_block(&mut heap, &r.proof.streams()?)?;
                    records.extend([RIGHTS_LANE, 0, 0, 0, base, RIGHTS_KEY as u64, names[0], names[1]]);
                }
                Shown::Below(claim, by) => {
                    next(1)?;
                    records.extend([BELOW, 0, 0, 0]);
                    records.extend_from_slice(below(&mut heap, keys, names, claim, by)?.as_flattened());
                }
            }
            consumed += s.claim_count();
        }
        if !claims.is_empty() {
            return Err(StepError::Shape("not a word on every claim"));
        }
        records.extend([DONE, 0, 0, 0]);
        heap[2] = put(&mut heap, records);
        Ok(heap)
    }

    fn execute(&self, inst: &Root, keys: &Root, pre: Root, heap: Vec<u64>) -> Result<SemExecution, SemVmError> {
        let args = [*inst, *keys];
        let args = if self.fixed.is_some() { &args[..1] } else { &args[..] };
        self.program.execute_with_args(ENTRY, 0, 0, args.as_flattened(), FUEL, pre, heap)
    }

    /// Wrap a decoded closing state book directly (e.g., an emitted test book).
    pub fn from_program(program: SemVmProgram) -> Self {
        Self { program, fixed: None }
    }

    /// The run on the proof of a batch of the instance `inst`, of all whose claims, in order, `shown` says what becomes.
    pub fn run(&self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>]) -> Result<SemExecution, StepError> {
        let exec = self.execute(inst, &keys.digest(), batch.statement().pre_root, self.arena(inst, keys, batch, shown)?)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Build a closing arena bypassing host `Stretch::follows` preflight so negative-control tests
    /// can deliver a valid child proof for an altered claim directly into ClosingBook region 20.
    pub fn run_unchecked_executed(&self, inst: &Root, keys: &Keys, batch: &Child, by: &super::sbpf_closing::Executed) -> Result<SemExecution, StepError> {
        let mut heap = vec![0; 12];
        let all = keys.names();
        let first = put(&mut heap, all.iter().flatten().copied());
        let names = [first, all.len() as u64];
        heap[8..10].copy_from_slice(&names);
        let descriptor = keys.get(batch.key).ok_or(StepError::Shape("a batch of no key"))?;
        let base = descriptor.append_main_block(&mut heap, &batch.proof.streams()?)?;
        heap[..2].copy_from_slice(&[base, batch.key as u64]);
        let record = by.append_unchecked(keys, &mut heap, names)?;
        let mut records = Vec::new();
        records.extend([super::sbpf_closing::REGION, 0, 0, 0]);
        records.extend(record);
        records.extend([DONE, 0, 0, 0]);
        heap[2] = put(&mut heap, records);
        let exec = self.execute(inst, &keys.digest(), batch.statement().pre_root, heap)?;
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
        self.prove_run(batch, shown, self.run(inst, keys, batch, shown)?, entropy)
    }

    /// Take in as many of `calls` as fit beside the batch, from the first, and return how many. Positions are among the claims
    /// the batch still has. A closing costs the same with one program's proof in it as with three. A refused proof fails the whole closing.
    pub fn prove_calls(&'static self, inst: &Root, keys: &Keys, batch: &Child, calls: &[(usize, &Claim, &ProgramCall)], entropy: [u8; 32]) -> Result<(Child, usize), StepError> {
        let room = room();
        for n in (1..=calls.len().min(room.activations[BOUND as usize])).rev() {
            let mut shown = vec![Shown::Left; batch.claims.len()];
            for &(at, claim, by) in &calls[..n] {
                match shown.get_mut(at) {
                    Some(slot @ Shown::Left) => *slot = Shown::Transmitted(claim, by),
                    Some(_) => return Err(StepError::Shape("the same claim twice")),
                    None => return Err(StepError::Shape("no such claim")),
                }
            }
            let exec = self.run(inst, keys, batch, &shown)?;
            if SemTileCounts::of(&exec).fits(&room) {
                return Ok((self.prove_run(batch, &shown, exec, entropy)?, n));
            }
        }
        Err(StepError::Shape("no program's proof fits in this closing"))
    }

    /// Take the longest fitting prefix and return how many legs it closed. Positions are among the claims
    /// the batch still has. Only an oversized run may be split. A refused proof fails the whole closing.
    pub fn prove_below(&'static self, inst: &Root, keys: &Keys, batch: &Child, legs: &[(usize, &Claim, &BelowLeg)], entropy: [u8; 32]) -> Result<(Child, usize), StepError> {
        let (shown, exec, n) = self.run_below(&room(), inst, keys, batch, legs)?;
        Ok((self.prove_run(batch, &shown, exec, entropy)?, n))
    }

    /// The run of [`Self::prove_below`]: what it shows, and how many legs are in it.
    fn run_below<'a>(&'static self, room: &SemTileCounts, inst: &Root, keys: &Keys, batch: &Child, legs: &[(usize, &'a Claim, &'a BelowLeg)]) -> Result<(Vec<Shown<'a>>, SemExecution, usize), StepError> {
        let count = below_limit(room, keys, batch, legs)?;
        let mut shown = vec![Shown::Left; batch.claims.len()];
        for &(at, claim, by) in &legs[..count] {
            let slot = shown.get_mut(at).ok_or(StepError::Shape("no such claim"))?;
            if !matches!(slot, Shown::Left) {
                return Err(StepError::Shape("the same claim twice"));
            }
            *slot = Shown::Below(claim, by);
        }
        for n in (1..=count).rev() {
            let exec = self.run(inst, keys, batch, &shown)?;
            if SemTileCounts::of(&exec).fits(room) {
                return Ok((shown, exec, n));
            }
            shown[legs[n - 1].0] = Shown::Left;
        }
        Err(StepError::Shape("no ledger fits in this closing"))
    }

    fn prove_run(&'static self, batch: &Child, shown: &[Shown<'_>], exec: SemExecution, entropy: [u8; 32]) -> Result<Child, StepError> {
        let proof = LastWireProof::of(&self.program, exec, FOLD_OPENING, &room(), entropy)?;
        let (mut claims, mut at) = (Vec::new(), 0);
        for s in shown {
            match s {
                Shown::Left => claims.push(batch.claims[at]),
                Shown::Paired(..) => claims.push(batch.claims[at + 1]),
                _ => {}
            }
            at += s.claim_count();
        }
        Ok(Child { proof, key: CLOSING_KEY, claims, deposits: batch.deposits.clone(), exits: batch.exits.clone() })
    }

    /// What Lean reads of the shape of such a child ([`SHAPE`]). It is of the room's counts and of no keys in particular, so a batch that leaves no claim has it.
    pub fn shape_files(&'static self, rooms: [Descriptor; ROOMS.len()]) -> Result<Vec<(&'static str, String)>, StepError> {
        let (inst, child) = any_batch()?;
        Ok(self.prove_child(&inst, &Keys::of_rooms(rooms), &child, &[], [3; 32])?.proof.files()?)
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
        statement.args.extend(keys);
        self.program.verify(&statement, &z.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }
}

#[cfg(test)]
#[path = "closing_tests.rs"]
mod tests;
