// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consecutive batches of a step ledger as one proof, at any depth.
//!
//! The program is Lean's `PanZk.Zkvm.SolanaSquared.Fold.foldBook`. Its run verifies [`CHILDREN`] transparent proofs, each of a batch
//! ([`step_book`]) or of such a fold, everything their verifier does included: the coprocessor runs, the transcript and the
//! opening. Its statement is the one a [`super::span::Span`] of the same batches has: from the first batch's root to the
//! last's, the actions of all of them, and one digest each of the claims they leave, the deposits they took in and the exits
//! they paid. Whoever checks a [`FoldZk`] holds no child's proof, and trusts nobody to have checked one.
//!
//! The verifier is one for every shape of proof; a shape is a [`Descriptor`], which the child's part of the heap starts with. A fold's
//! statement has beside the span's words the digest of its [`Keys`]: the names of the descriptors that a tree of proofs is made of. The first is
//! of proofs of this program in the room [`fold_room`] and the second of closings ([`super::closing`]), whose keys have to be the same; the third is of proofs of orders,
//! which are no child here, and so is the fourth, of proofs of a transaction's rights ([`super::rights_proof`]); the others are of batches, each in a *room*
//! ([`super::l1::Room`]), so that one key is of every batch with no more items of each kind than the room has. A receiver knows the
//! keys ([`Keys::digest`]) as it knows the program.
//!
//! A batch that leaves claims is folded with them: the fold names them as the batch does, and its receiver checks them
//! ([`FoldBook::verify`]) or L1 establishes them ([`super::l1_claims`]).

use std::sync::OnceLock;

use dsig_solana_wire::ledger_run::Crossing;
use dsig_binfield::{BinTarget, BinZkProfile, Destination};

use super::l1::{L1Proof, Opening1, Programs, ROOMS as L1_ROOMS, Room, shape_files_of_run};
use super::last_wire::{LastOpening, LastWireProof};
use super::{Batch, FUEL, LIMIT, Ledger, ProvingTape, Root, StepError, batch_statement, chain, step_book};
use crate::sem_vm::{
    SemBinPcsPolicy, SemExecution, SemField, SemHidingPolicy, SemOutcome, SemProveOptions, SemTileCounts, SemVmBinPcsProof, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof,
    StateAbi, TableOpening,
};
use crate::transparent_child::TransparentChild;
use crate::verifier_machine::{DIGEST_WORDS, Descriptor};

/// The statement's first word past its length and the program's name in a child's header (Lean `shape`).
use panzk_orders::solana_squared::step::last_wire::runs_file;

/// The children of a fold (Lean `foldBook`'s `n`, as `ssq-fold-emit` is called).
pub const CHILDREN: usize = 2;

/// The program's region a run starts at (Lean `entryId`).
const ENTRY: u64 = 9;

/// The rooms whose batches a fold takes, in the order of its keys after the first.
pub const ROOMS: [&str; 2] = ["small", "open"];

/// The numbers of the keys: of folds, of closings, of the proofs of orders and of rights (Lean `ordersKey`, `rightsKey`), and of the first of [`ROOMS`].
pub(super) const FOLD_KEY: usize = 0;
pub(super) const CLOSING_KEY: usize = 1;
pub(super) const ORDERS_KEY: usize = 2;
pub(super) const RIGHTS_KEY: usize = 3;
pub(super) const FIRST_ROOM: usize = 4;

/// Lean's `chainProg` consumes one lane per block and a final lane even on an empty list.
/// `foldProg` calls it once for the keys and `kidM` three times per child (claims, deposits, exits).
const CHAIN_LANES: usize = 1_024;
const TERMINALS: usize = 1 + 3 * CHILDREN;
// A plan can be sent to a receiver with either or both joined execution keys.
const PAYLOAD_BLOCKS: usize = CHAIN_LANES - TERMINALS - SHAPES.len() - ROOMS.len() - 2;

/// The room `name` of [`ROOMS`].
pub fn room(name: &str) -> Option<Room> {
    let (_, mut room) = *L1_ROOMS.iter().find(|r| r.0 == name && ROOMS.contains(&name))?;
    // The recursive open room also carries execution claims. The standalone
    // open-room key remains unchanged.
    if name == "open" {
        let (_, claims) = *L1_ROOMS.iter().find(|r| r.0 == "claims")?;
        (room.calls, room.writes, room.mints) = (claims.calls, claims.writes, claims.mints);
    }
    Some(room)
}

/// The counts that every fold's proof is padded to when it is to be a child. `the_room_holds_any_two_children`
/// measures the verifier lanes for each pair of shapes. The heap adds up to 52 words for the header and keys and four per payload block to the two child blocks.
/// The last region has room for 1,009 payload blocks, eight keys and seven terminal lanes. The table has `2^32` bits.
pub fn fold_room() -> SemTileCounts {
    SemTileCounts { activations: vec![2, 40_960, 5_120, 7_680, 48, 55_296, 229_376, 4_096, 6, 1, CHAIN_LANES], arena_words: 3 << 20, hash_ops: 2_048 }
}

/// The counts of a root's proof, which is of one child and is no child itself: half as much of all that checks a child, so half the time and half the memory. They hold any child
/// (`the_room_holds_any_two_children`).
pub fn root_room() -> SemTileCounts {
    let mut room = fold_room();
    let lists = room.activations.len() - 1;
    room.activations[..lists].iter_mut().for_each(|n| *n = n.div_ceil(2));
    room.arena_words /= 2;
    room
}

/// The room of L1 whose proofs are a root's ([`FoldBook::prove_l1`]).
pub const ROOT: &str = "root";
/// The file of its key beside its verifier, for a network of `Everyday80` ([`FoldBook::root_key`]).
pub const KEY_FILE: &str = "key.words";

/// The files that folds, closings and roots are made with ([`Keys::read`], [`FoldBook::read_root`], and the shapes of the proofs that a node takes in), in the directory of all programs.
pub fn files() -> Vec<std::path::PathBuf> {
    use super::super::agent::book::SHAPE as AGENT_SHAPE;
    use super::super::agent::fulfil::SHAPE as AGENT_FULFIL_SHAPE;
    use super::super::blind_combinatorial::funded::ROOT_CLEARING;
    use super::super::fission_child::{CLMM, ORDERBOOK};
    use super::super::fission_lob::{personal, shared};
    use super::super::l2_rollup_finality::port::BOOKS as FINALITY_BOOKS;
    use super::super::venue_circuit::general::{DEALER_SHAPE, LADDER_SHAPE, autopoietic, hall, margin_plan, partition_feed};
    use super::closing::credential_door::{ACT_SHAPE, CRED_CHILD_SHAPE, PASS_SHAPE, WORD_SHAPE};
    use super::closing::directory::BOUND_SHAPE_NAMES;
    SHAPES.iter().chain(&ROOMS).chain(&[
        super::closing::MARKET, CLMM, ORDERBOOK, personal::NAME, shared::NAME, ROOT_CLEARING, LADDER_SHAPE, DEALER_SHAPE,
        autopoietic::SHAPE, hall::SHAPE, margin_plan::SHAPE, margin_plan::PARTITION_SHAPE, partition_feed::SHAPE,
        CRED_CHILD_SHAPE, WORD_SHAPE, ACT_SHAPE, PASS_SHAPE, AGENT_SHAPE, AGENT_FULFIL_SHAPE, WALLET_AUTHORITY, "directory_edit_child", "credential_gate_child", "move", "agate", "bloom", "weave",
        super::super::note_box::SHAPE, super::contract::PLAIN, super::contract::BETTER, super::closing::reverse_order::NAME,
        "pool5", "payword", "payword_leg", "payword_wrap", "masp_leg", "masp_wrap",
        super::closing::launchpad::NAME,
    ]).chain(&BOUND_SHAPE_NAMES)
        .map(|r| std::path::Path::new("verifier").join(r).join("verifier.desc"))
        .chain(FINALITY_BOOKS.iter().flat_map(|name| [
            std::path::Path::new("finality").join(format!("{name}.semstate")),
            std::path::Path::new("finality").join(name).join("verifier.desc"),
        ]))
        .chain(super::super::bounty::port::BOOKS.iter().flat_map(|name| {
            let dir = std::path::Path::new("kernel_bounty");
            [dir.join(format!("{name}.semstate")), dir.join(name).join("verifier.desc")]
        }))
        .chain([ROOT_BOOK.into(), super::closing::VERIFIER_BOOK.into(), "pool5_payword_leg.semstate".into(), "masp_leg.semstate".into(), "masp_wrap.semstate".into()])
        .collect()
}

/// Additional venue registrations shipped when present. Existing installations
/// only need their original descriptors. Each venue key binds its own shape.
pub fn additional_venues(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    use super::super::venue_circuit::general::margin_plan;
    use super::super::agent::brain_book;
    use super::closing::directory::clock;
    [margin_plan::STRIDED_SHAPE, clock::SHAPE, clock::NAME_SHAPE, clock::NAME_WIDE_SHAPE,
        brain_book::SHAPE, brain_book::REBALANCER_SHAPE].into_iter()
        .map(|name| std::path::Path::new("verifier").join(name).join("verifier.desc"))
        .filter(|f| dir.join(f).is_file()).collect()
}

/// Send the joined execution descriptors read by [`Keys::read`] and any
/// additional venue descriptors alongside [`files`]. Only the former enter
/// the digest of the tree.
pub fn beside(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    super::sbpf_closing::JOINED.iter()
        .map(|r| std::path::Path::new("verifier").join(r).join("verifier.desc"))
        .filter(|f| dir.join(f).exists()).chain(additional_venues(dir)).collect()
}
/// `wallet_authority_account::SHAPE`, of a crate above this one.
const WALLET_AUTHORITY: &str = "wallet-authority";
const ROOT_BOOK: &str = "solana_squared_root.semstate";

/// The directories of the first four descriptors, beside those of the rooms.
const SHAPES: [&str; FIRST_ROOM] = ["fold", super::closing::SHAPE, super::closing::ORDERS, super::closing::RIGHTS];

/// The opening of a fold's proof that is to be a child: 55 queries. At the rate `2^-3` it had 77, and a fold of two such did not fit the
/// table it was proved in.
pub const FOLD_OPENING: LastOpening = LastOpening::paths(TableOpening { log_inv_rate: 4, final_vars: 7, grinding: 24, first_fold: 6, fold: 5 });

/// The policy of a transparent proof that Lean's per-shape verifiers and L1 read.
pub(super) fn policy() -> SemBinPcsPolicy {
    SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Chain)
}

/// A span of a ledger with a transparent proof, a batch's or a fold's: a child of a fold. It hides nothing and goes to no receiver.
#[derive(Clone, Debug)]
pub struct Child {
    pub proof: LastWireProof,
    /// The number of the key it is of ([`Keys`]).
    pub key: usize,
    /// The digest of each claim it leaves, the deposits it took in and the exits it paid, in order.
    pub claims: Vec<Root>,
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
}

impl Child {
    pub fn statement(&self) -> &SemVmStatement {
        &self.proof.statement
    }
}

impl Batch {
    /// Close the batch as a child of a fold, in the room `name` of [`ROOMS`], and the ledger after it.
    pub fn prove_child(self, name: &str, entropy: [u8; 32]) -> Result<(Child, Ledger), StepError> {
        Ok((self.proving_tape().prove_child(name, entropy)?, self.ledger))
    }
}

impl ProvingTape {
    /// Prove the batch, or batches after one another, as a child of a fold in the room `name` of [`ROOMS`].
    pub fn prove_child(&self, name: &str, entropy: [u8; 32]) -> Result<Child, StepError> {
        let key = FIRST_ROOM + ROOMS.iter().position(|r| *r == name).ok_or(StepError::Shape("no room of a fold"))?;
        let counts = room(name).ok_or(StepError::Shape("no room of a fold"))?.counts()?;
        let proof = LastWireProof::of(step_book(), self.run()?, LastOpening::ROOM, &counts, entropy)?;
        Ok(Child { proof, key, claims: self.named()?, deposits: self.deposits.clone(), exits: self.exits.clone() })
    }

    /// The digests of the claims it leaves.
    fn named(&self) -> Result<Vec<Root>, StepError> {
        self.claims.iter().map(|c| c.digest(&self.inst)).collect::<Option<_>>().ok_or(StepError::Shape("a claim without a digest"))
    }

    /// What a child that folds or proves these batches says of them.
    pub fn told(&self) -> Result<Told, StepError> {
        Ok(Told { inst: self.inst, pre: self.pre, post: self.post, acts: self.acts, claims: self.named()?, deposits: self.deposits.clone(), exits: self.exits.clone() })
    }
}

/// What batches after one another did: what is known of them before anybody has proved it, and what a [`Child`] of them has to say.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Told {
    pub inst: Root,
    pub pre: Root,
    pub post: Root,
    pub acts: u64,
    /// The digest of each claim they leave, the deposits they took in and the exits they paid, in order.
    pub claims: Vec<Root>,
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
}

/// The part of a prefix needed to decide whether a further batch fits.
/// Count payload only. Keys and terminal lanes are reserved once for the whole fold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldPlan {
    inst: Root,
    post: Root,
    acts: u64,
    blocks: usize,
    exits: usize,
}

impl FoldPlan {
    /// Extend the plan without copying any claims or crossings.
    pub fn then(&self, next: &Told) -> Option<Self> {
        if self.inst != next.inst || self.post != next.pre {
            return None;
        }
        let n = next.plan();
        let both = Self {
            inst: self.inst,
            post: n.post,
            acts: self.acts.checked_add(n.acts)?,
            blocks: self.blocks.checked_add(n.blocks)?,
            exits: self.exits.checked_add(n.exits)?,
        };
        (both.blocks <= PAYLOAD_BLOCKS && both.exits <= dsig_solana_wire::bridge_vault::MAX_EXITS).then_some(both)
    }
}

impl Told {
    /// Start a plan with this batch. Each crossing contributes three blocks ([`Crossing::blocks`]).
    pub fn plan(&self) -> FoldPlan {
        FoldPlan {
            inst: self.inst,
            post: self.post,
            acts: self.acts,
            blocks: self.claims.len() + 3 * (self.deposits.len() + self.exits.len()),
            exits: self.exits.len(),
        }
    }

    /// What these batches and those of `next`, which go on from them, did; `None` where they do not go on, or one fold or one settlement cannot hold what both leave.
    pub fn then(&self, next: &Told) -> Option<Told> {
        let plan = self.plan().then(next)?;
        Some(Told {
            inst: plan.inst,
            pre: self.pre,
            post: plan.post,
            acts: plan.acts,
            claims: [&self.claims[..], &next.claims].concat(),
            deposits: [&self.deposits[..], &next.deposits].concat(),
            exits: [&self.exits[..], &next.exits].concat(),
        })
    }
}

impl Child {
    /// The bytes of a child, for whoever knows what it is to say ([`Self::read`]): the number of its key, what its run returned and the fuel it left, and its proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let s = self.statement();
        [&[self.key as u8][..], &s.ret0.to_le_bytes(), &s.fuel_out.to_le_bytes(), &self.proof.proof.to_bytes()].concat()
    }

    /// Read a child that is to say `told`, under a key of `keys`. Its proof is still to be checked ([`Self::holds`]).
    pub fn read(b: &[u8], keys: &Keys, told: &Told) -> Option<Self> {
        let (&key, b) = b.split_first()?;
        let (ret0, b) = b.split_first_chunk::<8>()?;
        let (fuel_out, b) = b.split_first_chunk::<8>()?;
        let key = usize::from(key);
        if key >= super::sbpf_closing::FIRST {
            return None;
        }
        keys.0.get(key)?;
        let run = [FUEL, u64::from_le_bytes(*ret0), u64::from_le_bytes(*fuel_out)];
        let mut statement = batch_statement(&told.inst, &told.pre, &told.post, told.acts, &chain(&told.claims), [&told.deposits, &told.exits], run);
        let (program, opening) = match key {
            ORDERS_KEY | RIGHTS_KEY => return None,
            FIRST_ROOM.. => (step_book(), LastOpening::ROOM),
            _ => {
                statement.entry_region = ENTRY;
                statement.args.extend(keys.digest());
                (if key == FOLD_KEY { &fold_book().program } else { super::closing::closing_book().program() }, FOLD_OPENING)
            }
        };
        let proof: LastWireProof = LastWireProof { program, statement, proof: SemVmBinPcsProof::decode(b)?, opening };
        Some(Child { proof, key, claims: told.claims.clone(), deposits: told.deposits.clone(), exits: told.exits.clone() })
    }

    /// Whether its proof is one of its statement in its key's room, which a fold asks for. It is checked once, beside whoever defers its checks ([`crate::checked`]).
    pub fn holds(&self) -> Result<(), String> {
        if self.key >= super::sbpf_closing::FIRST || self.key == ORDERS_KEY || self.key == RIGHTS_KEY {
            return Err("not a span key".into());
        }
        let s = self.statement();
        let shape = [s.args.len() as u64, s.outs.len() as u64].map(u64::to_le_bytes).concat();
        let key = crate::checked::key("a fold's child", &[self.proof.program.book_digest(), &shape, &s.to_bytes(), &[self.key as u8], &self.proof.proof.to_bytes()]);
        let check = |c: &Child| {
            let room = match c.key {
                FOLD_KEY => fold_room(),
                CLOSING_KEY => super::closing::room(),
                ORDERS_KEY | RIGHTS_KEY => return Err("a proof of orders or of rights is no batch's".into()),
                k => room(ROOMS[k - FIRST_ROOM]).ok_or("no room")?.counts().map_err(|e| format!("{e:?}"))?,
            };
            if c.proof.proof.trace_shape != c.proof.program.shape_in_room(&room) {
                return Err("a proof in another room than its key's".into());
            }
            c.proof.verify().map_err(|e| format!("{e:?}"))
        };
        crate::checked::once(key, || check(self), || {
            let c = self.clone();
            Box::new(move || check(&c))
        })
    }
}

/// The files that Lean's emitters read of the shape of a transparent proof over the challenge field `E`, of whatever book:
/// `(name, text)`. The transcript's positions, and so the files, are of that field.
pub fn shape_files_of<E: SemField>(c: &TransparentChild<'_, E>) -> Result<Vec<(&'static str, String)>, SemVmError> {
    let trace = c.record()?;
    let mut files = c.fixture_files(&trace)?;
    files.push(runs_file(&trace));
    Ok(files)
}

/// The descriptors of a tree of proofs, as Lean emits them: of folds, of closings, of the proofs of orders and of rights, and one a room of [`ROOMS`].
#[derive(Clone, Debug)]
pub struct Keys(Vec<Descriptor>);

impl Keys {
    pub(super) fn with_execution_descriptors(mut self, sparse: Descriptor, batched: Option<Descriptor>) -> Result<Self, StepError> {
        if self.0.len() != super::sbpf_closing::FIRST {
            return Err(StepError::Shape("execution descriptors already assigned"));
        }
        self.0.push(sparse);
        self.0.extend(batched);
        Ok(self)
    }

    pub fn new(fold: Descriptor, closing: Descriptor, orders: Descriptor, rights: Descriptor, rooms: [Descriptor; ROOMS.len()]) -> Self {
        Keys([fold, closing, orders, rights].into_iter().chain(rooms).collect())
    }

    /// Keys of the rooms alone, for a shape, which is of no keys in particular: that of folds and that of closings are not known before it.
    pub(super) fn of_rooms(rooms: [Descriptor; ROOMS.len()]) -> Self {
        let any = || rooms[0].clone();
        Self::new(any(), any(), any(), any(), rooms)
    }

    /// The descriptor of the key with the number `key`.
    pub(super) fn get(&self, key: usize) -> Option<&Descriptor> {
        self.0.get(key)
    }

    /// Those that Lean emitted, from the directory of all (`artifacts/sem_vm/verifier`).
    pub fn read(dir: &std::path::Path) -> Result<Self, String> {
        let keys = Keys(SHAPES.iter().chain(&ROOMS).map(|name| super::closing::descriptor(dir, name)).collect::<Result<_, _>>()?);
        super::sbpf_closing::read_execution(dir, keys)
    }

    /// The descriptor of the proofs of orders ([`super::orders`]).
    pub fn orders(&self) -> &Descriptor {
        &self.0[ORDERS_KEY]
    }

    /// The descriptor of the proofs of a transaction's rights ([`super::rights_proof`]).
    pub fn rights(&self) -> &Descriptor {
        &self.0[RIGHTS_KEY]
    }

    pub(super) fn names(&self) -> Vec<Root> {
        const { assert!(DIGEST_WORDS == 4) };
        self.0.iter().map(Descriptor::digest).collect()
    }

    /// What a fold's statement has of them.
    pub fn digest(&self) -> Root {
        chain(&self.names())
    }
}

/// A fold's program: the fold, whose keys' digest is in its statement ([`fold_book`]), or a *root*, which is of one child and has them in the program
/// ([`FoldBook::read_root`]). A root's statement is a batch's, word for word but for where its run starts, so L1 settles by it as it settles a batch, over whatever tree of
/// batches, folds and closings there is; and it is no child of anything.
pub struct FoldBook {
    program: SemVmProgram,
    fixed: Option<Root>,
    children: usize,
}

/// What the batches of a fold took in and paid, all of them, in order: what its receiver is told.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Flows {
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
}

/// Consecutive batches, proved.
#[derive(Clone, Debug)]
pub struct FoldZk {
    /// The ledger's root after all of them.
    pub post: Root,
    pub acts: u64,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

/// A small batch that leaves no claim, and its instance: any does for a shape.
pub(super) fn any_batch() -> Result<(Root, Child), StepError> {
    let batch = room(ROOMS[0]).ok_or(StepError::Shape("no room of a fold"))?.full()?;
    Ok((batch.inst, batch.prove_child(ROOMS[0], [1; 32])?.0))
}

/// Two small batches, one after the other, of an instance: any two do for a shape.
fn first_two() -> Result<(Root, Child, Child), StepError> {
    let first = room(ROOMS[0]).ok_or(StepError::Shape("no room of a fold"))?.full()?;
    let inst = first.inst;
    let (one, after) = first.prove_child(ROOMS[0], [1; 32])?;
    let (two, _) = Batch::new(inst, &after).prove_child(ROOMS[0], [2; 32])?;
    Ok((inst, one, two))
}

/// The program, as Lean emits it.
pub fn fold_book() -> &'static FoldBook {
    static BOOK: OnceLock<FoldBook> = OnceLock::new();
    BOOK.get_or_init(|| {
        let program = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_fold.semstate")).expect("the emitted fold loads");
        assert_eq!(program.state_abi(), Some(StateAbi { nargs: 8, nouts: 13 }));
        FoldBook { program, fixed: None, children: CHILDREN }
    })
}

impl FoldBook {
    /// The root that Lean emitted for `keys` (`artifacts/sem_vm/solana_squared_root.semstate`). Which keys it has is in the program, whose digest a receiver pins; under others a run of it is refused.
    /// Proofs refer to their program, so it is kept until the process ends.
    pub fn read_root(sem_vm: &std::path::Path, keys: &Keys) -> Result<&'static Self, String> {
        let path = sem_vm.join(ROOT_BOOK);
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/solana-squared-root)", path.display()))?;
        let program = SemVmProgram::from_lean_state_book_bytes(&bytes).map_err(|e| format!("{e:?}"))?;
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts: 13 }) {
            return Err(format!("{}: not a root", path.display()));
        }
        Ok(Box::leak(Box::new(FoldBook { program, fixed: Some(keys.digest()), children: 1 })))
    }

    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// Registry digest pinned by the one-child root book.
    pub(super) fn root_registry(&self) -> Option<Root> {
        self.fixed
    }

    /// The public arguments of a run for the instance `inst` under `keys`.
    fn args(&self, inst: &Root, keys: &Root) -> Vec<u64> {
        if self.fixed.is_some() { inst.to_vec() } else { [*inst, *keys].concat() }
    }

    /// The run's heap (Lean `kidCells`): four cells a child, its base and the number of its key and then, of its claims, deposits and
    /// exits, where their blocks are and how many; the same of the keys; each child's part; the blocks.
    fn arena(&self, keys: &Keys, children: &[&Child]) -> Result<Vec<u64>, SemVmError> {
        let header = (8 * children.len() + 2).next_multiple_of(4);
        let descriptor = |c: &Child| keys.0.get(c.key)
            .filter(|_| c.key < super::sbpf_closing::FIRST && c.key != ORDERS_KEY && c.key != RIGHTS_KEY)
            .ok_or_else(|| SemVmError::Execution("not a span key".into()));
        let mut words = header + 4 * keys.0.len();
        for c in children {
            words += descriptor(c)?.block_words().next_multiple_of(4) + 4 * c.claims.len() + 12 * (c.deposits.len() + c.exits.len());
        }
        let mut heap = Vec::with_capacity(words);
        heap.resize(header, 0);
        for (i, child) in children.iter().enumerate() {
            let base = descriptor(child)?.append_main_block(&mut heap, &child.proof.streams()?)?;
            heap[8 * i..8 * i + 2].copy_from_slice(&[base, child.key as u64]);
        }
        heap.resize(heap.len().next_multiple_of(4), 0);
        fn list(heap: &mut Vec<u64>, at: usize, blocks: impl IntoIterator<Item = Root>) {
            let first = heap.len();
            heap.extend(blocks.into_iter().flatten());
            let count = (heap.len() - first) / 4;
            heap[at..at + 2].copy_from_slice(&[first as u64 / 2, count as u64]);
        }
        for (i, child) in children.iter().enumerate() {
            list(&mut heap, 8 * i + 2, child.claims.iter().copied());
            list(&mut heap, 8 * i + 4, child.deposits.iter().flat_map(|x| x.blocks(1)));
            list(&mut heap, 8 * i + 6, child.exits.iter().flat_map(|x| x.blocks(2)));
        }
        list(&mut heap, 8 * children.len(), keys.0.iter().map(Descriptor::digest));
        debug_assert_eq!(heap.len(), words);
        Ok(heap)
    }

    fn execute(&self, inst: &Root, keys: &Root, pre: Root, heap: Vec<u64>) -> Result<SemExecution, SemVmError> {
        self.program.execute_with_args(ENTRY, 0, 0, &self.args(inst, keys), FUEL, pre, heap)
    }

    /// The run on `children`, one after the other, of the instance `inst`.
    fn run(&self, inst: &Root, keys: &Keys, children: &[&Child]) -> Result<SemExecution, StepError> {
        if children.len() != self.children {
            return Err(StepError::Shape("not as many children as the fold has"));
        }
        if self.fixed.is_some_and(|k| k != keys.digest()) {
            return Err(StepError::Shape("a root of other keys"));
        }
        let mut laps = dsig_slab::slab::PhaseTimer::start();
        let heap = self.arena(keys, children)?;
        laps.lap("fold: the children's streams and the heap");
        let exec = self.execute(inst, &keys.digest(), children[0].statement().pre_root, heap)?;
        laps.lap("fold: the run");
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Prove that `children`, one after the other, are batches of the instance `inst`.
    pub fn prove(&self, inst: &Root, keys: &Keys, children: &[&Child], profile: BinZkProfile, entropy: [u8; 32]) -> Result<FoldZk, StepError> {
        let exec = self.run(inst, keys, children)?;
        let s = &exec.statement;
        let options = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy);
        Ok(FoldZk { post: s.settled_root, acts: s.outs[0], ret0: s.ret0, fuel_out: s.fuel_out, proof: self.program.prove(&exec, &options)? })
    }

    /// The same as a child of another fold: a transparent proof in the room of folds. It names what all of them leave and move.
    pub fn prove_child(&'static self, inst: &Root, keys: &Keys, children: &[&Child], entropy: [u8; 32]) -> Result<Child, StepError> {
        self.prove_in(inst, keys, children, FOLD_OPENING, &fold_room(), entropy)
    }

    fn prove_in(&'static self, inst: &Root, keys: &Keys, children: &[&Child], opening: LastOpening, room: &SemTileCounts, entropy: [u8; 32]) -> Result<Child, StepError> {
        let proof = LastWireProof::of(&self.program, self.run(inst, keys, children)?, opening, room, entropy)?;
        let all = |of: fn(&Child) -> &[Crossing]| children.iter().flat_map(|c| of(c).iter().cloned()).collect();
        Ok(Child {
            proof,
            key: FOLD_KEY,
            claims: children.iter().flat_map(|c| c.claims.iter().copied()).collect(),
            deposits: all(|c| &c.deposits),
            exits: all(|c| &c.exits),
        })
    }

    /// What Lean reads of the shape of a fold's proof in the room of folds. `rooms` are the rooms' descriptors; the shape is of no
    /// keys in particular, and the first is not known before it.
    pub fn shape_files(&'static self, rooms: [Descriptor; ROOMS.len()]) -> Result<Vec<(&'static str, String)>, StepError> {
        self.shape_files_in(rooms, FOLD_OPENING, &fold_room())
    }

    fn shape_files_in(&'static self, rooms: [Descriptor; ROOMS.len()], opening: LastOpening, room_of: &SemTileCounts) -> Result<Vec<(&'static str, String)>, StepError> {
        let keys = Keys::of_rooms(rooms);
        let (inst, one, two) = first_two()?;
        Ok(self.prove_in(&inst, &keys, &[&one, &two], opening, room_of, [3; 32])?.proof.files()?)
    }

    /// Prove for L1 what `child` says of the instance `inst`: a proof in the room [`ROOT`], which L1 settles as it settles a batch's. Of a root alone.
    pub fn prove_l1(&'static self, inst: &Root, keys: &Keys, child: &Child, opening: Opening1, entropy: [u8; 32]) -> Result<L1Proof, StepError> {
        if self.fixed.is_none() {
            return Err(StepError::Shape("a fold that is no root"));
        }
        Ok(L1Proof::of(&self.program, self.run(inst, keys, &[child])?, opening, &root_room(), entropy)?)
    }

    /// The key under which L1 checks a root, given its room's programs: read off a proof of one, as every key is off a proof of its room.
    ///
    /// It is at [`Opening1::EVERYDAY`], the target of the proofs under it. [`Opening1::COMMON`] would be a fifth smaller and say less: it bounds each round by `2^-128`, counts the grinding whole and grants an
    /// adversary no queries, which is 58 queries at this rate; 80 bits against `2^40` quantum queries are `2^-168` a round with half of the grinding, and 85.
    pub fn root_key(&'static self, keys: &Keys, programs: &Programs) -> Result<Vec<u64>, StepError> {
        let (inst, child) = any_batch()?;
        Ok(self.prove_l1(&inst, keys, &child, Opening1::EVERYDAY, [4; 32])?.key(programs)?)
    }

    /// What `ssq-l1-emit` reads of the room [`ROOT`]. The shape is of the room's counts, so any batch has it.
    pub fn root_shape_files(&'static self, keys: &Keys) -> Result<Vec<(&'static str, String)>, StepError> {
        let (inst, child) = any_batch()?;
        shape_files_of_run(&self.program, self.run(&inst, keys, &[&child])?, &root_room())
    }

    /// Check that batches of `inst` take the ledger under `pre` to one under `f.post`, leave the claims whose digests are `claims` and have the
    /// flows `by`, all in order; `keys` is [`Keys::digest`]. The claims are still to be checked; with none, nothing is.
    #[allow(clippy::too_many_arguments)]
    pub fn verify(&self, inst: &Root, keys: &Root, pre: &Root, claims: &[Root], by: &Flows, profile: BinZkProfile, f: &FoldZk) -> Result<(), SemVmError> {
        if by.deposits.iter().chain(&by.exits).any(|x| x.lamports() >= LIMIT) {
            return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
        }
        let mut statement = batch_statement(inst, pre, &f.post, f.acts, &chain(claims), [&by.deposits, &by.exits], [FUEL, f.ret0, f.fuel_out]);
        statement.entry_region = ENTRY;
        statement.args = self.args(inst, keys);
        self.program.verify(&statement, &f.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }
}

#[cfg(test)]
mod tests {
    use super::super::closing::{Shown, closing_book};
    use super::super::span::Span;
    use super::super::{Auth, Keys as Signers, Moves, StepLeg, Transaction, ZERO, account, tx_of};
    use super::*;

    const E80: BinZkProfile = BinZkProfile::Everyday80;
    const INST: Root = [11, 22, 33, 44];
    const A: Root = [1, 0, 0, 0];
    const B: Root = [2, 0, 0, 0];
    const L1: Root = [900, 0, 0, 0];

    fn verifier_dir() -> std::path::PathBuf {
        std::env::var_os("SSQ_VERIFIER_DIR").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm/verifier").into(), Into::into)
    }

    /// The descriptor emitted for `name`: `fold`, `below`, `orders`, or a room.
    fn descriptor(name: &str) -> Descriptor {
        let path = verifier_dir().join(name).join("verifier.desc");
        Descriptor::from_bytes(&std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/verifier)", path.display()))).unwrap()
    }

    /// The descriptors of the spans alone, before any of executions.
    fn span_keys() -> Keys {
        Keys(SHAPES.iter().chain(&ROOMS).map(|n| descriptor(n)).collect())
    }

    /// The tree that the emitted root has as a constant, with the descriptors of executions that are there.
    fn keys() -> Keys {
        super::super::sbpf_closing::read_execution(&verifier_dir(), span_keys()).unwrap()
    }

    /// The keys of `a` and `b`, and a ledger that holds nothing but their accounts.
    fn setup() -> ([Signers; 2], Ledger) {
        let keys = [1, 2].map(|n| Signers::new([n; 32]));
        let accounts = vec![(A, account(&keys[0].vk(), &ZERO)), (B, account(&keys[1].vk(), &ZERO))];
        (keys, Ledger::genesis(accounts, &[]).unwrap())
    }

    /// A transaction of `legs`, each an account and what it gains in lamports, signed or left as claims.
    fn transact(b: &mut Batch, keys: &[Signers; 2], salt: [u64; 2], legs: &[(usize, i64)], exits: Vec<Crossing>, fee: u64, signed: bool) {
        let salt = [salt[0], salt[1], 0, 0];
        let of = |i: usize| [A, B][i];
        let tx = tx_of(&salt, &exits, legs.iter().map(|g| of(g.0)));
        let legs = legs
            .iter()
            .map(|&(i, d)| {
                let (key, commitment, moves) = (of(i), [salt[1], i as u64, 0, 0], Moves::lamports(d));
                let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
                let m = b.leg_digest(&tx, &key, &commitment, &moves).unwrap();
                let auth = if signed { Auth::Signed(keys[i].sign(nonce, &m).unwrap()) } else { Auth::Claimed };
                StepLeg { key, commitment, moves, auth }
            })
            .collect();
        b.transaction(&Transaction { salt, legs, exits, fee, ..Transaction::default() }).unwrap();
    }

    /// A batch of the room `small`, from `from`, of the kind `kind`. The kinds have nothing in common but the room:
    /// `0` a deposit to `a`, a transfer of `n` to `b` with a fee of 5, and an exit of `n - 50` from `b`;
    /// `1` a tick and a transfer of `n` whose two legs nobody signed, which leaves two claims;
    /// `2` a deposit alone.
    fn batch(from: &Ledger, keys: &[Signers; 2], inst: Root, kind: u8, n: u64) -> Batch {
        let mut b = Batch::new(inst, from);
        match kind {
            0 => {
                b.deposit(A, 1_000 + n).unwrap();
                transact(&mut b, keys, [70, n], &[(0, -(n as i64) - 5), (1, n as i64)], vec![], 5, true);
                transact(&mut b, keys, [71, n], &[(1, 50 - n as i64)], vec![Crossing::value(L1, n - 50)], 0, true);
            }
            1 => {
                b.tick();
                transact(&mut b, keys, [72, n], &[(0, -(n as i64)), (1, n as i64)], vec![], 0, false);
            }
            _ => b.deposit(B, n).unwrap(),
        }
        b
    }

    /// Batches of the kinds and rooms `kinds`, each from where the one before ends, proved; and the same batches as a span.
    fn children(inst: Root, kinds: &[(u8, &str)]) -> (Ledger, Vec<Child>, Span) {
        let (keys, from) = setup();
        let (mut at, mut made, mut span) = (from.clone(), Vec::new(), None::<Span>);
        for (i, (kind, room)) in kinds.iter().enumerate() {
            let b = batch(&at, &keys, inst, *kind, 300 + 144 * i as u64);
            match &mut span {
                None => span = Some(Span::new(b.clone())),
                Some(s) => s.push(b.clone()).unwrap(),
            }
            let (child, next) = b.prove_child(room, [i as u8 + 1; 32]).unwrap();
            made.push(child);
            at = next;
        }
        (from, made, span.unwrap())
    }

    fn told(children: &[&Child]) -> (Vec<Root>, Flows) {
        let claims = children.iter().flat_map(|c| c.claims.clone()).collect();
        let all = |of: fn(&Child) -> &Vec<Crossing>| children.iter().flat_map(|c| of(c).clone()).collect();
        (claims, Flows { deposits: all(|c| &c.deposits), exits: all(|c| &c.exits) })
    }

    /// The words of a fold's statement that a span's has: all but where a run starts, what it returns and the fuel it leaves, and
    /// the keys.
    fn spans(s: &SemVmStatement) -> (Root, Root, Vec<u64>, Vec<u64>) {
        (s.pre_root, s.settled_root, s.args[..4].to_vec(), s.outs.clone())
    }

    /// What the program refuses when its prover skips every check of its own: batches that do not follow one another, or are of another
    /// instance, a changed word of each kind that a child's part holds, a key that is another shape's, other keys than the statement's,
    /// and blocks that are not the child's.
    #[test]
    fn the_program_checks_its_children() {
        let (book, keys) = (fold_book(), keys());
        let (from, kids, span) = children(INST, &[(0, "small"), (1, "open"), (2, "small")]);
        let [one, two, three] = [&kids[0], &kids[1], &kids[2]];
        let name = keys.digest();
        let outcome = |inst: &Root, pre: Root, heap: Vec<u64>| book.execute(inst, &name, pre, heap).ok().map(|e| e.statement.outcome);
        let heap = book.arena(&keys, &[one, two]).unwrap();
        let exec = book.run(&INST, &keys, &[one, two]).unwrap();
        for (r, lanes) in book.program.regions().iter().zip(&exec.activation_counts) {
            println!("fold {:<20} {lanes:>6} lanes of {:>4} words", r.name, r.system.word_count);
        }
        println!("fold: a heap of {}, {} hashes", heap.len(), exec.hash_ops.len());
        // What a fold of folds states is what the span of all the batches states; here, of the first two.
        let two_of = children(INST, &[(0, "small"), (1, "open")]).2;
        assert_eq!(spans(&exec.statement), spans(&two_of.whole().run().unwrap().statement));
        assert_ne!(spans(&exec.statement), spans(&span.whole().run().unwrap().statement));
        // Any two batches that follow one another, of whatever rooms.
        assert_eq!(outcome(&INST, two.statement().pre_root, book.arena(&keys, &[two, three]).unwrap()), Some(SemOutcome::Ok));
        let refused = |inst: &Root, pre: Root, heap: Vec<u64>| outcome(inst, pre, heap) != Some(SemOutcome::Ok);
        let pre = from.root();
        assert!(!refused(&INST, pre, heap.clone()));
        assert!(refused(&INST, two.statement().pre_root, heap.clone()));
        assert!(refused(&[1; 4], pre, heap.clone()));
        for pair in [[one, one], [two, one], [two, two], [one, three]] {
            assert!(refused(&INST, pair[0].statement().pre_root, book.arena(&keys, &pair).unwrap()));
        }
        // A good batch of another instance after a good batch of this one.
        let (_, other, _) = children([5; 4], &[(0, "small"), (1, "open")]);
        assert!(refused(&INST, pre, book.arena(&keys, &[one, &other[1]]).unwrap()));
        // The second child's part: its descriptor, its streams by the descriptor's head, its registers, its out record.
        let base = 2 * heap[8] as usize;
        let head = |i: usize| base + heap[base + i] as usize;
        let out = base + 2 * heap[base + 9] as usize;
        // The blocks: the second child's two claims, and the first's deposit and exit, three blocks each; and the keys.
        let list = |at: usize| (2 * heap[at] as usize, heap[at + 1] as usize);
        assert_eq!([list(8 + 2).1, list(4).1, list(6).1, list(2).1, list(8 + 4).1, list(16).1], [2, 3, 3, 0, 0, keys.0.len()]);
        for (what, at) in [
            ("a call", head(2) + 3),
            ("the header", head(4) + 30),
            ("a message", head(4) + 900),
            ("a drawn word", head(5) + 100),
            ("an exported claim", head(10) + 2),
            ("a tree's block", head(13) + 5),
            ("a register", base + 2 * heap[base + 8] as usize + 4 * 9),
            ("the name", out + 1),
            ("the root after", out + 4 + 12),
            ("the number of its key", 9),
            ("where the out record is", base + 9),
            ("a claim's digest", list(8 + 2).0 + 4),
            ("a deposit's amount", list(4).0 + 9),
            ("an exit's receiver", list(6).0),
            ("a key", list(16).0 + 9),
        ] {
            let mut heap = heap.clone();
            heap[at] ^= 1;
            assert!(refused(&INST, pre, heap), "{what}");
        }
        // Fewer blocks than a child has, more, and one child's blocks said to be another's; a key left out.
        for (what, at, to) in [
            ("a claim left out", 8 + 3, 1),
            ("a claim too many", 8 + 3, 3),
            ("no deposit", 5, 0),
            ("the second child's claims as the first's", 3, 2),
            ("a key left out", 17, keys.0.len() as u64 - 1),
        ] {
            let mut heap = heap.clone();
            heap[at] = to;
            if what.starts_with("the second") {
                heap[2] = heap[8 + 2];
            }
            assert!(refused(&INST, pre, heap), "{what}");
        }
    }

    /// Batches of two rooms, one of which leaves claims, in a tree three deep: two folds of batches, the fold of those, and the fold of that
    /// and a batch. Each states what the span of the batches below it states. A fold beside a batch is as good a pair as two of either;
    /// folds in the wrong order, or made under other keys, are not.
    #[test]
    fn folds_fold() {
        let (book, keys) = (fold_book(), keys());
        let (_, kids, span) = children(INST, &[(0, "small"), (1, "open"), (0, "open"), (2, "small"), (0, "small")]);
        let four = children(INST, &[(0, "small"), (1, "open"), (0, "open"), (2, "small")]).2;
        let fold = |what: &str, two: [&Child; 2], seed: u8| {
            let t = std::time::Instant::now();
            let c = book.prove_child(&INST, &keys, &two, [seed; 32]).unwrap();
            println!("{what}: proved in {:.1?}, {} bytes", t.elapsed(), c.proof.proof.to_bytes().len());
            let t = std::time::Instant::now();
            c.proof.verify().unwrap();
            println!("{what}: checked in {:.1?}", t.elapsed());
            c
        };
        let left = fold("a fold of batches", [&kids[0], &kids[1]], 21);
        let right = fold("a fold of batches", [&kids[2], &kids[3]], 22);
        assert!(book.run(&INST, &keys, &[&left, &kids[2]]).is_ok());
        assert!(matches!(book.run(&INST, &keys, &[&right, &left]), Err(StepError::Refused)));
        let others = Keys::new(descriptor("fold"), descriptor("closing"), descriptor("orders"), descriptor("rights"), [descriptor("open"), descriptor("small")]);
        assert!(matches!(book.run(&INST, &others, &[&left, &right]), Err(StepError::Refused)));
        let top = fold("a fold of folds", [&left, &right], 23);
        assert_eq!(spans(top.statement()), spans(&four.whole().run().unwrap().statement));
        let exec = book.run(&INST, &keys, &[&top, &kids[4]]).unwrap();
        println!("a fold of a fold of folds: {:?} lanes, a heap of {}, {} hashes", exec.activation_counts, exec.arena_words.len(), exec.hash_ops.len());
        assert_eq!(spans(&exec.statement), spans(&span.whole().run().unwrap().statement));
        assert_eq!(exec.statement.args[4..], keys.digest());
    }

    /// Exercise the verifier regions for each pairing of child shapes within the list budget.
    #[test]
    fn the_room_holds_any_two_children() {
        let (book, keys, room) = (fold_book(), keys(), fold_room());
        let (_, kids, _) = children(INST, &[(0, "small"), (1, "small"), (0, "open"), (1, "open"), (0, "small"), (0, "open")]);
        let mut small = vec![];
        let mut holds = |what: &str, two: [&Child; 2]| {
            let c = SemTileCounts::of(&book.run(&INST, &keys, &two).unwrap());
            println!("{what}: {:?}, {} words, {} hashes", c.activations, c.arena_words, c.hash_ops);
            if !c.fits(&room) {
                small.push(what.to_string());
            }
        };
        for i in 0..5 {
            holds(["small, small", "small, open", "open, open", "open, small", "small, open"][i], [&kids[i], &kids[i + 1]]);
        }
        let fold = |i: usize| book.prove_child(&INST, &keys, &[&kids[i], &kids[i + 1]], [i as u8 + 50; 32]).unwrap();
        let (left, right) = (fold(1), fold(3));
        holds("fold, fold", [&left, &right]);
        holds("small, fold", [&kids[0], &left]);
        holds("fold, open", [&left, &kids[3]]);
        let closed = |c: &Child, seed: u8| closing_book().prove_child(&INST, &keys, c, &vec![Shown::Left; c.claims.len()], [seed; 32]).unwrap();
        let (left_closed, right_closed) = (closed(&left, 60), closed(&right, 61));
        holds("closing, closing", [&left_closed, &right_closed]);
        holds("closing, fold", [&left_closed, &right]);
        holds("small, closing", [&kids[0], &left_closed]);
        assert!(small.is_empty(), "the room is too small for {small:?}");
        // What a run on one of them takes is half of what one on two alike takes, but for the lists: a root's room has that.
        let root = FoldBook::read_root(std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm")), &keys).unwrap();
        for (what, c) in [("small", &kids[0]), ("open", &kids[2]), ("fold", &left), ("closing", &left_closed)] {
            let c = SemTileCounts::of(&root.run(&INST, &keys, &[c]).unwrap());
            println!("a root of {what}: {:?}, {} words, {} hashes", c.activations, c.arena_words, c.hash_ops);
            assert!(c.fits(&root_room()), "a root's room is too small for {what}");
        }
    }

    #[test]
    fn fold_plan_reserves_each_terminal_and_checks_exit_count() {
        // Fill the room exactly with one deposit plus claims, then exceed each independent bound.
        let batch = Told { inst: INST, pre: A, post: A, acts: 1, claims: vec![B], deposits: vec![], exits: vec![] };
        let mut prefix = Told { claims: vec![], deposits: vec![Crossing::value(L1, 1)], ..batch.clone() };
        let mut plan = prefix.plan();
        for _ in 0..1_009 - 3 {
            plan = plan.then(&batch).unwrap();
        }
        prefix.claims.resize(1_009 - 4, B);
        prefix.acts += prefix.claims.len() as u64;
        assert_eq!(plan, prefix.then(&batch).unwrap().plan());
        assert_eq!(plan.blocks, 1_009);
        assert!(plan.then(&batch).is_none());
        for blocks in 1_010..=1_019 {
            let tail = Told { claims: vec![B; blocks - 1_008], ..batch.clone() };
            assert!(prefix.then(&tail).is_none(), "{blocks} payload blocks");
        }
        let mut exits = Told { exits: vec![Crossing::value(L1, 1); dsig_solana_wire::bridge_vault::MAX_EXITS], ..batch.clone() };
        let full = exits.plan();
        assert!(full.then(&batch).is_some());
        exits.exits.truncate(1);
        assert!(full.then(&exits).is_none());
        assert!(batch.plan().then(&Told { acts: u64::MAX, ..batch.clone() }).is_none());
        assert!(batch.plan().then(&Told { inst: B, ..batch.clone() }).is_none());
    }

    /// Compare the planner with the actual emitted fold, including an execution one lane too large to prove.
    #[test]
    fn the_room_holds_any_two_children_up_to_the_payload_limit() {
        let (book, room) = (fold_book(), fold_room());
        let keys = span_keys().with_execution_descriptors(descriptor("orders"), Some(descriptor("orders"))).unwrap();
        let (signers, mut at) = setup();
        // Seven open batches of 126 blocks and an eighth of 124 blocks (1,006 total).
        let mut prefix = None::<(Told, Child)>;
        for i in 0..8 {
            let mut b = Batch::new(INST, &at);
            for j in 0..4 {
                let n = 4 * i + j;
                b.deposit(A, 16).unwrap();
                b.deposit([100 + n, 0, 0, 0], 1).unwrap();
                b.arrive([200 + n, 0, 0, 0], 1, ZERO, [5; 4]).unwrap();
                b.send_back(A, 1, ZERO, [5; 4]).unwrap();
                transact(&mut b, &signers, [73, n], &[(0, -5), (1, 1)], vec![Crossing::value(L1, 1); 4], 0, false);
            }
            let extra = if i == 7 { 2 } else { 3 };
            for j in 0..extra {
                transact(&mut b, &signers, [75, 3 * i + j], &[(0, -1), (1, 1)], vec![], 0, false);
            }
            let t = b.proving_tape().told().unwrap();
            assert_eq!((t.deposits.len(), t.exits.len(), t.claims.len()), (16, 20, 12 + 2 * extra as usize));
            let (child, post) = b.prove_child("open", [70 + i as u8; 32]).unwrap();
            at = post;
            prefix = Some(match prefix {
                None => (t, child),
                Some((prev, left)) => (prev.then(&t).unwrap(), book.prove_child(&INST, &keys, &[&left, &child], [80 + i as u8; 32]).unwrap()),
            });
        }
        let (prev, left) = prefix.unwrap();
        assert_eq!(prev.plan().blocks, 1_006);
        // A deposit and no claim, or one. The last child's empty lists still need their final lanes.
        for (blocks, legs, fee) in [(1_009, vec![], 0), (1_010, vec![(0, -1)], 1)] {
            let mut b = Batch::new(INST, &at);
            b.deposit(A, 1).unwrap();
            if !legs.is_empty() {
                transact(&mut b, &signers, [74, blocks as u64], &legs, vec![], fee, false);
            }
            let tail = b.proving_tape().told().unwrap();
            assert_eq!(prev.plan().blocks + tail.plan().blocks, blocks);
            let (right, _) = b.prove_child("small", [90 + legs.len() as u8; 32]).unwrap();
            let actual = SemTileCounts::of(&book.run(&INST, &keys, &[&left, &right]).unwrap());
            println!("{blocks} payload blocks: {actual:?}");
            assert_eq!(actual.activations.last().copied(), Some(blocks + 15));
            assert_eq!(actual.fits(&room), blocks <= 1_009);
            assert_eq!(prev.plan().then(&tail).is_some(), actual.fits(&room));
            assert_eq!(prev.then(&tail).is_some(), actual.fits(&room));
            let mut extra_lane = room.clone();
            *extra_lane.activations.last_mut().unwrap() += 1;
            assert!(actual.fits(&extra_lane));
        }
    }

    /// A child goes from who proves it to who folds it as bytes, and is read as what the reader knows that it has to say. Of two batches it is what two children of one each say, folded or proved
    /// as one. One that says another thing, or that is of another key, holds no more.
    #[test]
    fn a_child_is_what_its_reader_knows() {
        let keys = keys();
        let (signers, from) = setup();
        let one = batch(&from, &signers, INST, 0, 300);
        let two = batch(one.ledger(), &signers, INST, 1, 444);
        let (mut both, next) = (one.proving_tape(), two.proving_tape());
        let told = both.told().unwrap().then(&next.told().unwrap()).unwrap();
        assert!(next.told().unwrap().then(&both.told().unwrap()).is_none(), "the other way round they do not go on");
        both.push(next).unwrap();
        assert_eq!(both.told().unwrap(), told);
        let made = both.prove_child("open", [9; 32]).unwrap();
        let bytes = made.to_bytes();
        let read = Child::read(&bytes, &keys, &told).unwrap();
        assert_eq!((read.statement(), read.key), (made.statement(), 5));
        read.holds().unwrap();
        assert!(Child::read(&bytes, &keys, &Told { acts: told.acts + 1, ..told.clone() }).unwrap().holds().is_err());
        assert!(Child::read(&bytes, &keys, &Told { claims: vec![], ..told.clone() }).unwrap().holds().is_err());
        for key in [0u8, 1, 4] {
            assert!(Child::read(&[&[key][..], &bytes[1..]].concat(), &keys, &told).unwrap().holds().is_err(), "key {key}");
        }
        for key in [2u8, 3, 6] {
            assert!(Child::read(&[&[key][..], &bytes[1..]].concat(), &keys, &told).is_none(), "key {key}");
        }
        assert!(Child::read(&bytes[..bytes.len() - 1], &keys, &told).is_none());
    }

    /// The hiding proof of a fold of batches: its receiver checks it against the two roots, the keys, the claims and the flows, and
    /// against nothing else.
    #[test]
    fn a_folds_receiver_holds_one_proof() {
        let (book, keys) = (fold_book(), keys());
        let (from, kids, _) = children(INST, &[(0, "small"), (1, "small")]);
        let kids: Vec<&Child> = kids.iter().collect();
        let (claims, flows) = told(&kids);
        let t = std::time::Instant::now();
        let z = book.prove(&INST, &keys, &kids, E80, [3; 32]).unwrap();
        println!("proved in {:.1?}, {} bytes", t.elapsed(), z.proof.byte_len());
        let ok = |keys: &Root, pre: &Root, claims: &[Root], by: &Flows, z: &FoldZk| book.verify(&INST, keys, pre, claims, by, E80, z).is_ok();
        let t = std::time::Instant::now();
        assert!(ok(&keys.digest(), &from.root(), &claims, &flows, &z));
        println!("checked in {:.1?}", t.elapsed());
        assert!(!ok(&[7; 4], &from.root(), &claims, &flows, &z));
        assert!(!ok(&keys.digest(), &kids[1].statement().pre_root, &claims, &flows, &z));
        assert!(!ok(&keys.digest(), &from.root(), &claims[..1], &flows, &z));
        assert!(!ok(&keys.digest(), &from.root(), &[claims[1], claims[0]], &flows, &z));
        assert!(!ok(&keys.digest(), &from.root(), &claims, &Flows { deposits: vec![], ..flows.clone() }, &z));
        assert!(!ok(&keys.digest(), &from.root(), &claims, &flows, &FoldZk { acts: z.acts + 1, ..z.clone() }));
    }

    /// A room and an opening for folds: `FOLD_TRY` is the opening's `rate,grinding,final,first,fold`, `FOLD_COUNTS` the regions' lanes, the
    /// arena's words and the hashes. Without a descriptor in `SSQ_VERIFIER_DIR/fold`, or with `FOLD_SHAPE`, this writes the shape there;
    /// with one, it proves two folds in the room, and says what a fold of them takes.
    #[test]
    #[ignore = "tries a room for folds; prints"]
    fn a_room_for_folds() {
        let numbers = |var: &str| -> Vec<usize> { std::env::var(var).unwrap_or_else(|_| panic!("{var}")).split(',').map(|n| n.parse().unwrap()).collect() };
        let o = numbers("FOLD_TRY");
        let opening = LastOpening::paths(TableOpening { log_inv_rate: o[0], grinding: o[1] as u32, final_vars: o[2], first_fold: o[3], fold: o[4] });
        let c = numbers("FOLD_COUNTS");
        let counts = SemTileCounts { activations: c[..11].to_vec(), arena_words: c[11], hash_ops: c[12] };
        let book = fold_book();
        if std::env::var_os("FOLD_SHAPE").is_some() {
            let dir = std::path::PathBuf::from(std::env::var_os("SSQ_VERIFIER_DIR").unwrap()).join("fold");
            std::fs::create_dir_all(&dir).unwrap();
            for (name, text) in book.shape_files_in(ROOMS.map(descriptor), opening, &counts).unwrap() {
                std::fs::write(dir.join(name), text).unwrap();
            }
            return;
        }
        let keys = keys();
        let (_, kids, _) = children(INST, &[(0, "small"), (1, "open"), (0, "open"), (2, "small")]);
        let mut folds = Vec::new();
        for (i, pair) in kids.chunks(2).enumerate() {
            let t = std::time::Instant::now();
            let c = book.prove_in(&INST, &keys, &[&pair[0], &pair[1]], opening, &counts, [i as u8 + 40; 32]).unwrap();
            println!("fold {i}: proved in {:.1?}, {} bytes, {:?}", t.elapsed(), c.proof.proof.to_bytes().len(), c.proof.permutations().unwrap());
            let params = c.proof.params().unwrap();
            println!("a table of 2^{}, {} queries, folds {:?}", params.word_vars + 6, params.queries, params.fold_schedule);
            c.proof.verify().unwrap();
            folds.push(c);
        }
        let exec = book.run(&INST, &keys, &[&folds[0], &folds[1]]).unwrap();
        println!("COUNTS {:?} arena {} hashes {}", exec.activation_counts, exec.arena_words.len(), exec.hash_ops.len());
    }
}
