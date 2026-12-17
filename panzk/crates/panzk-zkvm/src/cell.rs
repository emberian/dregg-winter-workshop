//! Cells: histories of a Lean-compiled class in the recursive cycle
//! (`lean/PanZk/Bushel/Cell.lean`).
//!
//! A [`Class`] is a compiled bushel operation registered as a cycle program:
//! the `WPRG` bytes Lean compiled, under the ports Lean emitted for them. A
//! [`Cell`] is one history of a class: the state its calls have reached and a
//! receipt of that history. The receipt, not a journal kept by a host, is
//! what another party checks, so a cell is a value: it can be handed over
//! ([`Cell::adopt`]), and two holders of one cell can each advance their copy
//! ([`Cell::fork`]).
//!
//! **A call is taken at once and proved later.** [`Cell::call`] runs the
//! program on the cell's state and the call's words, with the witness
//! compiler the registration itself uses, and moves the cell to the state the
//! program commits. [`Cell::attest`] then proves the calls taken since the
//! last receipt, one cycle step each. Between the two the cell holds the
//! words of the unproved calls; the statement they reach ([`Cell::tip`]) is
//! the statement the next receipt proves, because the digest of a history is
//! a function of its published words.
//!
//! **Refusals.** A total class decides every call: a refused call is a step
//! that leaves the state words as they were and publishes its reason in a
//! result word, and it is recorded like an accepted one. A program that
//! rejects its words has no step at all ([`CellError::NoTurn`]): nothing is
//! recorded and nothing can be proved.
//!
//! **Authority.** [`Cell::call`] takes an [`AuthCtx`], which only an Authmesh
//! verifier or an embedder answering for a grant can make, on this cell. The
//! call's words are the selector, which is also the grant's operation bit,
//! the operands, and the five words the class reads of the context: caller,
//! the principal the operation is done for, the first unit and the end of the
//! grant's slice, and the verified era. The receipt proves the program ran on
//! those published words. It does not prove that a verifier produced them: a
//! receiver that needs that checks each call's presentation and compares the
//! context it verified with the published words ([`Class::replay`]).
//!
//! **Joins.** A class with a Join program ([`Class::kit_tree`]) is
//! registered as a tree: a cell's receipt may also be the Join of two
//! receipts ([`Cell::join`]), the Join program deciding on the two proved
//! states and leaving the state of the second. The capability's Join
//! (`PanZk.Bushel.Cap.join`) vouches a derived child against its parent.
//!
//! What a receipt states is `PanZk.Bushel.Cell.history`: an accepted receipt
//! of size `n` is the root of a tree of `n` turns of the class.

use crate::bushel_host::{AuthCtx, TabState, Target};
use crate::word_ivc::cycle::{StepProgram, class_step, tab_step};
use crate::word_ivc::{Tip, WordIvcError};
use dsig_field::keccak::{Digest, digest50_framed, digest50_to_words};
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::{Capacity, Cycle, Start};

#[derive(Debug)]
pub enum CellError {
    /// The class's bytes or ports do not register.
    Program(WordIvcError),
    /// The class does not have one application per step, or the genesis or a
    /// call has the wrong number of words.
    Shape,
    /// The program has no step on these words from this state.
    NoTurn,
    /// The context was verified for a call on another object.
    WrongTarget,
    /// The call count of the history is exhausted.
    Exhausted,
    /// A Join needs a class registered with a Join program and two cells
    /// with no calls waiting to be proved.
    NoJoin,
    /// A receipt is not a history of this class reaching the tip it is
    /// shown for, or a step could not be proved.
    Receipt(StepError),
}

/// What one call published and the state it left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Turn {
    pub public: Vec<u64>,
    pub after: Vec<u64>,
}

/// A compiled operation with the keys of its cycle. Registering builds the
/// keys, which is the expensive part; a class is registered once and serves
/// every cell that starts at its genesis state.
pub struct Class {
    step: StepProgram,
    /// The Join program of a tree registration.
    join: Option<StepProgram>,
    cycle: Cycle,
    genesis: Tip,
    args: usize,
}

impl Class {
    /// Register `step` with cells starting at `genesis`.
    pub fn register(step: StepProgram, genesis: Vec<u64>) -> Result<Self, CellError> {
        Self::register_with(step, None, genesis)
    }

    /// Register `step`, and with a Join program `join` a tree
    /// (`Cycle::register_tree`), with cells starting at `genesis`.
    fn register_with(step: StepProgram, join: Option<StepProgram>, genesis: Vec<u64>) -> Result<Self, CellError> {
        let p = step.program();
        if p.copies() != 1 || genesis.len() != p.state_words() {
            return Err(CellError::Shape);
        }
        let args = step.given_words() - p.state_words();
        let cycle = match &join {
            None => Cycle::register(p.clone(), genesis.clone()),
            Some(j) => Cycle::register_tree(p.clone(), j.program().clone(), Start::Constant(genesis.clone())),
        }
        .map_err(CellError::Receipt)?;
        let genesis = Tip::genesis(p, genesis).map_err(CellError::Receipt)?;
        Ok(Self { step, join, cycle, genesis, args })
    }

    /// Register the operation whose compiled `WPRG` bytes are `wprg`, under
    /// the cell ports `ports` Lean emitted for it
    /// (`PanZk.Bushel.Cell.ports`, as `PanZk.Zkvm.CycleTab.encodePorts`
    /// writes them).
    pub fn from_lean(wprg: &[u8], ports: &[u8], genesis: Vec<u64>) -> Result<Self, CellError> {
        Self::register(class_step(wprg, ports).map_err(CellError::Program)?, genesis)
    }

    /// Register a class written with the Lean class kit
    /// (`PanZk.Bushel.Kit.Class`): its compiled bytes under its cell ports,
    /// at the start of all zero words. One registration serves every cell
    /// of the class: a cell is vacant until its opening call names it, and
    /// the Lean theorems about a class's receipts are stated at this start
    /// (`Voice.receipt_latch`, `Cap.receipt_lineage`).
    pub fn kit(wprg: &[u8], ports: &[u8]) -> Result<Self, CellError> {
        let step = class_step(wprg, ports).map_err(CellError::Program)?;
        let vacant = vec![0; step.program().state_words()];
        Self::register(step, vacant)
    }

    /// [`Self::kit`] for a class with Joins (`PanZk.Bushel.Kit.Join`): its
    /// step `(wprg, ports)` and its Join program `join`, registered as a
    /// tree at the start of all zero words. The Join program's state in is
    /// two states of the class and its state out one
    /// (`PanZk.Bushel.Cell.joinPorts`); it publishes its one argument word,
    /// the kind of Join, which the statement follows with zeros up to the
    /// step's published width. Every key of a tree is over the wide table.
    pub fn kit_tree(step: (&[u8], &[u8]), join: (&[u8], &[u8])) -> Result<Self, CellError> {
        let step = class_step(step.0, step.1).map_err(CellError::Program)?;
        let join = class_step(join.0, join.1).map_err(CellError::Program)?;
        let vacant = vec![0; step.program().state_words()];
        Self::register_with(step, Some(join), vacant)
    }

    /// The tab escrow opened at `opened` (`PanZk.Bushel.Examples.tabStepProg`,
    /// `PanZk.Zkvm.CycleTab`).
    pub fn tab(opened: &TabState) -> Result<Self, CellError> {
        Self::register(tab_step().map_err(CellError::Program)?, opened.cells().to_vec())
    }

    /// The digests of the leaf and Step keys: what names this class to a
    /// receiver.
    pub fn key_digests(&self) -> [[u8; 50]; 2] {
        self.cycle.key_digests()
    }

    /// The words, rows, state and published words of the registered
    /// program, and the digest blocks and segment variables of its step.
    pub fn capacity(&self) -> Capacity {
        self.step.program().capacity()
    }

    /// The Step key's table variables, public words, local query fields,
    /// transcript calls and structured regions, and the bits of the table
    /// no segment occupies.
    pub fn dimensions(&self) -> ((usize, usize, usize, usize, usize), usize) {
        (self.cycle.dimensions(), self.cycle.free_table_bits())
    }

    /// The statement of a cell no call has been made on.
    pub fn genesis(&self) -> Tip {
        self.genesis.clone()
    }

    /// Words of one call.
    pub fn args(&self) -> usize {
        self.args
    }

    /// Decide `receipt` as a history of this class reaching `tip`.
    pub fn verify(&self, tip: &Tip, receipt: &[u8]) -> Result<(), CellError> {
        tip.verify(&self.cycle, receipt).map_err(CellError::Receipt)
    }

    /// The statement the calls `calls` reach from the genesis, in order, with
    /// what each published. A receiver that holds the calls of a history
    /// compares the result with the tip a receipt proves: a retained list
    /// with the receipt's digest is the history
    /// (`PanZk.Zkvm.CycleSound.checked_request`).
    pub fn replay<A: AsRef<[u64]>>(&self, calls: &[A]) -> Result<(Tip, Vec<Turn>), CellError> {
        let mut tip = self.genesis();
        let mut turns = Vec::with_capacity(calls.len());
        for call in calls {
            let (next, turn, _) = self.apply(&tip, call.as_ref())?;
            tip = next;
            turns.push(turn);
        }
        Ok((tip, turns))
    }

    /// Write the outputs of the class's hash ports into the words `args` of a
    /// call on `state` (`PanZk.Bushel.Kit.Class.hashes`): the program cannot
    /// compute them, and the registration checks them on every step.
    fn ported(&self, state: &[u64], args: &mut [u64]) -> Result<(), CellError> {
        if args.len() != self.args {
            return Err(CellError::Shape);
        }
        let mut given: Vec<u64> = state.iter().chain(args.iter()).copied().collect();
        self.step.fill_hashes(&mut given).map_err(CellError::Program)?;
        args.copy_from_slice(&given[state.len()..]);
        Ok(())
    }

    /// One application of the program: the next statement, what the call
    /// published, and the witness a proof of it needs.
    fn apply(&self, tip: &Tip, args: &[u64]) -> Result<(Tip, Turn, Vec<u64>), CellError> {
        if args.len() != self.args {
            return Err(CellError::Shape);
        }
        let p = self.step.program();
        let given: Vec<u64> = tip.state.iter().chain(args).copied().collect();
        let witness = self.step.witness(&given).map_err(CellError::Program)?;
        if p.check(&tip.state, &witness).is_err() {
            return Err(CellError::NoTurn);
        }
        let turn = Turn { public: p.public_of(&witness), after: p.state_of(&witness) };
        let digest = p.digest(tip.digest, &turn.public, &turn.after).map_err(CellError::Receipt)?;
        let blocks = tip.blocks.checked_add(1).ok_or(CellError::Exhausted)?;
        Ok((Tip { blocks, state: turn.after.clone(), digest }, turn, witness))
    }

    /// One application of the Join program to the statements `left` and
    /// `right` with kind `kind`: the joined statement, what the Join
    /// published, and the witness a proof of it needs.
    fn joined(&self, left: &Tip, right: &Tip, kind: u64) -> Result<(Tip, Turn, Vec<u64>), CellError> {
        let join = self.join.as_ref().ok_or(CellError::NoJoin)?;
        let p = join.program();
        let states: Vec<u64> = left.state.iter().chain(&right.state).copied().collect();
        let given: Vec<u64> = states.iter().copied().chain([kind]).collect();
        let witness = join.witness(&given).map_err(CellError::Program)?;
        if p.check(&states, &witness).is_err() {
            return Err(CellError::NoTurn);
        }
        let turn = Turn { public: p.public_of(&witness), after: p.state_of(&witness) };
        let digest = p
            .join_digest(left.digest, right.digest, &turn.public, &turn.after)
            .map_err(CellError::Receipt)?;
        let blocks = left
            .blocks
            .checked_add(right.blocks)
            .and_then(|b| b.checked_add(1))
            .ok_or(CellError::Exhausted)?;
        Ok((Tip { blocks, state: turn.after.clone(), digest }, turn, witness))
    }
}

/// One history of a class, held by one party.
#[derive(Clone, Debug)]
pub struct Cell {
    target: Target,
    /// The statement every call taken has reached.
    live: Tip,
    /// The statement `receipt` proves.
    proved: Tip,
    receipt: Vec<u8>,
    /// The words of the calls taken since `proved`, oldest first.
    pending: Vec<Vec<u64>>,
}

impl Cell {
    /// A new cell of `class` named `target`, with the receipt of its leaf.
    pub fn open(class: &Class, target: Target, seed: [u8; 32]) -> Result<Self, CellError> {
        let receipt = class.cycle.leaf(seed).map_err(CellError::Receipt)?;
        let genesis = class.genesis();
        Ok(Self { target, live: genesis.clone(), proved: genesis, receipt, pending: Vec::new() })
    }

    /// Take a cell received from another holder: `receipt` is decided as a
    /// history of `class` reaching `tip` before anything is held.
    pub fn adopt(class: &Class, target: Target, tip: Tip, receipt: Vec<u8>) -> Result<Self, CellError> {
        class.verify(&tip, &receipt)?;
        Ok(Self { target, live: tip.clone(), proved: tip, receipt, pending: Vec::new() })
    }

    /// A second copy of this cell. Each copy advances on its own from here;
    /// their receipts are two histories that share this one.
    pub fn fork(&self) -> Self {
        self.clone()
    }

    pub fn target(&self) -> Target {
        self.target
    }

    /// The statement every call taken has reached, proved or not.
    pub fn tip(&self) -> &Tip {
        &self.live
    }

    /// The latest proved statement and its receipt.
    pub fn proved(&self) -> (&Tip, &[u8]) {
        (&self.proved, &self.receipt)
    }

    /// The words of the calls taken and not yet proved, oldest first.
    pub fn pending(&self) -> &[Vec<u64>] {
        &self.pending
    }

    /// Make operation `selector` with `operands` under the verified context
    /// `ctx`. The step is taken now and proved by [`Self::attest`]. A call
    /// the class refuses is a step too, and its [`Turn`] carries the reason.
    pub fn call(
        &mut self,
        class: &Class,
        ctx: &AuthCtx,
        selector: u32,
        operands: &[u64],
    ) -> Result<Turn, CellError> {
        if ctx.target() != self.target {
            return Err(CellError::WrongTarget);
        }
        let mut args = Vec::with_capacity(operands.len() + 6);
        args.push(u64::from(selector));
        args.extend_from_slice(operands);
        args.extend([
            ctx.caller(),
            ctx.acts_for(selector),
            ctx.grant().offset,
            ctx.slice_end(),
            ctx.verified_era(),
        ]);
        class.ported(&self.live.state, &mut args)?;
        let (next, turn, _) = class.apply(&self.live, &args)?;
        self.live = next;
        self.pending.push(args);
        Ok(turn)
    }

    /// Make operation `tag` of a kit class ([`Class::kit`]) with `operands`
    /// under the verified context `ctx`, as the call signed at the cell's
    /// sequence number `seq` whose digest is `signed`. The words are the
    /// layout every kit class reads: the tag, the caller, the principal the
    /// operation is done for (its grant bit is the tag's low byte: a home
    /// tag is `class * 256 + operation`, `PanZk.Bushel.Kit.home`), the first unit and the end of the grant's
    /// slice, the verified era, `seq`, the second signer `co` (zero for
    /// none), then the operands, zero filled. The turn also publishes
    /// `signed` as seven words no program reads, so a receiver that holds
    /// the turns finds the signed call of each. The output words of the
    /// class's hash ports are computed here from the call's other words and
    /// the cell's state, whatever the operands put there (the escrow's
    /// digest words, `PanZk.Bushel.Escrow.Call.digest`). A call the class
    /// refuses is a step too, and its [`Turn`] carries the reason.
    #[allow(clippy::too_many_arguments)]
    pub fn turn(
        &mut self,
        class: &Class,
        ctx: &AuthCtx,
        tag: u32,
        seq: u64,
        co: u64,
        operands: &[u64],
        signed: &Digest,
    ) -> Result<Turn, CellError> {
        const CONTEXT: usize = 8;
        const HEADER: usize = 7;
        if ctx.target() != self.target {
            return Err(CellError::WrongTarget);
        }
        let room = class.args.checked_sub(CONTEXT + HEADER).ok_or(CellError::Shape)?;
        if operands.len() > room {
            return Err(CellError::Shape);
        }
        let mut args = Vec::with_capacity(class.args);
        args.extend([
            u64::from(tag),
            ctx.caller(),
            ctx.acts_for(tag % 256),
            ctx.grant().offset,
            ctx.slice_end(),
            ctx.verified_era(),
            seq,
            co,
        ]);
        args.extend_from_slice(operands);
        args.resize(CONTEXT + room, 0);
        args.extend(digest50_to_words(signed));
        class.ported(&self.live.state, &mut args)?;
        let (next, turn, _) = class.apply(&self.live, &args)?;
        self.live = next;
        self.pending.push(args);
        Ok(turn)
    }

    /// Prove every call taken since the last receipt, oldest first, one cycle
    /// step each. A call leaves the pending list when its step is proved, so
    /// an error leaves the cell at the last receipt that was.
    pub fn attest(&mut self, class: &Class, seed: [u8; 32]) -> Result<(), CellError> {
        while let Some(args) = self.pending.first() {
            let (next, _, witness) = class.apply(&self.proved, args)?;
            let step_seed: [u8; 32] =
                digest50_framed(b"panzk-zkvm/cell/attest/v1", &[&seed, &next.blocks.to_le_bytes()])[..32]
                    .try_into()
                    .expect("a 50-byte digest has 32 bytes");
            let receipt = class
                .cycle
                .advance(self.proved.count(), &self.receipt, &witness, step_seed)
                .map_err(CellError::Receipt)?;
            self.proved = next;
            self.receipt = receipt;
            self.pending.remove(0);
        }
        Ok(())
    }

    /// Join `left`'s history with this cell's, by the Join of kind `kind`
    /// of a class registered with Joins ([`Class::kit_tree`]), and prove it
    /// at once: this cell continues from the state the Join leaves, with a
    /// receipt whose two children are `left`'s receipt and this cell's.
    /// Both cells must have every call proved ([`Self::attest`]). A Join the
    /// program does not accept on the two states is no step
    /// ([`CellError::NoTurn`]) and leaves this cell as it was.
    pub fn join(&mut self, class: &Class, left: &Cell, kind: u64, seed: [u8; 32]) -> Result<Turn, CellError> {
        if !self.pending.is_empty() || !left.pending.is_empty() {
            return Err(CellError::NoJoin);
        }
        let (next, turn, witness) = class.joined(&left.proved, &self.proved, kind)?;
        let receipt = class
            .cycle
            .join(
                (left.proved.count(), &left.receipt),
                (self.proved.count(), &self.receipt),
                &witness,
                seed,
            )
            .map_err(CellError::Receipt)?;
        self.live = next.clone();
        self.proved = next;
        self.receipt = receipt;
        Ok(turn)
    }
}
