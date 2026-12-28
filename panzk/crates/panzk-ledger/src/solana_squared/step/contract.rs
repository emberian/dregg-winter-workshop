// SPDX-License-Identifier: AGPL-3.0-or-later
//! A contract with a bounty whose moves are shown by proofs (Lean `PanZk.Zkvm.SolanaSquared.Contract`).
//!
//! The account pays its owner what its circuit accepts, and pays whoever puts a cheaper circuit in force that accepts the same. Its key is a [`ProvenKey::bound_vk`]: the shapes of this program's proofs and the hash of
//! its [`Terms`]. A closing ([`super::closing`], `Shown::Bound`) takes a proof of a move in, and compares the transaction, the count, the slot, the account and the ledger that it states with the leg's. Nobody else looks at the move:
//! no committee, no receiver of the batch.
//!
//! * [`Move::Fund`] adds principal only if the release counter has room for it all and it is a whole number of payments of a size accepted next.
//!   Exact treasuries can pay out every such installment. The bounty is capped by what all rows in force earn (Lean `bounty_is_earned`).
//! * [`Move::Pay`]: the owner takes lamports out of the principal. The program evaluates every gate of the circuit in force, or of the first one, which accepts the same payments. The transaction is of this account and the
//!   owner's alone, so the owner's signature on its own leg is the one under the payment.
//! * [`Move::Improve`]: the program runs the `.zolean` kernel on a derivation of `Ratchets (Step.mk old new) ∧ f = f`, where `f` are the bits of the other account of the transaction. So a derivation that is
//!   seen by somebody else pays nobody but whom it names. The bounty pays [`Terms::reward`] for every constraint row saved, or what is left.
//!
//! Lean `contract_moves` is what an accepted run says, and `Run`'s theorems what any number of them do.

use std::path::Path;
use std::sync::OnceLock;

use super::closing::{Place, ProvenKey, ProvenLeg};
use super::fold::FOLD_OPENING;
use super::last_wire::{LastOpening, LastWireProof};
use super::{FUEL, LIMIT, Moves, Root, StepError, ZERO, chain, h, tx_of};
use crate::named_goal::name_theorem;
use crate::proof_compiler::ProofCompiler;
use crate::ratchet_floor::{Measure, RatchetInterface};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::verifier_machine::Descriptor;
use crate::vk_refine::{CircuitDesc, Gate, Wire};
use crate::zolean::{HolographicEnv, ZoleanWitness, digest48_to_words, expr_app_hash, expr_const_hash};
use crate::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};

/// Lean `entryId`.
const ENTRY: u64 = 25;
/// Lean `dict`: the cell of the first constant, and the cell after the last where a move's own data begins.
const DICT: usize = 64;
const FREE: usize = 128;
/// Lean `gateCells`.
const GATE_CELLS: usize = 14;

/// The shapes of these proofs, by the directories of their descriptors: a move without a derivation, and an improvement.
pub const PLAIN: &str = "contract";
pub const BETTER: &str = "contract-improve";

/// The program, as Lean emits it.
pub fn contract_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_contract.semstate")).expect("the emitted book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        b
    })
}

/// The constants of the interface, by the numbers that Lean `K.id` has, in the order of their places.
mod id {
    pub const NIL: u64 = 20;
    pub const DIGITS: [u64; 2] = [21, 22];
    pub const NUM: u64 = 25;
    pub const NAT: [u64; 2] = [16, 17];
    pub const CIRCUIT: u64 = 30;
    pub const GATES: [u64; 2] = [33, 34];
    pub const MUL: u64 = 37;
    pub const ADD: u64 = 38;
    pub const WIRE: [u64; 4] = [41, 42, 43, 44];
    pub const PLAIN: [u64; 18] = [20, 21, 22, 25, 16, 17, 30, 33, 34, 37, 38, 41, 42, 43, 44, 27, 65, 6];
    pub const BITS: u64 = 19;
}

fn app(f: Root, a: Root) -> Root {
    expr_app_hash(f, a, false)
}
fn con(c: u64) -> Root {
    expr_const_hash(c, false)
}
fn bits_hash(v: u64) -> Root {
    let len = 64 - v.leading_zeros();
    (0..len).rev().fold(con(id::NIL), |t, i| app(con(id::DIGITS[(v >> i & 1) as usize]), t))
}
fn num_hash(v: u64) -> Root {
    app(con(id::NUM), bits_hash(v))
}
fn wire_hash(w: Wire) -> Root {
    match w {
        Wire::Inp => con(id::WIRE[0]),
        Wire::Out => con(id::WIRE[1]),
        Wire::Wit(i) => app(con(id::WIRE[2]), (0..i).fold(con(id::NAT[0]), |t, _| app(con(id::NAT[1]), t))),
        Wire::Lit(n) => app(con(id::WIRE[3]), num_hash(n)),
    }
}
/// `(which wire, its number)`, as the program has it (Lean `IsW`).
fn wire_cell(w: Wire) -> [u64; 2] {
    match w {
        Wire::Inp => [0, 0],
        Wire::Out => [1, 0],
        Wire::Wit(i) => [2, i],
        Wire::Lit(n) => [3, n],
    }
}

/// The hash of the gates from each on; the last is of none.
fn gate_hashes(gates: &[Gate]) -> Vec<Root> {
    let mut out = vec![con(id::GATES[0])];
    for g in gates.iter().rev() {
        let one = g.wires().into_iter().fold(con(if g.is_mul() { id::MUL } else { id::ADD }), |f, w| app(f, wire_hash(w)));
        out.push(app(app(con(id::GATES[1]), one), out[out.len() - 1]));
    }
    out.reverse();
    out
}

/// The hash of a circuit's term, as the kernel has it (Lean `nm H (circuitE c)`).
pub fn circuit_hash(c: &CircuitDesc) -> Root {
    app(app(con(id::CIRCUIT), num_hash(c.rows)), gate_hashes(&c.gates)[0])
}

/// The environment that `Ratchets` is stated in: its root's six words and the depth of its table (Lean `envRoot`, `envDepth`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub root: [u64; 6],
    pub depth: u64,
}

impl Statement {
    pub fn of(env: &HolographicEnv) -> Self {
        Statement { root: digest48_to_words(&env.env_root), depth: env.depth() as u64 }
    }
}

/// What a contract is for good.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The owner's account in the ledger.
    pub owner: Root,
    pub first: CircuitDesc,
    /// Lamports for each constraint row that an improvement saves.
    pub reward: u64,
    /// Contracts with the same terms are told apart by it.
    pub number: u64,
    pub statement: Statement,
}

impl Terms {
    fn blocks(&self) -> [Root; 5] {
        let r = self.statement.root;
        [self.owner, circuit_hash(&self.first), [self.reward, self.number, r[4], r[5]], [r[0], r[1], r[2], r[3]], [self.statement.depth, 0, 0, 0]]
    }

    /// The program's arguments (Lean `Terms.hash`).
    pub fn hash(&self) -> Root {
        chain(&self.blocks())
    }

    /// The key of the account. `shapes` are the names of the shapes [`PLAIN`] and [`BETTER`].
    pub fn key(&self, shapes: [Root; 2]) -> ProvenKey {
        ProvenKey { shapes: shapes.to_vec(), terms: self.hash(), asset: 0 }
    }

    /// The contract that has had no move.
    pub fn fresh(&self) -> Contract {
        Contract { circuit: self.first.clone(), released: 0, principal: 0, bounty: 0 }
    }
}

/// What the account's commitment is of (Lean `ParetoBountyAccount.Contract`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    pub circuit: CircuitDesc,
    pub released: u64,
    pub principal: u64,
    pub bounty: u64,
}

/// A derivation that somebody found a better circuit, with that account's name in its goal.
#[derive(Clone, Debug)]
pub struct Finding {
    env: HolographicEnv,
    wit: ZoleanWitness,
}

impl Finding {
    /// The theorem `thm` of the export that `scripts/emit-all panzk/zklean-vaultfloor` leaves in `dir` ([`EXPORT`]), for the account `finder`.
    pub fn read(dir: &Path, thm: &str, finder: &Root) -> Result<Self, String> {
        let text = |name: &str| std::fs::read_to_string(dir.join(name)).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/zklean-vaultfloor)", dir.join(name).display()));
        let why = |e| format!("{e:?}");
        let names = text("zklean_ratchet.zlnames")?;
        let face = RatchetInterface::new(&text("zklean_ratchet.zlface")?, &names).map_err(|e| format!("{e:?}"))?;
        let mut file = LeanExportFile::parse(&text(EXPORT)?).map_err(why)?;
        let env = HolographicExportEnv::from_zlface_and_export(face.env(), &names, &file).map_err(why)?;
        let bytes: Vec<u8> = finder.iter().flat_map(|w| w.to_le_bytes()).collect();
        let named = name_theorem(&mut file, thm, bytes.as_slice().try_into().expect("32 bytes"))?;
        let wit = ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, &named, &[], None, true).map_err(why)?.witness;
        let (wit, _) = ProofCompiler::new().compile(face.env(), &wit).map_err(why)?;
        Ok(Finding { env: face.env().clone(), wit })
    }

    /// The environment that the derivation is in.
    pub fn env(&self) -> &HolographicEnv {
        &self.env
    }

    /// The statement whose derivation it is, whatever it is.
    pub fn of(env: HolographicEnv, wit: ZoleanWitness) -> Self {
        Finding { env, wit }
    }
}

/// The export of the proofs that improvements of payments are made of.
pub const EXPORT: &str = "zklean_ratchet_proofs.export";

/// One move, as everybody can say it. What shows an improvement is a [`Finding`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    /// `payment`: the size of a payment that the circuit in force or the first one accepts next, of which the principal is then a whole number. It is zero where nothing goes to the principal.
    Fund { principal: u64, bounty: u64, payment: u64 },
    /// `first`: by the first circuit, and not by the one in force.
    Pay { lamports: u64, first: bool },
    Improve { next: CircuitDesc },
}

/// The other account of a move's transaction, and whether that account's leg comes before the contract's. What it signs has the whole move in it ([`port_salt`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct With {
    pub other: Root,
    pub first: bool,
}

/// The salt of a transaction of the account `key` of a program under `vk` with one other: it is of the account's commitments, its count and what it gains (Lean `portSalt`). A transaction does not name its fee, so
/// without this whoever makes a batch could take more from a program than the other account signed for, and keep the rest.
pub fn port_salt(key: Root, vk: Root, before: Root, after: Root, nonce: u64, moves: Moves) -> Root {
    chain(&[[u64::from_le_bytes(*b"SSQPORT1"), 0, 0, 0], key, vk, before, after, [nonce, moves.lamports as u64, moves.asset, moves.amount as u64]])
}

impl Contract {
    /// Lean `held`.
    pub fn commitment(&self) -> Root {
        h(circuit_hash(&self.circuit), [self.released, self.principal, self.bounty, 0])
    }

    /// The contract after a move, and the lamports that its account gains (Lean `Step`, `Move.gain`). That a payment's circuit accepts it and that an improvement is one, the program says alone.
    pub fn after(&self, terms: &Terms, m: &Move) -> Result<(Contract, i64), StepError> {
        let (next, gain) = self.moved(terms, m)?;
        if let Move::Fund { principal, bounty, payment } = m {
            if *principal == 0 && *payment != 0 {
                return Err(StepError::Shape("a size of payment without a principal"));
            }
            if *principal != 0 && (*payment == 0 || !next.principal.is_multiple_of(*payment)) {
                return Err(StepError::Shape("the principal is no whole number of payments, and the rest could never leave"));
            }
            if *principal != 0 {
                // Reserve room for the last payment as well as the one whose wires we supply.
                if self.released.checked_add(next.principal).is_none_or(|n| n >= LIMIT) {
                    return Err(StepError::Shape("the release counter cannot hold all the principal"));
                }
                self.wires(terms, *payment)?;
            }
            if *bounty != 0 && u128::from(next.bounty) > u128::from(terms.reward).saturating_mul(Measure::of(&self.circuit).cost) {
                return Err(StepError::Shape("a bounty beyond the prizes for all rows, and nobody could ever take the rest out"));
            }
        }
        Ok((next, gain))
    }

    /// Whether the first circuit accepts a payment of `lamports` next, or else the one in force does, with the wires that show it.
    fn wires(&self, terms: &Terms, lamports: u64) -> Result<(bool, Vec<u8>), StepError> {
        let after = self.released.checked_add(lamports).filter(|n| *n < LIMIT).ok_or(StepError::Shape("more lamports than there are"))?;
        let by = |c: &CircuitDesc| c.solve(self.released, after).and_then(|w| c.wires_of(&w)).ok();
        by(&terms.first).map(|w| (true, w)).or_else(|| by(&self.circuit).map(|w| (false, w))).ok_or(StepError::Shape("the circuit has no payment of so much"))
    }

    /// The amounts of [`Self::after`], whether or not the move is one that is taken.
    fn moved(&self, terms: &Terms, m: &Move) -> Result<(Contract, i64), StepError> {
        let few = |n: Option<u64>| n.filter(|n| *n < LIMIT).ok_or(StepError::Shape("an amount the ledger does not take"));
        let c = self.clone();
        Ok(match m {
            Move::Fund { principal, bounty, .. } => {
                let next = Contract { principal: few(c.principal.checked_add(*principal))?, bounty: few(c.bounty.checked_add(*bounty))?, ..c };
                (next, few(principal.checked_add(*bounty))? as i64)
            }
            Move::Pay { lamports, .. } => {
                let principal = few(c.principal.checked_sub(*lamports))?;
                (Contract { principal, released: few(c.released.checked_add(*lamports))?, ..c }, -(few(Some(*lamports))? as i64))
            }
            Move::Improve { next } => {
                let prize = self.prize(terms, next);
                (Contract { circuit: next.clone(), bounty: c.bounty - prize, ..c }, -(prize as i64))
            }
        })
    }

    /// Lean `prize`.
    pub fn prize(&self, terms: &Terms, next: &CircuitDesc) -> u64 {
        let saved = Measure::of(&self.circuit).cost.saturating_sub(Measure::of(next).cost);
        u128::from(terms.reward).saturating_mul(saved).min(self.bounty.into()) as u64
    }
}

/// Append `words` at an even cell of `heap` and return the cell.
fn put(heap: &mut Vec<u64>, words: impl IntoIterator<Item = u64>) -> u64 {
    heap.resize(heap.len().next_multiple_of(4), 0);
    let at = heap.len() as u64 / 2;
    heap.extend(words);
    at
}

/// The gates' cells (Lean `gateCells`).
fn put_gates(heap: &mut Vec<u64>, gates: &[Gate]) -> u64 {
    let hashes = gate_hashes(gates);
    let mut words = Vec::with_capacity(2 * GATE_CELLS * gates.len());
    for (i, g) in gates.iter().enumerate() {
        words.extend([u64::from(g.is_mul()), u64::from(i + 1 < gates.len()), 0, 0]);
        words.extend(g.wires().into_iter().flat_map(wire_hash));
        words.extend(hashes[i + 1]);
        words.extend(g.wires().into_iter().flat_map(wire_cell));
        words.extend([0, 0]);
    }
    put(heap, words)
}

/// The gates of `by` and the wires `w` of one payment by it (`CircuitDesc::wires_of`), for Lean `acceptM`: `(rows, gates' cell, rows' cell)` and the hash of the gates.
fn put_payment(heap: &mut Vec<u64>, by: &CircuitDesc, w: &[u8]) -> ([u64; 3], Root) {
    // How many wires a row has, then row by row those and the count after it.
    let (each, words) = (usize::from(w[0]), w[1..].chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes"))).collect::<Vec<_>>());
    let gates = put_gates(heap, &by.gates);
    let rows: Vec<_> = words.chunks_exact(each + 1).map(|r| (put(heap, r[..each].iter().flat_map(|w| [*w, 0])), r[each])).collect();
    let rows_at = put(heap, rows.into_iter().flat_map(|(at, n)| [at, n]));
    ([by.rows, gates, rows_at], gate_hashes(&by.gates)[0])
}

/// The blocks and the constants that every run's heap begins with (Lean `entryProg`, `dictM`).
fn front(blocks: &[Root; 19]) -> Vec<u64> {
    let mut a = vec![0; 4];
    a.extend_from_slice(blocks.as_flattened());
    a.resize(2 * DICT, 0);
    a.extend(id::PLAIN.into_iter().flat_map(con));
    a.extend(eq_bits());
    a.resize(2 * FREE, 0);
    a
}

/// The hash of `Eq.{1} Bits`.
fn eq_bits() -> Root {
    use crate::floor_checker::CodeTerm::Const;
    let eq = crate::zolean_statement::term_hash(&Const(1, vec![1]), &Default::default());
    let w = digest48_to_words(&eq);
    app([w[0], w[1], w[2], w[3]], con(id::BITS))
}

/// A move and all that the program is told of it.
#[derive(Clone, Copy, Debug)]
pub struct Leg<'a> {
    pub terms: &'a Terms,
    pub before: &'a Contract,
    pub action: &'a Move,
    /// Of an improvement, whose derivation it is.
    pub finding: Option<&'a Finding>,
    pub place: &'a Place,
    /// The account's key.
    pub vk: Root,
    /// Whoever else is in the transaction. Nobody is asked for of a [`Move::Fund`].
    pub with: Option<With>,
}

impl Leg<'_> {
    /// The run's heap (Lean `entryProg`).
    pub fn heap(&self) -> Result<Vec<u64>, StepError> {
        let (t, c, p) = (self.terms.blocks(), self.before, self.place);
        let with = self.with.unwrap_or(With { other: ZERO, first: false });
        let (after, gain) = c.moved(self.terms, self.action)?;
        let mut blocks = [
            circuit_hash(&c.circuit), [c.released, c.principal, c.bounty, 0], t[0], t[1], t[2], t[3], t[4], p.tx, [p.nonce, p.slot, 0, 0], p.key, p.inst, with.other,
            port_salt(p.key, self.vk, c.commitment(), after.commitment(), p.nonce, Moves::lamports(gain)), ZERO, ZERO, ZERO, ZERO, [0, u64::from(with.first), 0, 0], self.vk,
        ];
        let mut data = front(&blocks);
        match self.action {
            &Move::Fund { principal, bounty, payment } => {
                blocks[8][2..].copy_from_slice(&[principal, bounty]);
                if principal != 0 {
                    let (first, w) = c.wires(self.terms, payment)?;
                    let ([rows, gates, rows_at], hash) = put_payment(&mut data, if first { &self.terms.first } else { &c.circuit }, &w);
                    blocks[13] = [rows, gates, rows_at, after.principal.checked_div(payment).ok_or(StepError::Shape("payments of nothing"))?];
                    blocks[14] = hash;
                    blocks[17][2..].copy_from_slice(&[payment, u64::from(first)]);
                }
                if bounty != 0 {
                    blocks[15] = [c.circuit.rows, put_gates(&mut data, &c.circuit.gates), 0, 0];
                    blocks[16] = gate_hashes(&c.circuit.gates)[0];
                }
            }
            &Move::Pay { lamports, first } => {
                let by = if first { &self.terms.first } else { &c.circuit };
                let after = c.released.checked_add(lamports).ok_or(StepError::Shape("more lamports than there are"))?;
                let w = by.solve(c.released, after).and_then(|w| by.wires_of(&w)).map_err(|_| StepError::Shape("the circuit has no payment of so much"))?;
                let ([rows, gates, rows_at], hash) = put_payment(&mut data, by, &w);
                blocks[1][3] = 1;
                blocks[8][2..].copy_from_slice(&[lamports, u64::from(first)]);
                blocks[13] = [rows, gates, rows_at, 0];
                blocks[14] = hash;
            }
            Move::Improve { next } => {
                let finding = self.finding.ok_or(StepError::Shape("an improvement without its derivation"))?;
                blocks[1][3] = 2;
                for (i, c) in [(13, next), (15, &c.circuit)] {
                    blocks[i] = [c.rows, put_gates(&mut data, &c.gates), 0, 0];
                    blocks[i + 1] = gate_hashes(&c.gates)[0];
                }
                let (heap, header) = finding.wit.arena_behind(&finding.env, &data[4..]).map_err(|_| StepError::Shape("the derivation is not whole"))?;
                data = heap;
                blocks[17][0] = header;
            }
        }
        data[4..4 + 4 * blocks.len()].copy_from_slice(blocks.as_flattened());
        data.resize(data.len().next_multiple_of(4), 0);
        Ok(data)
    }

    /// Run the program on `heap`, whoever wrote it.
    fn execute(terms: Root, before: Root, heap: Vec<u64>) -> Result<SemExecution, StepError> {
        let exec = contract_book().execute_with_args(ENTRY, 0, 0, &terms, FUEL, before, heap)?;
        if exec.statement.outcome == SemOutcome::Ok { Ok(exec) } else { Err(StepError::Refused) }
    }

    /// The run of the move, whose statement is the one that [`Contract::after`] and the leg's place make.
    pub fn run(&self) -> Result<(Contract, i64, SemExecution), StepError> {
        let (after, gain) = self.before.after(self.terms, self.action)?;
        let exec = Self::execute(self.terms.hash(), self.before.commitment(), self.heap()?)?;
        let outs = [&[0, gain as u64, 0][..], &self.place.outs()].concat();
        if exec.statement.settled_root != after.commitment() || exec.statement.outs != outs {
            return Err(StepError::Shape("another move than the program makes"));
        }
        Ok((after, gain, exec))
    }

    /// The name of the shape that the move's proof has.
    pub fn shape(&self) -> &'static str {
        if matches!(self.action, Move::Improve { .. }) { BETTER } else { PLAIN }
    }

    /// [`Self::run`], proved for the closing. The proof hides nothing: a move is public.
    pub fn prove(&self, entropy: [u8; 32]) -> Result<(Contract, i64, LastWireProof), StepError> {
        let (after, gain, exec) = self.run()?;
        let (room, opening) = room(self.shape());
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("a move larger than the room of its proofs"));
        }
        Ok((after, gain, LastWireProof::of(contract_book(), exec, opening, &room, entropy)?))
    }

    /// What shows the account's leg to a closing. `shapes` are the descriptors of [`PLAIN`] and [`BETTER`].
    pub fn show(&self, shapes: &[Descriptor; 2], entropy: [u8; 32]) -> Result<(Contract, i64, ProvenLeg), StepError> {
        let (after, gain, proof) = self.prove(entropy)?;
        let shape = shapes[usize::from(self.shape() == BETTER)].clone();
        Ok((after, gain, ProvenLeg { key: self.terms.key([shapes[0].digest(), shapes[1].digest()]), shape, proof }))
    }
}

/// What Lean reads of the shape of these proofs, `(name, text)`: the same of every one of its room. `dir` has the certificates' artifacts.
pub fn shape_files(shape: &str, dir: &Path) -> Result<Vec<(&'static str, String)>, String> {
    let why = |e: StepError| format!("{e:?}");
    let pays = |share: u64, rows: u64| {
        let w = Wire::Wit(0);
        CircuitDesc { rows, gates: vec![Gate::Mul(Wire::Lit(1_000_000), Wire::Lit(share), w), Gate::Add(Wire::Inp, w, Wire::Out)] }
    };
    let other = [2; 4];
    let finding = Finding::read(dir, FIRST_FOLD, &other)?;
    let terms = Terms { owner: other, first: pays(5, 4), reward: 1, number: 0, statement: Statement::of(&finding.env) };
    let before = Contract { principal: 20_000_000, bounty: 6, ..terms.fresh() };
    let action = if shape == BETTER { Move::Improve { next: pays(10, 2) } } else { Move::Pay { lamports: 20_000_000, first: true } };
    let with = With { other, first: false };
    let (_, place) = place(&terms, &before, &action, [3; 4], [[1; 4], ZERO], [0, 0], with).map_err(why)?;
    let (_, _, proof) = Leg { terms: &terms, before: &before, action: &action, finding: Some(&finding), place: &place, vk: [3; 4], with: Some(with) }.prove([0; 32]).map_err(why)?;
    proof.files().map_err(|e| format!("{e:?}"))
}

/// The theorem of [`EXPORT`] that four rows of a payment do what two do.
pub const FIRST_FOLD: &str = "PanZk.ZkLean.ParetoRatchetFloor.Export.bounty_first";

/// Where the leg of a move is, in a transaction with nobody but `with`: the place that the proof names.
#[allow(clippy::too_many_arguments)]
pub fn place(terms: &Terms, before: &Contract, action: &Move, vk: Root, [key, inst]: [Root; 2], [nonce, slot]: [u64; 2], with: With) -> Result<(Root, Place), StepError> {
    let (after, gain) = before.after(terms, action)?;
    let salt = port_salt(key, vk, before.commitment(), after.commitment(), nonce, Moves::lamports(gain));
    let tx = tx_of(&salt, &[], if with.first { [with.other, key] } else { [key, with.other] }.into_iter());
    Ok((salt, Place { tx, nonce, slot, key, inst }))
}

/// All that a move is of beside its proof: what a node applies and keeps, and what it tells whoever looks for a better circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub terms: Terms,
    pub before: Contract,
    pub action: Move,
}

/// The most bytes of a circuit's code in an opening.
const MOST_CIRCUIT: usize = 1 << 16;

impl Opening {
    pub fn to_bytes(&self) -> Vec<u8> {
        let (t, c) = (&self.terms, &self.before);
        let mut b = b"SSQCON01".to_vec();
        write_terms(&mut b, t);
        write_contract(&mut b, c);
        match &self.action {
            Move::Fund { principal, bounty, payment } => words(&mut b, &[0, *principal, *bounty, *payment]),
            Move::Pay { lamports, first } => words(&mut b, &[1, *lamports, u64::from(*first)]),
            Move::Improve { next } => {
                words(&mut b, &[2]);
                write_circuit(&mut b, next);
            }
        }
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = b.strip_prefix(b"SSQCON01")?;
        let r = &mut r;
        let (terms, before) = (read_terms(r)?, read_contract(r)?);
        let action = match read_word(r)? {
            0 => Move::Fund { principal: read_word(r)?, bounty: read_word(r)?, payment: read_word(r)? },
            1 => Move::Pay { lamports: read_word(r)?, first: match read_word(r)? { 0 => false, 1 => true, _ => return None } },
            2 => Move::Improve { next: read_circuit(r)? },
            _ => return None,
        };
        r.is_empty().then_some(Opening { terms, before, action })
    }
}

fn words(b: &mut Vec<u8>, w: &[u64]) {
    b.extend(w.iter().flat_map(|w| w.to_le_bytes()));
}
fn write_circuit(b: &mut Vec<u8>, c: &CircuitDesc) {
    let code = c.code();
    words(b, &[code.len() as u64]);
    b.extend(code);
}
pub fn write_terms(b: &mut Vec<u8>, t: &Terms) {
    words(b, &t.owner);
    words(b, &[t.reward, t.number]);
    words(b, &t.statement.root);
    words(b, &[t.statement.depth]);
    write_circuit(b, &t.first);
}
pub fn write_contract(b: &mut Vec<u8>, c: &Contract) {
    words(b, &[c.released, c.principal, c.bounty]);
    write_circuit(b, &c.circuit);
}

fn read_word(r: &mut &[u8]) -> Option<u64> {
    let (w, rest) = r.split_first_chunk()?;
    *r = rest;
    Some(u64::from_le_bytes(*w))
}
fn read_words<const N: usize>(r: &mut &[u8]) -> Option<[u64; N]> {
    let mut w = [0; N];
    for x in &mut w {
        *x = read_word(r)?;
    }
    Some(w)
}
/// Bound gates, rows, and total unary `Wire::Wit(i)` index sum in decoded circuits before `wire_hash`.
const MOST_GATES: usize = 256;
const MOST_WIT_SUM: u64 = 256;

pub fn circuit_bounded(c: &CircuitDesc) -> bool {
    if c.gates.len() > MOST_GATES || c.rows > MOST_GATES as u64 {
        return false;
    }
    let mut sum = 0u64;
    for g in &c.gates {
        let wires = match *g {
            Gate::Add(a, b, c) | Gate::Mul(a, b, c) => [a, b, c],
        };
        for w in wires {
            if let Wire::Wit(i) = w {
                sum = match sum.checked_add(i) {
                    Some(s) if s <= MOST_WIT_SUM => s,
                    _ => return false,
                };
            }
        }
    }
    true
}

fn read_circuit(r: &mut &[u8]) -> Option<CircuitDesc> {
    let n = usize::try_from(read_word(r)?).ok().filter(|n| *n <= MOST_CIRCUIT)?;
    let (code, rest) = r.split_at_checked(n)?;
    *r = rest;
    CircuitDesc::from_code(code).filter(circuit_bounded)
}
pub fn read_terms(r: &mut &[u8]) -> Option<Terms> {
    let (owner, [reward, number]) = (read_words(r)?, read_words(r)?);
    let statement = Statement { root: read_words(r)?, depth: read_word(r)? };
    Some(Terms { owner, first: read_circuit(r)?, reward, number, statement })
}
pub fn read_contract(r: &mut &[u8]) -> Option<Contract> {
    let [released, principal, bounty] = read_words(r)?;
    Some(Contract { circuit: read_circuit(r)?, released, principal, bounty })
}

/// The counts that every proof of the shape is padded to, and its opening.
pub fn room(shape: &str) -> (SemTileCounts, LastOpening) {
    let mut activations = vec![0; 31];
    if shape == BETTER {
        // Lanes of the kernel by its regions, for a derivation of 65,536 facts, then those of the contract.
        activations = vec![1, 1 << 11, 1 << 8, 0, 1 << 15, 1 << 8, 1 << 9, 1 << 14, 1 << 13, 1 << 13, 1 << 15, 1 << 13, 1 << 17, 1 << 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1 << 11, 1 << 8, 1 << 6, 0, 257];
        return (SemTileCounts { activations, arena_words: 1 << 21, hash_ops: 1 << 16 }, FOLD_OPENING);
    }
    activations[25..].copy_from_slice(&[1, 1 << 11, 1 << 8, 1 << 6, 1 << 7, 0]);
    (SemTileCounts { activations, arena_words: 1 << 13, hash_ops: 1 << 13 }, LastOpening::ROOM)
}

#[cfg(test)]
#[path = "contract_tests.rs"]
mod tests;
