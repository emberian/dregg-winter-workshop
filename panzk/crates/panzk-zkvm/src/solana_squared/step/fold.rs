// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consecutive batches of a step ledger as one proof.
//!
//! The program is Lean's `PanZk.Zkvm.SolanaSquared.Fold.foldBook`. Its run verifies [`CHILDREN`] transparent proofs
//! of [`step_book`], everything their verifier does included: the coprocessor runs, the transcript and the
//! opening. Its statement is the one a [`super::span::Span`] of the same batches has: from the first batch's root to the
//! last's, the actions of all of them, and one digest each of the claims they leave, the deposits they took in and the exits
//! they paid. Whoever checks a [`FoldZk`] holds no child's proof, and trusts nobody to have checked one.
//!
//! A child is proved in a *room* ([`super::l1::Room`]), so its proof has the shape of every batch with no more items of each
//! kind than the room has, and one program folds any of them. [`FoldBook::load`] takes the bytes the emitter wrote for a room
//! and the digest the receiver pinned. [`shape_files`] is what the emitter reads.
//!
//! A batch that leaves claims is folded with them: the fold names them as the batch does, and its receiver checks them
//! ([`FoldBook::verify`]) or L1 establishes them ([`super::l1_claims`]).

use dsig_solana_wire::ledger_run::Crossing;
use dsig_binfield::{BinTarget, BinZkProfile, Destination};

use super::l1::{ROOMS as L1_ROOMS, Room};
use super::{Batch, FUEL, LIMIT, Ledger, Root, StepError, batch_statement, chain, step_book};
use crate::sem_vm::{
    SemBinPcsPolicy, SemExecution, SemField, SemHidingPolicy, SemOutcome, SemProveInput, SemProveOptions, SemTileCounts, SemVmBinPcsProof, SemVmError, SemVmProgram,
    SemVmStatement, SemVmZkProof, StateAbi,
};
use crate::transparent_child::{EXPORT_WORDS, TransparentChild, TransparentChildTrace};

/// The statement's first word past its length and the program's name in a child's header (Lean `emit`).
pub(super) const STATEMENT_AT: usize = 9;
/// The words of a statement that differ between batches (Lean `varying`): every one but the entry, the
/// arguments, the fuel limit and the outcome.
const VARYING: [std::ops::Range<usize>; 2] = [4..10, 11..32];

/// The children of a fold (Lean `foldBook`'s `k`, as `ssq-fold-emit` is called).
pub const CHILDREN: usize = 2;

/// The rooms with a fold beside the crate (`scripts/emit-all panzk/solana-squared-fold`), each the fold of [`CHILDREN`] batches of it.
/// A room's book is the children's verifier written out for the room's proof shape, 25 MB for `small`, and Lean takes minutes to
/// write one; a room is added here and in the job's list.
pub const ROOMS: [&str; 1] = ["small"];

/// The room `name` of [`ROOMS`].
pub fn room(name: &str) -> Option<Room> {
    L1_ROOMS.iter().find(|r| r.0 == name && ROOMS.contains(&name)).map(|r| r.1)
}

/// A transparent proof is checked inside the fold, so it is made for that verifier.
pub(super) fn policy() -> SemBinPcsPolicy {
    SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Chain)
}

/// A span of a ledger with a transparent proof, a batch's or a fold's: a child of a fold. It hides nothing and goes to no receiver.
#[derive(Clone, Debug)]
pub struct Child {
    pub statement: SemVmStatement,
    pub proof: SemVmBinPcsProof,
    /// The digest of each claim it leaves, the deposits it took in and the exits it paid, in order.
    pub claims: Vec<Root>,
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
}

impl Batch {
    /// Close the batch as a child of the fold of a room of the counts `room`, and the ledger after it.
    pub fn prove_child(self, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(Child, Ledger), StepError> {
        let claims = self.claims.iter().map(|c| c.digest(&self.inst)).collect::<Option<_>>().ok_or(StepError::Shape("a claim without a digest"))?;
        let exec = self.run()?;
        let proof = in_room(step_book(), &exec, room, entropy)?;
        Ok((Child { statement: exec.statement, proof, claims, deposits: self.deposits, exits: self.exits }, self.ledger))
    }
}

/// A transparent proof of the run `exec` of `program` at the shape of the room `room`.
fn in_room(program: &SemVmProgram, exec: &SemExecution, room: &SemTileCounts, entropy: [u8; 32]) -> Result<SemVmBinPcsProof, SemVmError> {
    let table = program.assemble_with_room(exec, room)?;
    program.prove(SemProveInput::PlainTable { statement: &exec.statement, table }, &SemProveOptions::new(policy(), entropy))
}

impl Child {
    fn recorded(&self) -> Result<(TransparentChild<'static>, TransparentChildTrace), SemVmError> {
        let child = TransparentChild { program: step_book(), statement: self.statement.clone(), policy: policy(), proof: self.proof.clone() };
        let trace = child.record()?;
        Ok((child, trace))
    }
}

/// The files the Lean emitter reads of a room, from a batch that fills it: `(name, text)`.
pub fn shape_files(room: &Room) -> Result<Vec<(&'static str, String)>, StepError> {
    let exec = room.full()?.run()?;
    let proof = in_room(step_book(), &exec, &SemTileCounts::of(&exec), [0; 32])?;
    Ok(shape_files_of(&TransparentChild { program: step_book(), statement: exec.statement, policy: policy(), proof })?)
}

/// [`shape_files`] of a transparent proof over the challenge field `E`, of whatever book: the transcript's positions, and so the
/// files, are of that field.
pub fn shape_files_of<E: SemField>(c: &TransparentChild<'_, E>) -> Result<Vec<(&'static str, String)>, SemVmError> {
    let trace = c.record()?;
    let line = |of: String, words: &[u64]| [of].into_iter().chain(words.iter().map(u64::to_string)).collect::<Vec<_>>().join(" ") + "\n";
    let mut runs: String = trace.run_shapes.iter().map(|(run, family, words)| line(format!("{run} {family}"), words)).collect();
    runs += &line("end closing".into(), &trace.closing_parameters());
    let mut files = c.fixture_files(&trace)?;
    files.push(("runs.txt", runs));
    Ok(files)
}

/// The fold of the batches of one room.
pub struct FoldBook {
    program: SemVmProgram,
    tx_plan: Vec<u8>,
    qp_plan: Vec<u8>,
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

/// The blocks of `l` in the digest of a batch's entries (`kind` 1) or exits (2).
fn blocks(kind: u64, l: &[Crossing]) -> Vec<Root> {
    l.iter().flat_map(|x| x.blocks(kind)).collect()
}

impl FoldBook {
    /// The program from its bytes and the plans beside it. A receiver names the program by `digest`; the
    /// plans say how a prover lays the openings out, and a wrong one makes no proof.
    pub fn load(book: &[u8], digest: &[u8; 48], tx_plan: &[u8], qp_plan: &[u8]) -> Result<Self, SemVmError> {
        let program = SemVmProgram::from_lean_state_book_bytes(book)?;
        if program.book_digest() != digest || program.state_abi() != Some(StateAbi { nargs: 4, nouts: 13 }) {
            return Err(SemVmError::InvalidProgram("not the pinned fold".into()));
        }
        Ok(FoldBook { program, tx_plan: tx_plan.into(), qp_plan: qp_plan.into() })
    }

    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// The run's heap (Lean `kidCells`): four cells a child, its base and descriptor and then, of its claims, deposits and exits, where their
    /// blocks are and how many; each child's part; the blocks.
    fn arena(&self, children: &[&Child]) -> Result<Vec<u64>, SemVmError> {
        let mut heap = vec![0; 8 * children.len()];
        for (i, child) in children.iter().enumerate() {
            let (c, trace) = child.recorded()?;
            let opening = c.opening_arena(&trace, &c.proof.opening.pcs, &self.tx_plan, &self.qp_plan)?;
            let mut exports = trace.exports().0;
            // The bits of the statement's words, which the wiring's program asks for after the exports.
            let at = c.header_parts()?[..4].iter().map(|p| p.1).sum::<usize>() + STATEMENT_AT;
            for i in VARYING.into_iter().flatten() {
                for b in 0..64 {
                    exports.push(trace.absorbed[at + i] >> b & 1);
                    exports.resize(exports.len() + EXPORT_WORDS - 1, 0);
                }
            }
            let (part, descriptor) = trace.arena(&exports, &opening);
            let base = heap.len() as u64 / 2;
            heap[8 * i..8 * i + 2].copy_from_slice(&[base, descriptor]);
            heap.extend(part);
            // A part starts at an even cell: digests are pairs of cells.
            heap.resize(heap.len().next_multiple_of(4), 0);
        }
        for (i, child) in children.iter().enumerate() {
            for (j, list) in [child.claims.clone(), blocks(1, &child.deposits), blocks(2, &child.exits)].iter().enumerate() {
                let at = 8 * i + 2 + 2 * j;
                let from = heap.len() as u64 / 2;
                heap[at..at + 2].copy_from_slice(&[from, list.len() as u64]);
                heap.extend(list.iter().flatten());
            }
        }
        Ok(heap)
    }

    /// The run on `children`, one after the other, of the instance `inst`.
    fn run(&self, inst: &Root, children: &[&Child]) -> Result<SemExecution, StepError> {
        if children.len() != CHILDREN {
            return Err(StepError::Shape("not as many children as the fold has"));
        }
        let pre = children[0].statement.pre_root;
        let exec = self.program.execute_with_args(0, 0, 0, inst, FUEL, pre, self.arena(children)?)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Prove that `children`, one after the other, are batches of the instance `inst`.
    pub fn prove(&self, inst: &Root, children: &[&Child], profile: BinZkProfile, entropy: [u8; 32]) -> Result<FoldZk, StepError> {
        let exec = self.run(inst, children)?;
        let s = &exec.statement;
        let options = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy);
        Ok(FoldZk { post: s.settled_root, acts: s.outs[0], ret0: s.ret0, fuel_out: s.fuel_out, proof: self.program.prove(&exec, &options)? })
    }

    /// The same with a transparent proof: the span of `children` as it would be a child of a program that checks proofs of this one.
    /// It names what all of them leave and move.
    pub fn prove_child(&self, inst: &Root, children: &[&Child], entropy: [u8; 32]) -> Result<Child, StepError> {
        let exec = self.run(inst, children)?;
        let proof = self.program.prove(&exec, &SemProveOptions::new(policy(), entropy))?;
        let all = |of: fn(&Child) -> &[Crossing]| children.iter().flat_map(|c| of(c).iter().cloned()).collect();
        Ok(Child {
            statement: exec.statement,
            proof,
            claims: children.iter().flat_map(|c| c.claims.iter().copied()).collect(),
            deposits: all(|c| &c.deposits),
            exits: all(|c| &c.exits),
        })
    }

    /// Check that batches of `inst` take the ledger under `pre` to one under `f.post`, leave the claims whose digests are `claims` and have the
    /// flows `by`, all in order. The claims are still to be checked; with none, nothing is.
    pub fn verify(&self, inst: &Root, pre: &Root, claims: &[Root], by: &Flows, profile: BinZkProfile, f: &FoldZk) -> Result<(), SemVmError> {
        if by.deposits.iter().chain(&by.exits).any(|x| x.n >= LIMIT) {
            return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
        }
        let statement = batch_statement(inst, pre, &f.post, f.acts, &chain(claims), [&by.deposits, &by.exits], [super::FUEL, f.ret0, f.fuel_out]);
        self.program.verify(&statement, &f.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }
}

#[cfg(test)]
mod tests {
    use super::super::span::Span;
    use super::super::{Auth, Keys, Moves, StepLeg, Transaction, ZERO, account, tx_of};
    use super::*;

    const E80: BinZkProfile = BinZkProfile::Everyday80;
    const INST: Root = [11, 22, 33, 44];
    const A: Root = [1, 0, 0, 0];
    const B: Root = [2, 0, 0, 0];
    const L1: Root = [900, 0, 0, 0];

    fn dir(room: &str) -> std::path::PathBuf {
        let base: std::path::PathBuf =
            std::env::var_os("SSQ_FOLD_DIR").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/solana_squared_fold").into(), Into::into);
        base.join(room)
    }

    /// The shape each emitted book was written for is its room's.
    #[test]
    fn the_shapes_are_the_rooms() {
        for name in ROOMS {
            for (file, text) in shape_files(&room(name).unwrap()).unwrap() {
                let path = dir(name).join(file);
                let emitted = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                assert!(emitted == text, "{}: scripts/emit-all panzk/solana-squared-fold", path.display());
            }
        }
    }

    fn load(room: &str) -> FoldBook {
        let read = |n: &str| std::fs::read(dir(room).join(n)).unwrap_or_else(|e| panic!("{room}/{n}: {e} (scripts/emit-all panzk/solana-squared-fold)"));
        let book = read("solana_squared_fold.semstate");
        let digest = String::from_utf8(read("digest.txt")).unwrap();
        let digest: Vec<u8> = (0..48).map(|i| u8::from_str_radix(&digest[2 * i..2 * i + 2], 16).unwrap()).collect();
        FoldBook::load(&book, &digest.try_into().unwrap(), &read("opening.txplan"), &read("opening.qpplan")).unwrap()
    }

    /// The keys of `a` and `b`, and a ledger that holds nothing but their accounts.
    fn setup() -> ([Keys; 2], Ledger) {
        let keys = [1, 2].map(|n| Keys::new([n; 32]));
        let accounts = vec![(A, account(&keys[0].vk(), &ZERO)), (B, account(&keys[1].vk(), &ZERO))];
        (keys, Ledger::genesis(accounts, &[]).unwrap())
    }

    /// A transaction of `legs`, each an account and what it gains in lamports, signed or left as claims.
    fn transact(b: &mut Batch, keys: &[Keys; 2], salt: [u64; 2], legs: &[(usize, i64)], exits: Vec<Crossing>, fee: u64, signed: bool) {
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
    fn batch(from: &Ledger, keys: &[Keys; 2], inst: Root, kind: u8, n: u64) -> Batch {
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

    /// Batches of the kinds `kinds`, each from where the one before ends, proved in the room; and the same batches as a span.
    fn children(inst: Root, kinds: &[u8]) -> (Ledger, Vec<Child>, Span) {
        let (keys, from) = setup();
        let counts = room("small").unwrap().counts().unwrap();
        let (mut at, mut made, mut span) = (from.clone(), Vec::new(), None::<Span>);
        for (i, kind) in kinds.iter().enumerate() {
            let b = batch(&at, &keys, inst, *kind, 300 + 144 * i as u64);
            match &mut span {
                None => span = Some(Span::new(b.clone())),
                Some(s) => s.push(b.clone()).unwrap(),
            }
            let (child, next) = b.prove_child(&counts, [i as u8 + 1; 32]).unwrap();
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

    fn outcome(book: &FoldBook, inst: &Root, pre: Root, heap: Vec<u64>) -> Option<SemOutcome> {
        book.program.execute_with_args(0, 0, 0, inst, FUEL, pre, heap).ok().map(|e| e.statement.outcome)
    }

    /// Two batches of one room and of different items, one of which leaves claims, fold into one proof. Its receiver checks it against the
    /// two roots, the claims and what the batches took in and paid, and against nothing else; and what it states is what the span of the
    /// two batches states.
    #[test]
    fn batches_of_a_room_are_one_proof() {
        let book = load("small");
        let (from, kids, span) = children(INST, &[0, 1]);
        let kids: Vec<&Child> = kids.iter().collect();
        let (claims, flows) = told(&kids);
        assert_eq!((claims.len(), flows.deposits.len(), flows.exits.len()), (2, 1, 1));
        let t = std::time::Instant::now();
        let z = book.prove(&INST, &kids, E80, [3; 32]).unwrap();
        println!("fold of {} actions: proved in {:?}, {} bytes; its children {} and {} bytes", z.acts, t.elapsed(), z.proof.byte_len(),
            kids[0].proof.to_bytes().len(), kids[1].proof.to_bytes().len());
        let t = std::time::Instant::now();
        let ok = |inst: &Root, pre: &Root, claims: &[Root], by: &Flows, z: &FoldZk| book.verify(inst, pre, claims, by, E80, z).is_ok();
        assert!(ok(&INST, &from.root(), &claims, &flows, &z));
        println!("checked in {:?}", t.elapsed());
        // The span's statement, but for what its run returned and the fuel it left.
        let s = span.whole().run().unwrap().statement;
        let folded = batch_statement(&INST, &from.root(), &z.post, z.acts, &chain(&claims), [&flows.deposits, &flows.exits], [FUEL, s.ret0, s.fuel_out]);
        assert_eq!(folded, s);
        // Another instance, start, end or count; a claim left out, or the claims in another order; a deposit or an exit that was not made.
        let with = |h: &dyn Fn(&mut FoldZk)| {
            let mut z = z.clone();
            h(&mut z);
            z
        };
        assert!(!ok(&[1; 4], &from.root(), &claims, &flows, &z));
        assert!(!ok(&INST, &kids[1].statement.pre_root, &claims, &flows, &z));
        assert!(!ok(&INST, &from.root(), &claims, &flows, &with(&|z| z.post[0] ^= 1)));
        assert!(!ok(&INST, &from.root(), &claims, &flows, &with(&|z| z.acts += 1)));
        assert!(!ok(&INST, &from.root(), &claims[..1], &flows, &z));
        assert!(!ok(&INST, &from.root(), &[], &flows, &z));
        assert!(!ok(&INST, &from.root(), &[claims[1], claims[0]], &flows, &z));
        let more = Flows { exits: vec![Crossing::value(L1, flows.exits[0].n + 1)], ..flows.clone() };
        assert!(!ok(&INST, &from.root(), &claims, &more, &z));
        let less = Flows { deposits: vec![], ..flows.clone() };
        assert!(!ok(&INST, &from.root(), &claims, &less, &z));
    }

    /// What the program refuses when its prover skips every check of its own: batches that do not follow one
    /// another, or are of another instance, a changed word of each kind a child's part holds, and blocks that are not the child's.
    #[test]
    fn the_program_checks_its_children() {
        let book = load("small");
        let (from, kids, _) = children(INST, &[0, 1, 2]);
        let [one, two, three] = [&kids[0], &kids[1], &kids[2]];
        let heap = book.arena(&[one, two]).unwrap();
        assert_eq!(outcome(&book, &INST, from.root(), heap.clone()), Some(SemOutcome::Ok));
        // What the run states is what the span of the two batches states, but for what a run returns and the fuel it leaves.
        let (folded, span) = (book.run(&INST, &[one, two]).unwrap().statement, children(INST, &[0, 1]).2.whole().run().unwrap().statement);
        assert_eq!((folded.pre_root, folded.settled_root, &folded.args, &folded.outs), (span.pre_root, span.settled_root, &span.args, &span.outs));
        assert_eq!((folded.entry_region, folded.arg0, folded.arg1, folded.fuel_limit, folded.outcome), (span.entry_region, span.arg0, span.arg1, span.fuel_limit, span.outcome));
        // Any two batches of the room that follow one another.
        assert_eq!(outcome(&book, &INST, two.statement.pre_root, book.arena(&[two, three]).unwrap()), Some(SemOutcome::Ok));
        let refused = |inst: &Root, pre: Root, heap: Vec<u64>| outcome(&book, inst, pre, heap) != Some(SemOutcome::Ok);
        assert!(refused(&INST, two.statement.pre_root, heap.clone()));
        assert!(refused(&[1; 4], from.root(), heap.clone()));
        for pair in [[one, one], [two, one], [two, two], [one, three]] {
            assert!(refused(&INST, pair[0].statement.pre_root, book.arena(&pair).unwrap()));
        }
        // A good batch of another instance after a good batch of this one.
        let (_, other, _) = children([5; 4], &[0, 1]);
        assert!(refused(&INST, from.root(), book.arena(&[one, &other[1]]).unwrap()));
        // The second child's streams: its statement's root after, in the header and in the wiring's constants and
        // both; a drawn word; a bit of a statement word; an exported claim; a word of the opening.
        let (base, desc) = (heap[8] as usize, heap[9] as usize);
        let cell = 2 * (base + desc);
        let stream = |k: usize| 2 * (base + heap[cell + k] as usize);
        let (absorbed, drawn, exports) = (stream(0), stream(1), stream(2));
        let c = two.recorded().unwrap();
        let settled = c.0.header_parts().unwrap()[..4].iter().map(|p| p.1).sum::<usize>() + STATEMENT_AT + 11;
        let word = c.1.absorbed[settled];
        let start = c.1.runs.last().unwrap().absorbed;
        let copy = start + c.1.absorbed[start..].iter().position(|w| *w == word).expect("the wiring pins the root");
        let bits = exports + c.1.exports().0.len() + EXPORT_WORDS * 64 * (VARYING[0].len());
        // The blocks: the second child's two claims, and the first's deposit and exit, three blocks each.
        let list = |child: usize, kind: usize| (heap[8 * child + 2 + 2 * kind] as usize, heap[8 * child + 3 + 2 * kind] as usize);
        assert_eq!([list(1, 0).1, list(0, 1).1, list(0, 2).1, list(0, 0).1, list(1, 1).1], [2, 3, 3, 0, 0]);
        for (what, at) in [
            ("the header", vec![absorbed + settled]),
            ("the wiring", vec![absorbed + copy]),
            ("both", vec![absorbed + settled, absorbed + copy]),
            ("both and the bit", vec![absorbed + settled, absorbed + copy, bits]),
            ("a message", vec![absorbed + start - 40]),
            ("a drawn word", vec![drawn + 100]),
            ("a bit", vec![bits]),
            ("a claim of the opening", vec![exports + 6]),
            ("the opening", vec![2 * base + 20]),
            ("a claim's digest", vec![2 * list(1, 0).0 + 4]),
            ("a deposit's amount", vec![2 * list(0, 1).0 + 9]),
            ("an exit's receiver", vec![2 * list(0, 2).0]),
        ] {
            let mut heap = heap.clone();
            at.iter().for_each(|&i| heap[i] ^= 1);
            assert!(refused(&INST, from.root(), heap), "{what}");
        }
        // Fewer blocks than a child has, more, and one child's blocks said to be another's.
        for (what, at, to) in [
            ("a claim left out", 8 + 3, 1),
            ("a claim too many", 8 + 3, 3),
            ("no deposit", 5, 0),
            ("the second child's claims as the first's", 3, 2),
        ] {
            let mut heap = heap.clone();
            heap[at] = to;
            if what.starts_with("the second") {
                heap[2] = heap[8 + 2];
            }
            assert!(refused(&INST, from.root(), heap), "{what}");
        }
    }
}
