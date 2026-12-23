// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two consecutive batches of a step ledger as one proof.
//!
//! The program is Lean's `PanZk.Zkvm.SolanaSquared.Fold.foldBook`. Its run verifies two transparent proofs
//! of [`step_book`], everything their verifier does included: the coprocessor runs, the transcript and the
//! opening. Its statement goes from the first batch's root to the second's, and names each batch's
//! deposits and exits. Whoever checks a [`FoldZk`] holds neither proof, and trusts nobody to have
//! checked one.
//!
//! The program is of batches of one *form*: the same items, one after another, so that their proofs have
//! one shape. [`FoldBook::load`] takes the bytes the emitter wrote for a form and the digest the receiver
//! pinned. [`shape_files`] is what the emitter reads.

use dsig_solana_wire::ledger_run::Crossing;
use dsig_binfield::{BinTarget, BinZkProfile, Destination};

use super::{Batch, FUEL, LIMIT, Ledger, Root, StepError, flows, step_book};
use crate::sem_vm::{SemBinPcsPolicy, SemField, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmBinPcsProof, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi};
use crate::transparent_child::{EXPORT_WORDS, TransparentChild, TransparentChildTrace};

/// The statement's first word past its length and the program's name in a child's header (Lean `emit`).
pub(super) const STATEMENT_AT: usize = 9;
/// The words of a statement that differ between batches (Lean `varying`): every one but the entry, the
/// arguments, the fuel limit and the outcome.
const VARYING: [std::ops::Range<usize>; 2] = [4..10, 11..32];

/// A transparent proof is checked inside the fold, so it is made for that verifier.
pub(super) fn policy() -> SemBinPcsPolicy {
    SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Chain)
}

/// A batch with a transparent proof: a child of a fold. It hides nothing and goes to no receiver.
#[derive(Clone, Debug)]
pub struct Child {
    pub statement: SemVmStatement,
    pub proof: SemVmBinPcsProof,
}

impl Batch {
    /// Close the batch as a child of a fold, and the ledger after it. A batch that leaves claims is none.
    pub fn prove_child(self, entropy: [u8; 32]) -> Result<(Child, Ledger), StepError> {
        if !self.claims.is_empty() {
            return Err(StepError::Shape("a batch that leaves claims"));
        }
        let exec = self.run()?;
        let proof = step_book().prove(&exec, &SemProveOptions::new(policy(), entropy))?;
        Ok((Child { statement: exec.statement, proof }, self.ledger))
    }
}

impl Child {
    fn recorded(&self) -> Result<(TransparentChild<'static>, TransparentChildTrace), SemVmError> {
        let child = TransparentChild { program: step_book(), statement: self.statement.clone(), policy: policy(), proof: self.proof.clone() };
        let trace = child.record()?;
        Ok((child, trace))
    }
}

/// The files the Lean emitter reads of a form, from one batch of it: `(name, text)`.
pub fn shape_files(child: &Child) -> Result<Vec<(&'static str, String)>, SemVmError> {
    let (c, _) = child.recorded()?;
    shape_files_of(&c)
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
    let words = 15 + c.statement.args.len() + c.statement.outs.len();
    files.iter_mut().filter(|f| f.0 == "shape.txt").for_each(|f| f.1 += &format!("statement_words {words}\n"));
    Ok(files)
}

/// The fold of one form.
pub struct FoldBook {
    program: SemVmProgram,
    tx_plan: Vec<u8>,
    qp_plan: Vec<u8>,
}

/// A batch as the receiver of a fold knows it: deposits taken in and exits paid, in order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Flows {
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
}

/// Two batches, proved.
#[derive(Clone, Debug)]
pub struct FoldZk {
    /// The ledger's root after both.
    pub post: Root,
    pub acts: u64,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

impl FoldBook {
    /// The program from its bytes and the plans beside it. A receiver names the program by `digest`; the
    /// plans say how a prover lays the openings out, and a wrong one makes no proof.
    pub fn load(book: &[u8], digest: &[u8; 48], tx_plan: &[u8], qp_plan: &[u8]) -> Result<Self, SemVmError> {
        let program = SemVmProgram::from_lean_state_book_bytes(book)?;
        if program.book_digest() != digest || program.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 }) {
            return Err(SemVmError::InvalidProgram("not the pinned fold".into()));
        }
        Ok(FoldBook { program, tx_plan: tx_plan.into(), qp_plan: qp_plan.into() })
    }

    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// The run's heap: each child's base and descriptor, then each child's part.
    fn arena(&self, children: [&Child; 2]) -> Result<Vec<u64>, SemVmError> {
        let mut heap = vec![0; 4];
        for (i, child) in children.into_iter().enumerate() {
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
            heap[2 * i..2 * i + 2].copy_from_slice(&[base, descriptor]);
            heap.extend(part);
            // A part starts at an even cell: digests are pairs of cells.
            heap.resize(heap.len().next_multiple_of(4), 0);
        }
        Ok(heap)
    }

    /// Prove that `children`, one after the other, are batches of the instance `inst`.
    pub fn prove(&self, inst: &Root, children: [&Child; 2], profile: BinZkProfile, entropy: [u8; 32]) -> Result<FoldZk, StepError> {
        let pre = children[0].statement.pre_root;
        let exec = self.program.execute_with_args(0, 0, 0, inst, FUEL, pre, self.arena(children)?)?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        let options = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy);
        Ok(FoldZk { post: s.settled_root, acts: s.outs[0], ret0: s.ret0, fuel_out: s.fuel_out, proof: self.program.prove(&exec, &options)? })
    }

    /// Check that two batches of `inst` take the ledger under `pre` to one under `f.post`, the first with the
    /// flows `flows[0]` and the second with `flows[1]`. Nothing is left to be checked.
    pub fn verify(&self, inst: &Root, pre: &Root, by: [&Flows; 2], profile: BinZkProfile, f: &FoldZk) -> Result<(), SemVmError> {
        if by.iter().flat_map(|b| b.deposits.iter().chain(&b.exits)).any(|x| x.n >= LIMIT) {
            return Err(SemVmError::InvalidStatement("an amount the program does not take".into()));
        }
        let mut outs = vec![f.acts];
        by.iter().for_each(|b| outs.extend([flows(1, &b.deposits), flows(2, &b.exits)].as_flattened()));
        let statement = SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: FUEL,
            pre_root: *pre,
            ret0: f.ret0,
            fuel_out: f.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: f.post,
            args: inst.to_vec(),
            outs,
        };
        self.program.verify(&statement, &f.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::step::{Auth, Keys, Moves, StepLeg, Transaction, ZERO, account, tx_of};

    const INST: Root = [11, 22, 33, 44];
    const E80: BinZkProfile = BinZkProfile::Everyday80;
    const A: Root = [1, 0, 0, 0];
    const B: Root = [2, 0, 0, 0];
    const L1: Root = [900, 0, 0, 0];

    fn dir() -> std::path::PathBuf {
        std::env::var_os("SSQ_FOLD_DIR")
            .map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/solana_squared_fold").into(), Into::into)
    }

    /// A batch of the form folded here: a deposit to `a`, a transfer of `n` from `a` to `b` with a fee of 5, and
    /// an exit of `n - 50` from `b`.
    fn batch(from: &Ledger, keys: &[Keys; 2], inst: Root, n: u64) -> (Batch, Flows) {
        let mut b = Batch::new(inst, from);
        b.deposit(A, 1_000 + n).unwrap();
        let mut transact = |salt: u64, legs: &[(usize, i64)], exits: Vec<Crossing>, fee| {
            let salt = [salt, n, 0, 0];
            let of = |i: usize| [A, B][i];
            let tx = tx_of(&salt, &exits, legs.iter().map(|g| of(g.0)));
            let legs = legs
                .iter()
                .map(|&(i, d)| {
                    let (key, commitment, moves) = (of(i), [n, i as u64, 0, 0], Moves::lamports(d));
                    let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
                    let m = b.leg_digest(&tx, &key, &commitment, &moves).unwrap();
                    StepLeg { key, commitment, moves, auth: Auth::Signed(keys[i].sign(nonce, &m).unwrap()) }
                })
                .collect();
            b.transaction(&Transaction { salt, legs, exits, fee, ..Transaction::default() }).unwrap();
        };
        transact(70, &[(0, -(n as i64) - 5), (1, n as i64)], vec![], 5);
        transact(71, &[(1, 50 - n as i64)], vec![Crossing::value(L1, n - 50)], 0);
        (b, Flows { deposits: vec![Crossing { data: dsig_solana_wire::ledger_run::carried(&A, &[0; 4]), ..Crossing::value(A, 1_000 + n) }], exits: vec![Crossing::value(L1, n - 50)] })
    }

    fn setup() -> ([Keys; 2], Ledger) {
        let keys = [1, 2].map(|n| Keys::new([n; 32]));
        let accounts = vec![(A, account(&keys[0].vk(), &ZERO)), (B, account(&keys[1].vk(), &ZERO))];
        (keys, Ledger::genesis(accounts, &[]).unwrap())
    }

    /// The shape committed beside the emitter's output is this form's. With `SSQ_FOLD_WRITE` set, write it.
    #[test]
    fn the_shape_is_this_forms() {
        let (keys, from) = setup();
        let (b, _) = batch(&from, &keys, INST, 300);
        let (child, _) = b.prove_child([1; 32]).unwrap();
        for (name, text) in shape_files(&child).unwrap() {
            let path = dir().join(name);
            if std::env::var_os("SSQ_FOLD_WRITE").is_some() {
                std::fs::create_dir_all(dir()).unwrap();
                std::fs::write(&path, &text).unwrap();
            }
            let committed = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            assert!(committed == text, "{name}: run with SSQ_FOLD_WRITE=1 and emit the book again");
        }
        // The emitted book's name, once it is there.
        let book = std::fs::read(dir().join("solana_squared_fold.semstate"));
        if let (Ok(book), Some(_)) = (book, std::env::var_os("SSQ_FOLD_WRITE")) {
            let hex: String = SemVmProgram::from_lean_state_book_bytes(&book).unwrap().book_digest().iter().map(|b| format!("{b:02x}")).collect();
            std::fs::write(dir().join("digest.txt"), hex + "\n").unwrap();
        }
    }

    fn load() -> FoldBook {
        let read = |n: &str| std::fs::read(dir().join(n)).unwrap_or_else(|e| panic!("{n}: {e} (scripts/emit-all panzk/solana-squared-fold)"));
        let book = read("solana_squared_fold.semstate");
        let digest = String::from_utf8(read("digest.txt")).unwrap();
        let digest: Vec<u8> = (0..48).map(|i| u8::from_str_radix(&digest[2 * i..2 * i + 2], 16).unwrap()).collect();
        FoldBook::load(&book, &digest.try_into().unwrap(), &read("opening.txplan"), &read("opening.qpplan")).unwrap()
    }

    /// Two batches of the form, the second from where the first ends.
    fn two() -> (Ledger, [(Child, Flows); 2], Ledger) {
        let (keys, from) = setup();
        let (b, f) = batch(&from, &keys, INST, 300);
        let (one, mid) = b.prove_child([1; 32]).unwrap();
        let (b, g) = batch(&mid, &keys, INST, 444);
        let (two, end) = b.prove_child([2; 32]).unwrap();
        (from, [(one, f), (two, g)], end)
    }

    fn outcome(book: &FoldBook, inst: &Root, pre: Root, heap: Vec<u64>) -> Option<SemOutcome> {
        book.program.execute_with_args(0, 0, 0, inst, FUEL, pre, heap).ok().map(|e| e.statement.outcome)
    }

    /// Two batches fold into one proof, which its receiver checks against the two roots and what each batch took
    /// in and paid, and against nothing else.
    #[test]
    fn two_batches_are_one_proof() {
        let book = load();
        let (from, [(one, f), (two, g)], end) = two();
        let t = std::time::Instant::now();
        let z = book.prove(&INST, [&one, &two], E80, [3; 32]).unwrap();
        println!("fold of {} actions: proved in {:?}, {} bytes; its children {} and {} bytes", z.acts, t.elapsed(), z.proof.byte_len(),
            one.proof.to_bytes().len(), two.proof.to_bytes().len());
        let t = std::time::Instant::now();
        let ok = |inst: &Root, pre: &Root, by: [&Flows; 2], z: &FoldZk| book.verify(inst, pre, by, E80, z).is_ok();
        assert!(ok(&INST, &from.root(), [&f, &g], &z));
        println!("checked in {:?}", t.elapsed());
        assert_eq!((z.post, z.acts), (end.root(), 6));
        // Another instance, start, end, count, or order; a deposit or an exit that was not made.
        let with = |h: &dyn Fn(&mut FoldZk)| {
            let mut z = z.clone();
            h(&mut z);
            z
        };
        assert!(!ok(&[1; 4], &from.root(), [&f, &g], &z));
        assert!(!ok(&INST, &two.statement.pre_root, [&f, &g], &z));
        assert!(!ok(&INST, &from.root(), [&g, &f], &z));
        assert!(!ok(&INST, &from.root(), [&f, &g], &with(&|z| z.post[0] ^= 1)));
        assert!(!ok(&INST, &from.root(), [&f, &g], &with(&|z| z.acts += 1)));
        let more = Flows { exits: vec![Crossing::value(L1, g.exits[0].n + 1)], ..g.clone() };
        assert!(!ok(&INST, &from.root(), [&f, &more], &z));
        let less = Flows { deposits: vec![], ..f.clone() };
        assert!(!ok(&INST, &from.root(), [&less, &g], &z));
    }

    /// What the program refuses when its prover skips every check of its own: batches that do not follow one
    /// another, or are of another instance, and a changed word of each kind a child's part holds.
    #[test]
    fn the_program_checks_its_children() {
        let book = load();
        let (from, [(one, _), (two, _)], _) = two();
        let heap = book.arena([&one, &two]).unwrap();
        assert_eq!(outcome(&book, &INST, from.root(), heap.clone()), Some(SemOutcome::Ok));
        let refused = |inst: &Root, pre: Root, heap: Vec<u64>| outcome(&book, inst, pre, heap) != Some(SemOutcome::Ok);
        assert!(refused(&INST, two.statement.pre_root, heap.clone()));
        assert!(refused(&[1; 4], from.root(), heap.clone()));
        for pair in [[&one, &one], [&two, &one], [&two, &two]] {
            assert!(refused(&INST, pair[0].statement.pre_root, book.arena(pair).unwrap()));
        }
        // A good batch of another instance after a good batch of this one.
        let (keys, _) = setup();
        let (b, _) = batch(&from, &keys, [5; 4], 300);
        let (other, _) = b.prove_child([4; 32]).unwrap();
        assert!(refused(&INST, from.root(), book.arena([&other, &two]).unwrap()));
        // The second child's streams: its statement's root after, in the header and in the wiring's constants and
        // both; a drawn word; a bit of a statement word; an exported claim; a word of the opening.
        let (base, desc) = (heap[2] as usize, heap[3] as usize);
        let cell = 2 * (base + desc);
        let stream = |k: usize| 2 * (base + heap[cell + k] as usize);
        let (absorbed, drawn, exports) = (stream(0), stream(1), stream(2));
        let c = two.recorded().unwrap();
        let settled = c.0.header_parts().unwrap()[..4].iter().map(|p| p.1).sum::<usize>() + STATEMENT_AT + 11;
        let word = c.1.absorbed[settled];
        let start = c.1.runs.last().unwrap().absorbed;
        let copy = start + c.1.absorbed[start..].iter().position(|w| *w == word).expect("the wiring pins the root");
        let bits = exports + c.1.exports().0.len() + EXPORT_WORDS * 64 * (VARYING[0].len());
        for (what, at) in [
            ("the header", vec![absorbed + settled]),
            ("the wiring", vec![absorbed + copy]),
            ("both", vec![absorbed + settled, absorbed + copy]),
            ("both and the bit", vec![absorbed + settled, absorbed + copy, bits]),
            ("a message", vec![absorbed + start - 40]),
            ("a drawn word", vec![drawn + 100]),
            ("a bit", vec![bits]),
            ("a claim", vec![exports + 6]),
            ("the opening", vec![2 * base + 20]),
        ] {
            let mut heap = heap.clone();
            at.iter().for_each(|&i| heap[i] ^= 1);
            assert!(refused(&INST, from.root(), heap), "{what}");
        }
    }
}
