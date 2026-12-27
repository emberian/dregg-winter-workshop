//! A bounded call tree for SemVM books. The verifier chooses the tree.
//! The proof selects enabled paths, and every allocated activation has a
//! distinct copy of its region equations. The native witness traversal and
//! the constraints both use the effect index to identify a call site.
use crate::sem_vm::{SemEffect, SemRegion, SemVmProgram, StateRootMode, SubcallPort};
use dsig_sheetpan::{
    StepError,
    transition::prefix::Program,
};
use dsig_slab::word_ops::{ShiftOp, WordLin as L, WordSystem, WordSystemComposer};

use super::arena::{ArenaPlan, MAX_WORDS, RootPorts};

#[path = "calls/projected.rs"]
mod projected;
pub use projected::Access;

enum Memory {
    ReadOnly(ArenaPlan),
    Projected(usize),
}

const BAD_TREE: StepError = StepError::BadStatement("invalid SemVM call tree");
const TOO_LARGE: StepError = StepError::BadStatement("call tree exceeds cycle program capacity");

/// One slot per Call effect in program order. A missing child forces
/// that site off. A supplied child may still be disabled by the program.
#[derive(Clone, Debug)]
pub struct CallTree {
    pub entry: usize,
    pub children: Vec<Option<CallTree>>,
}

struct Frame<'a> {
    base: usize,
    region: &'a SemRegion,
    // Indexed by effect, including non-call stages.
    children: Vec<Option<usize>>,
}

fn inputs<'a>(p: &'a SubcallPort, dst: &'a SemRegion) -> impl Iterator<Item = (usize, usize)> + 'a {
    [p.arg0_word, p.arg1_word, p.fuel_in_word]
        .into_iter()
        .chain(p.carry_words.iter().copied())
        .zip(dst.record[2..5].iter().chain(dst.carry_words()).copied())
}

/// The root activation's input and reply form a four-word step of a
/// cycle [`Program`]: the reply of one call is the input of the next.
/// A projected activation binds only the accessed part of the input.
pub struct CallRelation<'a> {
    frames: Vec<Frame<'a>>,
    arena: Memory,
    system: WordSystem,
}

impl<'a> CallRelation<'a> {
    /// Compile with no initial cells. Any enabled read is unsatisfiable.
    pub fn compile(program: &'a SemVmProgram, tree: &CallTree) -> Result<Self, StepError> {
        Self::compile_read_only(program, tree, 0)
    }

    /// Each frame shares the same initial Arena of two-word cells.
    pub fn compile_read_only(
        program: &'a SemVmProgram,
        tree: &CallTree,
        initial_cells: usize,
    ) -> Result<Self, StepError> {
        Self::lower(program, tree, initial_cells, None)
    }

    /// A successful internal activation, including ArenaHashPtr books.
    /// The reply is the raw activation record, *not* a settled post-root.
    /// The receiver supplies the immutable initial image. A public route
    /// may come from anyone. It describes reads and allocations in effect
    /// order, descending into every expanded child at its call site.
    pub fn projected(
        program: &'a SemVmProgram,
        tree: &CallTree,
        image: &[u64],
        route: &[Access],
    ) -> Result<Self, StepError> {
        if image.len() % 2 != 0 {
            return Err(BAD_TREE);
        }
        Self::lower(program, tree, image.len() / 2, Some((image, route)))?.require_success()
    }

    fn lower(
        program: &'a SemVmProgram,
        tree: &CallTree,
        initial_cells: usize,
        projection: Option<(&[u64], &[Access])>,
    ) -> Result<Self, StepError> {
        if !program.channels().is_empty()
            || (projection.is_none() && program.root_mode() != StateRootMode::RetWord)
        {
            return Err(BAD_TREE);
        }
        let mut composer = WordSystemComposer::empty();
        let mut frames = Vec::new();
        let mut pending = vec![tree];
        let mut heads = vec![0; program.regions().len()];
        let mut pinned = vec![false; heads.len()];
        *heads.get_mut(tree.entry).ok_or(BAD_TREE)? = 1;
        while frames.len() < pending.len() {
            let node = pending[frames.len()];
            let r = program.regions().get(node.entry).ok_or(BAD_TREE)?;
            if r.region_id != node.entry as u64
                || (frames.is_empty() && !r.carry_words().is_empty())
                || r.field.is_some()
                || !r.muls.is_empty()
            {
                return Err(BAD_TREE);
            }
            let base = composer.word_count();
            if base.saturating_add(r.system.word_count) > MAX_WORDS {
                return Err(TOO_LARGE);
            }
            let map = composer.alloc_vec(r.system.word_count);
            composer
                .embed(&r.system, &map)
                .map_err(|_| StepError::Codec)?;
            let mut children = vec![None; r.effects.len()];
            let mut supplied = node.children.iter();
            for (stage, effect) in r.effects.iter().enumerate() {
                let p = match effect {
                    SemEffect::Call(p) => p,
                    SemEffect::Read(_) => continue,
                    SemEffect::Alloc { .. } if projection.is_some() => continue,
                    _ => return Err(StepError::BadStatement("unsupported effect in call tree")),
                };
                let Some(child) = supplied.next().ok_or(BAD_TREE)? else {
                    continue;
                };
                let dst = program.regions().get(child.entry).ok_or(BAD_TREE)?;
                if p.carry_words.len() != dst.carry_words().len()
                    || p.adj && child.entry != node.entry
                    || p.row0.is_some_and(|target| target != child.entry)
                {
                    return Err(BAD_TREE);
                }
                if !p.adj {
                    heads[child.entry] += 1;
                    pinned[child.entry] |= p.row0.is_some();
                }
                children[stage] = Some(pending.len());
                pending.push(child);
            }
            if supplied.next().is_some() {
                return Err(BAD_TREE);
            }
            frames.push(Frame {
                base,
                region: r,
                children,
            });
        }
        // A row-zero call must start the only possible chain of its
        // region. Adjacent links within that chain do not start heads.
        if heads.iter().zip(pinned).any(|(&n, pin)| pin && n != 1) {
            return Err(BAD_TREE);
        }
        let arena = if projection.is_some() {
            Memory::Projected(initial_cells)
        } else {
            let nodes: Vec<_> = frames.iter().map(|f| (f.base, f.region)).collect();
            Memory::ReadOnly(ArenaPlan::read_only(&mut composer, &nodes, initial_cells)?)
        };
        let mut system = composer.finish().map_err(|_| StepError::Codec)?;
        let z = L::zero();
        let on = L::from_const(u64::MAX);
        let root = frames[0].region;
        system.push_lin(&z, &z, &L::word(root.en_word).xor_with(&on));
        for frame in &frames {
            let r = frame.region;
            let w = |i| L::word(frame.base + i);
            let active = w(r.en_word);
            system.push_lin(
                &active,
                &w(r.region_id_word).xor_with(&L::from_const(r.region_id)),
                &z,
            );
            // SemOutcome is encoded by 0, 1 or 2.
            system.push_lin(&w(r.status_word), &L::from_const(!3), &z);
            system.push_lin(
                &w(r.status_word),
                &L::shifted(frame.base + r.status_word, ShiftOp::Srl(1)),
                &z,
            );
            let mut adjacent = Vec::new();
            for (stage, effect) in r.effects.iter().enumerate() {
                let SemEffect::Call(p) = effect else { continue };
                let en = w(p.en_word);
                let Some(id) = frame.children[stage] else {
                    system.push_lin(&z, &z, &en);
                    system.push_lin(&z, &z, &w(p.ret0_word));
                    system.push_lin(&z, &z, &w(p.status_word));
                    system.push_lin(&z, &z, &w(p.fuel_in_word).xor_with(&w(p.fuel_out_word)));
                    continue;
                };
                let child = &frames[id];
                let dst = child.region;
                let v = |i| L::word(child.base + i);
                // A call is wholly on or off, and requires a live caller.
                system.push_lin(
                    &z,
                    &z,
                    &en.xor_with(&L::shifted(frame.base + p.en_word, ShiftOp::Rotr64(1))),
                );
                system.push_lin(&active, &en, &en);
                system.push_lin(&z, &z, &en.xor_with(&v(dst.en_word)));
                system.push_lin(&en, &w(p.callee_word).xor_with(&v(dst.region_id_word)), &z);
                if p.adj {
                    for prev in &adjacent {
                        system.push_lin(prev, &en, &z);
                    }
                    adjacent.push(en.clone());
                }
                // A disabled subtree gets zero inputs. Its oracle reply
                // to the caller must be (0, caller.fuel_in, 0).
                for (src, to) in inputs(p, dst) {
                    system.push_lin(&en, &w(src), &v(to));
                }
                system.push_lin(&en, &v(dst.ret0_word), &w(p.ret0_word));
                system.push_lin(&en, &v(dst.status_word), &w(p.status_word));
                let fuel = w(p.fuel_in_word);
                system.push_lin(
                    &en,
                    &v(dst.fuel_out_word).xor_with(&fuel),
                    &w(p.fuel_out_word).xor_with(&fuel),
                );
            }
        }
        if let Some((image, route)) = projection {
            projected::wire(&frames, &mut system, image, route)?;
        }
        if system.num_rows() > MAX_WORDS {
            return Err(TOO_LARGE);
        }
        system.validate().map_err(|_| StepError::Codec)?;
        Ok(Self {
            frames,
            arena,
            system,
        })
    }

    /// Fix a verifier-supplied prefix of the initial Arena in the key.
    /// For example, bind the term DAG and leave the proof steps as advice.
    pub fn bind_prefix(mut self, cells: &[[u64; 2]]) -> Result<Self, StepError> {
        let Memory::ReadOnly(plan) = &self.arena else {
            return Err(BAD_TREE);
        };
        plan.bind_prefix(&mut self.system, cells)?;
        Ok(self)
    }

    /// Every transition under this key must return Ok, even when a
    /// subsequent invocation ignores its predecessor's status.
    pub fn require_success(mut self) -> Result<Self, StepError> {
        if self.system.num_rows() >= MAX_WORDS {
            return Err(TOO_LARGE);
        }
        let status = self.ports().output[2];
        self.system
            .push_lin(&L::zero(), &L::zero(), &L::word(status));
        Ok(self)
    }

    /// Bind every initial cell in the registration and require success.
    /// Each call uses the same immutable input image.
    pub fn fixed(
        program: &'a SemVmProgram,
        tree: &CallTree,
        cells: &[[u64; 2]],
    ) -> Result<Self, StepError> {
        Self::compile_read_only(program, tree, cells.len())?
            .bind_prefix(cells)?
            .require_success()
    }

    pub fn system(&self) -> &WordSystem {
        &self.system
    }

    /// Input [entry, arg0, arg1, fuel], output [entry, ret0, status,
    /// fuel_out]. The entry is fixed by the compiled relation.
    pub fn ports(&self) -> RootPorts {
        let r = self.frames[0].region;
        RootPorts {
            input: [r.region_id_word, r.arg0_word, r.arg1_word, r.fuel_in_word],
            output: [
                r.region_id_word,
                r.ret0_word,
                r.status_word,
                r.fuel_out_word,
            ],
        }
    }

    /// The cycle step: one root activation, the four input words as the
    /// state it starts from and the four reply words as the next state.
    /// Nothing is published.
    pub fn program(&self) -> Result<Program, StepError> {
        Program::new(self.system.clone(), self.ports().cycle(), &[])
    }

    pub fn witness(&self, arg0: u64, arg1: u64, fuel: u64) -> Result<Vec<u64>, StepError> {
        self.witness_read_only(arg0, arg1, fuel, &[])
    }

    pub fn witness_read_only(
        &self,
        arg0: u64,
        arg1: u64,
        fuel: u64,
        arena: &[u64],
    ) -> Result<Vec<u64>, StepError> {
        if !matches!(self.arena, Memory::ReadOnly(_)) {
            return Err(BAD_TREE);
        }
        self.witness_on(arg0, arg1, fuel, arena)
    }

    /// Solve the original staged programs in call order. Even hostile
    /// inputs cannot recurse beyond the registered tree. The returned
    /// row assigns every word of [`Self::program`].
    pub fn witness_on(
        &self,
        arg0: u64,
        arg1: u64,
        fuel: u64,
        arena: &[u64],
    ) -> Result<Vec<u64>, StepError> {
        let mut row = vec![0; self.system.word_count];
        let r = self.frames[0].region;
        row[r.en_word] = u64::MAX;
        row[r.arg0_word] = arg0;
        row[r.arg1_word] = arg1;
        row[r.fuel_in_word] = fuel;
        if matches!(self.arena, Memory::Projected(n) if arena.len()!=2*n) {
            return Err(BAD_TREE);
        }
        self.fill(0, &mut row, arena, &mut Vec::new())?;
        if let Memory::ReadOnly(plan) = &self.arena {
            plan.fill(&mut row, arena)?;
        }
        if !self.system.eval_check(&row) {
            return Err(StepError::BadStatement("invalid call witness"));
        }
        Ok(row)
    }

    fn fill(
        &self,
        id: usize,
        row: &mut [u64],
        arena: &[u64],
        suffix: &mut Vec<[u64; 2]>,
    ) -> Result<(), StepError> {
        let frame = &self.frames[id];
        let r = frame.region;
        let b = frame.base;
        let lane = b..b + r.system.word_count;
        for (stage, effect) in r.effects.iter().enumerate() {
            r.jit.eval_stage(stage, &mut row[lane.clone()]);
            match effect {
                SemEffect::Read(p) => {
                    if row[b + p.en_word] != 0 {
                        let addr = usize::try_from(row[b + p.addr_word]).map_err(|_| BAD_TREE)?;
                        let n = arena.len() / 2;
                        let [x, y] = if addr < n {
                            [arena[2 * addr], arena[2 * addr + 1]]
                        } else {
                            *suffix
                                .get(addr - n)
                                .ok_or(StepError::BadStatement("read past current Arena"))?
                        };
                        row[b + p.fst_word] = x;
                        row[b + p.snd_word] = y;
                    }
                }
                SemEffect::Alloc {
                    en_word,
                    ptr_word,
                    cells,
                } => {
                    if row[b + en_word] != 0 {
                        let n = arena.len() / 2;
                        while !(n + suffix.len()).is_multiple_of(cells.len()) {
                            suffix.push([0, 0]);
                        }
                        row[b + ptr_word] = (n + suffix.len()) as u64;
                        for &[_, x, y] in cells {
                            suffix.push([row[b + x], row[b + y]]);
                        }
                    }
                }
                SemEffect::Call(p) => {
                    let en = row[b + p.en_word];
                    row[b + p.fuel_out_word] = row[b + p.fuel_in_word];
                    let Some(child) = frame.children[stage] else {
                        if en != 0 {
                            return Err(StepError::BadStatement("call exceeds registered tree"));
                        }
                        continue;
                    };
                    let c = self.frames[child].base;
                    let dst = self.frames[child].region;
                    row[c + dst.en_word] = en;
                    for (src, to) in inputs(p, dst) {
                        row[c + to] = row[b + src] & en;
                    }
                    self.fill(child, row, arena, suffix)?;
                    if en != 0 {
                        row[b + p.ret0_word] = row[c + dst.ret0_word];
                        row[b + p.fuel_out_word] = row[c + dst.fuel_out_word];
                        row[b + p.status_word] = row[c + dst.status_word];
                    }
                }
                _ => return Err(BAD_TREE),
            }
        }
        r.jit.eval_stage(r.effects.len(), &mut row[lane]);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sem_vm::SemOutcome;

    fn leaf(entry: usize) -> CallTree {
        CallTree {
            entry,
            children: vec![],
        }
    }

    fn dispatch(depth: usize) -> CallTree {
        let mut tail = None;
        for _ in 0..depth {
            tail = Some(CallTree {
                entry: 3,
                children: vec![tail],
            });
        }
        CallTree {
            entry: 0,
            children: vec![Some(leaf(1)), Some(leaf(2)), tail],
        }
    }

    fn compare(
        program: &SemVmProgram,
        calls: &CallRelation<'_>,
        a: u64,
        b: u64,
        fuel: u64,
        arena: &[u64],
    ) -> Vec<u64> {
        let exec = program
            .execute(0, a, b, fuel, [0; 4], arena.to_vec())
            .unwrap();
        let row = calls.witness_read_only(a, b, fuel, arena).unwrap();
        let s = exec.statement;
        assert_eq!(calls.ports().input.map(|i| row[i]), [0, a, b, fuel]);
        assert_eq!(
            calls.ports().output.map(|i| row[i]),
            [0, s.ret0, s.outcome as u64, s.fuel_out]
        );
        row
    }

    fn check_transition(calls: &CallRelation<'_>, mut row: Vec<u64>) {
        eprintln!(
            "call tree {} slots {} words {} rows",
            calls.frames.len(),
            calls.system().word_count,
            calls.system().num_rows()
        );
        let program = calls.program().unwrap();
        let input = calls.ports().input.map(|i| row[i]);
        program.check(&input, &row).unwrap();
        row[calls.ports().output[1]] ^= 1;
        assert!(program.check(&input, &row).is_err());
    }

    #[test]
    fn branches_countdown_and_fuel() {
        let program = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let calls = CallRelation::compile(&program, &dispatch(3)).unwrap();
        for (a, b, fuel) in [(100, 1, 50), (101, 2, 50), (10, 0, 1), (9, 1, 0), (9, 2, 4)] {
            compare(&program, &calls, a, b, fuel, &[]);
        }
        assert!(calls.witness(100, u64::MAX, 1000).is_err());
        check_transition(&calls, calls.witness(101, 2, 50).unwrap());
    }

    #[track_caller]
    fn only_link_refuses(calls: &CallRelation<'_>, row: &[u64]) {
        for frame in &calls.frames {
            let r = frame.region;
            assert!(
                r.system
                    .eval_check(&row[frame.base..frame.base + r.system.word_count]),
                "broken local equations in {}",
                r.name
            );
        }
        assert!(!calls.system.eval_check(row));
    }

    fn recompute_root(calls: &CallRelation<'_>, row: &mut [u64]) {
        let root = calls.frames[0].region;
        let inputs: Vec<_> = root
            .jit
            .input_words()
            .iter()
            .map(|&w| row[w as usize])
            .collect();
        root.jit.eval_1(&inputs, &mut row[..root.system.word_count]);
    }

    #[test]
    fn fresh_local_witnesses_cannot_forge_a_reply_or_reorder_calls() {
        let program = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let calls = CallRelation::compile(&program, &dispatch(2)).unwrap();
        let row = calls.witness(100, 1, 50).unwrap();
        let root = &calls.frames[0];
        let [
            SemEffect::Call(even),
            SemEffect::Call(odd),
            SemEffect::Call(next),
        ] = &root.region.effects[..]
        else {
            panic!()
        };

        // Inject a different branch reply, then compute the entire
        // continuation on that answer and repair the dispatcher's rows.
        let mut bad = row.clone();
        bad[even.ret0_word] = 999;
        recompute_root(&calls, &mut bad);
        let id = root.children[2].unwrap();
        let tail = &calls.frames[id];
        bad[tail.base..].fill(0);
        bad[tail.base + tail.region.en_word] = u64::MAX;
        for (src, dst) in inputs(next, tail.region) {
            bad[tail.base + dst] = bad[src];
        }
        calls.fill(id, &mut bad, &[], &mut Vec::new()).unwrap();
        bad[next.ret0_word] = bad[tail.base + tail.region.ret0_word];
        recompute_root(&calls, &mut bad);
        assert_ne!(row[root.region.ret0_word], bad[root.region.ret0_word]);
        only_link_refuses(&calls, &bad);

        // Every disabled oracle has a defined value, including fuel.
        for index in [
            odd.ret0_word,
            odd.fuel_out_word,
            odd.status_word,
            next.fuel_out_word,
            next.status_word,
        ] {
            let mut bad = row.clone();
            bad[index] ^= 1;
            recompute_root(&calls, &mut bad);
            if [odd.ret0_word, odd.fuel_out_word, odd.status_word].contains(&index) {
                assert!(!calls.system.eval_check(&bad));
            } else {
                only_link_refuses(&calls, &bad);
            }
        }
        let mut swapped = row.clone();
        let other = &calls.frames[tail.children[0].unwrap()];
        for i in 0..tail.region.system.word_count {
            swapped.swap(tail.base + i, other.base + i);
        }
        only_link_refuses(&calls, &swapped);
        let mut wrong = dispatch(2);
        wrong.children.swap(0, 1);
        let wrong = CallRelation::compile(&program, &wrong).unwrap();
        // All frames use the swapped target's own equations. The callee
        // named by the actual dispatch port still has to match.
        assert!(wrong.witness(100, 1, 50).is_err());
        let mut missing = dispatch(2);
        missing.children.pop();
        assert!(CallRelation::compile(&program, &missing).is_err());
    }

    #[test]
    fn adjacent_call_carries_and_shared_reads() {
        let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../../panzk-zkvm/artifacts/eqsat_cfg/branch_outlined.sembook"
        ))
        .unwrap();
        let mut tail = None;
        for _ in 0..3 {
            tail = Some(CallTree {
                entry: 1,
                children: vec![Some(leaf(2)), tail],
            });
        }
        let tree = CallTree {
            entry: 0,
            children: vec![tail],
        };
        let calls = CallRelation::compile_read_only(&program, &tree, 4).unwrap();
        let arena = [1, 2 << 32, 0, 13, 123, 456, 789, 999];
        let row = compare(&program, &calls, 2, 10, 48, &arena);
        assert_eq!(row[calls.ports().output[2]], SemOutcome::Ok as u64);
        // The only link of arg1 into the loop is its carry word.
        let pairs: Vec<_> = arena.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let fixed = CallRelation::fixed(&program, &tree, &pairs).unwrap();
        assert!(fixed.system().eval_check(&row));
        let mut other = arena;
        other[7] ^= 1;
        assert!(fixed.witness_read_only(2, 10, 48, &other).is_err());
        let mut bad = row.clone();
        bad[calls.frames[0].region.arg1_word] ^= 1;
        recompute_root(&calls, &mut bad);
        only_link_refuses(&calls, &bad);
        check_transition(&calls, row);
    }

    #[test]
    fn eqsat_dynamic_rule_and_term_checker() {
        let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../../panzk-zkvm/artifacts/eqsat_cfg/eqsat_cert.sembook"
        ))
        .unwrap();
        // EqSatCertificate wire format. Four terms x, AND, (AND x),
        // ((AND x) x), then one proof step AndSelf (region 19).
        let terms = [[0, 42], [9 << 1, 0], [1, 1], [1, 2]];
        let mut arena: Vec<_> = terms
            .into_iter()
            .flatten()
            .chain([19 | (2 << 6), 3])
            .collect();
        let meta = 4 | (1 << 16) | (4 << 32) | (19 << 48);
        let unary = |entry| {
            Some(CallTree {
                entry,
                children: vec![None],
            })
        };
        let tree = CallTree {
            entry: 0,
            children: vec![unary(1), unary(19)],
        };
        let calls = CallRelation::compile_read_only(&program, &tree, 5).unwrap();
        let row = compare(&program, &calls, meta, 3, 40, &arena);
        assert_eq!(row[calls.ports().output[2]], SemOutcome::Ok as u64);
        // A new variable name preserves the rewrite, its term indices,
        // and the whole public record. Bind the actual terms below.
        arena[1] += 1;
        let renamed = compare(&program, &calls, meta, 3, 40, &arena);
        assert_eq!(
            calls.ports().output.map(|i| row[i]),
            calls.ports().output.map(|i| renamed[i])
        );
        arena[1] -= 1;
        // A different operator cannot use this rule. The same key
        // reports the trap and refuses a claimed success.
        arena[2] = 8 << 1;
        let mut bad = compare(&program, &calls, meta, 3, 40, &arena);
        let status = calls.ports().output[2];
        assert_eq!(bad[status], SemOutcome::Trap as u64);
        let successful = CallRelation::compile_read_only(&program, &tree, 5)
            .unwrap()
            .require_success()
            .unwrap();
        assert!(successful.system().eval_check(&row));
        assert!(!successful.system().eval_check(&bad));
        bad[status] = SemOutcome::Ok as u64;
        assert!(!calls.system.eval_check(&bad));
        // Asking for a different rule violates the enabled target link.
        assert!(
            calls
                .witness_read_only(meta ^ (1 << 48), 3, 40, &arena)
                .is_err()
        );
        let bound = calls.bind_prefix(&terms).unwrap();
        assert!(!bound.system.eval_check(&renamed));
        check_transition(&bound, row);
    }

    /// Two chained calls as a cycle from a constant start: a leaf, then one
    /// Step per call. Gate pending on hbox: `cargo test --locked -j4 -p
    /// panzk-zkvm --lib -- word_ivc::calls::tests::recursive_call_receipt
    /// --nocapture` with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`.
    #[test]
    fn recursive_call_receipt() {
        use dsig_sheetpan::transition::prefix::Cycle;
        let program = SemVmProgram::embedded_oblivious_branch_and_loop().unwrap();
        let calls = CallRelation::fixed(&program, &dispatch(3), &[]).unwrap();
        let initial = [0, 101, 2, 50];
        let register = || Cycle::register(calls.program().unwrap(), initial.to_vec()).unwrap();
        let run = |[_, a, b, fuel]: [u64; 4]| {
            let row = compare(&program, &calls, a, b, fuel, &[]);
            let output = calls.ports().output.map(|i| row[i]);
            assert_eq!(output[2], SemOutcome::Ok as u64);
            (row, output)
        };
        let issuer = register();
        let mut tip = issuer.leaf([30; 32]).unwrap();
        let mut state = initial;
        for n in 0..2u64 {
            let (row, next) = run(state);
            tip = issuer.advance([n, 0, 0, 0, 0], &tip, &row, [31 + n as u8; 32]).unwrap();
            state = next;
        }
        eprintln!("calls {initial:?} -> {state:?}, receipt {} bytes", tip.len());
        drop(issuer);
        let accepted = register().verify([2, 0, 0, 0, 0], &tip).unwrap();
        assert_eq!(accepted.state, state.to_vec());
        assert!(accepted.public.is_empty());
        assert!(register().verify([1, 0, 0, 0, 0], &tip).is_err());
        let mut other = initial;
        other[3] += 1;
        assert!(
            Cycle::register(calls.program().unwrap(), other.to_vec())
                .unwrap()
                .verify([2, 0, 0, 0, 0], &tip)
                .is_err()
        );
    }
}
