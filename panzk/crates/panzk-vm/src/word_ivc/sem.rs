//! Compile an endpoint book to the Step of a recursive cycle. Each
//! registered call consumes a fixed linear sequence of Arena cells, runs
//! word gates and one-block hashes, and allocates an endpoint-pair hash.
//! There are no SemVM proofs to import. The verifier checks the actual
//! application equations and the predecessor in the same recursive key.
//!
//! The cycle is a tree registration of segments
//! (`PanZk.Zkvm.CycleSegment`): a receipt states a frontier commitment a
//! history starts at and the one it ends at. Leaves are the empty segment;
//! a Step extends a segment by one block of calls; a Join composes two
//! segments that meet. `CycleSegment.run_segments` states that every
//! reachable statement is empty or a nonempty path of lane steps between
//! its two commitments. Receipts are transparent and of one length.
use super::arena::ArenaPlan;
use crate::sem_vm::{HashSpongeKind, SemEffect, SemOutcome, SemVmProgram, StateRootMode};
use dsig_sheetpan::{
    StepError,
    transition::{
        HashPort, State,
        prefix::{Count, Cycle, Ports, Program, Start},
    },
};
use dsig_slab::word_ops::{ShiftOp, WordCircuitBundle, WordLin as L, WordSystemComposer};
use std::sync::OnceLock;
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;

/// `PanZk.Zkvm.CycleSegment.segStep`, the fragment around each lane.
const SEGMENT_STEP: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/segment_step.wprg");
/// `PanZk.Zkvm.CycleSegment.segJoin`, the Join program.
const SEGMENT_JOIN: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/segment_join.wprg");
/// One region's request and reply at a shared port (CycleHashBank.route).
const SEGMENT_ROUTE: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/segment_route.wprg");
/// The mask word of a nonempty segment.
const ONES: u64 = u64::MAX;
/// Words of a segment statement: the mask, then the two commitments.
const SEGMENT_WORDS: usize = 9;

fn size(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

/// The statement of a nonempty segment from `from` to `to`.
fn segment_state(from: Frontier, to: Frontier) -> Vec<u64> {
    let mut words = vec![ONES];
    words.extend(from.commitment());
    words.extend(to.commitment());
    words
}

fn join(a: State, b: State) -> State {
    HASH.hash64([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

/// Registered entry and public arguments. The entry cost fixes the fuel.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Invocation {
    pub entry: usize,
    pub args: [u64; 2],
}

/// State and digest of the preceding frontier plus this invocation.
/// Every prior state is bound, including when two branches converge.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Frontier {
    pub root: State,
    pub history: State,
}

impl Frontier {
    pub fn commitment(self) -> State {
        join(self.root, self.history)
    }
}

struct Arm {
    base: usize,
    cells: usize,
    arena: Option<ArenaPlan>,
    disabled: Vec<u64>,
    hashes: Vec<HashPort>,
}

/// A single static registration covers any mixture of the selected entries.
/// A receipt states its number of tree nodes and the frontier commitments
/// its segment starts and ends at. The keys are built on first use.
pub struct EndpointIvc<'a> {
    program: &'a SemVmProgram,
    step: Program,
    cycle: OnceLock<Cycle>,
    arms: Vec<(usize, Arm)>,
    // Empty for a single entry, where the region's own wires are the ports.
    bank: Vec<HashPort>,
    io: usize,
    /// Lane words of the `segStep` fragment, by fragment word.
    seg: Vec<usize>,
}

impl<'a> EndpointIvc<'a> {
    /// All effects are checked. Unsupported shapes fail registration,
    /// including implicit channels, dynamic calls and other hash variants.
    pub fn register(
        program: &'a SemVmProgram,
        entries: &[usize],
        lanes: usize,
    ) -> Result<Self, StepError> {
        Self::compile(program, entries, lanes, None)
    }

    /// Explicitly register the initial cell count per selected entry.
    /// This path constrains repeated or dynamic reads and conditional
    /// allocations as well as the returned endpoint hash.
    pub fn register_with_arena(
        program: &'a SemVmProgram,
        entries: &[(usize, usize)],
        lanes: usize,
    ) -> Result<Self, StepError> {
        let (ids, cells): (Vec<_>, Vec<_>) = entries.iter().copied().unzip();
        Self::compile(program, &ids, lanes, Some(&cells))
    }

    fn compile(
        program: &'a SemVmProgram,
        entries: &[usize],
        lanes: usize,
        bounds: Option<&[usize]>,
    ) -> Result<Self, StepError> {
        let bad = StepError::BadStatement("expected a static TurboSHAKE12 endpoint book");
        if program.hash_kind() != HASH
            || program.root_mode() != StateRootMode::ArenaHashPtr
            || !program.channels().is_empty()
            || entries.is_empty()
            || entries.windows(2).any(|p| p[0] >= p[1])
        {
            return Err(bad);
        }
        let mut composer = WordSystemComposer::empty();
        let mut arms = Vec::new();
        for &k in entries {
            let r = program.regions().get(k).ok_or(StepError::Codec)?;
            if r.region_id != k as u64
                || !r.carry_words().is_empty()
                || r.field.is_some()
                || r.cost == 0
                || composer.word_count().saturating_add(r.system.word_count) > 4096
            {
                return Err(bad);
            }
            let base = composer.word_count();
            let map = composer.alloc_vec(r.system.word_count);
            composer
                .embed(&r.system, &map)
                .map_err(|_| StepError::Codec)?;
            let empty = r
                .disabled_lane_inputs(0, 0, 0)
                .map_err(|_| StepError::Codec)?;
            let mut arm = Arm {
                base,
                cells: 0,
                arena: None,
                disabled: r.jit.eval_1_vec(&empty),
                hashes: Vec::new(),
            };
            let Some((SemEffect::Alloc { cells, .. }, ops)) = r.effects.split_last() else {
                return Err(bad);
            };
            if cells.len() != 2 {
                return Err(bad);
            }
            for op in ops {
                match op {
                    SemEffect::Read(_) => arm.cells += 1,
                    SemEffect::Alloc { .. } if bounds.is_some() => {}
                    SemEffect::Hash(h) => {
                        arm.hashes.push(HashPort {
                            input: h.in_words.map(|i| base + i).to_vec(),
                            output: h.out_words.map(|i| base + i).to_vec(),
                        });
                    }
                    _ => return Err(bad),
                }
            }
            if let Some(limits) = bounds {
                arm.cells = limits[arms.len()];
                arm.arena = Some(ArenaPlan::compile(&mut composer, r, base, arm.cells)?);
            }
            if (bounds.is_none() && arm.cells % 2 != 0)
                || !matches!(ops.last(), Some(SemEffect::Hash(_)))
            {
                return Err(bad);
            }
            arms.push((k, arm));
        }
        // The key fixes the number of ports. Slot j serves request j in
        // whichever arm is enabled. A shorter arm leaves a spare suffix.
        let mut bank = Vec::new();
        let mut ports = if arms.len() == 1 {
            arms[0].1.hashes.clone()
        } else {
            let route = WordCircuitBundle::from_lean_wprg_bytes(SEGMENT_ROUTE)
                .map_err(|_| StepError::Codec)?;
            if !route.mul_rows.is_empty() {
                return Err(StepError::Codec);
            }
            for (k, arm) in &arms {
                let en = arm.base + program.regions()[*k].en_word;
                for (j, request) in arm.hashes.iter().enumerate() {
                    if j == bank.len() {
                        bank.push(HashPort {
                            input: composer.alloc_words::<8>().to_vec(),
                            output: composer.alloc_words::<4>().to_vec(),
                        });
                    }
                    let mut wires = vec![en];
                    wires.extend_from_slice(&request.input);
                    wires.extend_from_slice(&request.output);
                    wires.extend_from_slice(&bank[j].input);
                    wires.extend_from_slice(&bank[j].output);
                    composer
                        .embed(&route.and_system, &wires)
                        .map_err(|_| StepError::Codec)?;
                }
            }
            bank.clone()
        };
        // Common lane wires: pre, post, operation, history, next history,
        // incoming frontier commitment and outgoing frontier commitment.
        let io = composer.word_count();
        let pre: [usize; 4] = composer.alloc_words();
        let post: [usize; 4] = composer.alloc_words();
        let call: [usize; 4] = composer.alloc_words();
        let history: [usize; 4] = composer.alloc_words();
        let next: [usize; 4] = composer.alloc_words();
        let input: [usize; 4] = composer.alloc_words();
        let output: [usize; 4] = composer.alloc_words();
        let pair = |a: [usize; 4], b: [usize; 4]| [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]];
        ports.extend([
            HashPort {
                input: pair(input, call).to_vec(),
                output: next.to_vec(),
            },
            HashPort {
                input: pair(pre, history).to_vec(),
                output: input.to_vec(),
            },
            HashPort {
                input: pair(post, next).to_vec(),
                output: output.to_vec(),
            },
        ]);
        // The segment fragment: its start and end commitments (fragment
        // words 13-16 and 17-20) are the lane's incoming and outgoing ones.
        let fragment = WordCircuitBundle::from_lean_wprg_bytes(SEGMENT_STEP)
            .map_err(|_| StepError::Codec)?;
        let mut seg = composer.alloc_vec(13);
        seg.extend(input);
        seg.extend(output);
        seg.extend(composer.alloc_vec(SEGMENT_WORDS));
        if fragment.and_system.word_count != seg.len() || !fragment.mul_rows.is_empty() {
            return Err(StepError::Codec);
        }
        composer
            .embed(&fragment.and_system, &seg)
            .map_err(|_| StepError::Codec)?;
        let mut sys = composer.finish().map_err(|_| StepError::Codec)?;
        let z = L::zero();
        let mut selectors = Vec::new();
        let mut sum = L::from_const(u64::MAX);
        for (k, arm) in &arms {
            let r = &program.regions()[*k];
            let w = |i| L::word(arm.base + i);
            let en = w(r.en_word);
            // A rotation-invariant selector is either all zero or all one.
            // Pairwise exclusion and parity then enforce exactly one entry.
            sys.push_lin(
                &z,
                &z,
                &en.xor_with(&L::shifted(arm.base + r.en_word, ShiftOp::Rotr64(1))),
            );
            for prev in &selectors {
                sys.push_lin(prev, &en, &z);
            }
            selectors.push(en.clone());
            sum = sum.xor_with(&en);
            let mut require = |x: L, y: L| sys.push_lin(&en, &x.xor_with(&y), &z);
            let constw = L::from_const;
            require(w(r.region_id_word), constw(*k as u64));
            require(w(r.status_word), z.clone());
            require(w(r.fuel_in_word), constw(r.cost));
            require(w(r.fuel_out_word), z.clone());
            if arm.arena.is_none() {
                require(w(r.ret0_word), constw(arm.cells as u64));
            }
            for (src, dst) in r.record[1..5].iter().zip(call) {
                require(w(*src), L::word(dst));
            }
            let mut cell = 0;
            let last = arm.hashes.last().unwrap();
            for (&src, dst) in last.input.iter().zip(pair(pre, post)) {
                require(L::word(src), L::word(dst));
            }
            for (index, op) in r.effects.iter().enumerate() {
                let enable = match op {
                    SemEffect::Read(_) if arm.arena.is_some() => continue,
                    SemEffect::Read(p) => {
                        require(w(p.addr_word), constw(cell));
                        cell += 1;
                        p.en_word
                    }
                    SemEffect::Hash(p) => p.en_word,
                    SemEffect::Alloc {
                        en_word,
                        ptr_word,
                        cells,
                    } => {
                        if index + 1 != r.effects.len() {
                            continue;
                        }
                        if arm.arena.is_none() {
                            require(w(*ptr_word), constw(cell));
                        }
                        for (i, [addr, fst, snd]) in cells.iter().enumerate() {
                            if arm.arena.is_none() {
                                require(w(*addr), constw(cell + i as u64));
                            }
                            require(w(*fst), L::word(last.output[2 * i]));
                            require(w(*snd), L::word(last.output[2 * i + 1]));
                        }
                        *en_word
                    }
                    _ => return Err(bad),
                };
                require(w(enable), constw(u64::MAX));
            }
        }
        sys.push_lin(&z, &z, &sum);
        let state = Ports {
            state_in: seg[..SEGMENT_WORDS].to_vec(),
            state_out: seg[21..].to_vec(),
            public: vec![],
            fixed: vec![],
        };
        let step = Program::new(sys, state, &ports)?.repeated(lanes)?;
        Ok(Self {
            program,
            step,
            cycle: OnceLock::new(),
            arms,
            bank,
            io,
            seg,
        })
    }

    /// The tree registration: this Step, the segment Join, empty leaves.
    pub fn cycle(&self) -> Result<&Cycle, StepError> {
        if let Some(cycle) = self.cycle.get() {
            return Ok(cycle);
        }
        let join = Program::join_from_lean_wprg(SEGMENT_JOIN)?;
        let cycle =
            Cycle::register_tree(self.step.clone(), join, Start::Constant(vec![0; SEGMENT_WORDS]))?;
        Ok(self.cycle.get_or_init(|| cycle))
    }

    /// The Step program, before any key is built.
    pub fn program_words(&self) -> &Program {
        &self.step
    }

    /// Calls per block.
    pub fn lanes(&self) -> usize {
        self.step.copies()
    }

    /// The digests of the leaf, Step and Join keys.
    pub fn key_digests(&self) -> Result<[[u8; 50]; 3], StepError> {
        let cycle = self.cycle()?;
        let [leaf, step] = cycle.key_digests();
        let join = cycle.join_key_digest().ok_or(StepError::Codec)?;
        Ok([leaf, step, join])
    }

    fn op(&self, request: Invocation) -> Result<State, StepError> {
        let k = request.entry;
        if !self.arms.iter().any(|(i, _)| *i == k) {
            return Err(StepError::BadStatement("entry outside registered set"));
        }
        Ok([
            k as u64,
            request.args[0],
            request.args[1],
            self.program.regions()[k].cost,
        ])
    }

    pub(crate) fn program(&self) -> &'a SemVmProgram {
        self.program
    }

    /// Reconstruct only the newly requested edges, with no witnesses.
    pub fn extend(
        &self,
        mut cursor: Frontier,
        steps: &[(Invocation, State)],
    ) -> Result<Frontier, StepError> {
        for &(request, root) in steps {
            cursor = Frontier {
                root,
                history: join(cursor.commitment(), self.op(request)?),
            };
        }
        Ok(cursor)
    }

    /// One call from `prior`, in a segment that starts at the commitment
    /// `from` (`None`: the empty segment, which this call starts at `prior`).
    fn lane(
        &self,
        from: Option<State>,
        prior: Frontier,
        request: Invocation,
        arena: &[u64],
    ) -> Result<(Frontier, Vec<u64>), StepError> {
        let op = self.op(request)?;
        let mut row = vec![0; self.step.witness_words() / self.step.copies()];
        let mut root = None;
        for (k, arm) in &self.arms {
            let r = &self.program.regions()[*k];
            let dst = &mut row[arm.base..arm.base + r.system.word_count];
            if *k == request.entry {
                if arena.len() != 2 * arm.cells {
                    return Err(StepError::BadStatement("wrong arena shape"));
                }
                let exec = self
                    .program
                    .execute(op[0], op[1], op[2], op[3], prior.root, arena.to_vec())
                    .map_err(|_| StepError::BadStatement("execution failed"))?;
                if exec.statement.outcome != SemOutcome::Ok {
                    return Err(StepError::BadStatement("unsuccessful invocation"));
                }
                r.jit.eval_1(&exec.region_lane_inputs[*k][0], dst);
                if let Some(plan) = &arm.arena {
                    plan.fill(&mut row, arena)?;
                }
                let last = arm.hashes.last().unwrap();
                root = Some(core::array::from_fn(|i| row[last.input[i + 4]]));
                // The active execution already evaluated these digests.
                // The registered sponge and route rows check both copies.
                for (j, port) in self.bank.iter().enumerate() {
                    if let Some(src) = arm.hashes.get(j) {
                        for (&to, &from) in port
                            .input
                            .iter()
                            .zip(&src.input)
                            .chain(port.output.iter().zip(&src.output))
                        {
                            row[to] = row[from];
                        }
                    } else {
                        // Unused inputs retain their initial zero words.
                        for (&i, x) in port.output.iter().zip(HASH.hash64([0; 8])) {
                            row[i] = x;
                        }
                    }
                }
            } else {
                dst.copy_from_slice(&arm.disabled);
            }
        }
        let after = Frontier {
            root: root.ok_or(StepError::Codec)?,
            history: join(prior.commitment(), op),
        };
        for (i, part) in [
            prior.root,
            after.root,
            op,
            prior.history,
            after.history,
            prior.commitment(),
            after.commitment(),
        ]
        .iter()
        .enumerate()
        {
            row[self.io + i * 4..self.io + i * 4 + 4].copy_from_slice(part);
        }
        // The fragment's start (13-16) and end (17-20) are the commitments
        // just written. An empty segment starts here at the free word `a`.
        let start = prior.commitment();
        let (mask, s, t) = match from {
            Some(s) => (ONES, s, start),
            None => (0, [0; 4], [0; 4]),
        };
        let fill: [(usize, &[u64]); 7] = [
            (0, &[mask]),
            (1, &s),
            (5, &t),
            (9, &start),
            (21, &[ONES]),
            (22, &from.unwrap_or(start)),
            (26, &after.commitment()),
        ];
        for (at, words) in fill {
            for (j, &x) in words.iter().enumerate() {
                row[self.seg[at + j]] = x;
            }
        }
        Ok((after, row))
    }

    /// The witness of the next block of the segment that starts at `from`
    /// and so far ends at `end` (`None`: the empty segment, which the
    /// block starts at `from`), and the frontier the block ends at.
    pub fn block_witness(
        &self,
        from: Frontier,
        end: Option<Frontier>,
        block: &[(Invocation, Vec<u64>)],
    ) -> Result<(Frontier, Vec<u64>), StepError> {
        if block.len() != self.lanes() {
            return Err(StepError::BadStatement("wrong block size"));
        }
        let mut segment = end.map(|_| from.commitment());
        let mut cursor = end.unwrap_or(from);
        let mut witness = Vec::with_capacity(self.step.witness_words());
        for (request, arena) in block {
            let (next, lane) = self.lane(segment, cursor, *request, arena)?;
            witness.extend(lane);
            segment = Some(from.commitment());
            cursor = next;
        }
        Ok((cursor, witness))
    }

    /// Prove the next block of the segment that starts at `from`. `prior`
    /// is the segment so far: its number of blocks, the frontier it ends
    /// at and its receipt. Without one the block starts the segment at
    /// `from`, over this registration's leaf. No receipt is decided here.
    pub fn append(
        &self,
        from: Frontier,
        prior: Option<(u64, Frontier, &[u8])>,
        block: &[(Invocation, Vec<u64>)],
        seed: [u8; 32],
    ) -> Result<(Frontier, Vec<u8>), StepError> {
        let (end, witness) = self.block_witness(from, prior.map(|(_, end, _)| end), block)?;
        let cycle = self.cycle()?;
        let proof = match prior {
            Some((n, _, bytes)) => cycle.advance(size(n), bytes, &witness, seed)?,
            None => {
                let mut leaf_seed = seed;
                leaf_seed[31] ^= 0x80;
                cycle.advance(size(0), &cycle.leaf(leaf_seed)?, &witness, seed)?
            }
        };
        Ok((end, proof))
    }

    /// Join the receipt of a segment from `from` to `mid` of `left.0` tree
    /// nodes with one from `mid` to `end` of `right.0` nodes, into a
    /// receipt of `left.0 + right.0 + 1` nodes from `from` to `end`.
    /// Neither receipt is decided here.
    pub fn join(
        &self,
        left: (u64, &[u8]),
        right: (u64, &[u8]),
        [from, mid, end]: [Frontier; 3],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let mut witness = segment_state(from, mid);
        witness.extend(segment_state(mid, end));
        witness.extend(segment_state(from, end));
        witness.push(ONES);
        self.cycle()?
            .join((size(left.0), left.1), (size(right.0), right.1), &witness, seed)
    }

    /// Decide a receipt of `nodes` tree nodes and accept it only if it
    /// proves a nonempty segment from `from` to `to`.
    pub fn verify(
        &self,
        nodes: u64,
        from: Frontier,
        to: Frontier,
        receipt: &[u8],
    ) -> Result<(), StepError> {
        let accepted = self.cycle()?.verify(size(nodes), receipt)?;
        if accepted.state != segment_state(from, to) {
            return Err(StepError::BadStatement("receipt proves another segment"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_payment_hashes() {
        let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../../panzk-zkvm/tests/sem_payment/payment.sembook"
        ))
        .unwrap()
        .with_hash_kind(HASH);
        let key = EndpointIvc::register(&program, &[0, 1], 4).unwrap();
        assert_eq!(key.bank.len(), 3);
        assert_eq!(key.program_words().capacity().hashes, 24);
        let prior = Frontier {
            root: HASH.hash64([0x4452475041590001, 100, 0, 0, 17, 19, 23, 29]),
            history: [5; 4],
        };
        let arena = [100, 0, 0, 0, 17, 19, 23, 29];
        let empty = [0; SEGMENT_WORDS];
        let mixed = EndpointIvc::register(&program, &[0, 1], 1).unwrap();
        for entry in 0..2 {
            let single = EndpointIvc::register(&program, &[entry], 1).unwrap();
            assert_eq!(single.step.capacity().hashes, 6);
            let request = Invocation {
                entry,
                args: [17, if entry == 0 { 0 } else { 23 }],
            };
            let (end, direct) = single.lane(None, prior, request, &arena).unwrap();
            single.step.check(&empty, &direct).unwrap();
            let (actual, row) = mixed.lane(None, prior, request, &arena).unwrap();
            mixed.step.check(&empty, &row).unwrap();
            assert_eq!(actual, end);
            for (j, port) in mixed.bank.iter().enumerate() {
                let off = &mixed.arms[1 - entry].1.hashes[j];
                for &dst in &off.output {
                    assert_eq!(row[dst], 0);
                    let mut bad = row.clone();
                    bad[dst] = 1;
                    assert!(mixed.step.check(&empty, &bad).is_err());
                }
                for &input in &port.input {
                    // Repair the sponge too. A valid digest on a different
                    // message must fail the route rows themselves.
                    let mut bad = row.clone();
                    bad[input] ^= 1;
                    for (&dst, value) in port.output.iter().zip(port.digest(&bad)) {
                        bad[dst] = value;
                    }
                    assert!(matches!(
                        mixed.step.check(&empty, &bad),
                        Err(StepError::BadStatement("unsatisfied step program"))
                    ));
                }
                for &dst in &port.output {
                    let mut bad = row.clone();
                    bad[dst] ^= 1;
                    assert!(matches!(
                        mixed.step.check(&empty, &bad),
                        Err(StepError::BadStatement("unsatisfied step program"))
                    ));
                }
            }
        }
    }

    #[test]
    fn bounded_arenas_preserve_the_payment_path() {
        let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../../panzk-zkvm/tests/sem_payment/payment.sembook"
        ))
        .unwrap()
        .with_hash_kind(HASH);
        let sequential = EndpointIvc::register(&program, &[0, 1], 2).unwrap();
        let bounded = EndpointIvc::register_with_arena(&program, &[(0, 4), (1, 4)], 2).unwrap();
        let root = |a, b, c| HASH.hash64([0x4452475041590001, a, b, c, 17, 19, 23, 29]);
        let start = Frontier {
            root: root(100, 0, 0),
            history: [5; 4],
        };
        let history = [
            (
                Invocation {
                    entry: 0,
                    args: [17, 0],
                },
                vec![100, 0, 0, 0, 17, 19, 23, 29],
            ),
            (
                Invocation {
                    entry: 1,
                    args: [17, 23],
                },
                vec![82, 17, 1, 0, 17, 19, 23, 29],
            ),
        ];
        let mut witness = Vec::new();
        let mut cursor = start;
        let mut segment = None;
        for (op, arena) in history {
            let (end, lane) = bounded.lane(segment, cursor, op, &arena).unwrap();
            assert_eq!(end, sequential.lane(segment, cursor, op, &arena).unwrap().0);
            witness.extend(lane);
            segment = Some(start.commitment());
            cursor = end;
        }
        assert_eq!(cursor.root, root(40, 57, 3));
        // From the empty segment, the block proves the segment start..cursor.
        let p = bounded.program_words();
        let empty = [0; SEGMENT_WORDS];
        p.check(&empty, &witness).unwrap();
        assert_eq!(p.state_of(&witness), segment_state(start, cursor));
        let lane = witness.len() / 2;
        witness[lane + bounded.io] ^= 1;
        assert!(p.check(&empty, &witness).is_err());
    }
}
