//! Compile an endpoint book to a transparent recursive relation. Each
//! registered call consumes a fixed linear sequence of Arena cells, runs
//! word gates and one-block hashes, and allocates an endpoint-pair hash.
//! There are no SemVM proofs to import. The verifier checks the actual
//! application equations and the predecessor in the same recursive key.
use super::arena::ArenaPlan;
use crate::sem_vm::{HashSpongeKind, SemEffect, SemOutcome, SemVmProgram, StateRootMode};
use dsig_sheetpan::{
    StepError,
    transition::{HashPort, State, Transition, TransitionPorts},
};
use dsig_slab::word_ops::{ShiftOp, WordLin as L, WordSystemComposer};
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;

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
    hashes: Vec<(HashPort, [usize; 4])>,
}

/// A single static registration covers any mixture of the selected entries.
/// The public scope includes the compiled key, genesis frontier, exact
/// logical count and final frontier. Receipts are transparent.
pub struct EndpointIvc<'a> {
    program: &'a SemVmProgram,
    relation: Transition,
    arms: Vec<(usize, Arm)>,
    io: usize,
    bound: usize,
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
        let mut ports = Vec::new();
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
                        let port = HashPort {
                            input: h.in_words.map(|i| base + i),
                            output: composer.alloc_words(),
                        };
                        arm.hashes.push((port, h.out_words.map(|i| base + i)));
                        ports.push(port);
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
        // Common lane wires: pre, post, operation, history, next history,
        // incoming frontier commitment and outgoing frontier commitment.
        let io = composer.word_count();
        let pre = composer.alloc_words();
        let post = composer.alloc_words();
        let call = composer.alloc_words();
        let history = composer.alloc_words();
        let next = composer.alloc_words();
        let input = composer.alloc_words();
        let output = composer.alloc_words();
        let pair = |a: [usize; 4], b: [usize; 4]| [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]];
        ports.extend([
            HashPort {
                input: pair(input, call),
                output: next,
            },
            HashPort {
                input: pair(pre, history),
                output: input,
            },
            HashPort {
                input: pair(post, next),
                output,
            },
        ]);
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
            for (hash, outs) in &arm.hashes {
                for (raw, dst) in hash.output.into_iter().zip(*outs) {
                    sys.push_lin(&en, &L::word(raw), &L::word(dst));
                }
            }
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
            let (last, out) = arm.hashes.last().unwrap();
            for (src, dst) in last.input.into_iter().zip(pair(pre, post)) {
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
                            require(w(*fst), L::word(out[2 * i]));
                            require(w(*snd), L::word(out[2 * i + 1]));
                        }
                        *en_word
                    }
                    _ => return Err(bad),
                };
                require(w(enable), constw(u64::MAX));
            }
        }
        sys.push_lin(&z, &z, &sum);
        let relation = Transition::with_hashes(
            sys,
            TransitionPorts {
                input,
                output,
                lanes,
            },
            &ports,
        )?;
        let bound = relation.receipt_bound();
        Ok(Self {
            program,
            relation,
            arms,
            io,
            bound,
        })
    }

    /// Select the merged-opening frame ceiling for both writing and
    /// reading this registration. The receiver chooses before reading
    /// any bytes. Legacy frames remain the default and are never probed
    /// as a fallback. The underlying relation and key are unchanged.
    pub fn with_tight_frame(mut self) -> Result<Self, StepError> {
        self.bound = self.relation.tight_receipt_bound()?;
        Ok(self)
    }

    pub fn relation(&self) -> &Transition {
        &self.relation
    }
    pub fn receipt_bound(&self) -> usize {
        self.bound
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

    /// Complete receipt, including both canopies, a little-endian byte
    /// count and canonical zero padding up to the registration's ceiling.
    pub fn frame_bytes(&self) -> usize {
        self.bound + 8
    }

    /// Pad a raw receipt for this transport. Framing does not verify it.
    pub fn frame(&self, proof: &[u8]) -> Result<Vec<u8>, StepError> {
        if proof.is_empty() || proof.len() > self.bound {
            return Err(StepError::Codec);
        }
        let mut frame = Vec::with_capacity(self.frame_bytes());
        frame.extend((proof.len() as u64).to_le_bytes());
        frame.extend_from_slice(proof);
        frame.resize(self.frame_bytes(), 0);
        Ok(frame)
    }

    pub fn unframe<'b>(&self, bytes: &'b [u8]) -> Result<&'b [u8], StepError> {
        if bytes.len() != self.frame_bytes() {
            return Err(StepError::Codec);
        }
        let size = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        if size == 0
            || size > self.bound as u64
            || bytes[8 + size as usize..].iter().any(|&b| b != 0)
        {
            return Err(StepError::Codec);
        }
        Ok(&bytes[8..8 + size as usize])
    }

    fn lane(
        &self,
        prior: Frontier,
        request: Invocation,
        arena: &[u64],
    ) -> Result<(Frontier, Vec<u64>), StepError> {
        let op = self.op(request)?;
        let mut row = vec![0; self.relation.lane_words()];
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
                let last = arm.hashes.last().unwrap().0;
                root = Some(core::array::from_fn(|i| row[last.input[i + 4]]));
            } else {
                dst.copy_from_slice(&arm.disabled);
            }
            for (port, _) in &arm.hashes {
                let digest = HASH.hash64(port.input.map(|i| row[i]));
                for (i, x) in port.output.into_iter().zip(digest) {
                    row[i] = x;
                }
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
        Ok((after, row))
    }

    /// The old proof is untrusted witness data. No call verifies it on
    /// the host before the parent checks it. Only verify() admits a tip.
    pub fn append(
        &self,
        genesis: Frontier,
        prior: Option<(u64, Frontier, &[u8])>,
        block: &[(Invocation, Vec<u64>)],
        seed: [u8; 32],
    ) -> Result<(Frontier, Vec<u8>), StepError> {
        if block.len() != self.relation.ports().lanes {
            return Err(StepError::BadStatement("wrong block or receipt size"));
        }
        let mut cursor = prior.map_or(genesis, |(_, f, _)| f);
        let mut rows = Vec::with_capacity(block.len());
        for (request, arena) in block {
            let (next, lane) = self.lane(cursor, *request, arena)?;
            rows.push(lane);
            cursor = next;
        }
        let predecessor = prior
            .map(|(n, f, b)| self.unframe(b).map(|raw| (raw, n, f.commitment())))
            .transpose()?;
        let proof = self
            .relation
            .append_receipt(genesis.commitment(), predecessor, &rows, seed)?;
        Ok((cursor, self.frame(&proof)?))
    }

    /// Chain two independently issued histories of this book at the
    /// same frontier. Counts are local to each proof. The second issuer
    /// starts from the first result, with no earlier frame or witness.
    pub fn segment_join(
        &self,
        from: Frontier,
        counts: [u64; 2],
        profile: dsig_sheetpan::transition::join::prefix::FoldProfile,
    ) -> Result<dsig_sheetpan::transition::join::Graph<'_>, StepError> {
        use dsig_sheetpan::transition::join::{Graph, Node, Source};
        let lanes = self.relation.ports().lanes as u64;
        if counts.iter().any(|&n| n == 0 || n % lanes != 0) {
            return Err(StepError::BadStatement("expected two complete segments"));
        }
        let nodes = [
            Node::Seal {
                from: Source::Literal(from.commitment()),
                steps: counts[0],
            },
            Node::Seal {
                from: Source::Node(0),
                steps: counts[1],
            },
        ];
        Ok(Graph::new(&self.relation, &nodes)?
            .bridge()?
            .with_fold_profile(profile))
    }

    /// Pin both endpoints and the count from outside the proof.
    pub fn verify(
        &self,
        genesis: Frontier,
        steps: u64,
        expected: Frontier,
        proof: &[u8],
    ) -> Result<(), StepError> {
        let proof = self.unframe(proof)?;
        self.relation
            .verify(proof, genesis.commitment(), steps, expected.commitment())
            .map(|_| ())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn payment_frame_ceiling_is_a_receiver_choice() {
        let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../tests/sem_payment/payment.sembook"
        ))
        .unwrap()
        .with_hash_kind(HASH);
        let legacy = EndpointIvc::register(&program, &[0, 1], 4).unwrap();
        let tight = EndpointIvc::register(&program, &[0, 1], 4)
            .unwrap()
            .with_tight_frame()
            .unwrap();
        assert_eq!(legacy.relation().key_digest(), tight.relation().key_digest());
        assert_eq!(legacy.frame_bytes(), 616_960);
        assert_eq!(tight.frame_bytes(), 535_520);

        // Test the transport independently of proof decoding.
        let raw = vec![0x55; 525_240];
        let old = legacy.frame(&raw).unwrap();
        let mut new = tight.frame(legacy.unframe(&old).unwrap()).unwrap();
        assert_eq!(tight.unframe(&new).unwrap(), raw);
        assert!(legacy.unframe(&new).is_err());
        assert!(tight.unframe(&old).is_err());
        *new.last_mut().unwrap() = 1;
        assert!(tight.unframe(&new).is_err());
        assert!(tight.frame(&[]).is_err());
        let full = vec![0x5a; tight.receipt_bound()];
        assert_eq!(tight.unframe(&tight.frame(&full).unwrap()).unwrap(), full);
        assert!(tight.frame(&vec![0; full.len() + 1]).is_err());
    }

    #[test]
    fn bounded_arenas_preserve_the_payment_path() {
        let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../../tests/sem_payment/payment.sembook"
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
        let mut rows = Vec::new();
        let mut cursor = start;
        for (op, witness) in history {
            let (end, lane) = bounded.lane(cursor, op, &witness).unwrap();
            assert_eq!(end, sequential.lane(cursor, op, &witness).unwrap().0);
            rows.push(lane);
            cursor = end;
        }
        assert_eq!(cursor.root, root(40, 57, 3));
        assert_eq!(
            bounded
                .relation()
                .check_block(start.commitment(), &rows)
                .unwrap(),
            cursor.commitment()
        );
        rows[1][bounded.io] ^= 1;
        assert!(
            bounded
                .relation()
                .check_block(start.commitment(), &rows)
                .is_err()
        );
    }
}
