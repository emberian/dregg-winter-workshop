//! Successful Arena observations with two transparent strategies.
//! The producer may disclose a route through the receiver's immutable
//! image. Each index is checked in the circuit, never trusted as an
//! address. The receiver needs the image but no execution trace.
//!
//! This proves an observation on the given image. It deliberately permits
//! reuse on images agreeing on the selected cells and length. Do not use
//! it as a commitment to an entire heap or proof of a unique call event.
use super::*;

#[path = "requests.rs"]
mod requests;
pub use requests::{GroupCost, ObservationSet};

/// Fixed by the receiver independently of the supplied packet.
#[derive(Clone, Copy)]
pub struct ArenaQuery<'a> {
    pub program: &'a SemVmProgram,
    pub entry: usize,
    pub args: [u64; 2],
    pub image: &'a [u64],
    pub expected: State,
}

/// Full binds the whole image. Projected is a public access schedule.
/// None forces a read off. Some(i) permits only initial cell i when
/// enabled. Reads of freshly allocated cells require the full plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReadPlan {
    Full,
    Projected(Vec<Option<u64>>),
}

impl<'a> ArenaQuery<'a> {
    fn region(&self) -> Result<&'a SemRegion, StepError> {
        if self.image.len() % 2 != 0 {
            return Err(StepError::BadStatement("partial cell"));
        }
        self.program
            .regions()
            .get(self.entry)
            .ok_or(StepError::Codec)
    }

    fn input(&self) -> Result<State, StepError> {
        let r = self.region()?;
        Ok([r.region_id, self.args[0], self.args[1], r.cost])
    }

    /// Prover only. The route can equally well come from a different
    /// scheduler, be reused across queries, or be supplied by hand.
    pub fn project(&self) -> Result<ReadPlan, StepError> {
        match self.automatic()? {
            ReadPlan::Full => Err(StepError::BadStatement("requires allocated cell")),
            plan => Ok(plan),
        }
    }

    fn automatic(&self) -> Result<ReadPlan, StepError> {
        let r = self.region()?;
        let row = r
            .arena_lane(self.args, self.image)
            .map_err(|_| StepError::BadStatement("cannot route invocation"))?;
        if row[r.status_word] != 0 {
            return Err(StepError::BadStatement("failed invocation"));
        }
        let mut reads = Vec::new();
        for effect in &r.effects {
            if let SemEffect::Read(p) = effect {
                let index = (row[p.en_word] != 0).then_some(row[p.addr_word]);
                if index.is_some_and(|i| i >= (self.image.len() / 2) as u64) {
                    // The staged evaluator already resolved this read in the
                    // allocated suffix. Only the full plan can bind that source.
                    return Ok(ReadPlan::Full);
                }
                reads.push(index);
            }
        }
        Ok(ReadPlan::Projected(reads))
    }

    pub fn compile(&self, plan: &ReadPlan) -> Result<ArenaRelation<'a>, StepError> {
        self.region()?;
        let n = self.image.len() / 2;
        match plan {
            ReadPlan::Full => {
                let r = ArenaRelation::compile(self.program, self.entry, n)?;
                let pairs: Vec<_> = self.image.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
                r.bind_prefix(&pairs)
            }
            ReadPlan::Projected(reads) => ArenaRelation::lower(
                self.program,
                self.entry,
                n,
                Memory::Projected {
                    image: self.image,
                    reads,
                },
            ),
        }
    }

    /// One byte for the choice. The number of indices comes from the
    /// registered program. The packet carries no trusted digest or key.
    pub fn prove(&self, plan: &ReadPlan, seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        Self::prove_all(&[*self], std::slice::from_ref(plan), seed)
    }

    /// Conjoin independent observations in one transition. The head uses
    /// ordinary public ports. All other arguments and results are constants
    /// in the verifier-compiled key. This is a conjunction, not a history.
    fn bundle(
        queries: &[Self],
        plans: &[ReadPlan],
    ) -> Result<(Program, Vec<ArenaRelation<'a>>), StepError> {
        if queries.is_empty() || queries.len() != plans.len() {
            return Err(StepError::BadStatement("expected one plan per observation"));
        }
        let n = queries.len();
        let mut parts = Vec::new();
        let mut words = 0;
        let mut rows = 0;
        for (q, plan) in queries.iter().zip(plans) {
            let r = q.compile(plan)?;
            words = words.max(r.system.word_count);
            rows += r.system.num_rows() + if n > 1 { 8 } else { 0 };
            if rows > MAX_WORDS || words > MAX_WORDS / n {
                return Err(TOO_LARGE);
            }
            parts.push(r);
        }
        let key = Self::register(queries, &parts, words)?;
        Ok((key, parts))
    }

    // Both callers have already checked the logical dimensions. Retain
    // the local systems across retries and only redo the joint wiring.
    fn register(
        queries: &[Self],
        parts: &[ArenaRelation<'a>],
        words: usize,
    ) -> Result<Program, StepError> {
        let n = queries.len();
        debug_assert_eq!(n, parts.len());
        // Put the observation index in the low bits of both the row
        // and word coordinates for a power-of-two cohort. This lets
        // the existing wiring compiler reuse adjacent selectors. The
        // low coordinate is ordinary mixed radix at other arities.
        let mut system = WordSystem::new(words * n);
        let max_rows = parts.iter().map(|r| r.system.num_rows()).max().unwrap();
        for j in 0..max_rows {
            for (i, r) in parts.iter().enumerate() {
                let s = &r.system;
                if j >= s.num_rows() {
                    continue;
                }
                let side = |h: usize| L {
                    constant: s.consts[j][h],
                    terms: s
                        .row_terms(j, h)
                        .iter()
                        .map(|t| (t.word_index() * n + i, t.shift_op()))
                        .collect(),
                };
                system.push_lin(&side(0), &side(1), &side(2));
            }
        }
        // Repeat even the head's bindings to keep all eight rows uniform.
        if n > 1 {
            for j in 0..8 {
                for (i, (r, q)) in parts.iter().zip(queries).enumerate() {
                    let (w, x) = if j < 4 {
                        (r.ports.input[j], q.input()?[j])
                    } else {
                        (r.ports.output[j - 4], q.expected[j - 4])
                    };
                    system.push_lin(
                        &L::zero(),
                        &L::zero(),
                        &L::word(w * n + i).xor_with(&L::from_const(x)),
                    );
                }
            }
        }
        let head = parts[0].ports();
        let ports = RootPorts {
            input: head.input.map(|i| i * n),
            output: head.output.map(|i| i * n),
        };
        Program::new(system, ports.cycle(), &[])
    }

    pub fn prove_all(
        queries: &[Self],
        plans: &[ReadPlan],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        Self::issue(queries, plans, Self::bundle(queries, plans)?, seed)
    }

    fn issue(
        queries: &[Self],
        plans: &[ReadPlan],
        (k, parts): (Program, Vec<ArenaRelation<'a>>),
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let mut packet = vec![];
        let mut row = vec![0; k.witness_words()];
        for (i, ((q, r), plan)) in queries.iter().zip(parts).zip(plans).enumerate() {
            let witness = r.witness(q.args[0], q.args[1], q.image)?;
            if r.ports().output.map(|i| witness[i]) != q.expected {
                return Err(StepError::BadStatement("wrong result"));
            }
            for (j, x) in witness.into_iter().enumerate() {
                row[j * queries.len() + i] = x;
            }
            plan.write(&mut packet);
        }
        packet.extend(prove_once(k, queries[0].input()?, &row, seed)?);
        Ok(packet)
    }

    fn split<'b>(&self, packet: &'b [u8]) -> Result<(ReadPlan, &'b [u8]), StepError> {
        let (&mode, mut rest) = packet.split_first().ok_or(StepError::Codec)?;
        let plan = match mode {
            0 => ReadPlan::Full,
            1 => {
                let mut reads = Vec::new();
                for effect in &self.region()?.effects {
                    if matches!(effect, SemEffect::Read(_)) {
                        let (bytes, tail) =
                            rest.split_first_chunk::<8>().ok_or(StepError::Codec)?;
                        let i = u64::from_le_bytes(*bytes);
                        reads.push((i != u64::MAX).then_some(i));
                        rest = tail;
                    }
                }
                ReadPlan::Projected(reads)
            }
            _ => return Err(StepError::Codec),
        };
        Ok((plan, rest))
    }

    pub fn verify(&self, packet: &[u8]) -> Result<(), StepError> {
        Self::verify_all(&[*self], packet)
    }

    pub fn verify_all(queries: &[Self], mut packet: &[u8]) -> Result<(), StepError> {
        let mut plans = Vec::new();
        for q in queries {
            let (plan, rest) = q.split(packet)?;
            plans.push(plan);
            packet = rest;
        }
        let (key, _) = Self::bundle(queries, &plans)?;
        if verify_once(key, queries[0].input()?, packet)? != queries[0].expected {
            return Err(StepError::BadStatement("wrong observation result"));
        }
        Ok(())
    }
}

impl ReadPlan {
    fn write(&self, packet: &mut Vec<u8>) {
        match self {
            Self::Full => packet.push(0),
            Self::Projected(reads) => {
                packet.push(1);
                for i in reads {
                    packet.extend_from_slice(&i.unwrap_or(u64::MAX).to_le_bytes());
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{HOL, real_entry};
    use super::*;

    fn goal<'a>(program: &'a SemVmProgram, image: &'a [u64]) -> ArenaQuery<'a> {
        ArenaQuery {
            program,
            entry: 9,
            args: [0, 0],
            image,
            expected: [1 << 62, 0, 0, 0],
        }
    }

    #[test]
    fn routes_are_checked_even_when_values_coincide() {
        let program = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let image = real_entry();
        let q = goal(&program, &image);
        let plan = q.project().unwrap();
        let projected = q.compile(&plan).unwrap();
        let row = projected.witness(0, 0, &image).unwrap();
        let ReadPlan::Projected(mut addrs) = plan else {
            panic!()
        };
        assert_eq!(addrs.len(), 13);
        assert_eq!(addrs[0], Some(0));
        // Reading another all-zero cell must fail the address constraint
        // independently of the values returned by either read.
        let zero = addrs.iter().position(|i| *i == Some(1)).unwrap();
        assert_eq!(image[2..4], image[10..12]);
        addrs[zero] = Some(5);
        assert!(
            !q.compile(&ReadPlan::Projected(addrs.clone()))
                .unwrap()
                .system()
                .eval_check(&row)
        );
        addrs[zero] = None;
        assert!(
            !q.compile(&ReadPlan::Projected(addrs.clone()))
                .unwrap()
                .system()
                .eval_check(&row)
        );
        addrs[zero] = Some(15);
        assert!(q.compile(&ReadPlan::Projected(addrs.clone())).is_err());
        addrs[zero] = Some(1);
        addrs.pop();
        assert!(q.compile(&ReadPlan::Projected(addrs.clone())).is_err());
        addrs.extend([None, None]);
        assert!(q.compile(&ReadPlan::Projected(addrs)).is_err());
        for input in [&[][..], &[1], &[2], &[1; 104]] {
            assert!(q.split(input).is_err());
        }
        assert!(
            goal(&program, &image[..29])
                .compile(&ReadPlan::Full)
                .is_err()
        );
    }

    #[test]
    fn failed_entry_cannot_be_certified_with_a_hand_supplied_plan() {
        let program = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let mut image = real_entry();
        let q = goal(&program, &image);
        let ReadPlan::Projected(mut route) = q.project().unwrap() else {
            panic!()
        };
        // A disabled read does not need a unique address.
        assert_eq!(route[12], None);
        route[12] = Some(0);
        let manual = ReadPlan::Projected(route);
        assert!(q.compile(&manual).unwrap().witness(0, 0, &image).is_ok());
        image[25] = 0; // type-variable key 0 no longer falls below the string count
        let q = goal(&program, &image);
        let r = &program.regions()[9];
        let lane = r.arena_lane(q.args, q.image).unwrap();
        assert_ne!(lane[r.status_word], 0);
        assert!(r.system.eval_check(&lane));
        for plan in [manual, ReadPlan::Full] {
            // Bypass project(), the honest solver and the expected result
            // comparison. The lowered equations must reject the trace.
            let relation = q.compile(&plan).unwrap();
            let mut row = lane.clone();
            row.resize(relation.system.word_count, 0);
            relation.plan.fill(&mut row, q.image).unwrap();
            assert!(!relation.system.eval_check(&row));
        }
    }

    #[test]
    fn registration_tracks_reads_instead_of_image_size() {
        let program = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let mut image = real_entry();
        let mut counts = None;
        for n in [15, 40, 4096, 250_491] {
            image.resize(n * 2, 0);
            let q = goal(&program, &image);
            if n > 15 {
                assert!(q.compile(&ReadPlan::Full).is_err());
            }
            let plan = q.project().unwrap();
            let r = q.compile(&plan).unwrap();
            let k = r.program().unwrap();
            let costs = (r.system().word_count, r.system().num_rows(), k.witness_words());
            eprintln!("{n} cells: {costs:?}");
            assert_eq!(*counts.get_or_insert(costs), costs);
            let native = program.execute(9, 0, 0, 1, [0; 4], image.clone()).unwrap();
            let region = &program.regions()[9];
            assert_eq!(
                region.arena_lane([0, 0], &image).unwrap(),
                region.jit.eval_1_vec(&native.region_lane_inputs[9][0])
            );
            let row = r.witness(0, 0, &image).unwrap();
            k.check(&q.input().unwrap(), &row).unwrap();
            assert_eq!(k.state_of(&row), q.expected);
        }
    }

    #[test]
    fn receiver_binds_every_projection() {
        let program = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let image = real_entry();
        let q = goal(&program, &image);
        let plan = q.project().unwrap();
        let (k, parts) = ArenaQuery::bundle(&[q; 8], &vec![plan.clone(); 8]).unwrap();
        let mut row = vec![0; k.witness_words()];
        for (i, part) in parts.iter().enumerate() {
            for (j, x) in part.witness(0, 0, &image).unwrap().into_iter().enumerate() {
                row[j * 8 + i] = x;
            }
        }
        k.check(&q.input().unwrap(), &row).unwrap();
        assert_eq!(k.state_of(&row), q.expected);
        let mut bad = [q; 8];
        bad[7].expected[2] ^= 1;
        let (wrong, _) = ArenaQuery::bundle(&bad, &vec![plan.clone(); 8]).unwrap();
        assert!(wrong.check(&q.input().unwrap(), &row).is_err());
        assert!(ArenaQuery::bundle(&[], &[]).is_err());
        assert!(ArenaQuery::bundle(&[q], &[]).is_err());
        assert!(ArenaQuery::bundle(&[q; 10], &vec![plan; 10]).is_ok());
    }

    /// A receipt for a route that reads a different cell with equal
    /// contents is refused by the receiver's own compilation of the route.
    /// Gate pending on hbox (one leaf and one Step).
    #[test]
    fn false_route_receipt() {
        let program = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let image = real_entry();
        let q = goal(&program, &image);
        let plan = q.project().unwrap();
        let row = q.compile(&plan).unwrap().witness(0, 0, &image).unwrap();
        let ReadPlan::Projected(mut route) = plan else {
            panic!()
        };
        assert_eq!(route[1], Some(1));
        assert_eq!(image[2..4], image[10..12]);
        route[1] = Some(5);
        let wrong = ReadPlan::Projected(route);
        let key = q.compile(&wrong).unwrap().program().unwrap();
        let input = q.input().unwrap();
        assert!(key.check(&input, &row).is_err());
        // Prove it anyway: the unchecked path takes any assignment.
        let cycle = Cycle::register(key, input.to_vec()).unwrap();
        let leaf = cycle.leaf([3; 32]).unwrap();
        let receipt = cycle
            .advance_with_quotient([0; 5], &leaf, &row, [4; 32], |o, f, out| {
                cycle.quotient(o, f, out)
            })
            .unwrap();
        let mut packet = vec![];
        wrong.write(&mut packet);
        packet.extend(receipt);
        let err = q.verify(&packet).unwrap_err();
        eprintln!("{} bytes wrong cell: {err:?}", packet.len());
    }

    /// Both read strategies, each proved as a cycle (leaf, one Step).
    /// Gate pending on hbox.
    #[test]
    fn same_observation_two_receipts() {
        use std::time::Instant;
        let program = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let image = real_entry();
        let q = goal(&program, &image);
        let mut changed = image.clone();
        changed[10] ^= 1; // cell 5 is outside the selected set
        let mut touched = image.clone();
        touched[3] ^= 1; // even an ignored field in a selected pair is pinned
        for plan in [q.project().unwrap(), ReadPlan::Full] {
            let r = q.compile(&plan).unwrap();
            let t = Instant::now();
            let packet = q.prove(&plan, [92; 32]).unwrap();
            let proving = t.elapsed();
            let verifier = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
            let query = goal(&verifier, &image);
            let t = Instant::now();
            query.verify(&packet).unwrap();
            let verifying = t.elapsed();
            eprintln!(
                "{plan:?} {} words {} rows {} program words {} packet bytes ({:?} prove incl key, {:?} verify incl key)",
                r.system().word_count,
                r.system().num_rows(),
                r.program().unwrap().witness_words(),
                packet.len(),
                proving,
                verifying
            );
            assert_eq!(
                goal(&verifier, &changed).verify(&packet).is_ok(),
                plan != ReadPlan::Full
            );
            assert!(goal(&verifier, &touched).verify(&packet).is_err());
            assert!(
                ArenaQuery {
                    args: [0, 1],
                    ..query
                }
                .verify(&packet)
                .is_err()
            );
            assert!(
                ArenaQuery {
                    expected: [0; 4],
                    ..query
                }
                .verify(&packet)
                .is_err()
            );
            assert!(query.verify(&packet[..packet.len() - 1]).is_err());
            let mut bad = packet.clone();
            bad.push(0);
            assert!(query.verify(&bad).is_err());
            bad.pop();
            bad[0] ^= 1;
            assert!(query.verify(&bad).is_err());
            if let ReadPlan::Projected(_) = plan {
                bad[0] = 1;
                bad[1] ^= 1;
                assert!(query.verify(&bad).is_err());
            }
        }
    }
}
