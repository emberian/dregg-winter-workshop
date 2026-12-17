//! Step programs of the recursive cycle with their native witness compiler.
//!
//! A cycle registers a [`Program`]: the rows of a Lean-emitted `WPRG` and the
//! ports that carry state and published words. Issuing a step needs every
//! word of the program. [`StepProgram`] solves them from the state and the
//! step's inputs using the same rows, so no second description of a program
//! exists in Rust. Receivers need only [`StepProgram::program`].
use super::WordIvcError;
use crate::simd_jit::CompiledWordWitness;
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::{Ports, Program};
use dsig_slab::word_ops::{WordCircuitBundle, WordSystemComposer};

/// `PanZk.Zkvm.CyclePayment.paymentStep`: state `[payer, recipient, fees]`,
/// eight public amounts as four `[first, second]` pairs. A zero second
/// amount is a single transfer. `paymentStep_sound` relates every
/// satisfying trace to four legal calls.
pub const PAYMENT_WPRG: &[u8] =
    include_bytes!("../../../../../dsig-v2/crates/dsig-sheetpan/descriptors/cycle_payment.wprg");

pub struct StepProgram {
    program: Program,
    evaluator: CompiledWordWitness,
    given: Vec<usize>,
}

impl StepProgram {
    /// Header convention: the declared inputs are the state followed by the
    /// published words, and all of them are given to the witness compiler.
    pub fn from_lean_wprg(bytes: &[u8]) -> Result<Self, WordIvcError> {
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(bytes).map_err(|_| StepError::Codec)?;
        let state = bundle.output_words;
        if bundle.input_words < state {
            return Err(StepError::BadStatement("fewer inputs than state words").into());
        }
        let ports = Ports {
            state_in: (0..state).collect(),
            state_out: (bundle.output_offset..bundle.output_offset + state).collect(),
            public: (state..bundle.input_words).collect(),
            fixed: vec![],
        };
        let given: Vec<usize> = (0..bundle.input_words).collect();
        Self::new(bundle, ports, &given)
    }

    /// Register explicit ports. `given` lists the words a caller supplies to
    /// [`Self::witness`], in order. Fixed words are supplied automatically.
    /// The remaining words must be solvable from the rows.
    pub fn new(bundle: WordCircuitBundle, ports: Ports, given: &[usize]) -> Result<Self, WordIvcError> {
        Self::chained(&bundle, &ports, given, 1)
    }

    /// `copies` applications of one program in a single step. Copy `i + 1`
    /// takes the state-out words of copy `i` as its state-in words, so the
    /// chain is expressed by word indices alone and every row is still an
    /// index-remapped copy of a loaded row. Each copy publishes its own
    /// words, and [`Self::witness`] takes the state followed by each copy's
    /// remaining given words.
    pub fn chained(
        bundle: &WordCircuitBundle,
        ports: &Ports,
        given: &[usize],
        copies: usize,
    ) -> Result<Self, WordIvcError> {
        bundle.validate().map_err(|_| StepError::Codec)?;
        let n = bundle.and_system.word_count;
        if copies == 0
            || !bundle.mul_rows.is_empty()
            || ports.state_in.len() != ports.state_out.len()
            || ports.state_in.iter().any(|&w| w >= n)
        {
            return Err(StepError::BadStatement("invalid chained cycle program").into());
        }
        let mut composer = WordSystemComposer::empty();
        let mut all = Ports::default();
        let mut known = vec![];
        let mut previous: Vec<usize> = vec![];
        for i in 0..copies {
            let mut map = vec![usize::MAX; n];
            if i > 0 {
                for (&w, &from) in ports.state_in.iter().zip(&previous) {
                    map[w] = from;
                }
            }
            for slot in map.iter_mut().filter(|slot| **slot == usize::MAX) {
                *slot = composer.alloc_word();
            }
            composer
                .embed(&bundle.and_system, &map)
                .map_err(|_| StepError::Codec)?;
            let at = |w: &usize| map.get(*w).copied().ok_or(StepError::Codec);
            if i == 0 {
                all.state_in = ports.state_in.iter().map(at).collect::<Result<_, _>>()?;
            }
            previous = ports.state_out.iter().map(at).collect::<Result<_, _>>()?;
            for w in &ports.public {
                all.public.push(at(w)?);
            }
            for (w, v) in &ports.fixed {
                all.fixed.push((at(w)?, *v));
            }
            for w in given {
                if i == 0 || !ports.state_in.contains(w) {
                    known.push(at(w)?);
                }
            }
        }
        all.state_out = previous;
        let system = composer.finish().map_err(|_| StepError::Codec)?;
        let mut inputs = known.clone();
        inputs.extend(all.fixed.iter().map(|&(i, _)| i));
        let evaluator =
            CompiledWordWitness::compile(&system, &inputs).map_err(WordIvcError::Witness)?;
        Ok(Self {
            program: Program::new(system, all, &[])?,
            evaluator,
            given: known,
        })
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Solve every program word from the given ones. The result satisfies
    /// the rows only if the inputs are in the relation, which
    /// [`Program::check`] and the proof decide.
    pub fn witness(&self, given: &[u64]) -> Result<Vec<u64>, WordIvcError> {
        if given.len() != self.given.len() {
            return Err(WordIvcError::AdviceShape);
        }
        let mut inputs = given.to_vec();
        inputs.extend(self.program.ports().fixed.iter().map(|&(_, v)| v));
        let mut row = vec![0; self.evaluator.lane_stride()];
        self.evaluator.eval_1(&inputs, &mut row);
        row.truncate(self.program.witness_words());
        Ok(row)
    }
}

/// The total tab escrow step `PanZk.Bushel.Examples.tabStepProg` as a cycle
/// program, from the pinned bytes the Bushel host itself evaluates.
///
/// State is the eight escrow cells. Each step publishes the seven argument
/// words of the call (`tabArgs`) and the four result cells: delta asset,
/// delta amount, refusal code and delta count. A refused call is a step that
/// leaves the state unchanged and publishes its reason. The temporaries, the
/// incoming result cells and the control ports are fixed to the values of
/// `TabStepCircuit::run`. `tab_step_circuit_refines` relates every satisfying
/// trace with an encoded call on these ports to `tabStep`.
pub fn tab_step() -> Result<StepProgram, WordIvcError> {
    tab_steps(1)
}

/// [`tab_step`] applied `copies` times in one cycle step, each call with its
/// own published arguments and results.
pub fn tab_steps(copies: usize) -> Result<StepProgram, WordIvcError> {
    use crate::bushel_host::{
        TAB_FUEL, TAB_NARGS, TAB_STEP_NCELLS, TAB_STEP_NVARS, TAB_STEP_WPROG_BYTES,
    };
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(TAB_STEP_WPROG_BYTES)
        .map_err(|_| StepError::Codec)?;
    let ports_in = TAB_STEP_NVARS + TAB_STEP_NCELLS + 6;
    if bundle.input_words != ports_in || bundle.output_words != ports_in {
        return Err(StepError::BadStatement("not the total tab step layout").into());
    }
    let (cells, out) = (TAB_STEP_NVARS, bundle.output_offset + TAB_STEP_NVARS);
    let mut fixed: Vec<(usize, u64)> = (TAB_NARGS..cells).map(|i| (i, 0)).collect();
    fixed.extend((cells + 8..cells + TAB_STEP_NCELLS).map(|i| (i, 0)));
    let control = cells + TAB_STEP_NCELLS;
    fixed.extend([(control, TAB_FUEL), (control + 1, 1)]);
    fixed.extend((control + 2..control + 6).map(|i| (i, 0)));
    let ports = Ports {
        state_in: (cells..cells + 8).collect(),
        state_out: (out..out + 8).collect(),
        public: (0..TAB_NARGS).chain(out + 8..out + TAB_STEP_NCELLS).collect(),
        fixed,
    };
    let given: Vec<usize> = (cells..cells + 8).chain(0..TAB_NARGS).collect();
    StepProgram::chained(&bundle, &ports, &given, copies)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent checked arithmetic of CyclePayment.Legal on four calls.
    fn execute([mut a, mut b, mut fees]: [u64; 3], ops: [u64; 8]) -> Option<[u64; 3]> {
        for pair in ops.chunks_exact(2) {
            if pair[0] == 0 {
                return None;
            }
            for &amount in pair.iter().filter(|&&v| v != 0) {
                a = a.checked_sub(amount.checked_add(1)?)?;
                b = b.checked_add(amount)?;
                fees = fees.checked_add(1)?;
            }
        }
        Some([a, b, fees])
    }

    #[test]
    fn payment_program_decides_legal_blocks() {
        let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
        let p = step.program();
        let c = p.capacity();
        assert_eq!((c.words, c.rows, c.state_words, c.public_words), (56, 81, 3, 8));
        let max = u64::MAX;
        let singles = [1, 0, 1, 0, 1, 0, 1, 0];
        let mut cases = vec![
            ([1_000_000, 0, 0], [17, 0, 20, 23, 23, 0, 26, 0]),
            ([8, max - 4, max - 4], singles),
            ([7, 0, 0], singles),
            ([8, max - 3, 0], singles),
            ([8, 0, max - 3], singles),
            ([max, 0, 0], [max - 7, 0, 1, 0, 1, 0, 1, 0]),
            ([max, 0, 0], [max, 0, 1, 0, 1, 0, 1, 0]),
            ([max, 0, 0], [1, max, 1, 0, 1, 0, 1, 0]),
            ([1_000_000, 0, 0], [1, 0, 1, 2, 0, 0, 1, 0]),
            ([1_000_000, 5, 9], [0, 3, 1, 0, 1, 0, 1, 0]),
        ];
        for arms in 0..16u64 {
            cases.push((
                [999, 1, 2],
                core::array::from_fn(|i| if i % 2 == 0 { 17 } else { 23 * (arms >> (i / 2) & 1) }),
            ));
        }
        let mut accepted = 0;
        for (state, ops) in cases {
            let given: Vec<u64> = state.into_iter().chain(ops).collect();
            let w = step.witness(&given).unwrap();
            let decided = p.check(&state, &w).is_ok();
            let want = execute(state, ops);
            assert_eq!(decided, want.is_some(), "{state:?} {ops:?}");
            if let Some(next) = want {
                assert_eq!(p.state_of(&w), next);
                assert_eq!(p.public_of(&w), ops);
                accepted += 1;
            }
        }
        assert!(accepted >= 18);
        assert_eq!(
            execute([1_000_000, 0, 0], [17, 0, 20, 23, 23, 0, 26, 0]),
            Some([999_886, 109, 5])
        );
    }

    #[test]
    fn tab_step_program_matches_the_host_evaluation() {
        use crate::bushel_host::{TAB_STEP_NCELLS, TabStepCircuit};
        let step = tab_step().unwrap();
        let p = step.program();
        let c = p.capacity();
        assert_eq!((c.words, c.rows, c.state_words, c.public_words), (15_836, 15_796, 8, 11));
        assert_eq!((c.digest_blocks, c.segment_vars), (2, 20));
        let state = [77, 1000, 10, 100, 0, 0, 501, 502];
        // tag, operand, caller, actor, first unit and end of the slice, era.
        for args in [
            [0, 250, 502, 501, 0, 1000, 3],
            [0, 2000, 502, 501, 0, 1000, 3],
            [0, 250, 999, 501, 0, 1000, 3],
            [1, 150, 501, 501, 0, 1000, 3],
            [2, 0, 502, 501, 0, 1000, 3],
        ] {
            let given: Vec<u64> = state.into_iter().chain(args).collect();
            let w = step.witness(&given).unwrap();
            p.check(&state, &w).unwrap();
            let mut cells = [0u64; TAB_STEP_NCELLS];
            cells[..8].copy_from_slice(&state);
            let out = TabStepCircuit::pinned().run(&args, &cells).unwrap();
            assert_eq!(p.state_of(&w), out[..8]);
            let public = p.public_of(&w);
            assert_eq!(public[..7], args);
            assert_eq!(public[7..], out[8..]);
            let mut bad = w.clone();
            bad[p.ports().state_out[4]] ^= 1;
            assert!(p.check(&state, &bad).is_err());
        }
    }

    #[test]
    fn chained_tab_steps_carry_the_state() {
        let one = tab_step().unwrap();
        let three = tab_steps(3).unwrap();
        let c = three.program().capacity();
        assert_eq!((c.words, c.rows), (3 * 15_836 - 2 * 8, 3 * 15_796));
        assert_eq!((c.state_words, c.public_words), (8, 33));
        let state = [77, 1000, 10, 100, 0, 0, 501, 502];
        let calls = [
            [0, 250, 502, 501, 0, 1000, 3],
            [0, 2000, 502, 501, 0, 1000, 3],
            [0, 600, 502, 501, 0, 1000, 3],
        ];
        let mut given = state.to_vec();
        let mut cursor = state.to_vec();
        let mut public = vec![];
        for args in calls {
            given.extend(args);
            let single: Vec<u64> = cursor.iter().copied().chain(args).collect();
            let w = one.witness(&single).unwrap();
            public.extend(one.program().public_of(&w));
            cursor = one.program().state_of(&w);
        }
        let w = three.witness(&given).unwrap();
        three.program().check(&state, &w).unwrap();
        assert_eq!(three.program().state_of(&w), cursor);
        assert_eq!(three.program().public_of(&w), public);
        assert_eq!(cursor[4], 600);
    }
}
