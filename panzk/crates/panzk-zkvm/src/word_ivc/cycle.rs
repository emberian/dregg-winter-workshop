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
use dsig_slab::word_ops::WordCircuitBundle;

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
        let mut known = given.to_vec();
        known.extend(ports.fixed.iter().map(|&(i, _)| i));
        let evaluator =
            CompiledWordWitness::compile(&bundle.and_system, &known).map_err(WordIvcError::Witness)?;
        Ok(Self {
            program: Program::from_bundle(bundle, ports, &[])?,
            evaluator,
            given: given.to_vec(),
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
}
