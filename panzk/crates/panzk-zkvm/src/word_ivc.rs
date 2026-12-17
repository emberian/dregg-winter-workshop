//! Generate every intermediate witness from a Lean WPRG and per-step
//! advice, then prove the whole block under its registered Sheetpan key.
//! Advice is existential. Sheetpan's recursive proof is transparent.

pub mod arena;
pub mod calls;
pub mod cycle;
pub mod sem;

use crate::simd_jit::{CompiledWordWitness, SimdJitError};
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::{State, Transition, VerifiedTransition};
use dsig_slab::word_ops::WordCircuitBundle;

#[derive(Debug)]
pub enum WordIvcError {
    Circuit(StepError),
    Witness(SimdJitError),
    AdviceShape,
}

impl From<StepError> for WordIvcError {
    fn from(e: StepError) -> Self {
        Self::Circuit(e)
    }
}

/// An executable instance of the registered four-word transition relation.
/// Verification alone only needs [`Transition::from_lean_wprg`].
pub struct WordIvc {
    relation: Transition,
    evaluator: CompiledWordWitness,
}

impl WordIvc {
    /// Each advice row supplies the words at `advice_indices`, in order.
    /// The current state supplies the four declared input words. The
    /// remaining words must be solvable by the native witness compiler.
    pub fn register(
        wprg: &[u8],
        lanes: usize,
        advice_indices: &[usize],
    ) -> Result<Self, WordIvcError> {
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(wprg).map_err(|_| StepError::Codec)?;
        let relation = Transition::from_bundle(bundle.clone(), lanes)?;
        let mut inputs = relation.ports().input.to_vec();
        inputs.extend_from_slice(advice_indices);
        let evaluator = CompiledWordWitness::compile(&bundle.and_system, &inputs)
            .map_err(WordIvcError::Witness)?;
        Ok(Self {
            relation,
            evaluator,
        })
    }

    pub fn relation(&self) -> &Transition {
        &self.relation
    }

    fn trace<A: AsRef<[u64]>>(
        &self,
        start: State,
        advice: &[A],
    ) -> Result<(State, Vec<Vec<u64>>), WordIvcError> {
        let ports = self.relation.ports();
        if advice.len() != ports.lanes {
            return Err(WordIvcError::AdviceShape);
        }
        let mut inputs = vec![0; self.evaluator.input_words().len()];
        let mut state = start;
        let mut rows = Vec::with_capacity(ports.lanes);
        for step in advice {
            let words = step.as_ref();
            if words.len() != inputs.len() - 4 {
                return Err(WordIvcError::AdviceShape);
            }
            inputs[..4].copy_from_slice(&state);
            inputs[4..].copy_from_slice(words);
            let mut row = vec![0; self.relation.lane_words()];
            self.evaluator.eval_1(&inputs, &mut row);
            state = ports.output.map(|i| row[i]);
            rows.push(row);
        }
        Ok((state, rows))
    }

    /// Reconstruct and check the next block from its public advice.
    pub fn check_block<A: AsRef<[u64]>>(
        &self,
        start: State,
        advice: &[A],
    ) -> Result<State, WordIvcError> {
        let (_, rows) = self.trace(start, advice)?;
        Ok(self.relation.check_block(start, &rows)?)
    }

    /// The underlying prover checks every generated row and the state links.
    /// The caller can pass the bytes to a new verifier with independent pins.
    pub fn append<A: AsRef<[u64]>>(
        &self,
        initial: State,
        prior: Option<&VerifiedTransition>,
        advice: &[A],
        seed: [u8; 32],
    ) -> Result<(State, Vec<u8>), WordIvcError> {
        let start = prior.map_or(initial, VerifiedTransition::state);
        let (end, rows) = self.trace(start, advice)?;
        let proof = self.relation.append_wide(initial, prior, &rows, seed)?;
        Ok((end, proof))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    const MIX: &[u8] = include_bytes!(
        "../../../../dsig-v2/crates/dsig-sheetpan/descriptors/transition_mixer.wprg"
    );
    const PERM: &[u8] = include_bytes!(
        "../../../../dsig-v2/crates/dsig-sheetpan/descriptors/transition_permutation.wprg"
    );
    const INIT: State = [1, 17, 23, 41];

    #[test]
    fn generates_lanes_from_advice_and_state() {
        let mix = WordIvc::register(MIX, 3, &[8]).unwrap();
        let (end, rows) = mix.trace(INIT, &[[1], [2], [3]]).unwrap();
        assert_eq!(end, [41, 17, 18, 21]);
        assert_eq!(&rows[1][..4], &rows[0][4..8]);
        assert!(mix.trace(INIT, &[[0; 0]; 3]).is_err());
        assert!(mix.trace(INIT, &[[0]; 2]).is_err());
        assert!(WordIvc::register(MIX, 3, &[]).is_err());

        let perm = WordIvc::register(PERM, 16, &[]).unwrap();
        let (out, rows) = perm.trace(INIT, &[[0; 0]; 16]).unwrap();
        assert_eq!(rows[0].len(), 256);
        assert_eq!(
            out,
            [
                16221613969796058386,
                6646969270507724991,
                11491794989486706333,
                17949307263314952407
            ]
        );
    }

    /// Two three-lane mixer blocks generated from public advice 1..=3 and
    /// 4..=6, the second extending the first. Each receipt is accepted by a
    /// verifier built separately from the Lean program before it is returned.
    /// Proved once per test process.
    pub(crate) fn mixer_history() -> &'static [Vec<u8>; 2] {
        static HISTORY: std::sync::OnceLock<[Vec<u8>; 2]> = std::sync::OnceLock::new();
        HISTORY.get_or_init(|| {
            let program = WordIvc::register(MIX, 3, &[8]).unwrap();
            let verifier = Transition::from_lean_wprg(MIX, 3).unwrap();
            let (end, first) = program
                .append(INIT, None, &[[1], [2], [3]], [13; 32])
                .unwrap();
            assert_eq!(end, [41, 17, 18, 21]);
            let predecessor = verifier.verify(&first, INIT, 3, end).unwrap();
            let (end, second) = program
                .append(INIT, Some(&predecessor), &[[4], [5], [6]], [14; 32])
                .unwrap();
            let accepted = verifier.verify(&second, INIT, 6, [21, 61, 4, 1]).unwrap();
            assert_eq!(end, accepted.state());
            assert_eq!(accepted.steps(), 6);
            eprintln!("generated history receipts={} B, {} B", first.len(), second.len());
            [first, second]
        })
    }

    /// Two recursive mixer blocks from advice, each accepted by a separate
    /// verifier: `cargo test --locked -j4 -p panzk-zkvm --lib -- word_ivc::tests --nocapture`
    /// with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`: on hbox (2026-12-17), together
    /// with the node test below, 21 s and 1.19 GiB peak RSS; receipts 526 KB.
    #[test]
    fn independently_verify_generated_history() {
        let [first, second] = mixer_history();
        let verifier = Transition::from_lean_wprg(MIX, 3).unwrap();
        assert!(verifier.verify(second, INIT, 3, [21, 61, 4, 1]).is_err());
        assert!(verifier.verify(first, INIT, 6, [21, 61, 4, 1]).is_err());
    }
}
