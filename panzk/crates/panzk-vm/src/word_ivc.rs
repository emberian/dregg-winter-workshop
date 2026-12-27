//! A Lean WPRG applied `lanes` times per block as the Step of a recursive
//! cycle, with every witness word generated from the state and each
//! application's advice. The advice words are published: each application
//! rolls its advice and its new state into the cycle's digest, so a
//! receipt binds the whole history of advice, and a holder of the advice
//! recomputes the digest it must carry ([`WordIvc::check_block`]).
//! `PanZk.Zkvm.CycleLanes.step_iff` states what a Step registered this way
//! proves; the mixer is `PanZk.Zkvm.TransitionExamples.mixer`. Receipts are transparent.

pub mod arena;
pub mod calls;
pub mod cycle;
pub mod sem;

use crate::simd_jit::SimdJitError;
use cycle::StepProgram;
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::{Count, Cycle, Digest, Ports, Program};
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

/// The statement of a receipt after `blocks` blocks: the state after the
/// last application and the digest of every application's advice and
/// state. The receipt is decided at cycle count `blocks`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tip {
    pub blocks: u64,
    pub state: Vec<u64>,
    pub digest: Digest,
}

impl Tip {
    /// The statement of the cycle's leaf: the registered start, no blocks,
    /// and the leaf digest of the start under `program`.
    pub fn genesis(program: &Program, initial: Vec<u64>) -> Result<Self, StepError> {
        Ok(Self {
            blocks: 0,
            digest: program.leaf_digest(&initial)?,
            state: initial,
        })
    }

    pub fn count(&self) -> Count {
        [self.blocks, 0, 0, 0, 0]
    }

    /// Decide `receipt` under `cycle` at this tip's count and accept it
    /// only if it proves this state and digest.
    pub fn verify(&self, cycle: &Cycle, receipt: &[u8]) -> Result<(), StepError> {
        let accepted = cycle.verify(self.count(), receipt)?;
        if accepted.state != self.state || accepted.digest != self.digest {
            return Err(StepError::BadStatement("receipt proves another history"));
        }
        Ok(())
    }
}

/// A registered WPRG with its native witness compiler. Its declared inputs
/// are the state, its declared outputs the next state, and the words at
/// the advice indices are published. A block is `lanes` applications.
pub struct WordIvc {
    step: StepProgram,
    arity: usize,
}

impl WordIvc {
    /// Each lane's advice supplies the words at `advice_indices`, in order.
    /// The current state supplies the declared inputs. The remaining words
    /// must be solvable by the native witness compiler.
    pub fn register(
        wprg: &[u8],
        lanes: usize,
        advice_indices: &[usize],
    ) -> Result<Self, WordIvcError> {
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(wprg).map_err(|_| StepError::Codec)?;
        let state = bundle.output_words;
        if bundle.input_words != state || advice_indices.iter().any(|&i| i < state) {
            return Err(StepError::BadStatement("declared inputs must be exactly the state").into());
        }
        let ports = Ports {
            state_in: (0..state).collect(),
            state_out: (bundle.output_offset..bundle.output_offset + state).collect(),
            public: advice_indices.to_vec(),
            fixed: vec![],
        };
        let given: Vec<usize> = ports.state_in.iter().chain(advice_indices).copied().collect();
        Ok(Self {
            step: StepProgram::new(bundle, ports, &[], &given)?.repeated(lanes)?,
            arity: advice_indices.len(),
        })
    }

    pub fn program(&self) -> &Program {
        self.step.program()
    }

    /// Applications per block.
    pub fn lanes(&self) -> usize {
        self.program().copies()
    }

    /// Advice words per application.
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Register this program's cycle from the constant start `initial`.
    /// Building its keys is the expensive part of a receiver's setup.
    pub fn cycle(&self, initial: Vec<u64>) -> Result<Cycle, StepError> {
        Cycle::register(self.program().clone(), initial)
    }

    fn witness<A: AsRef<[u64]>>(&self, state: &[u64], advice: &[A]) -> Result<Vec<u64>, WordIvcError> {
        if advice.len() != self.lanes() || state.len() != self.program().state_words() {
            return Err(WordIvcError::AdviceShape);
        }
        let mut given = state.to_vec();
        for lane in advice {
            let words = lane.as_ref();
            if words.len() != self.arity {
                return Err(WordIvcError::AdviceShape);
            }
            given.extend_from_slice(words);
        }
        self.step.witness(&given)
    }

    fn next<A: AsRef<[u64]>>(&self, tip: &Tip, advice: &[A]) -> Result<(Tip, Vec<u64>), WordIvcError> {
        let p = self.program();
        let witness = self.witness(&tip.state, advice)?;
        p.check(&tip.state, &witness)?;
        let mut digest = tip.digest;
        for copy in 0..p.copies() {
            digest = p.digest(digest, &p.public_at(&witness, copy), &p.state_at(&witness, copy))?;
        }
        let blocks = tip
            .blocks
            .checked_add(1)
            .ok_or(StepError::BadStatement("block count exhausted"))?;
        let next = Tip {
            blocks,
            state: p.state_of(&witness),
            digest,
        };
        Ok((next, witness))
    }

    /// Replay the next block from `tip` and its public advice, one row of
    /// advice per lane, and return the statement its receipt must prove.
    pub fn check_block<A: AsRef<[u64]>>(&self, tip: &Tip, advice: &[A]) -> Result<Tip, WordIvcError> {
        self.next(tip, advice).map(|(next, _)| next)
    }

    /// Prove the next block from `receipt`, the receipt of `tip` under
    /// `cycle` (the cycle's leaf at the genesis tip). The predecessor is
    /// not decided here. Any receiver decides the result with
    /// [`Tip::verify`] against the returned tip.
    pub fn append<A: AsRef<[u64]>>(
        &self,
        cycle: &Cycle,
        tip: &Tip,
        receipt: &[u8],
        advice: &[A],
        seed: [u8; 32],
    ) -> Result<(Tip, Vec<u8>), WordIvcError> {
        let (next, witness) = self.next(tip, advice)?;
        let proof = cycle.advance(tip.count(), receipt, &witness, seed)?;
        Ok((next, proof))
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
    const INIT: [u64; 4] = [1, 17, 23, 41];

    #[test]
    fn generates_lanes_from_advice_and_state() {
        let mix = WordIvc::register(MIX, 3, &[8]).unwrap();
        let genesis = Tip::genesis(mix.program(), INIT.to_vec()).unwrap();
        let w = mix.witness(&INIT, &[[1], [2], [3]]).unwrap();
        let p = mix.program();
        assert_eq!(p.state_at(&w, 0), &p.trace(&w, 1)[..4]);
        let next = mix.check_block(&genesis, &[[1], [2], [3]]).unwrap();
        assert_eq!((next.blocks, &next.state[..]), (1, &[41, 17, 18, 21][..]));
        // CycleLanes.step_iff: one digest extension per application,
        // over its message and the state it leaves.
        let mut digest = genesis.digest;
        for (m, s) in [(1, [17, 23, 41, 17]), (2, [23, 41, 17, 18]), (3, [41, 17, 18, 21])] {
            digest = p.digest(digest, &[m], &s).unwrap();
        }
        assert_ne!(digest, [0; 4]);
        assert_eq!(next.digest, digest);
        assert!(mix.check_block(&genesis, &[[0; 0]; 3]).is_err());
        assert!(mix.check_block(&genesis, &[[0]; 2]).is_err());
        assert!(WordIvc::register(MIX, 3, &[]).is_err());
        assert!(WordIvc::register(MIX, 3, &[2]).is_err());

        let perm = WordIvc::register(PERM, 16, &[]).unwrap();
        // Words of one application: the emitted permutation's word count.
        assert_eq!(perm.program().capacity().words, 132);
        let out = perm.check_block(&genesis, &[[0; 0]; 16]).unwrap();
        assert_eq!(
            out.state,
            [
                16221613969796058386,
                6646969270507724991,
                11491794989486706333,
                17949307263314952407
            ]
        );
    }

    /// The leaf and two three-lane mixer blocks generated from public advice
    /// 1..=3 and 4..=6, the second extending the first. Each receipt is
    /// accepted by a cycle registered separately from the Lean program
    /// before it is returned. Proved once per test process.
    pub(crate) fn mixer_history() -> &'static [(Tip, Vec<u8>); 2] {
        static HISTORY: std::sync::OnceLock<[(Tip, Vec<u8>); 2]> = std::sync::OnceLock::new();
        HISTORY.get_or_init(|| {
            let program = WordIvc::register(MIX, 3, &[8]).unwrap();
            let cycle = program.cycle(INIT.to_vec()).unwrap();
            let verifier = WordIvc::register(MIX, 3, &[8])
                .unwrap()
                .cycle(INIT.to_vec())
                .unwrap();
            let genesis = Tip::genesis(program.program(), INIT.to_vec()).unwrap();
            let leaf = cycle.leaf([12; 32]).unwrap();
            genesis.verify(&verifier, &leaf).unwrap();
            let (tip, first) = program
                .append(&cycle, &genesis, &leaf, &[[1], [2], [3]], [13; 32])
                .unwrap();
            assert_eq!(tip.state, [41, 17, 18, 21]);
            tip.verify(&verifier, &first).unwrap();
            let (end, second) = program
                .append(&cycle, &tip, &first, &[[4], [5], [6]], [14; 32])
                .unwrap();
            assert_eq!((end.blocks, &end.state[..]), (2, &[21, 61, 4, 1][..]));
            end.verify(&verifier, &second).unwrap();
            eprintln!("generated history receipts={} B, {} B", first.len(), second.len());
            [(tip, first), (end, second)]
        })
    }

    /// Two recursive mixer blocks from advice, each accepted by a separately
    /// registered cycle, and each accepted only at its own count, start and
    /// digest: `cargo test --locked -j4 -p panzk-zkvm --lib -- word_ivc::tests --nocapture`
    /// with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`.
    #[test]
    fn independently_verify_generated_history() {
        let [(tip, first), (end, second)] = mixer_history();
        let program = WordIvc::register(MIX, 3, &[8]).unwrap();
        let verifier = program.cycle(INIT.to_vec()).unwrap();
        assert!(tip.verify(&verifier, second).is_err());
        assert!(end.verify(&verifier, first).is_err());
        // The right count and state with the digest of another last
        // message.
        let mut other = end.clone();
        other.digest = program.check_block(tip, &[[4], [5], [7]]).unwrap().digest;
        assert!(other.verify(&verifier, second).is_err());
        let elsewhere = program.cycle(vec![2, 17, 23, 41]).unwrap();
        assert!(end.verify(&elsewhere, second).is_err());
    }
}
