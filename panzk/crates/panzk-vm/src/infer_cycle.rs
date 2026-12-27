//! A block of tokens of a public model folded into one receipt.
//!
//! The token step is the Lean circuit `Dsig.Infer.Cycle` (`infer-emit --cycle`): the integer
//! forward pass and sampling rule of one token (`Dsig.Infer.Model`) lowered to AND rows
//! (`Dsig.Infer.Words`), with the position, the fed-back token and a transcript `T` in its
//! state. It is registered as the Step program of the recursive cycle
//! ([`Cycle`]), and a block of `n` steps is `n` advances: one receipt of constant size, whose
//! receiver runs one verification whatever `n` is.
//!
//! The emitted pair is the circuit (`infer_<model>_step.slbc`) and its ports file
//! (`infer_<model>_step.ports`, `INFC` v1, written by `Dsig.Infer.Cycle.portsBytes`): the
//! numbers of state, public-input and published words, the registered first state, and a
//! known-answer session. The public words of a step are `forced, prompt, draw, invT` (given)
//! then the sampled token (computed). The last four state words are the transcript:
//! `T' = Keccak-p[1600,12](block(T, [forced, fed token, draw, invT]))[0..4]`
//! (`Dsig.Infer.Cycle.absorb`).
//!
//! [`InferStep::witness`] solves every word of a step from the state and the four inputs with
//! the circuit's own rows ([`CompiledWordWitness`]); nothing of the model is written in Rust.
//! A receiver needs only [`InferStep::register`] and [`expected_transcript`].
use crate::simd_jit::{CompiledWordWitness, SimdJitError};
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::{Accepted, Count, Cycle, Program};
use dsig_slab::slab_circuit::LoadedSlabCircuit;

/// The nano model's token step (`Dsig.Infer.Cycle.circuit` at `Cfg.nano`).
pub const NANO_STEP_SLBC: &[u8] = include_bytes!("../../panzk-zkvm/descriptors/infer_nano_step.slbc");
/// Its ports file.
pub const NANO_STEP_PORTS: &[u8] = include_bytes!("../../panzk-zkvm/descriptors/infer_nano_step.ports");

/// Domain byte of a transcript block (`Dsig.Infer.Cycle.domain`).
const DOMAIN: u64 = 0x1c;

#[derive(Debug)]
pub enum InferCycleError {
    Codec,
    Circuit(StepError),
    Witness(SimdJitError),
    /// The receipt's state or published token is not the block the receiver named.
    Mismatch(&'static str),
}

impl From<StepError> for InferCycleError {
    fn from(e: StepError) -> Self {
        Self::Circuit(e)
    }
}

/// A known-answer session of the ports file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Session {
    pub inv_t: u64,
    pub prompt: Vec<u64>,
    /// The draw of every step, `0` at the prompt positions before the last.
    pub draws: Vec<u64>,
    /// The tokens sampled from the last prompt step on.
    pub tokens: Vec<u64>,
    pub transcript: [u64; 4],
}

/// The ports file `INFC` v1.
#[derive(Clone, Debug)]
pub struct InferPorts {
    pub state: usize,
    pub given: usize,
    pub published: usize,
    pub initial: Vec<u64>,
    pub session: Session,
}

impl InferPorts {
    pub fn decode(bytes: &[u8]) -> Result<Self, InferCycleError> {
        let mut at = 0usize;
        let mut rd = || -> Result<u64, InferCycleError> {
            let b = bytes.get(at..at + 4).ok_or(InferCycleError::Codec)?;
            at += 4;
            Ok(u32::from_le_bytes(b.try_into().unwrap()) as u64)
        };
        let words = |n: usize, rd: &mut dyn FnMut() -> Result<u64, InferCycleError>| {
            (0..n)
                .map(|_| Ok(rd()? | rd()? << 32))
                .collect::<Result<Vec<u64>, InferCycleError>>()
        };
        if rd()? != 0x4346_4E49 || rd()? != 1 {
            return Err(InferCycleError::Codec);
        }
        let (state, given, published) = (rd()? as usize, rd()? as usize, rd()? as usize);
        let initial = words(state, &mut rd)?;
        let inv_t = rd()?;
        let k = rd()? as usize;
        let prompt = (0..k).map(|_| rd()).collect::<Result<_, _>>()?;
        let steps = rd()? as usize;
        let draws = words(steps, &mut rd)?;
        let n = rd()? as usize;
        let tokens = (0..n).map(|_| rd()).collect::<Result<_, _>>()?;
        let t = words(4, &mut rd)?;
        if rd().is_ok() || state < 4 || given != 4 || published != 1 {
            return Err(InferCycleError::Codec);
        }
        Ok(Self {
            state,
            given,
            published,
            initial,
            session: Session { inv_t, prompt, draws, tokens, transcript: t.try_into().unwrap() },
        })
    }
}

/// The token step: the registered program, its witness compiler and its ports.
pub struct InferStep {
    program: Program,
    evaluator: CompiledWordWitness,
    words: usize,
    ports: InferPorts,
}

impl InferStep {
    pub fn new(slbc: &[u8], ports: &[u8]) -> Result<Self, InferCycleError> {
        let ports = InferPorts::decode(ports)?;
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(|_| InferCycleError::Codec)?;
        let io = circuit.pub_io_words();
        if io.len() != 2 * ports.state + ports.given + ports.published {
            return Err(InferCycleError::Codec);
        }
        let given = &io[..ports.state + ports.given];
        let evaluator =
            CompiledWordWitness::compile(circuit.word_system(), given).map_err(InferCycleError::Witness)?;
        let program = Program::from_lean_slbc(slbc, ports.state)?;
        Ok(Self { program, evaluator, words: circuit.word_system().word_count, ports })
    }

    pub fn nano() -> Result<Self, InferCycleError> {
        Self::new(NANO_STEP_SLBC, NANO_STEP_PORTS)
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    pub fn ports(&self) -> &InferPorts {
        &self.ports
    }

    /// Register the cycle from the model's first state.
    pub fn register(&self) -> Result<Cycle, InferCycleError> {
        Ok(Cycle::register(self.program.clone(), self.ports.initial.clone())?)
    }

    /// Every word of one step from `state` and `[forced, prompt, draw, invT]`.
    pub fn witness(&self, state: &[u64], inputs: [u64; 4]) -> Result<Vec<u64>, InferCycleError> {
        if state.len() != self.ports.state {
            return Err(InferCycleError::Mismatch("state length"));
        }
        let given: Vec<u64> = state.iter().copied().chain(inputs).collect();
        let mut row = vec![0; self.evaluator.lane_stride()];
        self.evaluator.eval_1(&given, &mut row);
        row.truncate(self.words);
        Ok(row)
    }
}

/// One transcript step (`Dsig.Infer.Cycle.absorb`).
pub fn absorb(t: [u64; 4], record: [u64; 4]) -> [u64; 4] {
    let mut s = [0u64; 25];
    s[..4].copy_from_slice(&t);
    s[4..8].copy_from_slice(&record);
    s[8] ^= DOMAIN;
    s[20] ^= 1 << 63;
    dsig_field::keccak::keccak_p12(&mut s);
    s[..4].try_into().unwrap()
}

/// The inputs of every step of a session: prompt tokens fed at the first positions, then each
/// sampled token, each step's draw as [`Session::draws`] lays it out (`Dsig.Infer.chain`).
pub fn step_inputs(prompt: &[u64], draws: &[u64], inv_t: u64) -> Vec<[u64; 4]> {
    let k = prompt.len();
    (0..k + draws.len() - 1)
        .map(|t| {
            let draw = if k <= t + 1 { draws[t + 1 - k] } else { 0 };
            if t < k { [1, prompt[t], draw, inv_t] } else { [0, 0, draw, inv_t] }
        })
        .collect()
}

/// The transcript a block ends in: prompt `prompt`, sampled `tokens` (one per draw in
/// `draws`, as [`step_inputs`] lays them out), inverse temperature `inv_t`. The token fed at
/// step `t ≥ k` is the one sampled at step `t - 1`.
pub fn expected_transcript(prompt: &[u64], tokens: &[u64], draws: &[u64], inv_t: u64) -> [u64; 4] {
    let k = prompt.len();
    step_inputs(prompt, draws, inv_t)
        .iter()
        .enumerate()
        .fold([0; 4], |t, (i, ins)| {
            let fed = if i < k { prompt[i] } else { tokens[i - k] };
            absorb(t, [ins[0], fed, ins[2], ins[3]])
        })
}

/// What a receiver checks of a receipt of a block: the cycle accepts it at `count`, its state
/// ends in the transcript of the prompt, the tokens and the draws, and the token the last step
/// published is the last one named.
pub fn verify_block(
    cycle: &Cycle,
    count: Count,
    receipt: &[u8],
    prompt: &[u64],
    tokens: &[u64],
    draws: &[u64],
    inv_t: u64,
) -> Result<Accepted, InferCycleError> {
    if prompt.is_empty() || tokens.len() != draws.len() || count != [(prompt.len() + draws.len() - 1) as u64, 0, 0, 0, 0] {
        return Err(InferCycleError::Mismatch("block shape"));
    }
    let accepted = cycle.verify(count, receipt)?;
    let t = expected_transcript(prompt, tokens, draws, inv_t);
    if accepted.state[accepted.state.len() - 4..] != t {
        return Err(InferCycleError::Mismatch("transcript"));
    }
    if accepted.public.last() != tokens.last() {
        return Err(InferCycleError::Mismatch("last token"));
    }
    Ok(accepted)
}
