//! Step programs of the recursive cycle with their native witness compiler.
//!
//! A cycle registers a [`Program`]: the rows of a Lean-emitted `WPRG` or `SLBC` and the
//! ports that carry state and published words. Issuing a step needs every
//! word of the program. [`StepProgram`] solves them from the state and the
//! step's inputs using the same rows, so no second description of a program
//! exists in Rust. Receivers need only [`StepProgram::program`].
use super::WordIvcError;
use crate::simd_jit::CompiledWordWitness;
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::HashPort;
use dsig_sheetpan::transition::prefix::{Ports, Program};
use dsig_slab::slab_circuit::LoadedSlabCircuit;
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
    /// Values of the fixed words among the program's declared inputs.
    fixed: Vec<u64>,
    /// The program's hash ports, every word of which is a given word.
    hashes: Vec<HashPort>,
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
        Self::new(bundle, ports, &[], &given)
    }

    /// A step in the slab form, whose rows may read masked shifts, which a `WPRG` has no bytes for. Its public words are the
    /// `state` words before, the published words and the `state` words after (Lean `WordSlab.portWords`), and the words
    /// before and the published ones are given to the witness compiler.
    pub fn from_lean_slbc(bytes: &[u8], state: usize) -> Result<Self, WordIvcError> {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes).map_err(|_| StepError::Codec)?;
        let io = circuit.pub_io_words();
        if !circuit.is_word_and_only() || io.len() < 2 * state {
            return Err(StepError::BadStatement("expected AND rows and the words of two states").into());
        }
        let (given, state_out) = io.split_at(io.len() - state);
        let (state_in, public) = given.split_at(state);
        let ports = Ports { state_in: state_in.to_vec(), state_out: state_out.to_vec(), public: public.to_vec(), fixed: vec![] };
        let system = circuit.word_system().clone();
        let evaluator = CompiledWordWitness::compile(&system, given).map_err(WordIvcError::Witness)?;
        Ok(Self { program: Program::new(system, ports, &[])?, evaluator, given: given.to_vec(), fixed: vec![], hashes: vec![] })
    }

    /// Register explicit ports and hash ports. `given` lists the words a
    /// caller supplies to [`Self::witness`], in order. Fixed words among the
    /// declared inputs are supplied automatically. The remaining words must
    /// be solvable from the rows, and a fixed word among them is a condition
    /// on what the rows solve. The rows compute no hash, so every word of a
    /// hash port is a given word; [`Self::fill_hashes`] writes the outputs.
    pub fn new(
        bundle: WordCircuitBundle,
        ports: Ports,
        hashes: &[HashPort],
        given: &[usize],
    ) -> Result<Self, WordIvcError> {
        bundle.validate().map_err(|_| StepError::Codec)?;
        if hashes.iter().any(|h| h.input.iter().chain(&h.output).any(|i| !given.contains(i))) {
            return Err(StepError::BadStatement("a hash port reads a word no caller gives").into());
        }
        let supplied = || ports.fixed.iter().filter(|&&(i, _)| i < bundle.input_words);
        let fixed: Vec<u64> = supplied().map(|&(_, v)| v).collect();
        let mut inputs = given.to_vec();
        inputs.extend(supplied().map(|&(i, _)| i));
        let evaluator = CompiledWordWitness::compile(&bundle.and_system, &inputs)
            .map_err(WordIvcError::Witness)?;
        Ok(Self {
            program: Program::from_bundle(bundle, ports, hashes)?,
            evaluator,
            given: given.to_vec(),
            fixed,
            hashes: hashes.to_vec(),
        })
    }

    /// Write the image of each hash port into its output words among
    /// `given`, the words of one application in the order
    /// [`Self::witness`] takes them, so that a caller states the other words
    /// and the step meets its ports. The image is the cycle's own
    /// ([`HashPort::digest`]), which the registration checks.
    pub fn fill_hashes(&self, given: &mut [u64]) -> Result<(), WordIvcError> {
        if given.len() != self.given.len() {
            return Err(WordIvcError::AdviceShape);
        }
        let Some(&top) = self.given.iter().max() else { return Ok(()) };
        let mut lane = vec![0; top + 1];
        for (&i, &v) in self.given.iter().zip(given.iter()) {
            lane[i] = v;
        }
        for port in &self.hashes {
            for (&o, v) in port.output.iter().zip(port.digest(&lane)) {
                lane[o] = v;
            }
        }
        for (&i, v) in self.given.iter().zip(given.iter_mut()) {
            *v = lane[i];
        }
        Ok(())
    }

    /// `copies` applications in a single step, registered once over lanes
    /// ([`Program::repeated`]). [`Self::witness`] then takes the given words
    /// of the first application followed by each later application's given
    /// words other than its state, which it carries over.
    pub fn repeated(self, copies: usize) -> Result<Self, WordIvcError> {
        Ok(Self {
            program: self.program.repeated(copies)?,
            ..self
        })
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// How many words a caller gives [`Self::witness`] for one application:
    /// the state, then the step's own inputs.
    pub fn given_words(&self) -> usize {
        self.given.len()
    }

    /// Solve every program word of every application from the given ones.
    /// The result satisfies the rows only if the inputs are in the
    /// relation, which [`Program::check`] and the proof decide.
    pub fn witness(&self, given: &[u64]) -> Result<Vec<u64>, WordIvcError> {
        let ports = self.program.ports();
        let copies = self.program.copies();
        let words = self.program.witness_words() / copies;
        let carried: Vec<Option<usize>> = self
            .given
            .iter()
            .map(|g| ports.state_in.iter().position(|w| w == g))
            .collect();
        let fresh = carried.iter().filter(|c| c.is_none()).count();
        if given.len() != self.given.len() + (copies - 1) * fresh {
            return Err(WordIvcError::AdviceShape);
        }
        let mut rest = given.iter().copied();
        let mut state: Vec<u64> = vec![];
        let mut out = Vec::with_capacity(copies * words);
        let mut row = vec![0; self.evaluator.lane_stride()];
        for copy in 0..copies {
            let mut inputs: Vec<u64> = carried
                .iter()
                .map(|slot| match slot {
                    Some(j) if copy > 0 => state[*j],
                    _ => rest.next().expect("length checked above"),
                })
                .collect();
            inputs.extend(&self.fixed);
            self.evaluator.eval_1(&inputs, &mut row);
            state = ports.state_out.iter().map(|&i| row[i]).collect();
            out.extend_from_slice(&row[..words]);
        }
        Ok(out)
    }
}

/// [`tab_step`] applied `copies` times in one cycle step. The receipt carries
/// the cells after the last call, that call's arguments and results, and
/// the digest extended once per call.
pub fn tab_steps(copies: usize) -> Result<StepProgram, WordIvcError> {
    tab_step()?.repeated(copies)
}

/// `PanZk.Zkvm.CycleTab.ports`, written by `CycleTabEmit.lean` after it
/// compares the `tab_step.wprog` beside it with `tabStepWprg`.
pub const TAB_STEP_PORTS: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/tab_step.ports");
/// Exact Lean-emitted `WPRG` v1 bytes for `PanZk.Bushel.Examples.tabStepProg`, the whole tab
/// escrow step with its refusal reason (`43,132 B`), emitted by `panzk-cycle-tab-emit`.
pub const TAB_STEP_WPROG_BYTES: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/tab_step.wprog");

/// Decode the `WPRT` v3 bytes of `PanZk.Zkvm.CycleTab.encodePorts`: magic,
/// version, the numbers of state-in, state-out, published and fixed words
/// and of hash ports, the state-in, state-out and published indices, each
/// fixed word as an index and a little-endian `u64` value, then each hash
/// port as the numbers of its input and output words and their indices.
/// Every word is a little-endian `u32`. A Step program has as many state-out
/// words as state-in; a Join program has half as many
/// (`PanZk.Bushel.Cell.joinPorts`). The hash ports of a kit class are
/// `PanZk.Bushel.Kit.Class.hashPorts`.
pub fn ports_from_lean(bytes: &[u8]) -> Result<(Ports, Vec<HashPort>), StepError> {
    if bytes.len() % 4 != 0 {
        return Err(StepError::Codec);
    }
    let mut words = bytes
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]));
    let mut next = || words.next().ok_or(StepError::Codec);
    if next()? != u32::from_le_bytes(*b"WPRT") || next()? != 3 {
        return Err(StepError::Codec);
    }
    let (state_in, state_out, public, fixed, hashes) =
        (next()? as usize, next()? as usize, next()? as usize, next()? as usize, next()? as usize);
    let mut list = |n: usize| -> Result<Vec<usize>, StepError> {
        (0..n).map(|_| next().map(|w| w as usize)).collect()
    };
    let state_in = list(state_in)?;
    let state_out = list(state_out)?;
    let public = list(public)?;
    let fixed = (0..fixed)
        .map(|_| -> Result<(usize, u64), StepError> {
            let index = next()? as usize;
            let low = next()? as u64;
            Ok((index, low | (next()? as u64) << 32))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let hashes = (0..hashes)
        .map(|_| -> Result<HashPort, StepError> {
            let (input, output) = (next()? as usize, next()? as usize);
            let input = (0..input).map(|_| next().map(|w| w as usize)).collect::<Result<_, _>>()?;
            let output = (0..output).map(|_| next().map(|w| w as usize)).collect::<Result<_, _>>()?;
            Ok(HashPort { input, output })
        })
        .collect::<Result<Vec<_>, _>>()?;
    if next().is_ok() {
        return Err(StepError::Codec);
    }
    Ok((Ports { state_in, state_out, public, fixed }, hashes))
}

/// The total tab escrow step `PanZk.Bushel.Examples.tabStepProg` as a cycle
/// program: the pinned bytes the Bushel host itself evaluates, registered
/// under the ports Lean emitted for them ([`TAB_STEP_PORTS`]).
///
/// State is the eight escrow cells. Each step publishes the seven argument
/// words of the call (`tabArgs`) and the four result cells: delta asset,
/// delta amount, refusal code and delta count. A refused call is a step that
/// leaves the state unchanged and publishes its reason. The temporaries, the
/// incoming result cells and the control ports are fixed to the values of
/// `TabStepCircuit::run`, and the returned word to `1`, so a tag that names
/// no operation has no satisfying trace. `PanZk.Zkvm.CycleTab.tabStep_sound`:
/// every satisfying trace under these ports is one call of `tabStep`. A
/// caller gives the state and the seven argument words.
pub fn tab_step() -> Result<StepProgram, WordIvcError> {
    class_step(TAB_STEP_WPROG_BYTES, TAB_STEP_PORTS)
}

/// A compiled bushel operation as a cycle program: the `WPRG` bytes Lean
/// compiled, registered under the `WPRT` ports and hash ports Lean emitted
/// for them (`PanZk.Bushel.Cell.ports`, `PanZk.Bushel.Kit.Class.hashPorts`).
/// A caller gives the state words and the argument words: the published
/// words among the declared inputs. `PanZk.Bushel.Kit.Class.relation_step`:
/// every trace that satisfies the circuit under these ports and hash ports
/// is one step of the class whose call meets its hash ports.
pub fn class_step(wprg: &[u8], ports: &[u8]) -> Result<StepProgram, WordIvcError> {
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(wprg).map_err(|_| StepError::Codec)?;
    let (ports, hashes) = ports_from_lean(ports)?;
    let given: Vec<usize> = ports
        .state_in
        .iter()
        .chain(ports.public.iter().filter(|&&i| i < bundle.input_words))
        .copied()
        .collect();
    StepProgram::new(bundle, ports, &hashes, &given)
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
        assert_eq!((c.words, c.rows, c.state_words, c.public_words), (752, 712, 8, 11));
        assert_eq!((c.digest_blocks, c.segment_vars), (2, 16));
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
        // A tag that names no operation: the rows solve to a trace that
        // returns 0 and leaves the cells as they were. The returned word is
        // fixed to 1, so that trace is outside the relation.
        let given: Vec<u64> = state.into_iter().chain([3, 250, 502, 501, 0, 1000, 3]).collect();
        let w = step.witness(&given).unwrap();
        assert_eq!(p.state_of(&w), state);
        assert!(p.check(&state, &w).is_err());
    }

    #[test]
    fn repeated_tab_steps_carry_the_state() {
        let one = tab_step().unwrap();
        let three = tab_steps(3).unwrap();
        let c = three.program().capacity();
        assert_eq!((c.words, c.rows, c.copies), (752, 712, 3));
        assert_eq!((c.state_words, c.public_words), (8, 11));
        assert_eq!((c.digest_blocks, c.segment_vars), (6, 18));
        let state = [77, 1000, 10, 100, 0, 0, 501, 502];
        let calls = [
            [0, 250, 502, 501, 0, 1000, 3],
            [0, 2000, 502, 501, 0, 1000, 3],
            [0, 600, 502, 501, 0, 1000, 3],
        ];
        let mut given = state.to_vec();
        let mut cursor = state.to_vec();
        let mut public = vec![];
        let mut traces = vec![];
        for args in calls {
            given.extend(args);
            let single: Vec<u64> = cursor.iter().copied().chain(args).collect();
            let w = one.witness(&single).unwrap();
            public.push(one.program().public_of(&w));
            cursor = one.program().state_of(&w);
            traces.extend(w);
        }
        let w = three.witness(&given).unwrap();
        assert_eq!(w, traces);
        let p = three.program();
        p.check(&state, &w).unwrap();
        assert_eq!(p.state_of(&w), cursor);
        for (copy, want) in public.iter().enumerate() {
            assert_eq!(&p.public_at(&w, copy), want);
        }
        assert_eq!(p.public_of(&w), public[2]);
        assert_eq!(cursor[4], 600);
        assert!(three.witness(&given[..given.len() - 1]).is_err());
        // The second call continued from another state.
        let mut bad = w.clone();
        let n = one.program().witness_words();
        let other: Vec<u64> = [78, 1000, 10, 100, 0, 0, 501, 502].into_iter().chain(calls[1]).collect();
        bad[n..2 * n].copy_from_slice(&one.witness(&other).unwrap());
        assert!(p.check(&state, &bad).is_err());
    }
}
